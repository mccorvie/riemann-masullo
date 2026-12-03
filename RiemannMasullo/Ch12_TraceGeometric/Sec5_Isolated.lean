module

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import RiemannMasullo.AppA_AlgebraicNT.Sec2b
import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.AppB_AnalyticNT.Sec4b
import RiemannMasullo.AppC_LCTVS.Sec3a_DenseIntertwinerTrace
import RiemannMasullo.AppC_LCTVS.Sec3a_part2
import RiemannMasullo.AppC_LCTVS.Sec3b_HilbertSchmidtProduct
import RiemannMasullo.AppD_SchwartzBruhat.Sec1c
import RiemannMasullo.AppD_SchwartzBruhat.Sec1d
import RiemannMasullo.Ch03_IdelicZeta.Sec3
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec4a
import RiemannMasullo.Ch11_ShellStructure.Sec3_Indentation
import RiemannMasullo.Ch12_TraceGeometric.Sec1b
import RiemannMasullo.Ch12_TraceGeometric.Sec4
import RiemannMasullo.Ch12_TraceGeometric.Sec5_SharpOrbitalDiagonal
import RiemannMasullo.ForMathlib.Analysis.Complex.ExpSumUniqueness
import RiemannMasullo.ForMathlib.Analysis.Meromorphic.VerticalStripZeros
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels
public import RiemannMasullo.Ch11_ShellStructure.Sec3
public import RiemannMasullo.Ch12_TraceGeometric.Sec5

/-! # Isolated statements of §12.5

The projective strip kernel and its consequences for the smoothened geometric diagonal.

## The projective strip kernel needed for (12.5.1.4)

The first theorem supplies the kernel hypothesis of the smoothened diagonal formula in §12.5.
The second theorem specializes that formula to this kernel.
-/

@[expose] public noncomputable section

open MeasureTheory NumberField Set
open scoped NNReal

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (zero_lt_one.trans hs₁(hs)).le

/-- Paper: (12.5.1.4), p. 520. For a test vanishing on the norm-one classes, a projective
Sobolev tensor represents convolution by the test after spectral projection at twist 1/2.
Reconstruction: Definition 10.4.3.7(2), p. 473, subtracts the spectral kernel. Using this
subtraction on p. 520 presupposes a tensor for the operator in (10.4.3.45).
Deviation: We ask for any representing tensor, restricted to the positive half-widths and
tests of Theorem 12.5.1.1. We impose no finite-rank expansion on the tensor.
Quotient nuclearity and a finite decomposition into weighted adjoints give the representing
tensor. The paper uses it on pp. 520, 522. -/
theorem exists_projectiveKernel_stripTestAction_spectralProjection
    (φ : BruhatCompactSupport C𝔽) (_hφ : ∀ g : C₁, φ.val g = 0)
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) :
    ∃ K, sobolevProjectiveKernelOperator (F := F) hα.le hs₀(hs) K =
      (hardySobolevTestAction μ𝔽 m𝔽 (-α) α s ((neg_nonpos.mpr hα.le).trans hα.le) hs₀(hs) φ).comp
        (spectralProjection (F := F) (1 / 2) hα.le hs₀(hs)) := by
  exact stripTestAction_spectralProjection_has_projectiveKernel (1 / 2) hα.le hs₀(hs) φ

/-- Paper: (12.5.1.4), p. 520. The smoothened geometric diagonal is Haar-integrable, and the
strip zero terms sum absolutely to its negative integral.
Deviation: As in §12.5 of the library, a measurable D′-sequence specifies the smoothening,
and the sum uses the closed strip with strict reciprocal-weight multiplicities on its edges.
It agrees with the printed interior sum when both edges are zero-free.
The projective kernel above supplies the witness in the smoothened diagonal formula. -/
theorem hasSum_stripZeros_neg_integral_smoothenedDiagonal_of_vanishing
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let hK := exists_projectiveKernel_stripTestAction_spectralProjection φ hφ hα hs
    let diagonal (x : C𝔽) := dSequenceKernelSmoothening μ𝔽 U
      (globalStripGeometricKernel (F := F) (1 / 2) hα.le hs₁(hs) φ hK) (x, x)
    let shift (b t : ℝ) := (b : ℂ) + (t : ℂ) * Complex.I
    let order (η : PontryaginDual C𝔽) := meromorphicOrderAt (continuedCompletedHeckeL η)
    let Z := {z : PontryaginDual C₁ × ℝ × ℝ //
      z.2.1 ∈ Icc (-α) α ∧ 0 < order (χ z.1) (shift (1 / 2 + z.2.1) z.2.2)}
    let term (z : Z) := ((spectralStripMultiplicity α s z.val.2.1
      (order (χ z.val.1) (shift (1 / 2 + z.val.2.1) z.val.2.2)).untop₀.toNat : ℕ) : ℂ) *
      modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
        μ𝔽 φ.val (ideleClassNormTwist (χ z.val.1) (shift z.val.2.1 z.val.2.2))
    Integrable diagonal μ𝔽 ∧ Summable (fun z ↦ ‖term z‖) ∧
      HasSum term (-(∫ x, diagonal x ∂μ𝔽)) :=
  hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hφ χ hχ hα hs
    (exists_projectiveKernel_stripTestAction_spectralProjection φ hφ hα hs) U hU hBorel

section OpenDifferentiationSequence

open Filter Function MeasureTheory Set Topology
open NumberField InfinitePlace.Completion IsDedekindDomain
open scoped BigOperators ENNReal Pointwise NumberField.AdeleRing
open scoped RestrictedProduct

/-- The images of shrinking balls times compact open subgroups form an open D′-sequence.
A fixed finite cover of the radius-two ball controls the doubling bound after rescaling
and applying the homomorphism. -/
private theorem exists_open_isDPrimeSequence_image_ball_prod
    {E K Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CommGroup K] [TopologicalSpace K] [CommGroup Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : Multiplicative E × K →* Y) (hq : Continuous q) (hopen : IsOpenMap q)
    (μ : Measure Y) [μ.IsHaarMeasure] (L : ℕ → OpenSubgroup K)
    (hcompact : ∀ n, IsCompact (L n : Set K)) (hanti : Antitone (fun n ↦ (L n : Set K)))
    (hK : ∀ W ∈ 𝓝 (1 : K), ∃ n, (L n : Set K) ⊆ W) :
    ∃ U : ℕ → Set Y, IsDPrimeSequence μ U ∧ ∀ n, IsOpen (U n) := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B (n : ℕ) : Set (Multiplicative E) := Metric.ball (0 : E) (r n)
  let U (n : ℕ) : Set Y := q '' (B n ×ˢ (L n : Set K))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hBanti : Antitone B := by
    intro j k hjk
    apply Metric.ball_subset_ball
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)
  have hUopen (n : ℕ) : IsOpen (U n) := hopen _ (Metric.isOpen_ball.prod (L n).isOpen)
  have hUone (n : ℕ) : 1 ∈ U n := by
    simpa only [map_one] using
      mem_image_of_mem q (show (1 : Multiplicative E × K) ∈ B n ×ˢ (L n : Set K) from
        ⟨Metric.mem_ball_self (hr n), (L n).one_mem⟩)
  have hUpos (n : ℕ) : 0 < μ (U n) := (hUopen n).measure_pos μ ⟨1, hUone n⟩
  have hUfin (n : ℕ) : μ (U n) < ∞ := by
    refine (measure_mono (image_mono
      (Set.prod_mono Metric.ball_subset_closedBall Subset.rfl))).trans_lt ?_
    exact (((isCompact_closedBall (0 : E) (r n)).prod (hcompact n)).image hq).measure_lt_top
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : E) 2).elim_finite_subcover
    (fun a ↦ Metric.ball a 1) (fun _ ↦ Metric.isOpen_ball)
    (fun a _ ↦ mem_iUnion.mpr ⟨a, Metric.mem_ball_self zero_lt_one⟩)
  have hdiff (n : ℕ) : U n * (U n)⁻¹ ⊆
      q '' ((Metric.closedBall (0 : E) (2 * r n) : Set (Multiplicative E)) ×ˢ (L n : Set K)) := by
    change (q '' _) * (q '' _)⁻¹ ⊆ _
    rw [← Set.image_inv, ← Set.image_mul]
    apply Set.image_mono
    rintro _ ⟨x, hx, z, hz, rfl⟩
    have hz' : z⁻¹ ∈ B n ×ˢ (L n : Set K) := hz
    have hxn : ‖x.1.toAdd‖ < r n := by
      have hm : x.1.toAdd ∈ Metric.ball (0 : E) (r n) := hx.1
      simpa only [Metric.mem_ball, dist_zero_right] using hm
    have hzn : ‖z.1.toAdd‖ < r n := by
      have hm : -z.1.toAdd ∈ Metric.ball (0 : E) (r n) := hz'.1
      simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hm
    have hzK : z.2⁻¹ ∈ L n := hz'.2
    refine ⟨?_, (L n).mul_mem hx.2 (inv_mem_iff.mp hzK)⟩
    change x.1.toAdd + z.1.toAdd ∈ Metric.closedBall (0 : E) (2 * r n)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith)
  let P (n : ℕ) (a : E) : Set Y :=
    (fun y ↦ (q (Multiplicative.ofAdd (r n • a), 1))⁻¹ * y) ⁻¹' U n
  have hscaled (n : ℕ) : q '' ((Metric.closedBall (0 : E) (2 * r n) :
      Set (Multiplicative E)) ×ˢ (L n : Set K)) ⊆ ⋃ a ∈ T, P n a := by
    rintro _ ⟨x, ⟨hx, hxK⟩, rfl⟩
    have hxn : ‖x.1.toAdd‖ ≤ 2 * r n := by
      have hm : x.1.toAdd ∈ Metric.closedBall (0 : E) (2 * r n) := hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using hm
    have hunit : (r n)⁻¹ • x.1.toAdd ∈ Metric.closedBall (0 : E) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_iff₀' (hr n)).mpr hxn
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hT hunit)
    obtain ⟨haT, haBall⟩ := mem_iUnion.mp ha
    have haDist : dist ((r n)⁻¹ • x.1.toAdd) a < (1 : ℝ) := haBall
    have hdis : dist x.1.toAdd (r n • a) < r n := by
      calc
        dist x.1.toAdd (r n • a) = dist (r n • ((r n)⁻¹ • x.1.toAdd)) (r n • a) := by
          rw [smul_inv_smul₀ (hr n).ne']
        _ = r n * dist ((r n)⁻¹ • x.1.toAdd) a := by
          rw [dist_smul₀, Real.norm_of_nonneg (hr n).le]
        _ < r n := by simpa only [mul_one] using mul_lt_mul_of_pos_left haDist (hr n)
    refine mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨haT, ?_⟩⟩
    change (q (Multiplicative.ofAdd (r n • a), 1))⁻¹ * q x ∈ U n
    rw [← map_inv, ← map_mul]
    apply mem_image_of_mem
    refine ⟨?_, ?_⟩
    · change -(r n • a) + x.1.toAdd ∈ Metric.ball (0 : E) (r n)
      rw [Metric.mem_ball, dist_zero_right, add_comm, ← sub_eq_add_neg, ← dist_eq_norm]
      exact hdis
    · change (1 : K)⁻¹ * x.2 ∈ (L n : Set K)
      simpa only [inv_one, one_mul] using hxK
  have hP (n : ℕ) (a : E) : μ (P n a) = μ (U n) := by
    let g := (q (Multiplicative.ofAdd (r n • a), 1))⁻¹
    change μ ((g * ·) ⁻¹' U n) = μ (U n)
    have hg : Measurable (fun y : Y ↦ g * y) := (continuous_const.mul continuous_id).measurable
    rw [← Measure.map_apply hg (hUopen n).measurableSet, map_mul_left_eq_self]
  refine ⟨U, ⟨⟨fun n ↦ ⟨hUone n, (hUopen n).measurableSet.nullMeasurableSet,
    hUpos n, hUfin n⟩, fun j k hjk ↦ image_mono (Set.prod_mono (hBanti hjk) (hanti hjk)),
    (T.card : ℝ) + 1, by positivity, fun n ↦ ⟨?_, ?_⟩⟩, ?_⟩, hUopen⟩
  · exact (hUpos n).trans_le (measure_mono (Set.subset_mul_left _ (by simpa using hUone n)))
  · calc
      μ (U n * (U n)⁻¹) ≤ μ (⋃ a ∈ T, P n a) := measure_mono ((hdiff n).trans (hscaled n))
      _ ≤ ∑ a ∈ T, μ (P n a) := measure_biUnion_finset_le T _
      _ = (T.card : ℝ≥0∞) * μ (U n) := by simp only [hP, Finset.sum_const, nsmul_eq_mul]
      _ < ENNReal.ofReal ((T.card : ℝ) + 1) * μ (U n) :=
        ENNReal.mul_lt_mul_left (hUpos n).ne' (hUfin n).ne
          (ENNReal.natCast_lt_ofReal.mpr (by linarith))
  · intro W hW
    have hpre : q ⁻¹' W ∈ 𝓝 ((1 : Multiplicative E), (1 : K)) := by
      change q ⁻¹' W ∈ 𝓝 (1 : Multiplicative E × K)
      apply hq.continuousAt.preimage_mem_nhds
      rwa [map_one]
    obtain ⟨V, hV, Z, hZ, hVZ⟩ := mem_nhds_prod_iff.mp hpre
    change V ∈ 𝓝 (0 : E) at hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
    have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    obtain ⟨k, hk⟩ := hK Z hZ
    refine ⟨max j k, image_subset_iff.mpr ((Set.prod_mono ?_ ?_).trans hVZ)⟩
    · exact (hBanti (le_max_left _ _)).trans ((Metric.ball_subset_ball hj.le).trans hεV)
    · exact (hanti (le_max_right _ _)).trans hk

private def realExpUnits : Multiplicative ℝ →* ℝˣ where
  toFun x := Units.mk0 (Real.exp x.toAdd) (Real.exp_ne_zero _)
  map_one' := Units.ext Real.exp_zero
  map_mul' x y := Units.ext (Real.exp_add x.toAdd y.toAdd)

private def complexExpUnits : Multiplicative ℂ →* ℂˣ where
  toFun x := Units.mk0 (Complex.exp x.toAdd) (Complex.exp_ne_zero _)
  map_one' := Units.ext Complex.exp_zero
  map_mul' x y := Units.ext (Complex.exp_add x.toAdd y.toAdd)

private theorem exists_mixedExp_open (F : Type*) [Field F] [NumberField F] :
    ∃ e : Multiplicative (mixedEmbedding.mixedSpace F) →* (InfiniteAdeleRing F)ˣ,
      Continuous e ∧ IsOpenMap e := by
  classical
  let R := {w : InfinitePlace F // w.IsReal}
  let C := {w : InfinitePlace F // w.IsComplex}
  let M := mixedEmbedding.mixedSpace F
  have hrcont : Continuous realExpUnits :=
    Units.isEmbedding_val₀.continuous_iff.mpr Real.continuous_exp
  have hccont : Continuous complexExpUnits :=
    Units.isEmbedding_val₀.continuous_iff.mpr Complex.continuous_exp
  have hropen : IsOpenMap realExpUnits :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).isOpenMap_iff.mpr Real.isOpenEmbedding_exp.isOpenMap
  have hcopen : IsOpenMap complexExpUnits :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).isOpenMap_iff.mpr Complex.isOpenMap_exp
  let w : Multiplicative M →* ((R → ℝˣ) × (C → ℂˣ)) :=
    { toFun := fun x ↦ (fun j ↦ realExpUnits (.ofAdd (x.toAdd.1 j)),
                        fun j ↦ complexExpUnits (.ofAdd (x.toAdd.2 j)))
      map_one' := Prod.ext (funext fun _ ↦ map_one realExpUnits) (funext fun _ ↦ map_one complexExpUnits)
      map_mul' := fun x y ↦ Prod.ext (funext fun _ ↦ map_mul realExpUnits _ _)
        (funext fun _ ↦ map_mul complexExpUnits _ _) }
  have hwcont : Continuous w := (Continuous.piMap fun _ : R ↦ hrcont).prodMap
    (Continuous.piMap fun _ : C ↦ hccont)
  have hwopen : IsOpenMap w := (IsOpenMap.piMap (fun _ : R ↦ hropen)
      (Filter.eventually_cofinite.mpr (Set.toFinite _))).prodMap
    (IsOpenMap.piMap (fun _ : C ↦ hcopen) (Filter.eventually_cofinite.mpr (Set.toFinite _)))
  let m := InfiniteAdeleRing.ringEquiv_mixedSpace F
  have hm : Continuous m := by
    change Continuous (fun x ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F x)
    simp only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (continuous_pi fun v ↦ (isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
      (continuous_apply v.val)).prodMk
      (continuous_pi fun v ↦ (isometry_extensionEmbedding v.val).continuous.comp
        (continuous_apply v.val))
  let (v : InfinitePlace F) : SecondCountableTopology v.Completion :=
    (isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (InfiniteAdeleRing F) :=
    inferInstanceAs (SecondCountableTopology (∀ v : InfinitePlace F, v.Completion))
  let mH := m.toEquiv.toHomeomorphOfContinuousOpen hm
    (m.toAddMonoidHom.isOpenMap_of_sigmaCompact m.surjective hm)
  let mU := Units.mapContinuousMulEquiv (ContinuousMulEquiv.mk' mH (map_mul m))
  let pR := ContinuousMulEquiv.piUnits (M := fun _ : R ↦ ℝ)
  let pC := ContinuousMulEquiv.piUnits (M := fun _ : C ↦ ℂ)
  let pU := (ContinuousMulEquiv.prodUnits (R → ℝ) (C → ℂ)).trans
    (ContinuousMulEquiv.mk' (pR.toHomeomorph.prodCongr pC.toHomeomorph)
      (fun x y ↦ Prod.ext (map_mul pR x.1 y.1) (map_mul pC x.2 y.2)))
  let e := (mU.trans pU).symm
  exact ⟨e.toMonoidHom.comp w, e.continuous.comp hwcont, e.isOpenMap.comp hwopen⟩

local notation "Primes(" F ")" => HeightOneSpectrum (𝓞 F)
local notation "𝕀[" F "]" => IdeleGroup (𝓞 F) F
local notation "C[" F "]" => IdeleClassGroup (𝓞 F) F
local notation "MixedExp(" F ")" => Multiplicative (mixedEmbedding.mixedSpace F)
local notation "IntegralUnitProduct(" F ")" =>
  (∀ v : Primes(F), ↥((v.adicCompletionIntegers F).units))

private theorem countable_primeIdeals (F : Type*) [Field F] [NumberField F] :
    Countable Primes(F) := by
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable (𝓞 F) := RingOfIntegers.coe_injective.countable
  let : Countable (Ideal (𝓞 F)) := by
    refine Function.Surjective.countable
      (f := fun s : Finset (𝓞 F) => Ideal.span (s : Set (𝓞 F))) ?_
    intro I
    exact (IsNoetherian.noetherian I : I.FG)
  exact HeightOneSpectrum.asIdeal_injective.countable

private theorem integralUnitProduct_topology (F : Type*) [Field F] [NumberField F] :
    CompactSpace IntegralUnitProduct(F) ∧ TotallyDisconnectedSpace IntegralUnitProduct(F) ∧
      FirstCountableTopology IntegralUnitProduct(F) := by
  let : Countable Primes(F) := countable_primeIdeals F
  have (v : Primes(F)) : CompactSpace ↥((v.adicCompletionIntegers F).units) := by
    have : CompactSpace (v.adicCompletionIntegers F) := compactSpace_adicCompletionIntegers v
    exact isCompact_iff_compactSpace.mp
      (Submonoid.units_isCompact (isCompact_iff_compactSpace.mpr this))
  have (v : Primes(F)) : TotallyDisconnectedSpace ↥((v.adicCompletionIntegers F).units) := by
    have : TotallyDisconnectedSpace (v.adicCompletion F)ˣ :=
      ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn
        Units.val_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
    infer_instance
  have (v : Primes(F)) : FirstCountableTopology ↥((v.adicCompletionIntegers F).units) := by
    have : FirstCountableTopology (v.adicCompletion F)ˣ :=
      Units.isEmbedding_val₀.firstCountableTopology
    exact Topology.IsInducing.subtypeVal.firstCountableTopology
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Paper: Lemma A.5.2.17(1), p. 577. The idèle class group has an open Borel
D′-sequence for any Haar normalization, as needed for the diagonal in §12.5.
Deviation: Exponential images of mixed-space balls times compact open integral-unit
subgroups replace the printed neighborhoods in (A.5.2.24), for which see ERRATA F220. -/
theorem exists_open_isDPrimeSequence_ideleClassGroup (F : Type*) [Field F] [NumberField F]
    [MeasurableSpace C[F]] [BorelSpace C[F]]
    (ν : Measure C[F]) [ν.IsHaarMeasure] :
    ∃ V : ℕ → Set C[F], IsDPrimeSequence ν V ∧ ∀ n, IsOpen (V n) := by
  classical
  let K := IntegralUnitProduct(F)
  let π := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  obtain ⟨_, _, hI_grp, ⟨e, -⟩, -, -⟩ := ideleGroup_topology F
  obtain ⟨a, hacont, haopen⟩ := exists_mixedExp_open F
  let RF := Πʳ v : Primes(F), [(v.adicCompletion F)ˣ, (v.adicCompletionIntegers F).units]
  let i : K →* RF :=
    { toFun := RestrictedProduct.structureMap _ _ Filter.cofinite
      map_one' := by ext v; rfl
      map_mul' := by intro x y; ext v; rfl }
  have hiemb : IsOpenEmbedding i :=
    RestrictedProduct.isOpenEmbedding_structureMap fun v ↦
      Submonoid.isOpen_units (Valued.isOpen_valuationSubring (v.adicCompletion F))
  let πU := ContinuousMulEquiv.piUnits (M := fun v : InfinitePlace F ↦ v.Completion)
  let a' := πU.toMonoidHom.comp a
  let f : MixedExp(F) × K →* 𝕀[F] := e.symm.toMonoidHom.comp (a'.prodMap i)
  have hfcont : Continuous f :=
    e.symm.continuous.comp ((πU.continuous.comp hacont).prodMap hiemb.continuous)
  have hfopen : IsOpenMap f :=
    e.symm.isOpenMap.comp ((πU.isOpenMap.comp haopen).prodMap hiemb.isOpenMap)
  obtain ⟨hKcompact, hKtd, hKfc⟩ := integralUnitProduct_topology F
  have hbasis : (𝓝 (1 : K)).HasBasis (fun L : OpenSubgroup K ↦ IsCompact (L : Set K))
      (fun L ↦ (L : Set K)) := by
    refine ⟨fun W ↦ ⟨exists_compact_openSubgroup_sub_mem_nhds, ?_⟩⟩
    rintro ⟨L, _, hLW⟩
    exact mem_of_superset L.mem_nhds_one hLW
  obtain ⟨L, hLcompact, hL⟩ := hbasis.exists_antitone_subbasis
  exact exists_open_isDPrimeSequence_image_ball_prod (π.comp f)
    (QuotientGroup.continuous_mk.comp hfcont) (QuotientGroup.isOpenMap_coe.comp hfopen) ν
    L hLcompact hL.antitone (fun _ hW ↦ hL.mem_iff.mp hW)

end OpenDifferentiationSequence

/-! ## Localizing the kernel condition

Tests supported in any prescribed nonempty open set of log norms suffice to check the kernel condition.
-/

section KernelLocalization

open scoped ContDiff

local notation "ℓ" => logIdeleClassNorm F
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 ℓ (-α) α s
local notation "A(" ha ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs φ
local notation "T(" ha ", " hs ", " g ")" =>
  hardySobolevTranslation μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs g
local notation "kerExists(" ha ", " hs ", " P ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) ha hs K = (A(ha, hs, φ)).comp P)

private theorem kernelLocalization_exists_translate (g : C𝔽) (φ : BruhatCompactSupport C𝔽) :
    ∃ ψ : BruhatCompactSupport C𝔽, ∀ x, ψ.val x = φ.val (g⁻¹ * x) := by
  have hφ := modulationWeight_mem_schwartzBruhat m𝔽 univ ⟨0, mem_univ _⟩
    ⟨φ.val, bruhatCompactSupport_le_modulatedExponentialDecay m𝔽 univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
      (fun t ↦ ⟨QuotientGroup.mk (canonicalIdeleNormSection F t),
        canonicalIdeleNormSection_rightInverse F t⟩) φ.property⟩
  rw [modulationWeight_zero] at hφ
  let f : SchwartzBruhat C𝔽 := ⟨φ.val, hφ⟩
  have hsm := schwartzBruhat_isBruhatSmooth (schwartzBruhatTranslate g f)
  have hc := (show HasCompactSupport φ.val from φ.property.2).comp_homeomorph
    (Homeomorph.mulLeft g⁻¹)
  exact ⟨⟨_, (mem_bruhatSmoothSubmodule_iff _).mpr hsm, hc⟩, fun _ ↦ rfl⟩

/-- Left translating a test postcomposes its weighted strip convolution with the same
translation. -/
theorem stripTestAction_translate {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (g : C𝔽) (φ ψ : BruhatCompactSupport C𝔽) (hψ : ∀ x, ψ.val x = φ.val (g⁻¹ * x)) :
    A(ha, hs, ψ) = (T(ha, hs, g)).comp (A(ha, hs, φ)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  apply (withDensity_absolutelyContinuous μ𝔽 _).ae_eq
  have hφ := hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs φ u
  have htr := (measurePreserving_mul_left μ𝔽 g⁻¹).quasiMeasurePreserving.ae_eq_comp hφ
  have ht := hardySobolevTranslation_apply μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs g
    (A(ha, hs, φ) u)
  filter_upwards [hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr ha).trans ha) hs ψ u,
    htr, ht] with x hx hy hz
  refine hx.trans ((?_ : lcaConvolution μ𝔽 ψ.val u x =
    lcaConvolution μ𝔽 φ.val u (g⁻¹ * x)).trans (hy.symm.trans hz.symm))
  unfold lcaConvolution
  rw [← integral_mul_left_eq_self (fun y ↦ ψ.val y * u (y⁻¹ * x)) g]
  apply integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [hψ, inv_mul_cancel_left, mul_inv_rev, mul_assoc]

private theorem kernelLocalization_nuclear_iff {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (B : W(α, s) →L[ℂ] W(α, s)) :
    (∃ K, sobolevProjectiveKernelOperator (F := F) ha hs K = B) ↔ IsNuclearOperator B := by
  refine ⟨fun ⟨K, hK⟩ ↦ (existsUnique_sobolevProjectiveKernel_iff_nuclear ha hs B).mp
    ⟨K, hK, fun L hL ↦ sobolevProjectiveKernelOperator_injective ha hs (hL.trans hK.symm)⟩,
    fun h ↦ ((existsUnique_sobolevProjectiveKernel_iff_nuclear ha hs B).mpr h).exists⟩

/-- Translating a test preserves projective kernel existence after any fixed input
operator on the strip. The inverse translation gives the converse. -/
theorem stripTestAction_projectiveKernel_translate_iff {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) (g : C𝔽) (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ x, ψ.val x = φ.val (g⁻¹ * x)) :
    kerExists(ha, hs, P, ψ) ↔ kerExists(ha, hs, P, φ) := by
  have h (g : C𝔽) (f k : BruhatCompactSupport C𝔽) (hk : ∀ x, k.val x = f.val (g⁻¹ * x))
      (hK : kerExists(ha, hs, P, f)) : kerExists(ha, hs, P, k) := by
    apply (kernelLocalization_nuclear_iff ha hs _).mpr
    rw [stripTestAction_translate ha hs g f k hk]
    exact mul_mem_nuclearEndomorphisms_left _ ⟨_, (kernelLocalization_nuclear_iff ha hs _).mp hK⟩
  exact ⟨h g⁻¹ ψ φ (fun x ↦ by simp only [inv_inv, hψ, inv_mul_cancel_left]), h g φ ψ hψ⟩

/-- For a translated test the trace norm on the strip is bounded by the endpoint
exponential times the Sobolev polynomial. This applies to any fixed input operator. -/
theorem stripTestAction_translate_traceNorm_le {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) (g : C𝔽) (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ x, ψ.val x = φ.val (g⁻¹ * x)) (N : nuclearEndomorphisms (W(α, s)))
    (hN : N.val = (A(ha, hs, φ)).comp P) :
    ∃ M : nuclearEndomorphisms (W(α, s)), M.val = (A(ha, hs, ψ)).comp P ∧
      traceNorm M ≤ Real.exp (α * |ℓ g|) * (1 + |ℓ g|) ^ (s / 2) * traceNorm N := by
  let T := T(ha, hs, g)
  refine ⟨⟨T * N.val, mul_mem_nuclearEndomorphisms_left T N⟩, ?_, ?_⟩
  · change T * N.val = _
    rw [hN, stripTestAction_translate ha hs g φ ψ hψ]
    rfl
  · have hn : 0 ≤ traceNorm N := by
      let : Norm (nuclearEndomorphisms (W(α, s))) := ⟨traceNorm⟩
      exact (traceNorm_normedSpaceCore (H := W(α, s))).norm_nonneg N
    refine (traceNorm_mul_left_le T N).trans (mul_le_mul_of_nonneg_right ?_ hn)
    apply (norm_hardySobolevTranslation_le μ𝔽 m𝔽 (-α) α s _ hs g).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    apply max_le <;> apply Real.exp_le_exp.mpr
    · calc -α * ℓ g = α * (-ℓ g) := by ring
           _ ≤ α * |ℓ g| := mul_le_mul_of_nonneg_left (neg_le_abs _) ha
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) ha

private theorem kernelLocalization_continuous_log : Continuous (ℓ : C𝔽 → ℝ) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp (m𝔽).continuous)).log
    fun g ↦ NNReal.coe_ne_zero.mpr (m𝔽 g).ne_zero

private theorem kernelLocalization_log_mul (g x : C𝔽) : ℓ (g * x) = ℓ g + ℓ x := by
  change Real.log ((ideleClassNorm F (g * x)).val : ℝ) = _
  rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
    (NNReal.coe_ne_zero.mpr (ideleClassNorm F g).ne_zero)
    (NNReal.coe_ne_zero.mpr (ideleClassNorm F x).ne_zero)]

private theorem kernelLocalization_log_surjective : Function.Surjective (ℓ : C𝔽 → ℝ) := by
  intro t
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  let g : C𝔽 := QuotientGroup.mk (canonicalIdeleNormSection F (e t))
  refine ⟨g, ?_⟩
  change Real.log ((ideleClassNorm F g).val : ℝ) = _
  rw [show ideleClassNorm F g = e t from canonicalIdeleNormSection_rightInverse F (e t)]
  exact Real.log_exp _


open scoped Manifold in
private theorem kernelLocalization_real_partition {K U : Set ℝ} (hc : IsCompact K)
    (ho : IsOpen U) {u : ℝ} (hu : u ∈ U) :
    ∃ (S : Finset ℝ) (ρ : S → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (ρ i)) ∧
      (∀ i t, t ∈ tsupport (ρ i) → (u - i.val) + t ∈ U) ∧
      ∀ t ∈ K, ∑ i, ρ i t = 1 := by
  classical
  let V (t : ℝ) := (fun x : ℝ ↦ (u - t) + x) ⁻¹' U
  have hV (t : ℝ) : IsOpen (V t) := ho.preimage (continuous_const.add continuous_id)
  obtain ⟨S, hS⟩ := hc.elim_finite_subcover V hV fun t _ ↦
    mem_iUnion.mpr ⟨t, by simpa only [V, mem_preimage, sub_add_cancel] using hu⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ) hc.isClosed
    (fun i : S ↦ V i.val) (fun i ↦ hV i.val) (by simpa only [iUnion_subtype] using hS)
  refine ⟨S, fun i t ↦ ρ i t, fun i ↦ contMDiff_iff_contDiff.mp (ρ i).contMDiff,
    fun i _ ht ↦ hρ i ht, fun t ht ↦ ?_⟩
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one ht

private def kernelLocalization_profile (φ : BruhatCompactSupport C𝔽) (r : ℝ → ℝ)
    (hr : ContDiff ℝ ∞ r) : BruhatCompactSupport C𝔽 :=
  ⟨fun x ↦ (r (ℓ x) : ℂ) * φ.val x, (mem_bruhatSmoothSubmodule_iff _).mpr fun p ↦
    isBruhatContDiff_mul (isBruhatSmooth_logProfile m𝔽 (Complex.ofRealCLM.contDiff.comp hr) p)
      ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1 p),
    (show HasCompactSupport φ.val from φ.property.2).mul_left⟩

private theorem kernelLocalization_profile_support (φ : BruhatCompactSupport C𝔽)
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r) :
    tsupport (kernelLocalization_profile φ r hr).val ⊆ ℓ ⁻¹' tsupport r :=
  tsupport_mul_subset_left.trans ((tsupport_comp_subset_preimage
    (fun t : ℝ ↦ (r t : ℂ)) kernelLocalization_continuous_log).trans
    (preimage_mono (tsupport_comp_subset Complex.ofReal_zero r)))

private theorem kernelLocalization_profile_sum {ι : Type*} [Fintype ι] (φ : BruhatCompactSupport C𝔽)
    (r : ι → ℝ → ℝ) (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (h1 : ∀ t ∈ ℓ '' tsupport φ.val, ∑ i, r i t = 1) :
    φ = ∑ i, kernelLocalization_profile φ (r i) (hr i) := by
  classical
  apply Subtype.ext
  funext x
  let ev : BruhatCompactSupport C𝔽 →+ ℂ :=
    { toFun k := k.val x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change φ.val x = ev (∑ i, kernelLocalization_profile φ (r i) (hr i))
  rw [map_sum]
  change φ.val x = ∑ i, (r i (ℓ x) : ℂ) * φ.val x
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases hx : x ∈ tsupport φ.val
  · rw [h1 _ (mem_image_of_mem ℓ hx), Complex.ofReal_one, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private theorem kernelLocalization_shift_support {U : Set ℝ} (d : ℝ) (f : BruhatCompactSupport C𝔽)
    (hf : ∀ x ∈ tsupport f.val, d + ℓ x ∈ U) :
    ∃ (g : C𝔽) (ψ : BruhatCompactSupport C𝔽), tsupport ψ.val ⊆ ℓ ⁻¹' U ∧
      ∀ x, f.val x = ψ.val (g⁻¹ * x) := by
  obtain ⟨g, hg⟩ := kernelLocalization_log_surjective (F := F) d
  obtain ⟨ψ, hψ⟩ := kernelLocalization_exists_translate g f
  refine ⟨g⁻¹, ψ, ?_, fun x ↦ by simp only [inv_inv, hψ, inv_mul_cancel_left]⟩
  intro x hx
  have he : ψ.val = f.val ∘ (fun y ↦ g⁻¹ * y) := funext hψ
  have hy := hf (g⁻¹ * x) (tsupport_comp_subset_preimage f.val
    (continuous_const.mul continuous_id) (he ▸ hx))
  rwa [← hg, ← kernelLocalization_log_mul, mul_inv_cancel_left] at hy

/-- A compact Bruhat test is a finite sum of translates of tests supported in any
prescribed nonempty open log-norm set. The summands and translations depend only on
the test and the set, so the same decomposition works at every strip width. -/
theorem bruhatCompactSupport_finite_sum_translates_of_logNorm {U : Set ℝ} (ho : IsOpen U)
    (hne : U.Nonempty) (φ : BruhatCompactSupport C𝔽) :
    ∃ (S : Finset ℝ) (f ψ : S → BruhatCompactSupport C𝔽) (g : S → C𝔽),
      φ = ∑ i, f i ∧ (∀ i, tsupport (ψ i).val ⊆ ℓ ⁻¹' U) ∧
      ∀ i x, (f i).val x = (ψ i).val ((g i)⁻¹ * x) := by
  classical
  obtain ⟨u, hu⟩ := hne
  have hc : IsCompact (ℓ '' tsupport φ.val) :=
    (show HasCompactSupport φ.val from φ.property.2).image kernelLocalization_continuous_log
  obtain ⟨S, ρ, hr, hsup, hsum⟩ := kernelLocalization_real_partition hc ho hu
  let f (i : S) := kernelLocalization_profile φ (ρ i) (hr i)
  have piece (i : S) := kernelLocalization_shift_support (u - i.val) (f i)
    (fun x hx ↦ hsup i (ℓ x) (kernelLocalization_profile_support φ (ρ i) (hr i) hx))
  choose g ψ hψ he using piece
  exact ⟨S, f, ψ, g, kernelLocalization_profile_sum φ ρ hr hsum, hψ, he⟩

private theorem kernelLocalization_sum {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) {ι : Type*} [Fintype ι] (f : ι → BruhatCompactSupport C𝔽)
    (h : ∀ i, kerExists(ha, hs, P, f i)) : kerExists(ha, hs, P, ∑ i, f i) := by
  classical
  choose kernels hk using h
  refine ⟨∑ i, kernels i, ?_⟩
  rw [map_sum, map_sum]
  change ∑ i, sobolevProjectiveKernelOperator (F := F) ha hs (kernels i) =
    (∑ i, (A(ha, hs, f i) : W(α, s) →L[ℂ] W(α, s))).comp P
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply, hk]
  change ∑ i, A(ha, hs, f i) (P v) =
    (∑ i, (A(ha, hs, f i) : W(α, s) →L[ℂ] W(α, s))) (P v)
  rw [sum_apply]

/-- At fixed strip and input operator, it suffices to test a single prescribed nonempty
open set of log norms. -/
theorem stripTestAction_projectiveKernel_iff_support_in_open {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s)
    (P : W(α, s) →L[ℂ] W(α, s)) {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) :
    (∀ φ : BruhatCompactSupport C𝔽, kerExists(ha, hs, P, φ)) ↔
      ∀ φ : BruhatCompactSupport C𝔽, tsupport φ.val ⊆ ℓ ⁻¹' U → kerExists(ha, hs, P, φ) := by
  refine ⟨fun h φ _ ↦ h φ, ?_⟩
  intro h φ
  obtain ⟨S, f, ψ, g, hsum, hsup, htr⟩ := bruhatCompactSupport_finite_sum_translates_of_logNorm ho hne φ
  rw [hsum]
  exact kernelLocalization_sum ha hs P f fun i ↦
    (stripTestAction_projectiveKernel_translate_iff ha hs P (g i) (ψ i) (f i) (htr i)).mpr (h _ (hsup i))

/-- Paper: (12.5.1.4), p. 520. The kernel assertion for all tests vanishing on the
norm-one classes is equivalent to testing any nonempty open set of log norms. In
particular a fixed short interval, or an arbitrary far half-line, suffices. -/
theorem exists_projectiveKernel_stripTestAction_spectralProjection_iff_support_in_open
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) :
    let hs' : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 3).trans hs
    let P := spectralProjection (F := F) (1 / 2) hα.le hs'
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → kerExists(hα.le, hs', P, φ)) ↔
      ∀ φ : BruhatCompactSupport C𝔽, tsupport φ.val ⊆ ℓ ⁻¹' U → kerExists(hα.le, hs', P, φ) := by
  intro hs' P
  apply Iff.trans _ (stripTestAction_projectiveKernel_iff_support_in_open hα.le hs' P ho hne)
  refine ⟨fun h ↦ ?_, fun h φ _ ↦ h φ⟩
  apply (stripTestAction_projectiveKernel_iff_support_in_open hα.le hs' P isOpen_Ioi
    (nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty)).mpr
  intro φ hφ
  apply h φ
  intro g
  apply image_eq_zero_of_notMem_tsupport
  intro hg
  have hx : 0 < ℓ g.val := hφ hg
  change 0 < Real.log ((ideleClassNorm F g.val).val : ℝ) at hx
  rw [g.property] at hx
  simp at hx

end KernelLocalization

section SharpOrbitalJetDeficit

open Filter IsDedekindDomain
open scoped NumberField.AdeleRing Topology

attribute [local instance] instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleLocallyCompactSec1 instSIdeleT2Sec4

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Hₛ" => sProjectedDiagonal F S
local notation "μₛ" => sMultiplicativeTamagawaMeasure F S
local notation "volS" => (((sLocalNormOneQuotientMeasure F S) univ).toReal : ℂ)
local notation "volF" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "normR(" g ")" => (((ideleClassNorm F g).val : ℝ))
local notation "rootS(" g ")" => (Real.sqrt (((sIdeleNorm F S g).val : ℝ)) : ℂ)
local notation "classAtS(" g ")" => (QuotientGroup.mk (sIdeleInsertion F S g) : C𝔽)
local notation "stripK(" hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 m𝔽 _ _ _ ((neg_nonpos.mpr hα).trans hα) hs₀(hs) φ).comp
      (spectralProjection (F := F) (1 / 2) hα hs₀(hs)))
local notation "diag(" hα ", " hs ", " φ ", " hK ", " U ")" =>
  (fun x : C𝔽 ↦ dSequenceKernelSmoothening μ𝔽 U
    (globalStripGeometricKernel (F := F) (1 / 2) hα hs₁(hs) φ hK) (x, x))

open Classical in
/-- Paper: Theorem 12.5.1.1, p. 520, with (12.4.1.25)–(12.4.1.28), p. 519.
Reconstruction: The corrected sharp local limit uses the global-to-local norm-one volume
ratio and the two local dilation moments. The full-width sharp limit equals the integral
of the narrower smoothened diagonal minus the omitted jet sum. The reference half-width
one half contains every completed zero in its interior. The deficit therefore comprises
the exterior zeros and the jets lost to the closed-strip multiplicity cap at either edge. -/
theorem sLocalTraceSharpMass_tendsto_globalDiagonal_sub_omittedJets
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
    (f : BruhatCompactSupport Iₛ)
    (hLift : ∀ g : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * g)) (φ.val (classAtS(g))))
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    {α s : ℝ} (hα : 0 < α) (hαhalf : α ≤ 1 / 2) (hs : 3 ≤ s)
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let shift (b t : ℝ) := (b : ℂ) + (t : ℂ) * Complex.I
    let order (z : PontryaginDual C₁ × ℝ × ℝ) :=
      meromorphicOrderAt (continuedCompletedHeckeL (χ z.1)) (shift (1 / 2 + z.2.1) z.2.2)
    let Z (β : ℝ) := {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-β) β ∧ 0 < order z}
    let term (β : ℝ) (z : Z β) :=
      ((spectralStripMultiplicity β s z.val.2.1 (order z.val).untop₀.toNat : ℕ) : ℂ) *
        modulatedFourierMellin m𝔽 univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 φ.val
          (ideleClassNormTwist (χ z.val.1) (shift z.val.2.1 z.val.2.2))
    let retained (z : Z (1 / 2)) :=
      if h : z.val.2.1 ∈ Icc (-α) α then term α ⟨z.val, h, z.property.2⟩ else 0
    let omitted (z : Z (1 / 2)) := term (1 / 2) z - retained z
    let polar := (∫ g : Iₛ, f.val g * rootS(g) ∂μₛ) + ∫ g : Iₛ, f.val g / rootS(g) ∂μₛ
    let hK := exists_projectiveKernel_stripTestAction_spectralProjection φ hφ hα hs
    let diagonal := diag(hα.le, hs, φ, hK, U)
    Integrable diagonal μ𝔽 ∧ ∃ δ : ℂ, HasSum omitted δ ∧
      Tendsto (fun R : ℝ ↦ volF / volS * ((∑' ξ : Hₛ, sLocalTraceSharpMass f ξ R) - polar))
        atTop (𝓝 ((∫ x, diagonal x ∂μ𝔽) - δ)) := by
  intro shift order Z term retained omitted polar hK diagonal
  have hhalf : (0 : ℝ) < 1 / 2 := by positivity
  have hKhalf : stripK(hhalf.le, hs, φ) :=
    exists_projectiveKernel_stripTestAction_spectralProjection φ hφ hhalf hs
  obtain ⟨hInt, _, hNarrow⟩ :=
    hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hφ χ hχ hα hs hK U hU hBorel
  obtain ⟨_, _, hWide⟩ :=
    hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hφ χ hχ hhalf hs hKhalf U hU hBorel
  let incl (z : Z α) : Z (1 / 2) :=
    ⟨z.val, Icc_subset_Icc (neg_le_neg hαhalf) hαhalf z.property.1, z.property.2⟩
  have hInc : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : Z (1 / 2) ↦ z.val) h)
  have hExt : Function.extend incl (term α) 0 = retained := by
    funext z
    by_cases hz : z.val.2.1 ∈ Icc (-α) α
    · let j : Z α := ⟨z.val, hz, z.property.2⟩
      have hj : incl j = z := Subtype.ext rfl
      calc
        Function.extend incl (term α) 0 z = Function.extend incl (term α) 0 (incl j) :=
          congrArg (Function.extend incl (term α) 0) hj.symm
        _ = term α j := hInc.extend_apply (term α) 0 j
        _ = retained z := by
          change term α j = if h : z.val.2.1 ∈ Icc (-α) α then
            term α ⟨z.val, h, z.property.2⟩ else 0
          rw [dite_eq_left hz]
    · have hnone : ¬ ∃ j, incl j = z := by
        rintro ⟨j, rfl⟩
        exact hz j.property.1
      rw [Function.extend_apply' (f := incl) (term α) 0 z hnone]
      change (0 : ℂ) = if h : z.val.2.1 ∈ Icc (-α) α then
        term α ⟨z.val, h, z.property.2⟩ else 0
      rw [dite_eq_right hz]
  have hNarrow' : HasSum retained (-(∫ x, diagonal x ∂μ𝔽)) :=
    hExt ▸ (hasSum_extend_zero hInc).mpr hNarrow
  let wideIntegral := ∫ x, diag(hhalf.le, hs, φ, hKhalf, U) x ∂μ𝔽
  let narrowIntegral := ∫ x, diagonal x ∂μ𝔽
  refine ⟨hInt, narrowIntegral - wideIntegral, ?_, ?_⟩
  · have hSum : HasSum omitted (-wideIntegral - -narrowIntegral) := hWide.sub hNarrow'
    have hsub (a b : ℂ) : -b - -a = a - b := by ring
    exact (hsub narrowIntegral wideIntegral) ▸ hSum
  · rw [sub_sub_cancel]
    exact (sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le φ hφ hPic hRam
      hOutside hB hS f hLift le_rfl hs hKhalf U hU hBorel).2

end SharpOrbitalJetDeficit

section ExteriorProbe

local notation "normalizedHecke(" τ ")" =>
  {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1}
local notation "divisorOrder(" χ ", " z ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ z
local notation "exteriorType(" χ ", " α ")" =>
  {z : ℂ // 0 < divisorOrder(χ, z) ∧ α ≤ |z.re - 1 / 2|}
local notation "exteriorAll(" τ ", " α ")" =>
  {z : normalizedHecke(τ) × ℂ //
    0 < divisorOrder(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "sample(" φ ", " χ ", " z ")" =>
  ((divisorOrder(χ, z) : ℤ) : ℂ) *
    modulatedFourierMellin m𝔽 univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽
      (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist (F := F) χ (z - 1 / 2))

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The printed trace formula uses the interior
zero sum.
Reconstruction: Comparing the printed identity with the all-zero explicit formula
gives the exterior cancellation in §12.5. This reduction tests that cancellation
on one norm-one-free probe per Hecke character at a fixed width, including the edge
zeros. It assumes both the probes with strictly positive real exterior samples and
the nonpositive real sign of their exterior sums. -/
theorem traceFormula_exteriorZeros_of_isotype_probe_sign
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (α : ℝ) (probe : normalizedHecke(τ) → BruhatCompactSupport C𝔽)
    (_hprobe : ∀ χ, ∀ g : C₁, (probe χ).val g = 0)
    (hpositive : ∀ χ, ∀ z : exteriorType(χ.val, α),
      0 < (sample(probe χ, χ.val, z.val)).re)
    (htrace : ∀ χ, ∃ c : ℂ,
      HasSum (fun z : exteriorType(χ.val, α) ↦ sample(probe χ, χ.val, z.val)) c ∧ c.re ≤ 0)
    (φ : BruhatCompactSupport C𝔽) :
    HasSum (fun z : exteriorAll(τ, α) ↦ sample(φ, z.val.1.val, z.val.2)) 0 := by
  have hempty : IsEmpty exteriorAll(τ, α) := ⟨fun z ↦ by
    let χ := z.val.1
    let w : exteriorType(χ.val, α) := ⟨z.val.2, z.property⟩
    obtain ⟨c, hc, hc0⟩ := htrace χ
    have hre := Complex.hasSum_re hc
    have hle := hre.summable.le_tsum w (fun y _ ↦ (hpositive χ y).le)
    rw [hre.tsum_eq] at hle
    exact ((hpositive χ w).trans_le (hle.trans hc0)).false⟩
  exact hasSum_empty

/-- Paper: Theorem 12.5.1.1, pp. 519–520. A moving family of probes can
test the exterior cancellation after taking a normalized limit. At a
finite stage the real samples may be signed. A summable majorant for
their negative parts allows the signed upper estimate and the persistent
positive response at a fixed exterior site to be used together. -/
theorem traceFormula_exteriorZeros_of_isotype_probe_asymptotic_sign
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (α : ℝ)
    (probe : normalizedHecke(τ) → ℕ → BruhatCompactSupport C𝔽)
    (_hprobe : ∀ χ n, ∀ g : C₁, (probe χ n).val g = 0)
    (scale : ℕ → ℝ)
    (value : normalizedHecke(τ) → ℕ → ℂ)
    (loss : (χ : normalizedHecke(τ)) → ℕ → exteriorType(χ.val, α) → ℝ)
    (hseries : ∀ χ n, HasSum
      (fun z : exteriorType(χ.val, α) ↦ sample(probe χ n, χ.val, z.val))
      (value χ n))
    (hLoss : ∀ χ n, Summable (loss χ n))
    (hNonneg : ∀ χ n z, 0 ≤ loss χ n z ∧
      0 ≤ scale n * (sample(probe χ n, χ.val, z.val)).re + loss χ n z)
    (hUpper : ∀ χ ε, 0 < ε → ∀ᶠ n in Filter.atTop,
      scale n * (value χ n).re + (∑' z, loss χ n z) ≤ ε)
    (hDetects : ∀ χ (z : exteriorType(χ.val, α)), ∃ δ > 0,
      ∀ᶠ n in Filter.atTop, δ ≤ scale n * (sample(probe χ n, χ.val, z.val)).re)
    (φ : BruhatCompactSupport C𝔽) :
    HasSum (fun z : exteriorAll(τ, α) ↦ sample(φ, z.val.1.val, z.val.2)) 0 := by
  have hempty : IsEmpty exteriorAll(τ, α) := ⟨fun z ↦ by
    let χ := z.val.1
    let w : exteriorType(χ.val, α) := ⟨z.val.2, z.property⟩
    obtain ⟨δ, hδ, hδevent⟩ := hDetects χ w
    obtain ⟨n, hnUpper, hnDetects⟩ :=
      ((hUpper χ (δ / 2) (by linarith)).and hδevent).exists
    have hsum : HasSum
        (fun v : exteriorType(χ.val, α) ↦
          scale n * (sample(probe χ n, χ.val, v.val)).re + loss χ n v)
        (scale n * (value χ n).re + ∑' v, loss χ n v) :=
      ((Complex.hasSum_re (hseries χ n)).mul_left (scale n)).add (hLoss χ n).hasSum
    have hle := hsum.summable.le_tsum w (fun v _ ↦ (hNonneg χ n v).2)
    rw [hsum.tsum_eq] at hle
    linarith [(hNonneg χ n w).1]⟩
  exact hasSum_empty

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Approximate a nonnegative reference
sample by a moving probe. A vanishing amplitude times a fixed summable weight
controls both the total negative correction and the error at each exterior site. -/
theorem traceFormula_exteriorZeros_of_isotype_probe_weighted_error
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (α : ℝ)
    (probe : normalizedHecke(τ) → ℕ → BruhatCompactSupport C𝔽)
    (hprobe : ∀ (χ : normalizedHecke(τ)) n, ∀ g : C₁, (probe χ n).val g = 0)
    (scale : ℕ → ℝ)
    (value : normalizedHecke(τ) → ℕ → ℂ)
    (reference : (χ : normalizedHecke(τ)) → ℕ → exteriorType(χ.val, α) → ℝ)
    (weight : (χ : normalizedHecke(τ)) → exteriorType(χ.val, α) → ℝ)
    (amplitude : ℕ → ℝ)
    (hseries : ∀ (χ : normalizedHecke(τ)) n, HasSum
      (fun z : exteriorType(χ.val, α) ↦ sample(probe χ n, χ.val, z.val))
      (value χ n))
    (hWeight : ∀ (χ : normalizedHecke(τ)), Summable (weight χ))
    (hAmplitude : Filter.Tendsto amplitude Filter.atTop (nhds 0))
    (hRefNonneg : ∀ (χ : normalizedHecke(τ)) (n : ℕ) (z : exteriorType(χ.val, α)), 0 ≤ reference χ n z)
    (hError : ∀ (χ : normalizedHecke(τ)) (n : ℕ) (z : exteriorType(χ.val, α)),
      |scale n * (sample(probe χ n, χ.val, z.val)).re - reference χ n z| ≤
        amplitude n * weight χ z)
    (hUpper : ∀ (χ : normalizedHecke(τ)) ε, 0 < ε → ∀ᶠ n in Filter.atTop, scale n * (value χ n).re ≤ ε)
    (hRefDetects : ∀ (χ : normalizedHecke(τ)) (z : exteriorType(χ.val, α)),
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop, δ ≤ reference χ n z)
    (φ : BruhatCompactSupport C𝔽) :
    HasSum (fun z : exteriorAll(τ, α) ↦ sample(φ, z.val.1.val, z.val.2)) 0 := by
  let loss (χ : normalizedHecke(τ)) (n : ℕ) (z : exteriorType(χ.val, α)) :=
    amplitude n * weight χ z
  have hLower (χ : normalizedHecke(τ)) (n : ℕ) (z : exteriorType(χ.val, α)) :
      reference χ n z ≤ scale n * (sample(probe χ n, χ.val, z.val)).re + loss χ n z := by
    have h := (abs_le.mp (hError χ n z)).1
    dsimp only [loss]
    linarith
  refine traceFormula_exteriorZeros_of_isotype_probe_asymptotic_sign
    τ α probe hprobe scale value loss hseries (fun χ n ↦ (hWeight χ).mul_left _) ?_ ?_ ?_ φ
  · intro χ n z
    exact ⟨(abs_nonneg _).trans (hError χ n z),
      (hRefNonneg χ n z).trans (hLower χ n z)⟩
  · intro χ ε hε
    have hLimit : Filter.Tendsto (fun n ↦ ∑' z, loss χ n z) Filter.atTop (nhds 0) := by
      simpa only [loss, tsum_mul_left, zero_mul] using hAmplitude.mul_const (∑' z, weight χ z)
    filter_upwards [hUpper χ (ε / 2) (by linarith),
      (tendsto_order.1 hLimit).2 (ε / 2) (by linarith)] with n hsum hloss
    linarith
  · intro χ z
    obtain ⟨δ, hδ, hSite⟩ := hRefDetects χ z
    have hLimit : Filter.Tendsto (fun n ↦ loss χ n z) Filter.atTop (nhds 0) := by
      simpa only [loss, zero_mul] using hAmplitude.mul_const (weight χ z)
    refine ⟨δ / 2, by linarith, ?_⟩
    filter_upwards [hSite, (tendsto_order.1 hLimit).2 (δ / 2) (by linarith)] with n hz hloss
    linarith [hLower χ n z]

/-- The two gate errors of a causal quadratic probe, after division by the
cubic probe mass, admit a fixed frequency weight. Here `ℓ` is the probe
length and `a` is the width of the smooth transition at each end. -/
theorem causalGate_normalizedError_le {a ℓ p : ℝ} (ha : 0 < a) (haℓ : a ≤ ℓ)
    (ha₁ : a ≤ 1) (hp : 0 ≤ p) (hp₂ : p ≤ 2) (γ : ℝ) :
    (ℓ ^ 2 + a ^ 2) * a / (ℓ ^ 3 * (1 + (a * |γ|) ^ 2)) ≤
      4 * (a ^ (1 - p) / ℓ) * (1 + |γ|) ^ (-p) := by
  have hℓ₀ : 0 < ℓ := ha.trans_le haℓ
  have hfreq : 0 < 1 + |γ| := by positivity
  have hbase : 1 ≤ 1 + a * |γ| := le_add_of_nonneg_right (by positivity)
  have hpow : a ^ p * (1 + |γ|) ^ p ≤ 2 * (1 + (a * |γ|) ^ 2) := by
    rw [← Real.mul_rpow ha.le hfreq.le]
    calc
      (a * (1 + |γ|)) ^ p ≤ (1 + a * |γ|) ^ p :=
        Real.rpow_le_rpow (mul_nonneg ha.le hfreq.le) (by linarith) hp
      _ ≤ (1 + a * |γ|) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hp₂
      _ ≤ 2 * (1 + (a * |γ|) ^ 2) := by
        rw [Real.rpow_two]
        nlinarith [sq_nonneg (a * |γ| - 1)]
  have hsquares : ℓ ^ 2 + a ^ 2 ≤ 2 * ℓ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr haℓ) (add_nonneg hℓ₀.le ha.le)]
  calc
    _ ≤ (2 * ℓ ^ 2) * a / (ℓ ^ 3 * (1 + (a * |γ|) ^ 2)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsquares ha.le) (by positivity)
    _ = 2 * a / (ℓ * (1 + (a * |γ|) ^ 2)) := by field_simp [hℓ₀.ne']
    _ ≤ _ := by
      rw [Real.rpow_sub ha, Real.rpow_one, Real.rpow_neg hfreq.le]
      have hapos : 0 < a ^ p := Real.rpow_pos_of_pos ha _
      have hfpos : 0 < (1 + |γ|) ^ p := Real.rpow_pos_of_pos hfreq _
      calc
        _ ≤ 4 * a / (ℓ * (a ^ p * (1 + |γ|) ^ p)) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          convert mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * a * ℓ by positivity)
            using 1 <;> ring
        _ = _ := by field_simp [hapos.ne', hfpos.ne', hℓ₀.ne']

/-- The real sample of the ungapped causal quadratic hinge is nonnegative
on the completed Hecke strip. Two integrations by parts test the convex
physical profile against the nonnegative cosine primitive. -/
theorem integral_causalQuadraticHinge_nonneg {ℓ u : ℝ} (hℓ : 0 ≤ ℓ)
    (hℓ₁ : ℓ ≤ 1) (hu : u ≤ 1 / 2) (γ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..ℓ, (ℓ - t) ^ 2 * Real.exp (u * t) * Real.cos (γ * t) := by
  let f (t : ℝ) := (ℓ - t) ^ 2 * Real.exp (u * t)
  change 0 ≤ ∫ t in (0 : ℝ)..ℓ, f t * Real.cos (γ * t)
  by_cases hγ : γ = 0
  · simp only [hγ, zero_mul, Real.cos_zero, mul_one]
    exact intervalIntegral.integral_nonneg hℓ (fun t _ ↦ by dsimp [f]; positivity)
  let f' (t : ℝ) := (u * (ℓ - t) ^ 2 - 2 * (ℓ - t)) * Real.exp (u * t)
  let f'' (t : ℝ) := (2 - 4 * u * (ℓ - t) + u ^ 2 * (ℓ - t) ^ 2) * Real.exp (u * t)
  let g (t : ℝ) := (1 - Real.cos (γ * t)) / γ ^ 2
  let g' (t : ℝ) := Real.sin (γ * t) / γ
  have hf (t : ℝ) : HasDerivAt f (f' t) t := by
    have hsub := (hasDerivAt_const t ℓ).sub (hasDerivAt_id t)
    have hexp := (Real.hasDerivAt_exp (u * t)).comp t ((hasDerivAt_id t).const_mul u)
    convert (hsub.pow 2).mul hexp using 1
    · rfl
    · dsimp [f']; ring
  have hf' (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have hsub := (hasDerivAt_const t ℓ).sub (hasDerivAt_id t)
    have hexp := (Real.hasDerivAt_exp (u * t)).comp t ((hasDerivAt_id t).const_mul u)
    convert (((hsub.pow 2).const_mul u).sub (hsub.const_mul 2)).mul hexp using 1
    · rfl
    · dsimp [f'']; ring
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have hcos := (Real.hasDerivAt_cos (γ * t)).comp t ((hasDerivAt_id t).const_mul γ)
    convert ((hasDerivAt_const t (1 : ℝ)).sub hcos).div_const (γ ^ 2) using 1
    · rfl
    · dsimp [g']; field_simp [hγ]; ring
  have hg' (t : ℝ) : HasDerivAt g' (Real.cos (γ * t)) t := by
    have hsin := (Real.hasDerivAt_sin (γ * t)).comp t ((hasDerivAt_id t).const_mul γ)
    convert hsin.div_const γ using 1
    dsimp
    field_simp [hγ]
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hf t) (fun t _ ↦ hg' t)
    (show IntervalIntegrable f' volume 0 ℓ from (by fun_prop : Continuous f').intervalIntegrable ..)
    (show IntervalIntegrable (fun t ↦ Real.cos (γ * t)) volume 0 ℓ from
      (by fun_prop : Continuous (fun t ↦ Real.cos (γ * t))).intervalIntegrable ..)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun t _ ↦ (hf' t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hf' t) (fun t _ ↦ hg t)
    (show IntervalIntegrable f'' volume 0 ℓ from (by fun_prop : Continuous f'').intervalIntegrable ..)
    (show IntervalIntegrable g' volume 0 ℓ from (by fun_prop : Continuous g').intervalIntegrable ..)
  have hfℓ : f ℓ = 0 := by simp [f]
  have hf'ℓ : f' ℓ = 0 := by simp [f']
  have hg₀ : g 0 = 0 := by simp [g]
  have hg'₀ : g' 0 = 0 := by simp [g']
  rw [h₁, hfℓ, hg'₀, h₂, hf'ℓ, hg₀]
  simp only [zero_mul, mul_zero, sub_zero, zero_sub, neg_neg]
  refine intervalIntegral.integral_nonneg hℓ fun t ht ↦ ?_
  have hsub₀ : 0 ≤ ℓ - t := sub_nonneg.mpr ht.2
  have hsub₁ : ℓ - t ≤ 1 := by linarith [ht.1]
  have hux : u * (ℓ - t) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hu hsub₀).trans (by linarith)
  have hpoly : 0 ≤ 2 - 4 * u * (ℓ - t) + u ^ 2 * (ℓ - t) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (ℓ - t))]
  exact mul_nonneg (mul_nonneg hpoly (Real.exp_pos _).le)
    (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg γ))

open Filter in
open scoped Topology in
/-- The normalized causal quadratic hinge has limiting sample mass (1/3)
at each fixed zero site. -/
theorem tendsto_causalQuadraticHinge_normalized (u γ : ℝ) :
    Tendsto (fun ℓ : ℝ ↦
      (∫ t in (0 : ℝ)..ℓ, (ℓ - t) ^ 2 * Real.exp (u * t) * Real.cos (γ * t)) / ℓ ^ 3)
      (𝓝[>] 0) (𝓝 (1 / 3)) := by
  let G (ℓ t : ℝ) := (1 - t) ^ 2 * Real.exp (u * (ℓ * t)) * Real.cos (γ * (ℓ * t))
  have hG : Continuous (Function.uncurry G) := by
    dsimp [Function.uncurry, G]
    fun_prop
  have hc : Continuous (fun ℓ ↦ ∫ t in (0 : ℝ)..1, G ℓ t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG 0 1
  have hM : (∫ t in (0 : ℝ)..1, G 0 t) = 1 / 3 := by
    simp only [G, zero_mul, mul_zero, Real.exp_zero, Real.cos_zero, mul_one]
    have hD (t : ℝ) : HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 3 / 3) ((1 - t) ^ 2) t := by
      convert (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 3).neg).div_const 3)
        using 1
      · rfl
      · dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hD t)
      (show IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2) volume 0 1 from
        (by fun_prop : Continuous (fun t : ℝ ↦ (1 - t) ^ 2)).intervalIntegrable ..)]
    norm_num
  have hLimit : Tendsto (fun ℓ ↦ ∫ t in (0 : ℝ)..1, G ℓ t) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    rw [← hM]
    exact hc.continuousAt.continuousWithinAt
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ₀ : ℓ ≠ 0 := (show 0 < ℓ from hℓ).ne'
  let f (t : ℝ) := (ℓ - t) ^ 2 * Real.exp (u * t) * Real.cos (γ * t)
  change (∫ t in (0 : ℝ)..1, G ℓ t) = (∫ t in (0 : ℝ)..ℓ, f t) / ℓ ^ 3
  have hscale := intervalIntegral.integral_comp_mul_right (f := f) (a := 0) (b := 1) hℓ₀
  simp only [zero_mul, one_mul, smul_eq_mul] at hscale
  have hsplit : (∫ t in (0 : ℝ)..1, f (t * ℓ)) = ℓ ^ 2 * ∫ t in (0 : ℝ)..1, G ℓ t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [f, G]
    rw [mul_comm t ℓ, show (ℓ - ℓ * t) ^ 2 = ℓ ^ 2 * (1 - t) ^ 2 by ring]
    ring
  rw [hsplit] at hscale
  field_simp [hℓ₀] at hscale ⊢
  linarith

section HeckeDivisorReflection

open Filter Function IsDedekindDomain
open scoped NumberField.AdeleRing Topology

local notation "U𝔽" => PontryaginDual C𝔽

open scoped ComplexConjugate in
/-- Conjugating both the parameter and value preserves meromorphic order. -/
private theorem conjugate_germ_order (f : ℂ → ℂ) (s : ℂ) (hf : MeromorphicNFAt f (conj s)) :
    MeromorphicNFAt (conj ∘ f ∘ conj) s ∧
      meromorphicOrderAt (conj ∘ f ∘ conj) s = meromorphicOrderAt f (conj s) := by
  have hc := Complex.continuous_conj.tendsto s
  rcases hf with hz | ⟨n, g, hg, hn, hfg⟩
  · have hr : conj ∘ f ∘ conj =ᶠ[𝓝 s] 0 := by
      filter_upwards [hc.eventually hz] with w hw
      exact (congrArg conj hw).trans (map_zero _)
    exact ⟨Or.inl hr,
      (meromorphicOrderAt_eq_top_iff.mpr (hr.filter_mono nhdsWithin_le_nhds)).trans
        (meromorphicOrderAt_eq_top_iff.mpr (hz.filter_mono nhdsWithin_le_nhds)).symm⟩
  · have hga : AnalyticAt ℂ (conj ∘ g ∘ conj) s := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [hc.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp hg)] with w hw
      simpa only [Complex.conj_conj] using hw.comp_ringHom conj conj
    have hgn : (conj ∘ g ∘ conj) s ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hn
    have he : (conj ∘ f ∘ conj) =ᶠ[𝓝 s] (· - s) ^ n • (conj ∘ g ∘ conj) := by
      filter_upwards [hc.eventually hfg] with w hw
      simpa only [comp_apply, Pi.smul_apply', Pi.pow_apply, smul_eq_mul, map_mul, map_zpow₀,
        map_sub, Complex.conj_conj] using congrArg conj hw
    have hr : MeromorphicNFAt (conj ∘ f ∘ conj) s := Or.inr ⟨n, _, hga, hgn, he⟩
    have hf : MeromorphicNFAt f (conj s) := Or.inr ⟨n, g, hg, hn, hfg⟩
    exact ⟨hr, ((meromorphicOrderAt_eq_int_iff hr.meromorphicAt).mpr
      ⟨_, hga, hgn, he.filter_mono nhdsWithin_le_nhds⟩).trans
      ((meromorphicOrderAt_eq_int_iff hf.meromorphicAt).mpr
        ⟨g, hg, hn, hfg.filter_mono nhdsWithin_le_nhds⟩).symm⟩

open scoped ComplexConjugate in
/-- Conjugating a finite Euler product on the half-plane of absolute convergence
replaces the character by its inverse and conjugates the parameter. -/
private theorem finite_euler_conj (χ : U𝔽) (s : ℂ) (hs : 1 < s.re) :
    finiteHeckeL χ⁻¹ ⟨s, hs⟩ = conj (finiteHeckeL χ ⟨conj s, hs⟩) := by
  apply (finiteHeckeL_hasProd χ⁻¹ ⟨s, hs⟩).unique
  apply ((finiteHeckeL_hasProd χ ⟨conj s, hs⟩).map conj Complex.continuous_conj).congr_fun
  intro v
  have hres (x : v.adicCompletion F) :
      (ideleClassNormTwist χ⁻¹ 0).restrict v x = conj ((ideleClassNormTwist χ 0).restrict v x) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    let u := Units.mk0 x hx
    change (ideleClassNormTwist χ⁻¹ 0).restrict v (u : v.adicCompletion F) =
      conj ((ideleClassNormTwist χ 0).restrict v (u : v.adicCompletion F))
    simp only [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    change (((χ _)⁻¹ : Circle) : ℂ) * _ ^ (0 : ℂ) = conj ((χ _ : ℂ) * _ ^ (0 : ℂ))
    simp only [Complex.cpow_zero, mul_one, Circle.coe_inv_eq_conj]
  have hu : (ideleClassNormTwist χ⁻¹ 0).IsUnramifiedAt v ↔
      (ideleClassNormTwist χ 0).IsUnramifiedAt v := by
    simp only [HeckeCharacter.isUnramifiedAt_iff, hres, map_eq_one_iff _ (starRingEnd ℂ).injective]
  have hv : (ideleClassNormTwist χ⁻¹ 0).localValue v =
      conj ((ideleClassNormTwist χ 0).localValue v) := hres _
  have hpow : conj ((v.asIdeal.absNorm : ℂ) ^ (-conj s)) = (v.asIdeal.absNorm : ℂ) ^ (-s) := by
    rw [← map_neg, ← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; positivity),
      Complex.conj_natCast]
  change finiteHeckeEulerFactor χ⁻¹ v s = conj (finiteHeckeEulerFactor χ v (conj s))
  unfold finiteHeckeEulerFactor
  rw [hu]
  split_ifs <;> simp only [map_inv₀, map_sub, map_mul, map_one, hpow, hv]

open scoped ComplexConjugate in
/-- Gamma removal on the right half-plane makes Euler product conjugation
an equality of orders for the two completed continuations. -/
private theorem completed_conj_order (χ : U𝔽) (s : ℂ) (hs : 0 < s.re) :
    meromorphicOrderAt (continuedCompletedHeckeL χ⁻¹) s =
      meromorphicOrderAt (continuedCompletedHeckeL χ) (conj s) := by
  let G (η : U𝔽) (z : ℂ) := (heckeGammaFactor η z)⁻¹
  have hG (η : U𝔽) : Differentiable ℂ (G η) := differentiable_inv_heckeGammaFactor η
  let H := conj ∘ G χ ∘ conj
  let L := conj ∘ continuedCompletedHeckeL χ ∘ conj
  have hH : Differentiable ℂ H := fun z ↦ by
    simpa only [H, Complex.conj_conj] using ((hG χ) (conj z)).comp_ringHom conj conj
  have hL (z : ℂ) : MeromorphicNFAt L z ∧
      meromorphicOrderAt L z = meromorphicOrderAt (continuedCompletedHeckeL χ) (conj z) :=
    conjugate_germ_order _ _ ((continuedCompletedHeckeL_spec χ).1 (mem_univ _))
  have hwide (η : U𝔽) (z : ℂ) (hz : 1 < z.re) :
      G η z * continuedCompletedHeckeL η z = finiteHeckeL η ⟨z, hz⟩ := by
    rw [(continuedCompletedHeckeL_spec η).2 ⟨z, hz⟩]
    exact inv_mul_cancel_left₀ (heckeGammaFactor_ne_zero_of_re_pos η (zero_lt_one.trans hz)) _
  let D := G χ⁻¹ * continuedCompletedHeckeL χ⁻¹ - H * L
  have hD : MeromorphicOn D univ := fun z hz ↦
    (((hG χ⁻¹).analyticAt z).meromorphicAt.mul
      ((continuedCompletedHeckeL_spec χ⁻¹).1 hz).meromorphicAt).sub
      ((hH.analyticAt z).meromorphicAt.mul (hL z).1.meromorphicAt)
  have he (z : ℂ) (hz : 1 < z.re) : D z = 0 := by
    change G χ⁻¹ z * continuedCompletedHeckeL χ⁻¹ z - conj (G χ (conj z)) *
      conj (continuedCompletedHeckeL χ (conj z)) = 0
    rw [← map_mul, hwide χ⁻¹ z hz, hwide χ (conj z) hz, finite_euler_conj χ z hz, sub_self]
  have hU : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hzero : meromorphicOrderAt D 2 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr ((hU.mono he).filter_mono nhdsWithin_le_nhds)
  have hloc := eventuallyEq_iff_sub.mpr (meromorphicOrderAt_eq_top_iff.mp
    (hD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ (2 : ℂ))
      (mem_univ s) hzero))
  have ho := meromorphicOrderAt_congr hloc
  have hHne : H s ≠ 0 :=
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
      (inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ hs))
  rw [meromorphicOrderAt_mul_of_ne_zero ((hG χ⁻¹).analyticAt s)
    (inv_ne_zero (heckeGammaFactor_ne_zero_of_re_pos χ⁻¹ hs)),
    meromorphicOrderAt_mul_of_ne_zero (hH.analyticAt s) hHne, (hL s).2] at ho
  exact ho

open scoped ComplexConjugate in
/-- The completed functional equation and conjugation of the finite Euler product reflect the order across the critical line for this same character. -/
private theorem completedHeckeL_sameCharacter_reflected_order (χ : U𝔽) (s : ℂ) (h₁ : s.re < 1) :
    meromorphicOrderAt (continuedCompletedHeckeL χ) (1 - conj s) =
      meromorphicOrderAt (continuedCompletedHeckeL χ) s := by
  obtain ⟨ε, hε, hne, he⟩ := completedHeckeL_continuation_functionalEquation χ
    (continuedCompletedHeckeL χ) (continuedCompletedHeckeL χ⁻¹)
    (continuedCompletedHeckeL_spec χ).1 (continuedCompletedHeckeL_spec χ).2
    (continuedCompletedHeckeL_spec χ⁻¹).1 (continuedCompletedHeckeL_spec χ⁻¹).2
  let r (z : ℂ) := 1 - z
  have hr : HasDerivAt r (-1) s := by simpa [r] using (hasDerivAt_id s).const_sub 1
  have e : continuedCompletedHeckeL χ⁻¹ ∘ r = fun z ↦ ε z * continuedCompletedHeckeL χ z := funext he
  have ho := meromorphicOrderAt_comp_of_deriv_ne_zero (f := continuedCompletedHeckeL χ⁻¹)
    (show AnalyticAt ℂ r s by dsimp [r]; fun_prop) (hr.deriv.trans_ne (by norm_num))
  rw [e] at ho
  change meromorphicOrderAt (ε * continuedCompletedHeckeL χ) s = _ at ho
  rw [meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt s) (hne s)] at ho
  have hrpos : 0 < (1 - s).re := by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr h₁
  have hc := completed_conj_order χ (1 - s) hrpos
  rw [map_sub, map_one] at hc
  exact hc.symm.trans ho.symm

open scoped ComplexConjugate in
/-- The order on the reflected point of the same completed Hecke L-function
agrees with the given order, hence the pair has equal divisor multiplicity. -/
theorem continuedCompletedHeckeL_divisor_reflect_of_re_lt_one (χ : U𝔽) (s : ℂ) (hs : s.re < 1) :
    MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ (1 - conj s) =
      MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ s := by
  rw [MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec χ).1.meromorphicOn (mem_univ _),
    MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec χ).1.meromorphicOn (mem_univ _),
    completedHeckeL_sameCharacter_reflected_order χ s hs]

end HeckeDivisorReflection

section CausalGateCriterion

open Filter Function
open scoped BigOperators Topology

private theorem exteriorProbe_site_inside
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (z : exteriorType(χ.val, α)) :
    |z.val.re - 1 / 2| < (1 / 2 : ℝ) := by
  have he := (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
    (fun φ _ ↦ traceFormula_exteriorZeros_of_half_le τ φ le_rfl)
  exact lt_of_not_ge (fun hz ↦ he.false ⟨(χ, z.val), z.property.1, hz⟩)

/-- The wide explicit formula supplies absolute summability for the samples
of any fixed normalized Hecke type, including both strip edges. -/
theorem summable_isotypeExteriorSamples
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (φ : BruhatCompactSupport C𝔽) :
    Summable (fun z : exteriorType(χ.val, α) ↦ sample(φ, χ.val, z.val)) := by
  let allZeros := {z : normalizedHecke(τ) × ℂ //
    0 < divisorOrder(z.1.val, z.2) ∧ |z.2.re - 1 / 2| < 1 / 2}
  let j (z : exteriorType(χ.val, α)) : allZeros :=
    ⟨(χ, z.val), z.property.1, exteriorProbe_site_inside τ hτ χ α z⟩
  have hj : Injective j := fun z w h ↦
    Subtype.ext (congrArg (fun x : allZeros ↦ x.val.2) h)
  obtain ⟨_, _, _, _, _, hall⟩ := traceFormula_of_half_le τ hτ φ (le_refl (1 / 2 : ℝ))
  simpa only [Function.comp_def, j] using hall.summable.comp_injective hj

local notation "siteMass(" χ ", " z ")" => ((divisorOrder(χ, z) : ℤ) : ℝ)
local notation "hingeSample(" ℓ ", " z ")" =>
  ((∫ t in (0 : ℝ)..ℓ, (ℓ - t) ^ 2 * Real.exp ((Complex.re z - 1 / 2) * t) *
    Real.cos (Complex.im z * t)) / ℓ ^ 3)

set_option maxHeartbeats 600000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. Any eventual bound on the
normalized real probe sum bounds a third of the multiplicity in every
finite collection of exterior sites, including the edges. -/
theorem isotypeExterior_finsetMass_le_of_causal_gate_sign
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (probe : ℕ → BruhatCompactSupport C𝔽)
    (ℓ a : ℕ → ℝ) {p C c : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 2) (hC : 0 ≤ C)
    (ha : ∀ n, 0 < a n) (haℓ : ∀ n, a n ≤ ℓ n) (hℓ₁ : ∀ n, ℓ n ≤ 1)
    (hℓlim : Tendsto ℓ atTop (𝓝[>] 0))
    (hScale : Tendsto (fun n ↦ a n ^ (1 - p) / ℓ n) atTop (𝓝 0))
    (hWeight : Summable (fun z : exteriorType(χ.val, α) ↦
      siteMass(χ.val, z.val) * (1 + |z.val.im|) ^ (-p)))
    (hError : ∀ n (z : exteriorType(χ.val, α)),
      |(sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 -
        siteMass(χ.val, z.val) * hingeSample(ℓ n, z.val)| ≤
        C * siteMass(χ.val, z.val) *
          ((ℓ n ^ 2 + a n ^ 2) * a n / (ℓ n ^ 3 * (1 + (a n * |z.val.im|) ^ 2))))
    (hUpper : ∀ᶠ n : ℕ in atTop,
      (∑' z : exteriorType(χ.val, α), sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 ≤ c)
    (S : Finset (exteriorType(χ.val, α))) :
    (∑ z ∈ S, siteMass(χ.val, z.val)) / 3 ≤ c := by
  let R (n : ℕ) (z : exteriorType(χ.val, α)) :=
    siteMass(χ.val, z.val) * hingeSample(ℓ n, z.val)
  let W (z : exteriorType(χ.val, α)) :=
    siteMass(χ.val, z.val) * (1 + |z.val.im|) ^ (-p)
  let amp (n : ℕ) := 4 * C * (a n ^ (1 - p) / ℓ n)
  let loss (n : ℕ) (z : exteriorType(χ.val, α)) := amp n * W z
  have hm (z : exteriorType(χ.val, α)) : 1 ≤ siteMass(χ.val, z.val) := by
    have hz := z.property.1
    exact_mod_cast (show (1 : ℤ) ≤ divisorOrder(χ.val, z.val) by omega)
  have hℓ₀ (n : ℕ) : 0 < ℓ n := (ha n).trans_le (haℓ n)
  have hMajor (n : ℕ) (z : exteriorType(χ.val, α)) :
      |(sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 - R n z| ≤ loss n z := by
    refine (hError n z).trans ?_
    have hGate := causalGate_normalizedError_le (ha n) (haℓ n) ((haℓ n).trans (hℓ₁ n))
      hp hp₂ z.val.im
    convert mul_le_mul_of_nonneg_left hGate
      (mul_nonneg hC ((zero_le_one : (0 : ℝ) ≤ 1).trans (hm z))) using 1
    dsimp [loss, amp, W]
    ring
  have hLower (n : ℕ) (z : exteriorType(χ.val, α)) :
      R n z ≤ (sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 + loss n z := by
    have h := (abs_le.mp (hMajor n z)).1
    linarith
  have hNonneg (n : ℕ) (z : exteriorType(χ.val, α)) : 0 ≤ R n z := by
    have hu := (abs_lt.mp (exteriorProbe_site_inside τ hτ χ α z)).2.le
    exact mul_nonneg (zero_le_one.trans (hm z)) (div_nonneg
      (integral_causalQuadraticHinge_nonneg (hℓ₀ n).le (hℓ₁ n) hu z.val.im)
      (pow_nonneg (hℓ₀ n).le 3))
  have hAmp : Tendsto amp atTop (𝓝 0) := by
    simpa only [amp, mul_zero] using hScale.const_mul (4 * C)
  have hLoss : Tendsto (fun n ↦ ∑' z, loss n z) atTop (𝓝 0) := by
    simpa only [loss, tsum_mul_left, zero_mul] using hAmp.mul_const (∑' z, W z)
  have hRef (z : exteriorType(χ.val, α)) :
      Tendsto (fun n ↦ R n z) atTop (𝓝 (siteMass(χ.val, z.val) * (1 / 3))) :=
    ((tendsto_causalQuadraticHinge_normalized (z.val.re - 1 / 2) z.val.im).comp hℓlim).const_mul _
  have hRefSum : Tendsto (fun n ↦ ∑ z ∈ S, R n z) atTop
      (𝓝 (∑ z ∈ S, siteMass(χ.val, z.val) * (1 / 3))) :=
    tendsto_finsetSum S (fun z _ ↦ hRef z)
  have hevent : ∀ᶠ n in atTop, (∑ z ∈ S, R n z) ≤ c + ∑' z, loss n z := by
    filter_upwards [hUpper] with n hn
    have hsum : HasSum
        (fun v : exteriorType(χ.val, α) ↦ (sample(probe n, χ.val, v.val)).re / ℓ n ^ 3 + loss n v)
        ((∑' v : exteriorType(χ.val, α), sample(probe n, χ.val, v.val)).re / ℓ n ^ 3 +
          ∑' v, loss n v) := by
      simpa only [div_eq_mul_inv] using
        ((Complex.hasSum_re (summable_isotypeExteriorSamples τ hτ χ α (probe n)).hasSum).mul_right
          (ℓ n ^ 3)⁻¹).add ((hWeight.mul_left (amp n)).hasSum)
    calc
      _ ≤ ∑ z ∈ S, ((sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 + loss n z) :=
        Finset.sum_le_sum (fun z _ ↦ hLower n z)
      _ ≤ ∑' z, ((sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 + loss n z) :=
        hsum.summable.sum_le_tsum S (fun z _ ↦ (hNonneg n z).trans (hLower n z))
      _ ≤ c + ∑' z, loss n z := by
        rw [hsum.tsum_eq]
        exact add_le_add_left hn _
  have hlim := le_of_tendsto_of_tendsto hRefSum (tendsto_const_nhds.add hLoss) hevent
  simpa only [add_zero, ← Finset.sum_mul, div_eq_mul_inv, one_div, one_mul] using hlim

set_option maxHeartbeats 600000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. For a fixed normalized Hecke type
the moving gate estimate and summable frequency weight reduce exterior
emptiness to an eventual signed bound below `1 / 3` on the normalized sum.
The wide explicit formula supplies the sample series. -/
theorem isEmpty_isotypeExterior_of_causal_gate_sign
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (probe : ℕ → BruhatCompactSupport C𝔽)
    (ℓ a : ℕ → ℝ) {p C c : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 2) (hC : 0 ≤ C)
    (ha : ∀ n, 0 < a n) (haℓ : ∀ n, a n ≤ ℓ n) (hℓ₁ : ∀ n, ℓ n ≤ 1)
    (hℓlim : Tendsto ℓ atTop (𝓝[>] 0))
    (hScale : Tendsto (fun n ↦ a n ^ (1 - p) / ℓ n) atTop (𝓝 0))
    (hWeight : Summable (fun z : exteriorType(χ.val, α) ↦
      siteMass(χ.val, z.val) * (1 + |z.val.im|) ^ (-p)))
    (hError : ∀ n (z : exteriorType(χ.val, α)),
      |(sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 -
        siteMass(χ.val, z.val) * hingeSample(ℓ n, z.val)| ≤
        C * siteMass(χ.val, z.val) *
          ((ℓ n ^ 2 + a n ^ 2) * a n / (ℓ n ^ 3 * (1 + (a n * |z.val.im|) ^ 2))))
    (hc : c < 1 / 3)
    (hUpper : ∀ᶠ n : ℕ in atTop,
      (∑' z : exteriorType(χ.val, α), sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 ≤ c) :
    IsEmpty exteriorType(χ.val, α) := by
  classical
  refine ⟨fun z ↦ ?_⟩
  have h := isotypeExterior_finsetMass_le_of_causal_gate_sign τ hτ χ α probe ℓ a hp hp₂ hC
    ha haℓ hℓ₁ hℓlim hScale hWeight hError hUpper {z}
  rw [Finset.sum_singleton] at h
  have hz := z.property.1
  have hm : 1 ≤ siteMass(χ.val, z.val) := by
    exact_mod_cast (show (1 : ℤ) ≤ divisorOrder(χ.val, z.val) by omega)
  linarith

open scoped ComplexConjugate in
private theorem isotypeExterior_exists_distinct_reflection
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (hα : 0 < α) (z : exteriorType(χ.val, α)) :
    ∃ w : exteriorType(χ.val, α), z ≠ w := by
  have hrs : z.val.re < 1 := by
    have := (abs_lt.mp (exteriorProbe_site_inside τ hτ χ α z)).2
    linarith
  have hreal : (1 - conj z.val).re - 1 / 2 = -(z.val.re - 1 / 2) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    ring
  let w : exteriorType(χ.val, α) := ⟨1 - conj z.val,
    by rw [continuedCompletedHeckeL_divisor_reflect_of_re_lt_one χ.val z.val hrs]; exact z.property.1,
    by rw [hreal, abs_neg]; exact z.property.2⟩
  have hzw : z ≠ w := by
    intro he
    have hv := congrArg (fun v : exteriorType(χ.val, α) ↦ v.val.re) he
    change z.val.re = (1 - conj z.val).re at hv
    have hcenter : z.val.re - 1 / 2 = 0 := by linarith
    have hbound := z.property.2
    rw [hcenter, abs_zero] at hbound
    exact (not_le_of_gt hα) hbound
  exact ⟨w, hzw⟩

set_option maxHeartbeats 600000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. For a fixed normalized Hecke type
the reflected pair contributes at least `2 / 3` to the normalized sum.
The estimate includes both strip edges. -/
theorem isEmpty_isotypeExterior_of_paired_gate_sign
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (hα : 0 < α) (probe : ℕ → BruhatCompactSupport C𝔽)
    (ℓ a : ℕ → ℝ) {p C c : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 2) (hC : 0 ≤ C)
    (ha : ∀ n, 0 < a n) (haℓ : ∀ n, a n ≤ ℓ n) (hℓ₁ : ∀ n, ℓ n ≤ 1)
    (hℓlim : Tendsto ℓ atTop (𝓝[>] 0))
    (hScale : Tendsto (fun n ↦ a n ^ (1 - p) / ℓ n) atTop (𝓝 0))
    (hWeight : Summable (fun z : exteriorType(χ.val, α) ↦
      siteMass(χ.val, z.val) * (1 + |z.val.im|) ^ (-p)))
    (hError : ∀ n (z : exteriorType(χ.val, α)),
      |(sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 -
        siteMass(χ.val, z.val) * hingeSample(ℓ n, z.val)| ≤
        C * siteMass(χ.val, z.val) *
          ((ℓ n ^ 2 + a n ^ 2) * a n / (ℓ n ^ 3 * (1 + (a n * |z.val.im|) ^ 2))))
    (hc : c < 2 / 3)
    (hUpper : ∀ᶠ n : ℕ in atTop,
      (∑' z : exteriorType(χ.val, α), sample(probe n, χ.val, z.val)).re / ℓ n ^ 3 ≤ c) :
    IsEmpty exteriorType(χ.val, α) := by
  classical
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨w, hzw⟩ := isotypeExterior_exists_distinct_reflection τ hτ χ α hα z
  have hznot : z ∉ ({w} : Finset exteriorType(χ.val, α)) :=
    fun he ↦ hzw (Finset.mem_singleton.mp he)
  have h := isotypeExterior_finsetMass_le_of_causal_gate_sign τ hτ χ α probe ℓ a hp hp₂ hC
    ha haℓ hℓ₁ hℓlim hScale hWeight hError hUpper {z, w}
  simp only [Finset.sum_insert hznot, Finset.sum_singleton] at h
  have hm (v : exteriorType(χ.val, α)) : 1 ≤ siteMass(χ.val, v.val) := by
    have hv := v.property.1
    exact_mod_cast (show (1 : ℤ) ≤ divisorOrder(χ.val, v.val) by omega)
  linarith [hm z, hm w]

local notation "weightedSample(" probe ", " ℓ ", " weight ", " χ ", " n ", " z ")" =>
  (weight n z * ((sample(probe n, χ, (z).val)).re / ℓ n ^ 3))

private theorem finset_sum_le_of_negativePart_bound {ι : Type*}
    (a : ℕ → ι → ℝ) (r : ι → ℝ) (c : ℝ) (S : Finset ι)
    (hs : ∀ n, Summable (a n)) (hr : ∀ i, 0 ≤ r i)
    (hlim : ∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 (r i)))
    (hUpper : ∀ᶠ n in atTop, (∑' i, a n i) + (∑' i, max 0 (-a n i)) ≤ c) :
    (∑ i ∈ S, r i) ≤ c := by
  have hneg (n : ℕ) : Summable (fun i ↦ max 0 (-a n i)) :=
    (hs n).abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _)
      (fun i ↦ max_le (abs_nonneg _) (neg_le_abs _))
  have hsum (n : ℕ) : HasSum (fun i ↦ max 0 (a n i))
      ((∑' i, a n i) + (∑' i, max 0 (-a n i))) := by
    refine ((hs n).hasSum.add (hneg n).hasSum).congr_fun fun i ↦ ?_
    rcases le_total (a n i) 0 with hi | hi
    · rw [max_eq_left hi, max_eq_right (neg_nonneg.mpr hi), add_neg_cancel]
    · rw [max_eq_right hi, max_eq_left (neg_nonpos.mpr hi), add_zero]
  have hlimPos (i : ι) : Tendsto (fun n ↦ max 0 (a n i)) atTop (𝓝 (r i)) := by
    have hzero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    simpa only [max_eq_right (hr i)] using hzero.max (hlim i)
  apply le_of_tendsto_of_tendsto (tendsto_finsetSum S (fun i _ ↦ hlimPos i)) tendsto_const_nhds
  filter_upwards [hUpper] with n hn
  rw [← (hsum n).tsum_eq] at hn
  exact ((hsum n).summable.sum_le_tsum S (fun i _ ↦ le_max_left _ _)).trans hn

private theorem summable_bounded_weight_mul {ι : Type*} (w s : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : Summable s) :
    Summable (fun i ↦ w i * s i) := by
  refine hs.abs.of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw i).2

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The smallest nonnegative
correction that makes each normalized real sample nonnegative is its
negative part. A signed upper bound with this correction bounds a third
of the limiting weighted multiplicity of each finite collection. The
weights can retain a fraction of the multiplicity on the strip edges. -/
theorem isotypeExterior_finsetWeightedMass_le_of_negativePart_bound
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (probe : ℕ → BruhatCompactSupport C𝔽)
    (ℓ : ℕ → ℝ) (weight : ℕ → exteriorType(χ.val, α) → ℝ)
    (survival : exteriorType(χ.val, α) → ℝ) (c : ℝ)
    (hWeight : ∀ n z, 0 ≤ weight n z ∧ weight n z ≤ 1) (hSurvival : ∀ z, 0 ≤ survival z)
    (hlim : ∀ z : exteriorType(χ.val, α),
      Tendsto (fun n ↦ weightedSample(probe, ℓ, weight, χ.val, n, z)) atTop
        (𝓝 (survival z * siteMass(χ.val, z.val) / 3)))
    (hUpper : ∀ᶠ n : ℕ in atTop,
      (∑' z : exteriorType(χ.val, α), weightedSample(probe, ℓ, weight, χ.val, n, z)) +
        (∑' z : exteriorType(χ.val, α), max 0 (-weightedSample(probe, ℓ, weight, χ.val, n, z))) ≤ c)
    (S : Finset exteriorType(χ.val, α)) :
    (∑ z ∈ S, survival z * siteMass(χ.val, z.val)) / 3 ≤ c := by
  let Z := exteriorType(χ.val, α)
  let a (n : ℕ) (z : Z) := weightedSample(probe, ℓ, weight, χ.val, n, z)
  let r (z : Z) := survival z * siteMass(χ.val, z.val) / 3
  have hr (z : Z) : 0 ≤ r z := by
    have hm : 0 ≤ siteMass(χ.val, z.val) := Int.cast_nonneg (le_of_lt (show
      0 < divisorOrder(χ.val, z.val) from z.property.1))
    exact div_nonneg (mul_nonneg (hSurvival z) hm) (by norm_num)
  have hs (n : ℕ) : Summable (a n) := by
    let s (z : Z) := (sample(probe n, χ.val, z.val)).re / ℓ n ^ 3
    have hs : Summable s :=
      (Complex.hasSum_re (summable_isotypeExteriorSamples τ hτ χ α (probe n)).hasSum).summable.div_const _
    exact summable_bounded_weight_mul (weight n) s (hWeight n) hs
  have hm := finset_sum_le_of_negativePart_bound a r c S hs hr hlim hUpper
  simpa only [r, ← Finset.sum_div] using hm


/-- Paper: Theorem 12.5.1.1, pp. 519–520. If every site retains at least
the fraction `β` of its multiplicity in the limit, a corrected upper
bound below `2 * β / 3` excludes every site, including the edges. -/
theorem isEmpty_isotypeExterior_of_negativePart_bound
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : normalizedHecke(τ)) (α : ℝ) (hα : 0 < α) (probe : ℕ → BruhatCompactSupport C𝔽)
    (ℓ : ℕ → ℝ) (weight : ℕ → exteriorType(χ.val, α) → ℝ)
    (survival : exteriorType(χ.val, α) → ℝ) {β c : ℝ}
    (hWeight : ∀ n z, 0 ≤ weight n z ∧ weight n z ≤ 1) (hβ : 0 < β)
    (hSurvival : ∀ z, β ≤ survival z)
    (hlim : ∀ z : exteriorType(χ.val, α),
      Tendsto (fun n ↦ weightedSample(probe, ℓ, weight, χ.val, n, z)) atTop
        (𝓝 (survival z * siteMass(χ.val, z.val) / 3)))
    (hc : c < 2 * β / 3)
    (hUpper : ∀ᶠ n : ℕ in atTop,
      (∑' z : exteriorType(χ.val, α), weightedSample(probe, ℓ, weight, χ.val, n, z)) +
        (∑' z : exteriorType(χ.val, α), max 0 (-weightedSample(probe, ℓ, weight, χ.val, n, z))) ≤ c) :
    IsEmpty exteriorType(χ.val, α) := by
  classical
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨w, hzw⟩ := isotypeExterior_exists_distinct_reflection τ hτ χ α hα z
  have hznot : z ∉ ({w} : Finset exteriorType(χ.val, α)) :=
    fun he ↦ hzw (Finset.mem_singleton.mp he)
  have hzWeight (v : exteriorType(χ.val, α)) : 0 ≤ survival v := hβ.le.trans (hSurvival v)
  have h := isotypeExterior_finsetWeightedMass_le_of_negativePart_bound
    τ hτ χ α probe ℓ weight survival c hWeight hzWeight hlim hUpper {z, w}
  simp only [Finset.sum_insert hznot, Finset.sum_singleton] at h
  have hm (v : exteriorType(χ.val, α)) : β ≤ survival v * siteMass(χ.val, v.val) := by
    have hmass : 1 ≤ siteMass(χ.val, v.val) := by
      exact_mod_cast (show (1 : ℤ) ≤ divisorOrder(χ.val, v.val) from v.property.1)
    calc
      β ≤ survival v := hSurvival v
      _ = survival v * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (hzWeight v)
  linarith [hm z, hm w]

/-- The quadratic gate kernel has vanishing total against summable
inverse-square weights. -/
private theorem tendsto_tsum_quadratic_gate {ι : Type*} (γ m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hs : Summable (fun i ↦ m i / (1 + |γ i|) ^ 2)) :
    Tendsto (fun ε : ℝ ↦ ∑' i, m i * ε ^ 2 / (1 + (ε * γ i) ^ 2)) (𝓝 0) (𝓝 0) := by
  let f (ε : ℝ) (i : ι) := m i * ε ^ 2 / (1 + (ε * γ i) ^ 2)
  have hc (i : ι) : Continuous (fun ε ↦ f ε i) := by
    dsimp [f]
    exact (by fun_prop : Continuous (fun ε : ℝ ↦ m i * ε ^ 2)).div
      (by fun_prop) (fun ε ↦ by positivity)
  have hp (i : ι) : Tendsto (fun ε ↦ f ε i) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun ε ↦ f ε i) (0 : ℝ) := (hc i).continuousAt
    simpa [f] using h.tendsto
  have hd : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, ‖f ε i‖ ≤ 2 * (m i / (1 + |γ i|) ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε i
    have hεabs : |ε| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    have hεsq : ε ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg ε) hεabs.le 2
    have hg : (1 + |γ i|) ^ 2 ≤ 2 * (1 + (γ i) ^ 2) := by
      nlinarith [sq_abs (γ i), sq_nonneg (|γ i| - 1)]
    have hk : ε ^ 2 / (1 + (ε * γ i) ^ 2) ≤ 2 / (1 + |γ i|) ^ 2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        _ ≤ ε ^ 2 * (2 * (1 + (γ i) ^ 2)) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
        _ ≤ _ := by nlinarith only [hεsq]
    have hf : 0 ≤ f ε i := div_nonneg (mul_nonneg (hm i) (sq_nonneg _)) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hf, show
      f ε i = m i * (ε ^ 2 / (1 + (ε * γ i) ^ 2)) by dsimp [f]; ring]
    calc
      _ ≤ m i * (2 / (1 + |γ i|) ^ 2) := mul_le_mul_of_nonneg_left hk (hm i)
      _ = _ := by ring
  simpa only [f, tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ ↦ 0)
      (hs.mul_left (2 : ℝ)) hp hd)

private theorem exists_quadratic_gate_schedule {ι : Type*} (γ m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hs : Summable (fun i ↦ m i / (1 + |γ i|) ^ 2))
    (cutoff coefficient : ℕ → ℝ) (hcutoff : ∀ n, 0 < cutoff n)
    (hcoefficient : ∀ n, 0 ≤ coefficient n) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n < cutoff n) ∧
      Tendsto (fun n ↦ coefficient n * (∑' i, m i * ε n ^ 2 / (1 + (ε n * γ i) ^ 2)))
        atTop (𝓝 0) := by
  let f (ε : ℝ) := ∑' i, m i * ε ^ 2 / (1 + (ε * γ i) ^ 2)
  have ht : Tendsto f (𝓝 0) (𝓝 0) := tendsto_tsum_quadratic_gate γ m hm hs
  have hf (ε : ℝ) : 0 ≤ f ε := tsum_nonneg fun i ↦
    div_nonneg (mul_nonneg (hm i) (sq_nonneg _)) (by positivity)
  have hchoose (n : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε < cutoff n ∧
      coefficient n * f ε < 1 / ((n : ℝ) + 1) := by
    have hscaled : Tendsto (fun ε ↦ coefficient n * f ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (ht.const_mul (coefficient n)).mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have hcut : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < cutoff n :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hcutoff n))
    exact (hpos.and (hcut.and ((tendsto_order.1 hscaled).2 _ (by positivity)))).exists
  choose ε hε using hchoose
  refine ⟨ε, fun n ↦ ⟨(hε n).1, (hε n).2.1⟩, ?_⟩
  exact squeeze_zero (fun n ↦ mul_nonneg (hcoefficient n) (hf (ε n)))
    (fun n ↦ (hε n).2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The quadratic bound for the true Abel gate errors tends to zero
at any prescribed normalization after choosing the widths below the
given cutoffs. The only divisor input is inverse-square summability. -/
theorem exists_isotypeExterior_abel_gate_schedule (χ : PontryaginDual C𝔽) (α : ℝ)
    (cutoff coefficient : ℕ → ℝ) (hcutoff : ∀ n, 0 < cutoff n)
    (hcoefficient : ∀ n, 0 ≤ coefficient n) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n < cutoff n) ∧
      Tendsto (fun n ↦ coefficient n * (∑' z : exteriorType(χ, α),
        siteMass(χ, z.val) * ε n ^ 2 / (1 + (ε n * z.val.im) ^ 2))) atTop (𝓝 0) := by
  let D := MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ
  let Z := {z : ℂ // 0 < D z ∧ α ≤ |z.re - 1 / 2|}
  let W := {s : ℂ // 0 < D s}
  let w (s : W) := (D s.val : ℝ) / (1 + |s.val.im|) ^ 2
  let m (z : Z) := (D z.val : ℝ)
  let γ (z : Z) := z.val.im
  let j (z : Z) : W := ⟨z.val, z.property.1⟩
  have hj : Injective j := fun z w h ↦ Subtype.ext (congrArg (fun s : W ↦ s.val) h)
  have hwide : Summable w :=
    explicitFormulaCompletedHeckeL_summable_divisor_div_sq χ
  have hcomp : Summable (w ∘ j) := hwide.comp_injective (i := j) hj
  have hs : Summable (fun z : Z ↦ m z / (1 + |γ z|) ^ 2) := by
    simpa only [Function.comp_def, w, j, m, γ] using hcomp
  have hm (z : Z) : 0 ≤ m z := Int.cast_nonneg (le_of_lt (show 0 < D z.val from z.property.1))
  exact exists_quadratic_gate_schedule γ m hm hs cutoff coefficient hcutoff hcoefficient

private theorem weightedDrop_le_of_widthVariation {ι : Type*} (mass : ι → ℝ)
    (weight : ℕ → ι → ℝ) (value : ℕ → ℝ) (N : ℕ) (error : ℝ)
    (hmass : ∀ i, 0 ≤ mass i) (hs : Summable mass)
    (hWeight : ∀ j i, 0 ≤ weight j i ∧ weight j i ≤ 1)
    (hAnti : ∀ j i, weight (j + 1) i ≤ weight j i)
    (hApprox : ∀ j ≤ N, |value j + (∑' i, weight j i * mass i)| ≤ error)
    (i : ι) (j : ℕ) (hj : j < N) :
    (weight j i - weight (j + 1) i) * mass i ≤
      2 * error + Real.sqrt (∑ k ∈ Finset.range N, (value (k + 1) - value k) ^ 2) := by
  let row (k : ℕ) (i : ι) := weight k i * mass i
  have hrow (k : ℕ) : Summable (row k) :=
    summable_bounded_weight_mul (weight k) mass (hWeight k) hs
  have hnonneg (v : ι) : 0 ≤ row j v - row (j + 1) v :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hAnti j v) (hmass v))
  have hdrop := ((hrow j).sub (hrow (j + 1))).le_tsum i (fun v _ ↦ hnonneg v)
  rw [Summable.tsum_sub (hrow j) (hrow (j + 1))] at hdrop
  have hi : row j i - row (j + 1) i = (weight j i - weight (j + 1) i) * mass i := by
    simp only [row, sub_mul]
  rw [hi] at hdrop
  have hlo : value j + (∑' v, row j v) ≤ error := (abs_le.mp (hApprox j hj.le)).2
  have hhi : -error ≤ value (j + 1) + (∑' v, row (j + 1) v) :=
    (abs_le.mp (hApprox (j + 1) hj)).1
  have hsq : (value (j + 1) - value j) ^ 2 ≤
      ∑ k ∈ Finset.range N, (value (k + 1) - value k) ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ (value (k + 1) - value k) ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_range.mpr hj)
  have he := Real.le_sqrt_of_sq_le hsq
  linarith

local notation "offCenter(" χ ")" =>
  {z : ℂ // 0 < divisorOrder(χ, z) ∧ 0 < |z.re - 1 / 2|}

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Vanishing squared increments
across finite lists of widths gives exterior cancellation. The lists
must drop at least half the weight of each closed-exterior witness
in some adjacent pair eventually, allowing partial edge weights.
Uniform errors at the sampled widths need only tend to zero. -/
theorem traceFormula_exteriorZeros_of_widthVariation_zero
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (α : ℝ) (hα : 0 < α) (φ : BruhatCompactSupport C𝔽)
    (mass : (χ : normalizedHecke(τ)) → offCenter(χ.val) → ℝ)
    (weight : (χ : normalizedHecke(τ)) → ℕ → ℕ → offCenter(χ.val) → ℝ)
    (value : normalizedHecke(τ) → ℕ → ℕ → ℝ)
    (N : normalizedHecke(τ) → ℕ → ℕ) (error : normalizedHecke(τ) → ℕ → ℝ)
    (hmass : ∀ χ z, 0 < mass χ z) (hs : ∀ χ, Summable (mass χ))
    (hWeight : ∀ χ n j z, 0 ≤ weight χ n j z ∧ weight χ n j z ≤ 1)
    (hAnti : ∀ χ n j z, weight χ n (j + 1) z ≤ weight χ n j z)
    (hApprox : ∀ χ n j, j ≤ N χ n →
      |value χ n j + (∑' z, weight χ n j z * mass χ z)| ≤ error χ n)
    (hDrop : ∀ (χ : normalizedHecke(τ)) (z : offCenter(χ.val)), α ≤ |z.val.re - 1 / 2| →
      ∀ᶠ n in atTop, ∃ j < N χ n, (1 / 2 : ℝ) ≤ weight χ n j z - weight χ n (j + 1) z)
    (hError : ∀ χ, Tendsto (error χ) atTop (𝓝 0))
    (hVariation : ∀ χ, Tendsto (fun n ↦
      ∑ j ∈ Finset.range (N χ n), (value χ n (j + 1) - value χ n j) ^ 2) atTop (𝓝 0)) :
    HasSum (fun z : exteriorAll(τ, α) ↦ sample(φ, z.val.1.val, z.val.2)) 0 := by
  let E (χ : normalizedHecke(τ)) (n : ℕ) :=
    ∑ j ∈ Finset.range (N χ n), (value χ n (j + 1) - value χ n j) ^ 2
  have hlim (χ : normalizedHecke(τ)) :
      Tendsto (fun n ↦ 2 * error χ n + Real.sqrt (E χ n)) atTop (𝓝 0) := by
    have hroot : Tendsto (fun n ↦ Real.sqrt (E χ n)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (hVariation χ)
    simpa only [Real.sqrt_zero, mul_zero, zero_add] using
      ((hError χ).const_mul (2 : ℝ)).add hroot
  have hempty : IsEmpty exteriorAll(τ, α) := ⟨fun z ↦ by
    let χ := z.val.1
    let w : offCenter(χ.val) := ⟨z.val.2, z.property.1, hα.trans_le z.property.2⟩
    have hbound : ∀ᶠ n in atTop, mass χ w / 2 ≤ 2 * error χ n + Real.sqrt (E χ n) := by
      filter_upwards [hDrop χ w z.property.2] with n hn
      obtain ⟨j, hj, hhalf⟩ := hn
      have hnext := weightedDrop_le_of_widthVariation (mass χ) (weight χ n) (value χ n)
        (N χ n) (error χ n) (fun v ↦ (hmass χ v).le) (hs χ) (hWeight χ n)
        (hAnti χ n) (hApprox χ n) w j hj
      have hd := mul_le_mul_of_nonneg_right hhalf (hmass χ w).le
      linarith
    have hz := le_of_tendsto_of_tendsto tendsto_const_nhds (hlim χ) hbound
    linarith [hmass χ w]⟩
  exact hasSum_empty

private theorem summable_width_mask {ι : Type*} (mass : ι → ℝ)
    {p : ι → Prop} [DecidablePred p] (hs : Summable mass) :
    Summable (fun i ↦ if p i then mass i else 0) := by
  refine Summable.of_norm_bounded hs.norm fun i ↦ ?_
  by_cases hi : p i <;> simp [hi]

private theorem tendsto_signed_width_bracket {ι : Type*} (offset mass : ι → ℝ)
    (hs : Summable mass) (x : ℝ) (left right : ℕ → ℝ)
    (hleft : Tendsto left atTop (𝓝[<] x)) (hright : Tendsto right atTop (𝓝[>] x)) :
    Tendsto (fun n ↦ ∑' i, ((if left n < offset i then mass i else 0) -
        (if right n < offset i then mass i else 0))) atTop
      (𝓝 (∑' i, if offset i = x then mass i else 0)) := by
  let f (n : ℕ) (i : ι) := (if left n < offset i then mass i else 0) -
    (if right n < offset i then mass i else 0)
  let g (i : ι) := if offset i = x then mass i else 0
  have hl := hleft.mono_right nhdsWithin_le_nhds
  have hr := hright.mono_right nhdsWithin_le_nhds
  have hpoint (i : ι) : Tendsto (fun n ↦ f n i) atTop (𝓝 (g i)) := by
    refine tendsto_const_nhds.congr' ?_
    rcases lt_trichotomy (offset i) x with hlt | heq | hgt
    · filter_upwards [(tendsto_order.1 hl).1 _ hlt, (tendsto_order.1 hr).1 _ hlt]
        with n hln hrn
      simp [f, g, hlt.ne, not_lt_of_ge hln.le, not_lt_of_ge hrn.le]
    · have hln : ∀ᶠ n in atTop, left n < x := hleft.eventually self_mem_nhdsWithin
      have hrn : ∀ᶠ n in atTop, x < right n := hright.eventually self_mem_nhdsWithin
      filter_upwards [hln, hrn] with n hl' hr'
      simp [f, g, heq, hl', not_lt_of_ge hr'.le]
    · filter_upwards [(tendsto_order.1 hl).2 _ hgt, (tendsto_order.1 hr).2 _ hgt]
        with n hln hrn
      simp [f, g, hgt.ne', hln, hrn]
  refine tendsto_tsum_of_dominated_convergence hs.norm hpoint (Eventually.of_forall fun n i ↦ ?_)
  by_cases hi : left n < offset i <;> by_cases hj : right n < offset i <;> simp [hi, hj]

/-- At a width approached from strictly below and above, the limiting
difference of the calibrated scalar is the grouped signed mass at that
width. This holds for signed probes and for converging aperture errors. -/
theorem signedWidthAtom_eq_zero_of_vanishingBrackets {ι : Type*} (offset mass : ι → ℝ)
    (hs : Summable mass) (x : ℝ) (left right valueLeft valueRight error : ℕ → ℝ)
    (hleft : Tendsto left atTop (𝓝[<] x)) (hright : Tendsto right atTop (𝓝[>] x))
    (hApproxLeft : ∀ n, |valueLeft n + ∑' i, if left n < offset i then mass i else 0| ≤ error n)
    (hApproxRight : ∀ n, |valueRight n + ∑' i, if right n < offset i then mass i else 0| ≤ error n)
    (hError : Tendsto error atTop (𝓝 0))
    (hVariation : Tendsto (fun n ↦ valueRight n - valueLeft n) atTop (𝓝 0)) :
    (∑' i, if offset i = x then mass i else 0) = 0 := by
  let tail (b : ℝ) := ∑' i, if b < offset i then mass i else 0
  let actual (n : ℕ) := valueRight n - valueLeft n
  have hm (n : ℕ) : (∑' i, ((if left n < offset i then mass i else 0) -
        (if right n < offset i then mass i else 0))) = tail (left n) - tail (right n) :=
    Summable.tsum_sub (summable_width_mask mass hs) (summable_width_mask mass hs)
  have ht := (tendsto_signed_width_bracket offset mass hs x left right hleft hright).congr hm
  have he : Tendsto (fun n ↦ 2 * error n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hError.const_mul (2 : ℝ)
  have hUpper : ∀ n, tail (left n) - tail (right n) ≤ actual n + 2 * error n := fun n ↦ by
    have hl := (abs_le.mp (hApproxLeft n)).2
    have hr := (abs_le.mp (hApproxRight n)).1
    change valueLeft n + tail (left n) ≤ error n at hl
    change -error n ≤ valueRight n + tail (right n) at hr
    dsimp [actual]
    linarith
  have hLower : ∀ n, actual n - 2 * error n ≤ tail (left n) - tail (right n) := fun n ↦ by
    have hl := (abs_le.mp (hApproxLeft n)).1
    have hr := (abs_le.mp (hApproxRight n)).2
    change -error n ≤ valueLeft n + tail (left n) at hl
    change valueRight n + tail (right n) ≤ error n at hr
    dsimp [actual]
    linarith
  have hhi := le_of_tendsto_of_tendsto ht (hVariation.add he) (Eventually.of_forall hUpper)
  have hlo := le_of_tendsto_of_tendsto (hVariation.sub he) ht (Eventually.of_forall hLower)
  exact le_antisymm (by simpa only [add_zero] using hhi) (by simpa only [sub_zero] using hlo)

private theorem mass_le_of_zero_approximant_atom {ι : Type*} (offset mass approx : ι → ℝ)
    (hMass : ∀ i, 0 ≤ mass i) (hs : Summable mass) (ha : Summable approx)
    (i : ι) (hZero : (∑' j, if offset j = offset i then approx j else 0) = 0) :
    mass i ≤ ∑' j, |mass j - approx j| := by
  let m (j : ι) := if offset j = offset i then mass j else 0
  let a (j : ι) := if offset j = offset i then approx j else 0
  have hsm : Summable m := summable_width_mask mass hs
  have hsa : Summable a := summable_width_mask approx ha
  have hi : m i ≤ ∑' j, m j :=
    hsm.le_tsum i (fun j _ ↦ by dsimp only [m]; split <;> simp [hMass])
  have hd : (∑' j, (m j - a j)) = ∑' j, m j := by
    rw [Summable.tsum_sub hsm hsa, show (∑' j, a j) = 0 from hZero, sub_zero]
  calc
    mass i = m i := by simp [m]
    _ ≤ _ := hi
    _ = ∑' j, (m j - a j) := hd.symm
    _ ≤ ∑' j, |mass j - approx j| := (hsm.sub hsa).tsum_le_tsum (fun j ↦ by
      by_cases hj : offset j = offset i
      · simpa only [m, a, ite_eq_left hj] using le_abs_self (mass j - approx j)
      · simp only [m, a, ite_eq_right hj, sub_zero, abs_nonneg]) (hs.sub ha).abs

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Vanishing grouped signed
width masses for gapped tests imply exterior cancellation if their
masses converge absolutely to a strictly positive contact profile.
Grouping by the absolute offset includes both closed strip edges. -/
theorem traceFormula_exteriorZeros_of_signedWidthAtoms_zero
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (α : ℝ) (hα : 0 < α) (φ : BruhatCompactSupport C𝔽)
    (mass : (χ : normalizedHecke(τ)) → offCenter(χ.val) → ℝ)
    (approx : (χ : normalizedHecke(τ)) → ℕ → offCenter(χ.val) → ℝ)
    (hmass : ∀ χ z, 0 < mass χ z) (hs : ∀ χ, Summable (mass χ))
    (hSum : ∀ χ n, Summable (approx χ n))
    (hApprox : ∀ χ, Tendsto (fun n ↦ ∑' z, |mass χ z - approx χ n z|) atTop (𝓝 0))
    (hAtom : ∀ (χ : normalizedHecke(τ)) n (x : ℝ), α ≤ x →
      (∑' z : offCenter(χ.val), if |z.val.re - 1 / 2| = x then approx χ n z else 0) = 0) :
    HasSum (fun z : exteriorAll(τ, α) ↦ sample(φ, z.val.1.val, z.val.2)) 0 := by
  have hempty : IsEmpty exteriorAll(τ, α) := ⟨fun z ↦ by
    let χ := z.val.1
    let w : offCenter(χ.val) := ⟨z.val.2, z.property.1, hα.trans_le z.property.2⟩
    let offset (v : offCenter(χ.val)) := |v.val.re - 1 / 2|
    have hle (n : ℕ) : mass χ w ≤ ∑' v, |mass χ v - approx χ n v| :=
      mass_le_of_zero_approximant_atom offset (mass χ) (approx χ n)
        (fun v ↦ (hmass χ v).le) (hs χ) (hSum χ n) w (hAtom χ n (offset w) z.property.2)
    exact (not_le_of_gt (hmass χ w))
      (le_of_tendsto_of_tendsto tendsto_const_nhds (hApprox χ) (Eventually.of_forall hle))⟩
  exact hasSum_empty

local notation "ramp(" k ", " s ")" => max (0 : ℝ) (2 * (k : ℝ) + 1 - ((s : ℕ) : ℝ))
local notation "widthMoment(" s ", " m ")" =>
  ((∑ k ∈ Finset.range m, ramp(k, s)) / 2)

private theorem width_ramp_second_diff (j k : ℕ) :
    ramp(k, 2 * j) + ramp(k, 2 * j + 2) - 2 * ramp(k, 2 * j + 1) =
      if k = j then 1 else 0 := by
  push_cast
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · have h : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j from hlt)
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      ite_eq_right hlt.ne]
    ring
  · simp
  · have h : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k from hgt)
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      ite_eq_right hgt.ne']
    ring

private theorem width_moment_second_diff (j m : ℕ) :
    widthMoment(2 * j, m) + widthMoment(2 * j + 2, m) - 2 * widthMoment(2 * j + 1, m) =
      if j < m then 1 / 2 else 0 := by
  calc
    _ = (∑ k ∈ Finset.range m,
        (ramp(k, 2 * j) + ramp(k, 2 * j + 2) - 2 * ramp(k, 2 * j + 1))) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ = (∑ k ∈ Finset.range m, if k = j then (1 : ℝ) else 0) / 2 := by
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ width_ramp_second_diff j k
    _ = _ := by
      by_cases hj : j < m <;> simp [Finset.sum_ite_eq', Finset.mem_range, hj]

private theorem width_moment_nonneg (s m : ℕ) : 0 ≤ widthMoment(s, m) :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ le_max_left _ _) (by norm_num)

private theorem width_moment_le_sq (s m : ℕ) : widthMoment(s, m) ≤ (m : ℝ) ^ 2 := by
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ ≤ ∑ _k ∈ Finset.range m, (2 : ℝ) * m := Finset.sum_le_sum fun k hk ↦ by
      have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (show k + 1 ≤ m from Finset.mem_range.mp hk)
      exact max_le (by positivity) (by linarith [(show (0 : ℝ) ≤ s from Nat.cast_nonneg s)])
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The incomplete edge Gram trace has a linear integrated coefficient
at each Sobolev order. Vanishing signed coefficients at all integer
orders forces the separate grouped coefficient of every multiplicity
to vanish. The proof uses the discrete second difference at each odd order. -/
theorem signedMultiplicityMass_eq_zero_of_width_moments_zero {ι : Type*}
    (order : ι → ℕ) (coeff : ι → ℝ)
    (hs : Summable (fun i ↦ (1 + (order i : ℝ) ^ 2) * |coeff i|))
    (hZero : ∀ s : ℕ, (∑' i, coeff i * widthMoment(s, order i)) = 0)
    (m : ℕ) (hm : 0 < m) : (∑' i, if order i = m then coeff i else 0) = 0 := by
  have hsum (s : ℕ) : Summable (fun i ↦ coeff i * widthMoment(s, order i)) := by
    refine Summable.of_norm_bounded hs fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (width_moment_nonneg s (order i)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((width_moment_le_sq s (order i)).trans (by linarith))
      (abs_nonneg _)
  have hzero (s : ℕ) : HasSum (fun i ↦ coeff i * widthMoment(s, order i)) 0 := by
    simpa only [hZero s] using (hsum s).hasSum
  have hTail (j : ℕ) : HasSum (fun i ↦ if j < order i then coeff i else 0) 0 := by
    have hc : HasSum (fun i ↦ coeff i * widthMoment(2 * j, order i) +
        coeff i * widthMoment(2 * j + 2, order i) -
        2 * (coeff i * widthMoment(2 * j + 1, order i))) 0 := by
      simpa only [mul_zero, add_zero, sub_zero] using
        ((hzero (2 * j)).add (hzero (2 * j + 2))).sub ((hzero (2 * j + 1)).mul_left (2 : ℝ))
    have hh : HasSum (fun i ↦ if j < order i then coeff i / 2 else 0) 0 := by
      refine hc.congr_fun fun i ↦ ?_
      calc
        _ = coeff i * (if j < order i then 1 / 2 else 0) := by
          by_cases h : j < order i <;> simp [h, div_eq_mul_inv]
        _ = coeff i * (widthMoment(2 * j, order i) + widthMoment(2 * j + 2, order i) -
            2 * widthMoment(2 * j + 1, order i)) := by rw [width_moment_second_diff]
        _ = _ := by ring
    have hh2 : HasSum (fun i ↦ (if j < order i then coeff i / 2 else 0) * 2) 0 := by
      simpa only [zero_mul] using hh.mul_right (2 : ℝ)
    refine hh2.congr_fun fun i ↦ ?_
    by_cases h : j < order i <;> simp [h]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hdiff : HasSum (fun i ↦ (if j < order i then coeff i else 0) -
        (if j + 1 < order i then coeff i else 0)) 0 := by
    simpa only [sub_zero] using (hTail j).sub (hTail (j + 1))
  refine (hdiff.congr_fun fun i ↦ ?_).tsum_eq
  rcases lt_trichotomy (order i) (j + 1) with hlt | heq | hgt
  · have hn : ¬ j < order i := by omega
    simp [hlt.ne, hn, not_lt_of_ge hlt.le]
  · simp [heq]
  · have h : j < order i := by omega
    simp [hgt.ne', h, hgt]

private theorem isEmpty_of_pos_signed_tsum_limit {ι : Type*}
    (sample : ι → ℝ) (stage : ℕ → ℝ) (hpos : ∀ i, 0 < sample i)
    (hSum : Summable sample)
    (hLimit : Tendsto stage atTop (𝓝 (-(∑' i, sample i))))
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ stage n) : IsEmpty ι := by
  have hNonpos : (∑' i, sample i) ≤ 0 := by
    by_contra! hposSum
    have hbound := le_of_tendsto_of_tendsto tendsto_const_nhds hLimit
      (hLower _ (half_pos hposSum))
    linarith
  exact ⟨fun i ↦ (hNonpos.trans_lt (hpos i)).not_ge
    (hSum.le_tsum i fun j _ ↦ (hpos j).le)⟩

private theorem re_fourth_inverse_pos (z : ℂ) (hre : 0 < z.re)
    (him : 4 * z.re < |z.im|) : 0 < ((z⁻¹) ^ 4).re := by
  have hz : z ≠ 0 := by
    intro h
    simp [h] at hre
  have hnorm : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hImSq : 16 * z.re ^ 2 < z.im ^ 2 := by
    rw [← sq_abs z.im]
    nlinarith [mul_pos (sub_pos.mpr him) (show 0 < |z.im| + 4 * z.re by positivity)]
  have hre4 (v : ℂ) : (v ^ 4).re = v.re ^ 4 - 6 * v.re ^ 2 * v.im ^ 2 + v.im ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  rw [hre4, Complex.inv_re, Complex.inv_im]
  have hpoly : 0 < z.re ^ 4 - 6 * z.re ^ 2 * z.im ^ 2 + z.im ^ 4 := by
    have himSq : 0 < z.im ^ 2 := lt_of_le_of_lt (by positivity) hImSq
    have hdiff : 0 < z.im ^ 2 - 6 * z.re ^ 2 := by linarith
    nlinarith [mul_pos himSq hdiff, pow_nonneg hre.le 4]
  convert div_pos hpoly (pow_pos hnorm 4) using 1
  field_simp

/-- A signed comparison with a nonnegative lower limit excludes all
sites detected by the fourth resolvent. The anchor must be to their right
and each ordinate must clear four times the real distance to the anchor.
The ordinary rational multiplicities are the positive weights. -/
theorem isEmpty_of_fourthResolvent_signedLimit {ι : Type*}
    (site : ι → ℂ) (weight : ι → ℝ) (p : ℝ) (stage : ℕ → ℝ)
    (hweight : ∀ i, 0 < weight i)
    (hRe : ∀ i, (site i).re < p)
    (hIm : ∀ i, 4 * (p - (site i).re) < |(site i).im|)
    (hSum : Summable (fun i ↦ weight i * ((((p : ℂ) - site i)⁻¹) ^ 4).re))
    (hLimit : Tendsto stage atTop
      (𝓝 (-(∑' i, weight i * ((((p : ℂ) - site i)⁻¹) ^ 4).re))))
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ stage n) : IsEmpty ι := by
  have hpos (i : ι) : 0 < weight i * ((((p : ℂ) - site i)⁻¹) ^ 4).re := by
    apply mul_pos (hweight i)
    apply re_fourth_inverse_pos
    · simpa only [Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr (hRe i)
    · simpa only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
        abs_neg] using hIm i
  exact isEmpty_of_pos_signed_tsum_limit _ stage hpos hSum hLimit hLower

/-- A compensated first-resolvent comparison excludes sites if its remaining
error tends to zero and the comparison has a nonnegative lower limit.
The real first-resolvent samples are strictly positive at every height
when the real anchor is to the right of the sites. -/
theorem isEmpty_of_compensatedFirstResolvent_signedLimit {ι : Type*}
    (site : ι → ℂ) (weight : ι → ℝ) (p : ℝ) (stage compensation : ℕ → ℝ)
    (hweight : ∀ i, 0 < weight i)
    (hRe : ∀ i, (site i).re < p)
    (hSum : Summable (fun i ↦ weight i * (((p : ℂ) - site i)⁻¹).re))
    (hLimit : Tendsto (fun n ↦ stage n + compensation n) atTop
      (𝓝 (-(∑' i, weight i * (((p : ℂ) - site i)⁻¹).re))))
    (hComp : Tendsto compensation atTop (𝓝 0))
    (hLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ stage n) : IsEmpty ι := by
  apply isEmpty_of_pos_signed_tsum_limit _ stage _ hSum _ hLower
  · intro i
    apply mul_pos (hweight i)
    have hre : 0 < ((p : ℂ) - site i).re := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr (hRe i)
    have hne : (p : ℂ) - site i ≠ 0 := by
      intro h
      simp [h] at hre
    rw [Complex.inv_re]
    exact div_pos hre (Complex.normSq_pos.mpr hne)
  · simpa only [add_sub_cancel_right, sub_zero] using hLimit.sub hComp

/-- A fixed resolvent power detects an isolated site by approaching it with
the anchor. The error bound is uniform over retained subsets that include
the site, as needed when the upper endpoint of the width interval moves. -/
theorem norm_scaled_resolvent_tsum_sub_site_le {ι : Type*}
    (w a : ι → ℂ) (j : ι) (m : ℕ) (keep : ι → Prop) [DecidablePred keep]
    (hj : keep j) {δ : ℝ} (hd : 0 < δ)
    (hsep : ∀ i, i ≠ j → δ ≤ ‖w j - w i‖)
    (hs : Summable (fun i ↦ ‖a i‖ * (‖w j - w i‖⁻¹) ^ m))
    (ε : ℂ) (hε : ε ≠ 0) (hclose : 2 * ‖ε‖ ≤ δ) :
    ‖(∑' i, if keep i then a i * (ε / (w j + ε - w i)) ^ m else 0) - a j‖ ≤
      (2 * ‖ε‖) ^ m * ∑' i, ‖a i‖ * (‖w j - w i‖⁻¹) ^ m := by
  classical
  let g (i : ι) : ℂ := if i = j then 0 else
    if keep i then a i * (ε / (w j + ε - w i)) ^ m else 0
  let B (i : ι) : ℝ := ((2 * ‖ε‖) ^ m) * (‖a i‖ * (‖w j - w i‖⁻¹) ^ m)
  have hB : Summable B := hs.mul_left _
  have hBpos (i : ι) : 0 ≤ B i := by
    dsimp [B]
    positivity
  have hbound (i : ι) : ‖g i‖ ≤ B i := by
    by_cases hij : i = j
    · simpa [g, hij] using hBpos i
    by_cases hi : keep i
    · have htri : ‖w j - w i‖ ≤ ‖w j + ε - w i‖ + ‖ε‖ := by
        convert norm_sub_le (w j + ε - w i) ε using 2
        ring
      have hden : 0 < ‖w j + ε - w i‖ := by linarith [hsep i hij]
      have hdiv : ‖ε / (w j + ε - w i)‖ ≤ 2 * ‖ε‖ * ‖w j - w i‖⁻¹ := by
        rw [norm_div, ← div_eq_mul_inv]
        apply (div_le_div_iff₀ hden (hd.trans_le (hsep i hij))).2
        nlinarith [mul_nonneg (norm_nonneg ε)
          (show 0 ≤ 2 * ‖w j + ε - w i‖ - ‖w j - w i‖ by linarith [hsep i hij])]
      simp only [g, hij, hi, ite_false, ite_true, norm_mul, norm_pow, B, mul_pow]
      calc
        _ ≤ ‖a i‖ * (2 * ‖ε‖ * ‖w j - w i‖⁻¹) ^ m := by gcongr
        _ = _ := by rw [mul_pow, mul_pow]; ring
    · simpa [g, hij, hi] using hBpos i
  have hg : Summable (fun i ↦ ‖g i‖) := hB.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have hsingle : Summable (fun i ↦ if i = j then a j else 0) := by
    exact (hasSum_ite_eq j (a j)).summable
  have hsplit (i : ι) :
      (if keep i then a i * (ε / (w j + ε - w i)) ^ m else 0) =
        (if i = j then a j else 0) + g i := by
    by_cases hij : i = j
    · subst i
      simp [g, hj, hε]
    · simp [g, hij]
  rw [tsum_congr hsplit, hsingle.tsum_add hg.of_norm, tsum_ite_eq, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hg).trans ((hg.tsum_le_tsum hbound hB).trans_eq ?_)
  exact tsum_mul_left

end CausalGateCriterion

end ExteriorProbe

section OrderZeroDiagonalComparison

open Function
open scoped NumberField.AdeleRing

/-- The Haar convolution kernel minus the projective spectral kernel at order zero. -/
def orderZeroProjectiveGeometricKernel
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 ≤ α) (p : C𝔽 × C𝔽) : ℂ :=
  let hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2)
    hα (s := 0) le_rfl φ
  φ.val (p.1 * p.2⁻¹) - sobolevProjectiveKernelClass (F := F) hα le_rfl hK.choose p

/-- Paper: Theorem 12.5.1.1, pp. 519–520. A comparison between the narrow and
wide order-zero geometric diagonals would prove the exact exterior cancellation
for this test and width, including both edges.
Gap: The signed global-to-local comparison in §12.3, p. 514, is needed to obtain
the equality of the Haar integrals. The measurable D′-sequence is supplied as data. -/
theorem traceFormula_exteriorZeros_of_orderZeroDiagonalWidthComparison
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0) {α : ℝ} (hα : 0 < α)
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    (hComparison : (∫ x, dSequenceKernelSmoothening μ𝔽 U
        (orderZeroProjectiveGeometricKernel φ hα.le) (x, x) ∂μ𝔽) =
      ∫ x, dSequenceKernelSmoothening μ𝔽 U
        (orderZeroProjectiveGeometricKernel φ (by norm_num : (0 : ℝ) ≤ 1 / 2)) (x, x) ∂μ𝔽) :
    let Z := {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.1.val) univ z.2 ∧
        α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦
      ((MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.val.1.val) univ z.val.2 : ℤ) : ℂ) *
        modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
          μ𝔽 φ.val (ideleClassNormTwist (F := F) z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  intro Z
  have hwide : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨a, b, ha, hb, _, _⟩ := traceFormula_of_half_le τ hτ φ (le_refl (1 / 2 : ℝ))
  let hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2)
    hα.le (s := 0) le_rfl φ
  let hKwide := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2)
    hwide.le (s := 0) le_rfl φ
  have hφ1 : φ.val 1 = 0 := hφ 1
  have narrow := (hasSum_exteriorZeros_localTerms_add_smoothenedProjectiveGeometricDiagonal_of_le_one
    τ hτ hα le_rfl zero_le_one φ hφ1 a b ha hb hK.choose hK.choose_spec U hU hBorel).2
  have wide := (hasSum_exteriorZeros_localTerms_add_smoothenedProjectiveGeometricDiagonal_of_le_one
    τ hτ hwide le_rfl zero_le_one φ hφ1 a b ha hb hKwide.choose hKwide.choose_spec U hU hBorel).2
  have hz := wide.unique (traceFormula_exteriorZeros_of_half_le τ φ (le_refl (1 / 2 : ℝ)))
  change (∫ x, dSequenceKernelSmoothening μ𝔽 U
      (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹) -
        sobolevProjectiveKernelClass (F := F) hα.le le_rfl hK.choose p) (x, x) ∂μ𝔽) =
    (∫ x, dSequenceKernelSmoothening μ𝔽 U
      (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹) -
        sobolevProjectiveKernelClass (F := F) hwide.le le_rfl hKwide.choose p) (x, x) ∂μ𝔽)
    at hComparison
  rw [hComparison, hz] at narrow
  exact narrow

local notation "SectionCharacterPoint(" τ ")" =>
  ({χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ)
local notation "ord(" z ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) (z).1.val) univ (z).2
local notation "offset(" z ")" => |(z).2.re - 1 / 2|
local notation "zeroTerm(" φ ", " z ")" =>
  (((ord(z) : ℤ) : ℂ) * modulatedFourierMellin m𝔽 univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    μ𝔽 (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist (F := F) (z).1.val ((z).2 - 1 / 2)))

/-- The Haar integral of the smoothed projective geometric diagonal at Sobolev order zero. -/
def orderZeroProjectiveGeometricTrace (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 ≤ α)
    (U : ℕ → Set C𝔽) : ℂ :=
  ∫ x, dSequenceKernelSmoothening μ𝔽 U (orderZeroProjectiveGeometricKernel φ hα) (x, x) ∂μ𝔽

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The narrow-minus-wide order-zero
geometric traces give the signed sum of the zeros between the two widths.
The smaller boundary contributes in full, and the larger boundary does not contribute. -/
theorem hasSum_widthShell_orderZeroProjectiveGeometricTrace
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U)
    (hBorel : ∀ n, MeasurableSet (U n)) :
    HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ α ≤ offset(z) ∧ offset(z) < β} ↦
      zeroTerm(φ, z.val))
      (orderZeroProjectiveGeometricTrace φ hα.le U -
        orderZeroProjectiveGeometricTrace φ (hα.le.trans hαβ) U) := by
  classical
  have hβ : 0 < β := hα.trans_le hαβ
  obtain ⟨a, b, ha, hb, _, _⟩ := traceFormula_of_half_le τ hτ φ (le_refl (1 / 2 : ℝ))
  let hKα := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2)
    hα.le (s := 0) le_rfl φ
  let hKβ := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2)
    hβ.le (s := 0) le_rfl φ
  have narrow := (hasSum_exteriorZeros_localTerms_add_smoothenedProjectiveGeometricDiagonal_of_le_one
    τ hτ hα le_rfl zero_le_one φ hφ a b ha hb hKα.choose hKα.choose_spec U hU hBorel).2
  have wide := (hasSum_exteriorZeros_localTerms_add_smoothenedProjectiveGeometricDiagonal_of_le_one
    τ hτ hβ le_rfl zero_le_one φ hφ a b ha hb hKβ.choose hKβ.choose_spec U hU hBorel).2
  let A : Set SectionCharacterPoint(τ) := {p | 0 < ord(p) ∧ α ≤ offset(p)}
  let B : Set SectionCharacterPoint(τ) := {p | 0 < ord(p) ∧ β ≤ offset(p)}
  let S : Set SectionCharacterPoint(τ) := {p | 0 < ord(p) ∧ α ≤ offset(p) ∧ offset(p) < β}
  let term (p : SectionCharacterPoint(τ)) : ℂ := zeroTerm(φ, p)
  have hBA : B ⊆ A := fun p hp ↦ ⟨hp.1, hαβ.trans hp.2⟩
  have hS : S = A \ B := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1, hp.2.1⟩, fun hb' ↦ (not_le_of_gt hp.2.2) hb'.2⟩
    · intro hp
      exact ⟨hp.1.1, hp.1.2, lt_of_not_ge fun hb' ↦ hp.2 ⟨hp.1.1, hb'⟩⟩
  refine (hasSum_subtype_iff_indicator (f := term) (s := S)).mpr ?_
  rw [hS, Set.indicator_sdiff' hBA term]
  have hA := (hasSum_subtype_iff_indicator (f := term) (s := A)).mp narrow
  have hB := (hasSum_subtype_iff_indicator (f := term) (s := B)).mp wide
  have h := hA.sub hB
  rw [add_sub_add_left_eq_sub] at h
  exact h

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. Along any sequence of positive widths
converging to zero, the narrow-minus-wide order-zero geometric trace converges to the
full sum over the off-critical-line zeros for the test. -/
theorem hasSum_offCriticalZeros_orderZeroProjectiveGeometricTrace_limit
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) (hlim : Tendsto u atTop (𝓝 0))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0) :
    ∃ S : ℂ, HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ 0 < offset(z)} ↦
      zeroTerm(φ, z.val)) S ∧
      Tendsto (fun n ↦ orderZeroProjectiveGeometricTrace φ (hu n).le U -
        orderZeroProjectiveGeometricTrace φ (by norm_num : (0 : ℝ) ≤ 1 / 2) U) atTop (𝓝 S) := by
  classical
  let Full := {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ offset(z) < 1 / 2}
  let term (z : Full) : ℂ := zeroTerm(φ, z.val)
  obtain ⟨_, _, _, _, _, hfull⟩ := traceFormula_of_half_le τ hτ φ (le_refl (1 / 2 : ℝ))
  have hs : Summable term := hfull.summable
  let truncatedTerm (n : ℕ) : Full → ℂ := fun z ↦ if u n ≤ offset(z.val) then term z else 0
  let offLineTerm : Full → ℂ := fun z ↦ if 0 < offset(z.val) then term z else 0
  have hterm (z : Full) : Tendsto (fun n ↦ truncatedTerm n z) atTop (𝓝 (offLineTerm z)) := by
    by_cases hz : 0 < offset(z.val)
    · have he : ∀ᶠ n in atTop, u n < offset(z.val) := hlim.eventually (Iio_mem_nhds hz)
      change Tendsto (fun n ↦ truncatedTerm n z) atTop (𝓝 (if 0 < offset(z.val) then term z else 0))
      rw [ite_eq_left hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      change term z = (if u n ≤ offset(z.val) then term z else 0)
      rw [ite_eq_left hn.le]
    · have hz' : offset(z.val) = 0 := le_antisymm (not_lt.mp hz) (abs_nonneg _)
      have hoff : offLineTerm z = 0 := by
        change (if 0 < offset(z.val) then term z else 0) = 0
        exact ite_eq_right hz
      rw [hoff]
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      change 0 = (if u n ≤ offset(z.val) then term z else 0)
      rw [hz', ite_eq_right (not_le_of_gt (hu n))]
  have hconv : Tendsto (fun n ↦ ∑' z, truncatedTerm n z) atTop (𝓝 (∑' z, offLineTerm z)) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm hterm (Eventually.of_forall fun n z ↦ ?_)
    change ‖(if u n ≤ offset(z.val) then term z else 0)‖ ≤ ‖term z‖
    split_ifs <;> simp
  have htrace : (fun n ↦ ∑' z, truncatedTerm n z) =ᶠ[atTop]
      (fun n ↦ orderZeroProjectiveGeometricTrace φ (hu n).le U -
        orderZeroProjectiveGeometricTrace φ (by norm_num : (0 : ℝ) ≤ 1 / 2) U) := by
    filter_upwards [hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
    let A : Set Full := {z | u n ≤ offset(z.val)}
    let Shell := {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ u n ≤ offset(z) ∧ offset(z) < 1 / 2}
    let e : A ≃ Shell :=
      ⟨fun z ↦ ⟨z.val.val, z.val.property.1, z.property, z.val.property.2⟩,
        fun z ↦ ⟨⟨z.val, z.property.1, z.property.2.2⟩, z.property.2.1⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h := hasSum_widthShell_orderZeroProjectiveGeometricTrace τ hτ φ hφ
      (hu n) hn.le U hU hBorel
    have h' := (e.hasSum_iff).mpr h
    have h'' := (hasSum_subtype_iff_indicator (s := A) (f := term)).mp h'
    change (∑' z, A.indicator term z) = _
    exact h''.tsum_eq
  let B : Set Full := {z | 0 < offset(z.val)}
  have hSB : Summable (fun z : B ↦ term z.val) := hs.subtype (fun z ↦ z ∈ B)
  have hSel : HasSum offLineTerm (∑' z : B, term z.val) :=
    (hasSum_subtype_iff_indicator (s := B) (f := term)).mp hSB.hasSum
  have hWideEmpty : IsEmpty {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ 1 / 2 ≤ offset(z)} :=
    (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
      (fun ψ _ ↦ traceFormula_exteriorZeros_of_half_le τ ψ (le_refl (1 / 2 : ℝ)))
  have hhalf (z : SectionCharacterPoint(τ)) (hz : 0 < ord(z)) : offset(z) < 1 / 2 :=
    lt_of_not_ge fun h ↦ @IsEmpty.false _ hWideEmpty ⟨z, hz, h⟩
  let e : B ≃ {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ 0 < offset(z)} :=
    ⟨fun z ↦ ⟨z.val.val, z.val.property.1, z.property⟩,
      fun z ↦ ⟨⟨z.val, z.property.1, hhalf z.val z.property.1⟩, z.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨_, (e.hasSum_iff).mp hSB.hasSum, ?_⟩
  rw [← hSel.tsum_eq]
  exact hconv.congr' htrace

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. Testwise convergence to zero of the
order-zero geometric trace residuals along one sequence of positive widths implies
the exterior zero cancellation for every positive width. -/
theorem traceFormula_exteriorZeros_of_orderZeroProjectiveGeometricTrace_tendsto
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) (hlim : Tendsto u atTop (𝓝 0))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    (hResidual : ∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) →
      Tendsto (fun n ↦ orderZeroProjectiveGeometricTrace φ (hu n).le U -
        orderZeroProjectiveGeometricTrace φ (by norm_num : (0 : ℝ) ≤ 1 / 2) U) atTop (𝓝 0))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ α ≤ offset(z)} ↦
      zeroTerm(φ, z.val)) 0 := by
  have hOffLine : IsEmpty {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ 0 < offset(z)} := by
    apply isEmpty_selectedHeckeZeros_of_hasSum τ hτ (fun s ↦ 0 < |s.re - 1 / 2|)
    intro ψ hψ
    obtain ⟨S, hSum, hLimit⟩ :=
      hasSum_offCriticalZeros_orderZeroProjectiveGeometricTrace_limit τ hτ u hu hlim U hU hBorel
        ψ (hψ 1)
    have hZero : S = 0 := tendsto_nhds_unique hLimit (hResidual ψ hψ)
    exact hZero ▸ hSum
  apply (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr _ φ hφ
  exact ⟨fun z ↦ @IsEmpty.false _ hOffLine ⟨z.val, z.property.1, hα.trans_le z.property.2⟩⟩

local notation "stripOrderZero(" h ")" => (neg_nonpos.mpr h).trans h

/-- The order-zero trace after the common convolution diagonal is subtracted.
It is the negative spectral quotient trace, also for tests nonzero at the identity. -/
def orderZeroRenormalizedTrace (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 ≤ α) : ℂ :=
  -hilbertTrace
    (⟨spectralConvolution (F := F) (1 / 2) (stripOrderZero(hα)) (le_rfl : (0 : ℝ) ≤ 0) φ,
      spectralStripConvolution_nuclear_of_summable_clusterTraceNorms
        (F := F) (1 / 2) hα (le_rfl : (0 : ℝ) ≤ 0) φ⟩ :
      nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (stripOrderZero(hα))
        (le_rfl : (0 : ℝ) ≤ 0)))

private theorem orderZeroRenormalizedTrace_hasSum_interior
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ offset(z) < α} ↦
      zeroTerm(φ, z.val)) (-orderZeroRenormalizedTrace φ hα.le) := by
  rw [orderZeroRenormalizedTrace, neg_neg]
  exact hasSum_interiorZeros_spectralStripTrace_of_le_one τ hτ hα le_rfl zero_le_one φ _ rfl

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The difference of the renormalized traces
sums exactly the half-open shell, with full orders on the narrow edge.
Deviation: The common convolution is subtracted before comparing the two widths. -/
theorem hasSum_widthShell_orderZeroRenormalizedTrace
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ α ≤ offset(z) ∧ offset(z) < β} ↦
      zeroTerm(φ, z.val))
      (orderZeroRenormalizedTrace φ hα.le -
        orderZeroRenormalizedTrace φ (hα.le.trans hαβ)) := by
  classical
  let A : Set SectionCharacterPoint(τ) := {p | 0 < ord(p) ∧ offset(p) < β}
  let B : Set SectionCharacterPoint(τ) := {p | 0 < ord(p) ∧ offset(p) < α}
  let S : Set SectionCharacterPoint(τ) := {p | 0 < ord(p) ∧ α ≤ offset(p) ∧ offset(p) < β}
  let term (p : SectionCharacterPoint(τ)) : ℂ := zeroTerm(φ, p)
  have hBA : B ⊆ A := fun p hp ↦ ⟨hp.1, hp.2.trans_le hαβ⟩
  have hS : S = A \ B := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1, hp.2.2⟩, fun hb ↦ (not_lt_of_ge hp.2.1) hb.2⟩
    · intro hp
      exact ⟨hp.1.1, le_of_not_gt (fun h ↦ hp.2 ⟨hp.1.1, h⟩), hp.1.2⟩
  refine (hasSum_subtype_iff_indicator (f := term) (s := S)).mpr ?_
  rw [hS, Set.indicator_sdiff' hBA term]
  have hw := orderZeroRenormalizedTrace_hasSum_interior τ hτ φ (hα.trans_le hαβ)
  have hn := orderZeroRenormalizedTrace_hasSum_interior τ hτ φ hα
  have hh := ((hasSum_subtype_iff_indicator (f := term) (s := A)).mp hw).sub
    ((hasSum_subtype_iff_indicator (f := term) (s := B)).mp hn)
  rw [neg_sub_neg] at hh
  change HasSum (fun p ↦ A.indicator term p + -B.indicator term p) _
  simpa only [sub_eq_add_neg] using hh

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. The right limit of the renormalized
order-zero width residual is exactly the zero sum on the edge. The test may be
nonzero at the identity, and the widths need not decrease monotonically. -/
theorem hasSum_widthEdge_orderZeroRenormalizedTrace_rightLimit
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 < α)
    (u : ℕ → ℝ) (hu : ∀ n, α < u n) (hlim : Tendsto u atTop (𝓝 α)) :
    ∃ S : ℂ, HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ offset(z) = α} ↦
      zeroTerm(φ, z.val)) S ∧
      Tendsto (fun n ↦ orderZeroRenormalizedTrace φ hα.le -
        orderZeroRenormalizedTrace φ (hα.le.trans (hu n).le)) atTop (𝓝 S) := by
  classical
  have hwide : α < α + 1 := by linarith
  let Full := {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ offset(z) < α + 1}
  let term (z : Full) : ℂ := zeroTerm(φ, z.val)
  have hs : Summable term :=
    (orderZeroRenormalizedTrace_hasSum_interior τ hτ φ (hα.trans hwide)).summable
  let shell (n : ℕ) : Set Full := {z | α ≤ offset(z.val) ∧ offset(z.val) < u n}
  let edge : Set Full := {z | offset(z.val) = α}
  have hterm (z : Full) : Tendsto (fun n ↦ (shell n).indicator term z)
      atTop (𝓝 (edge.indicator term z)) := by
    by_cases heq : offset(z.val) = α
    · have hedge : z ∈ edge := heq
      rw [Set.indicator_of_mem hedge]
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      have hz : z ∈ shell n := ⟨heq.ge, by simpa only [heq] using hu n⟩
      exact (Set.indicator_of_mem hz _).symm
    · have hedge : z ∉ edge := heq
      rw [Set.indicator_of_notMem hedge]
      apply tendsto_const_nhds.congr'
      by_cases hle : α ≤ offset(z.val)
      · have hlt := lt_of_le_of_ne hle (Ne.symm heq)
        filter_upwards [hlim.eventually (Iio_mem_nhds hlt)] with n hn
        have hz : z ∉ shell n := fun hm ↦ (not_lt_of_ge hn.le) hm.2
        exact (Set.indicator_of_notMem hz _).symm
      · filter_upwards with n
        have hz : z ∉ shell n := fun hm ↦ hle hm.1
        exact (Set.indicator_of_notMem hz _).symm
  have hconv : Tendsto (fun n ↦ ∑' z, (shell n).indicator term z) atTop
      (𝓝 (∑' z, edge.indicator term z)) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm hterm (Eventually.of_forall fun n z ↦ ?_)
    by_cases hz : z ∈ shell n <;> simp [Set.indicator, hz]
  have htrace : (fun n ↦ ∑' z, (shell n).indicator term z) =ᶠ[atTop]
      (fun n ↦ orderZeroRenormalizedTrace φ hα.le -
        orderZeroRenormalizedTrace φ (hα.le.trans (hu n).le)) := by
    filter_upwards [hlim.eventually (Iio_mem_nhds hwide)] with n hn
    let Shell := {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ α ≤ offset(z) ∧ offset(z) < u n}
    let e : shell n ≃ Shell :=
      ⟨fun z ↦ ⟨z.val.val, z.val.property.1, z.property⟩,
        fun z ↦ ⟨⟨z.val, z.property.1, z.property.2.2.trans hn⟩, z.property.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h := hasSum_widthShell_orderZeroRenormalizedTrace τ hτ φ hα (hu n).le
    exact ((hasSum_subtype_iff_indicator (f := term) (s := shell n)).mp
      ((e.hasSum_iff).mpr h)).tsum_eq
  let e : edge ≃ {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ offset(z) = α} :=
    ⟨fun z ↦ ⟨z.val.val, z.val.property.1, z.property⟩,
      fun z ↦ ⟨⟨z.val, z.property.1, by simpa only [z.property.2] using hwide⟩, z.property.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he := (hs.subtype (fun z ↦ z ∈ edge)).hasSum
  have hei := (hasSum_subtype_iff_indicator (f := term) (s := edge)).mp he
  refine ⟨_, (e.hasSum_iff).mp he, ?_⟩
  rw [hei.tsum_eq] at hconv
  exact hconv.congr' htrace

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. For a probe whose real terms are
nonnegative in the surrounding shell, the real term at a prescribed edge point is
bounded by the limit of the renormalized width residual. -/
theorem zeroTerm_re_le_of_orderZeroRenormalizedTrace_tendsto
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 < α)
    (u : ℕ → ℝ) (hu : ∀ n, α < u n) (huWide : ∀ n, u n ≤ 1 / 2)
    (hNonneg : ∀ p : SectionCharacterPoint(τ), 0 < ord(p) → α ≤ offset(p) →
      offset(p) < 1 / 2 → 0 ≤ (zeroTerm(φ, p)).re)
    (p : SectionCharacterPoint(τ)) (hp : 0 < ord(p)) (hpEdge : offset(p) = α)
    {c : ℝ} (hlim : Tendsto (fun n ↦
      (orderZeroRenormalizedTrace φ hα.le -
        orderZeroRenormalizedTrace φ (hα.le.trans (hu n).le)).re) atTop (𝓝 c)) :
    (zeroTerm(φ, p)).re ≤ c := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  refine Eventually.of_forall fun n ↦ ?_
  let z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ α ≤ offset(z) ∧ offset(z) < u n} :=
    ⟨p, hp, hpEdge.ge, by simpa only [hpEdge] using hu n⟩
  have hh := Complex.reCLM.hasSum (hasSum_widthShell_orderZeroRenormalizedTrace τ hτ φ hα (hu n).le)
  have hsum := hh.summable.le_tsum z
    (fun q _ ↦ hNonneg q.val q.property.1 q.property.2.1 (q.property.2.2.trans_le (huWide n)))
  rw [hh.tsum_eq] at hsum
  exact hsum

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. A probe with a positive real term at each
prescribed off-line zero candidate suffices for exterior cancellation provided its real
shell terms are nonnegative and its renormalized width residual tends to a nonpositive limit.
The probe and width sequence may depend on the candidate. -/
theorem traceFormula_exteriorZeros_of_orderZeroRenormalizedTrace_tendsto_nonpos
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hResidual : ∀ (p : SectionCharacterPoint(τ)), 0 < ord(p) →
      ∀ (ha : 0 < offset(p)), offset(p) < 1 / 2 →
      ∃ (ψ : BruhatCompactSupport C𝔽) (u : ℕ → ℝ) (hu : ∀ n, offset(p) < u n) (c : ℝ),
        (∀ n, u n ≤ 1 / 2) ∧
        (∀ q : SectionCharacterPoint(τ), 0 < ord(q) → offset(p) ≤ offset(q) →
          offset(q) < 1 / 2 → 0 ≤ (zeroTerm(ψ, q)).re) ∧
        0 < (zeroTerm(ψ, p)).re ∧ c ≤ 0 ∧
        Tendsto (fun n ↦ (orderZeroRenormalizedTrace ψ ha.le -
          orderZeroRenormalizedTrace ψ (ha.le.trans (hu n).le)).re) atTop (𝓝 c))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ α ≤ offset(z)} ↦
      zeroTerm(φ, z.val)) 0 := by
  have hWide : IsEmpty {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ 1 / 2 ≤ offset(z)} :=
    (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
      (fun ψ _ ↦ traceFormula_exteriorZeros_of_half_le τ ψ le_rfl)
  apply (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr _ φ hφ
  refine ⟨fun p ↦ ?_⟩
  have hEdge := hα.trans_le p.property.2
  have hHalf : offset(p.val) < 1 / 2 :=
    lt_of_not_ge fun h ↦ @IsEmpty.false _ hWide ⟨p.val, p.property.1, h⟩
  obtain ⟨ψ, u, hu, c, huWide, hNonneg, hPos, hc, hlim⟩ := hResidual p.val p.property.1 hEdge hHalf
  have hle := zeroTerm_re_le_of_orderZeroRenormalizedTrace_tendsto τ hτ ψ hEdge u hu huWide
    hNonneg p.val p.property.1 rfl hlim
  exact (not_lt_of_ge (hle.trans hc)) hPos

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. An eventual nonpositive upper bound
along a sequence approaching each candidate edge implies exterior cancellation.
The probe need only have nonnegative real zero terms on the edge itself. -/
theorem traceFormula_exteriorZeros_of_orderZeroRenormalizedTrace_rightLimit_nonpos
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (hResidual : ∀ (p : SectionCharacterPoint(τ)), 0 < ord(p) →
      ∀ (ha : 0 < offset(p)), offset(p) < 1 / 2 →
      ∃ (ψ : BruhatCompactSupport C𝔽) (u : ℕ → ℝ) (hu : ∀ n, offset(p) < u n),
        Tendsto u atTop (𝓝 (offset(p))) ∧
        (∀ q : SectionCharacterPoint(τ), 0 < ord(q) → offset(q) = offset(p) →
          0 ≤ (zeroTerm(ψ, q)).re) ∧
        0 < (zeroTerm(ψ, p)).re ∧
        (∀ᶠ n in atTop, (orderZeroRenormalizedTrace ψ ha.le -
          orderZeroRenormalizedTrace ψ (ha.le.trans (hu n).le)).re ≤ 0))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ α ≤ offset(z)} ↦
      zeroTerm(φ, z.val)) 0 := by
  have hWide : IsEmpty {z : SectionCharacterPoint(τ) // 0 < ord(z) ∧ 1 / 2 ≤ offset(z)} :=
    (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
      (fun ψ _ ↦ traceFormula_exteriorZeros_of_half_le τ ψ le_rfl)
  apply (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr _ φ hφ
  refine ⟨fun p ↦ ?_⟩
  have hEdge := hα.trans_le p.property.2
  have hHalf : offset(p.val) < 1 / 2 :=
    lt_of_not_ge fun h ↦ @IsEmpty.false _ hWide ⟨p.val, p.property.1, h⟩
  obtain ⟨ψ, u, hu, huLim, hNonneg, hPos, hBound⟩ :=
    hResidual p.val p.property.1 hEdge hHalf
  obtain ⟨S, hSum, hLim⟩ :=
    hasSum_widthEdge_orderZeroRenormalizedTrace_rightLimit τ hτ ψ hEdge u hu huLim
  have hSle : S.re ≤ 0 := le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto S).comp hLim) tendsto_const_nhds hBound
  let z : {q : SectionCharacterPoint(τ) // 0 < ord(q) ∧ offset(q) = offset(p.val)} :=
    ⟨p.val, p.property.1, rfl⟩
  have hReal := Complex.reCLM.hasSum hSum
  have hle := hReal.summable.le_tsum z
    (fun q _ ↦ hNonneg q.val q.property.1 q.property.2)
  rw [hReal.tsum_eq] at hle
  exact (not_lt_of_ge (hle.trans hSle)) hPos

end OrderZeroDiagonalComparison

section WideSharpOrbitalTrace

open Filter Function IsDedekindDomain
open scoped NumberField.AdeleRing Topology

attribute [local instance] instFiniteCompletionUnitsLocallyCompactSec4b
  instSpectralQuotientPolynormableSec3 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSIdeleLocallyCompactSec1 instSIdeleT2Sec4

variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "μₛ" => sMultiplicativeTamagawaMeasure F S
local notation "volS" => (((sLocalNormOneQuotientMeasure F S) univ).toReal : ℂ)
local notation "volF" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "normR(" g ")" => (((ideleClassNorm F g).val : ℝ))
local notation "rootS(" g ")" => Real.sqrt (((sIdeleNorm F S g).val : ℝ))

/-- Paper: (12.4.1.25)–(12.4.1.28), p. 519, and (12.5.1.4), p. 520. The
corrected sharp orbital masses converge to the order-zero geometric trace on a
strip whose half-width is at least one half. The normalization uses both local
dilation moments and the ratio of the norm-one volumes. -/
theorem sLocalTraceSharpMass_tendsto_orderZeroProjectiveGeometricTrace_of_half_le
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (hRam : ∀ v : HeightOneSpectrum (𝓞 F), differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
    (f : BruhatCompactSupport Iₛ)
    (hLift : ∀ g : Iₛ, HasSum (fun ξ : sProjectedDiagonal F S ↦ f.val (ξ.val * g))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S g))))
    {α : ℝ} (hα : 1 / 2 ≤ α)
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let polar := (∫ g : Iₛ, f.val g * rootS(g) ∂μₛ) + ∫ g : Iₛ, f.val g / rootS(g) ∂μₛ
    Tendsto (fun R : ℝ ↦ volF / volS * ((∑' ξ : sProjectedDiagonal F S,
      sLocalTraceSharpMass f ξ R) - polar)) atTop
      (𝓝 (orderZeroProjectiveGeometricTrace φ (one_half_pos.trans_le hα).le U)) := by
  classical
  intro polar
  have hWide : 0 < α := one_half_pos.trans_le hα
  have hThree : (1 : ℝ) < 3 := by norm_num
  let hK₃ := exists_projectiveKernel_stripTestAction_spectralProjection φ hφ hWide (s := 3) le_rfl
  have hMass := (sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le
    φ hφ hPic hRam hOutside hB hS f hLift hα le_rfl hK₃ U hU hBorel).2
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ : ℝ≥0ˣ →ₜ* C𝔽 := q.comp
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  obtain ⟨a, b, ha, hb, _, _⟩ := traceFormula_of_half_le τ hτ φ hα
  let hK₀ := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2)
    hWide.le (s := 0) le_rfl φ
  have hExterior := (hasSum_exteriorZeros_localTerms_add_smoothenedProjectiveGeometricDiagonal_of_le_one
    τ hτ hWide le_rfl zero_le_one φ (hφ 1) a b ha hb hK₀.choose hK₀.choose_spec U hU hBorel).2
  have hZero := hExterior.unique (traceFormula_exteriorZeros_of_half_le τ φ hα)
  change _ + orderZeroProjectiveGeometricTrace φ hWide.le U = 0 at hZero
  obtain ⟨hn₃, _, hDiag₃⟩ := integral_smoothenedProjectiveGeometricKernel_diagonal
    φ (hφ 1) hWide.le (zero_lt_one.trans hThree).le hK₃.choose hK₃.choose_spec U hU hBorel
  have hTrace₃ := spectralStripTrace_eq_localTerms_of_half_le φ hα hThree a b ha hb ⟨_, hn₃⟩ rfl
  change (∫ x, dSequenceKernelSmoothening μ𝔽 U
    (globalStripGeometricKernel (F := F) (1 / 2) hWide.le hThree φ hK₃) (x, x) ∂μ𝔽) = _ at hDiag₃
  rw [hTrace₃, ← eq_neg_of_add_eq_zero_right hZero] at hDiag₃
  change Tendsto _ atTop (𝓝 (∫ x, dSequenceKernelSmoothening μ𝔽 U
    (globalStripGeometricKernel (F := F) (1 / 2) hWide.le hThree φ hK₃) (x, x) ∂μ𝔽)) at hMass
  exact hDiag₃ ▸ hMass

end WideSharpOrbitalTrace

private theorem hilbertTrace_factor_rightProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P C A : H →L[ℂ] H) (hP : P * P = P)
    (PC : nuclearEndomorphisms H) (hPC : PC.val = P * C)
    (T : nuclearEndomorphisms H) (hT : T.val = C * A * P) :
    hilbertTrace T = hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left A PC⟩ := by
  let left (S : H →L[ℂ] H) (N : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨S * N.val, mul_mem_nuclearEndomorphisms_left S N⟩
  let right (N : nuclearEndomorphisms H) (S : H →L[ℂ] H) : nuclearEndomorphisms H :=
    ⟨N.val * S, mul_mem_nuclearEndomorphisms_right S N⟩
  have hTP : right T P = T := Subtype.ext (by
    change T.val * P = T.val
    rw [hT, mul_assoc (C * A), hP])
  have hPT : left P T = right (right PC A) P := Subtype.ext (by
    change P * T.val = PC.val * A * P
    rw [hT, hPC]
    simp only [mul_assoc])
  have hPPC : left P (right PC A) = right PC A := Subtype.ext (by
    change P * (PC.val * A) = PC.val * A
    rw [hPC, ← mul_assoc, ← mul_assoc, hP])
  calc
    hilbertTrace T = hilbertTrace (right T P) := congrArg hilbertTrace hTP.symm
    _ = hilbertTrace (left P T) := (spectralRestriction_cyclic P T).symm
    _ = hilbertTrace (right (right PC A) P) := congrArg hilbertTrace hPT
    _ = hilbertTrace (left P (right PC A)) := (spectralRestriction_cyclic P _).symm
    _ = hilbertTrace (right PC A) := congrArg hilbertTrace hPPC
    _ = _ := (spectralRestriction_cyclic A PC).symm

/-- Paper: (12.4.1.8)–(12.4.1.10), pp. 516–517, and (12.5.1.4), p. 520.
The full spatial cutoff can be replaced by its upper cutoff on the
source-gated convolution. The discarded source term has the bare projected
convolution trace paired against the complementary source mask.
Reconstruction: The two support identities express the separation required
for the literal cutoffs. Nuclearity of the observed action is an input. -/
theorem fullMaskCutoff_trace_projectedConvolution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P C M Mupper B : H →L[ℂ] H) (hP : P * P = P) (hPCP : P * (C * P) = P * C)
    (hCP : IsNuclearOperator (C * P))
    (hSupport : M * C * B = Mupper * C * B)
    (hPlateau : Mupper * C * (1 - B) = C * (1 - B))
    (A : nuclearEndomorphisms H) (hA : A.val = M * C * B * P) :
    ∃ hPC : IsNuclearOperator (P * C),
      hilbertTrace A = hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left Mupper ⟨_, hCP⟩⟩ -
        hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (1 - B) ⟨_, hPC⟩⟩ := by
  let CP : nuclearEndomorphisms H := ⟨C * P, hCP⟩
  have hPC : IsNuclearOperator (P * C) := hPCP ▸ mul_mem_nuclearEndomorphisms_left P CP
  let PC : nuclearEndomorphisms H := ⟨P * C, hPC⟩
  let U : nuclearEndomorphisms H := ⟨Mupper * CP.val, mul_mem_nuclearEndomorphisms_left Mupper CP⟩
  have hT : (U - A).val = C * (1 - B) * P := by
    change Mupper * (C * P) - A.val = C * (1 - B) * P
    rw [hA, hSupport, ← hPlateau]
    noncomm_ring
  have hTrace := hilbertTrace_factor_rightProjection P C (1 - B) hP PC rfl (U - A) hT
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  rw [← htr, map_sub, htr, htr] at hTrace
  refine ⟨hPC, ?_⟩
  change hilbertTrace A = hilbertTrace U -
    hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (1 - B) PC⟩
  linear_combination - hTrace

/-- Paper: (12.4.1.8)–(12.4.1.10), pp. 516–517, and (12.5.1.4), p. 520.
For two separated masks around the convolution, the projected trace differs from the
outer-mask trace by a pairing of the missing inner mask with the fixed projected convolution.
Reconstruction: The hypotheses express preservation of theta by convolution and separation
of the outer commutator from the inner transition. This is the trace identity on one width. -/
theorem separatedCutoff_trace_projectedConvolution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P C M B : H →L[ℂ] H) (hP : P * P = P) (hPCP : P * (C * P) = P * C)
    (hCP : IsNuclearOperator (C * P)) (hMC : IsNuclearOperator (M * C - C * M))
    (hBC : IsNuclearOperator (B * C - C * B))
    (hseparated : (M * C - C * M) * B = M * C - C * M) :
    ∃ (hPC : IsNuclearOperator (P * C)) (hT : IsNuclearOperator (M * C * B * P)),
      hilbertTrace ⟨_, hT⟩ =
        hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left M ⟨_, hCP⟩⟩ -
        hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (M * (1 - B)) ⟨_, hPC⟩⟩ := by
  let left (A : H →L[ℂ] H) (T : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨A * T.val, mul_mem_nuclearEndomorphisms_left A T⟩
  let right (T : nuclearEndomorphisms H) (A : H →L[ℂ] H) : nuclearEndomorphisms H :=
    ⟨T.val * A, mul_mem_nuclearEndomorphisms_right A T⟩
  let CP : nuclearEndomorphisms H := ⟨C * P, hCP⟩
  let PC := left P CP
  have hPC : PC.val = P * C := hPCP
  let MC : nuclearEndomorphisms H := ⟨M * C - C * M, hMC⟩
  let BC : nuclearEndomorphisms H := ⟨B * C - C * B, hBC⟩
  let T_M := left M CP - right MC P
  let T_MB := left (M * B) CP - right (left M BC + right MC B) P
  have hM : T_M.val = C * M * P := by
    change M * (C * P) - (M * C - C * M) * P = C * M * P
    noncomm_ring
  have hMB : T_MB.val = C * (M * B) * P := by
    change (M * B) * (C * P) - (M * (B * C - C * B) + (M * C - C * M) * B) * P =
      C * (M * B) * P
    noncomm_ring
  let T := T_MB + (left M CP - T_M)
  have hT : T.val = M * C * B * P := by
    change T_MB.val + (M * (C * P) - T_M.val) = M * C * B * P
    rw [hMB, hM]
    calc
      _ = C * (M * B) * P + ((M * C - C * M) * B) * P := by
        rw [hseparated]
        noncomm_ring
      _ = _ := by noncomm_ring
  have hsub : left (M * B) PC - left M PC = -left (M * (1 - B)) PC := Subtype.ext (by
    change (M * B) * PC.val - M * PC.val = -(M * (1 - B) * PC.val)
    noncomm_ring)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have hcalc : hilbertTrace T =
      hilbertTrace (left M CP) - hilbertTrace (left (M * (1 - B)) PC) := by
    have ht : hilbertTrace T =
        hilbertTrace T_MB + (hilbertTrace (left M CP) - hilbertTrace T_M) := by
      simp only [← htr, T, map_add, map_sub]
    have hdiff : hilbertTrace (left (M * B) PC) - hilbertTrace (left M PC) =
        -hilbertTrace (left (M * (1 - B)) PC) := by
      simp only [← htr, ← map_sub, ← map_neg, hsub]
    rw [ht, hilbertTrace_factor_rightProjection P C (M * B) hP PC hPC T_MB hMB,
      hilbertTrace_factor_rightProjection P C M hP PC hPC T_M hM]
    linear_combination hdiff
  refine ⟨hPC ▸ PC.property, hT ▸ T.property, ?_⟩
  exact (congrArg hilbertTrace (Subtype.ext hT.symm)).trans
    (hcalc.trans (congrArg (fun N ↦ hilbertTrace (left M CP) - hilbertTrace N)
      (Subtype.ext (by change _ * PC.val = _ * (P * C); rw [hPC]))))

section SemilocalCutoffTransport

open IsDedekindDomain

/-- The scalar Mellin identity for rational semilocal Fourier followed by the prime-to-`P`
theta sum. The identity uses no division by zeta, so it holds at zeros as well.
This is the multiplier in the rational norm-radial presentation of the semilocal Fourier
transform, as in Connes–Consani, §4.4, (17)–(19), p. 468. -/
theorem riemannZeta_removedEuler_mul_sLocalFourier (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    let a : ℂ → ℂ := fun z ↦ ∏ p ∈ P, (1 - (p : ℂ) ^ (-z))
    (riemannZeta s * a s) *
        ((Complex.Gammaℝ s / Complex.Gammaℝ (1 - s)) * (a (1 - s) / a s)) =
      riemannZeta (1 - s) * a (1 - s) := by
  dsimp only
  have hEuler : ∏ p ∈ P, (1 - (p : ℂ) ^ (-s)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := hP p hp
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_lt_zero.mpr hs)
    intro h
    have heq : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one] at hnorm
    exact (lt_irrefl _ hnorm)
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hs₁ : 0 < (1 - s).re := by simpa using sub_pos.mpr hs'
  have hs₁0 : 1 - s ≠ 0 := by
    intro h
    simp [h] at hs₁
  rw [riemannZeta_def_of_ne_zero hs0, riemannZeta_def_of_ne_zero hs₁0,
    completedRiemannZeta_one_sub]
  field_simp [hEuler, Complex.Gammaℝ_ne_zero_of_re_pos hs,
    Complex.Gammaℝ_ne_zero_of_re_pos hs₁]

/-- For the comparison in §12.3, p. 514, and (12.4.1.8)–(12.4.1.10), pp. 516–517.
For an intertwining of the Fourier and convolution actions, only the two cutoff
commutators remain in the transport of the composed semilocal action. -/
private theorem sLocalCutoff_transport_sub_eq_mask_commutators
    {L G : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup G] [Module ℂ G]
    (J : L →ₗ[ℂ] G) (fourier testAction spatial frequency : L →ₗ[ℂ] L)
    (reflect testAction' spatial' frequency' : G →ₗ[ℂ] G)
    (hFourier : J.comp fourier = reflect.comp J)
    (hAction : J.comp testAction = testAction'.comp J) :
    J.comp (spatial.comp (testAction.comp (fourier.comp (frequency.comp fourier)))) -
        (spatial'.comp (testAction'.comp (reflect.comp (frequency'.comp reflect)))).comp J =
      (J.comp spatial - spatial'.comp J).comp
        (testAction.comp (fourier.comp (frequency.comp fourier))) +
      (spatial'.comp (testAction'.comp reflect)).comp
        ((J.comp frequency - frequency'.comp J).comp fourier) := by
  ext x
  have hF (y : L) : J (fourier y) = reflect (J y) := LinearMap.congr_fun hFourier y
  have hC (y : L) : J (testAction y) = testAction' (J y) := LinearMap.congr_fun hAction y
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
  rw [hC, hF, hF x]
  abel


/-- For the comparison in §12.3, p. 514, the two Fourier transforms in the cutoff
composition can be transported through theta insertion at the good omitted places.
The spatial and frequency maps are inputs, and their commutators are retained. -/
theorem sLocalThetaToGlobal_cutoff_defect_eq_mask_commutators
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hgood : ∀ v : HeightOneSpectrum (𝓞 F),
      v.asIdeal ∣ differentIdeal ℤ (𝓞 F) → v ∈ S)
    (localAction localSpatial localFrequency : SLocalAdelicThetaSpace F S →ₗ[ℂ]
      SLocalAdelicThetaSpace F S)
    (globalAction globalSpatial globalFrequency : GlobalAdelicThetaSpace F →ₗ[ℂ]
      GlobalAdelicThetaSpace F)
    (hAction : (sLocalThetaToGlobal F S).comp localAction =
      globalAction.comp (sLocalThetaToGlobal F S)) :
    let J := sLocalThetaToGlobal F S
    let localFourier := (existsUnique_sLocalThetaFourier (F := F) (S := S)).exists.choose
      |>.toLinearEquiv.toLinearMap
    let globalFourier := (existsUnique_globalThetaFourier (F := F)).exists.choose
      |>.toLinearEquiv.toLinearMap
    J.comp (localSpatial.comp (localAction.comp (localFourier.comp
        (localFrequency.comp localFourier)))) -
        (globalSpatial.comp (globalAction.comp (globalFourier.comp
          (globalFrequency.comp globalFourier)))).comp J =
      (J.comp localSpatial - globalSpatial.comp J).comp
        (localAction.comp (localFourier.comp (localFrequency.comp localFourier))) +
      (globalSpatial.comp (globalAction.comp globalFourier)).comp
        ((J.comp localFrequency - globalFrequency.comp J).comp localFourier) := by
  intro J localFourier globalFourier
  apply sLocalCutoff_transport_sub_eq_mask_commutators _ _ _ _ _ _ _ _ _ _ hAction
  apply LinearMap.ext
  intro x
  exact (sLocalThetaFourier_toGlobal hgood x).symm

end SemilocalCutoffTransport

section SemilocalCutoffTestAction

open Classical Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing

set_option maxSynthPendingDepth 8

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b instSIdeleT2Sec4

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Hₛ" => sProjectedDiagonal F S
local notation "νₛ" => sAdditiveTamagawaMeasure F S
local notation "μₛ" => sMultiplicativeTamagawaMeasure F S
local notation "ψₛ" => sAdeleStandardCharacter F S
local notation "fourierₛ" => tamagawaFourier νₛ ψₛ
local notation "testₛ" => SchwartzBruhat (Multiplicative Aₛ)
local notation "testAt(" f "," x ")" => (f : testₛ) (Multiplicative.ofAdd x)
local notation "modS(" x ")" => ((∏ w : InfinitePlace F, ‖(x : Aₛ).1 w‖ ^ w.mult) *
  ∏ v : S, ‖(x : Aₛ).2 v‖)
local notation "normS(" x ")" => (((sIdeleNorm F S x).val : ℝ))

private theorem boundedCutoff_additiveHaar : (νₛ).IsAddHaarMeasure := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : S) : MeasurableSpace (v.val.adicCompletion F) := borel _
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (v : S) : BorelSpace (v.val.adicCompletion F) := ⟨rfl⟩
  let (w : InfinitePlace F) : (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
    infiniteLocalAdditiveTamagawaMeasure_haar F w
  let (v : S) : (finiteLocalAdditiveTamagawaMeasure F v.val).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v.val
  let : (Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  let : (Measure.pi (fun v : S ↦ finiteLocalAdditiveTamagawaMeasure F v.val)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem boundedCutoff_integral_units (a : Aₛ → ℂ)
    (ha : ∀ t, t ∉ range (Units.val : Iₛ → Aₛ) → a t = 0) :
    (∫ t : Iₛ, (normS(t) : ℂ) * a t.val ∂μₛ) =
      (sLocalTraceMeasureFactor S : ℂ) * ∫ t, a t ∂νₛ := by
  have : BorelSpace Aₛ := sAdeleRing_borelSpace
  have : BorelSpace Iₛ := sIdeleGroup_borelSpace
  have ho : Topology.IsOpenEmbedding (Units.val : Iₛ → Aₛ) := IsOpenUnits.isOpenEmbedding_unitsVal
    (M := ((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F))
  let n (t : Aₛ) := modS(t)
  have hn (t : Iₛ) : normS(t) = n t.val := by simp [n, sIdeleNorm, Units.coe_prod]
  have hm : Continuous n := by
    unfold n
    exact (continuous_finsetProd _ fun w _ ↦
      (((continuous_apply w).comp continuous_fst).norm.pow _)).mul
      (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)
  let c := sLocalTraceMeasureFactor (F := F) S
  have hc : 0 ≤ c := by
    apply Finset.prod_nonneg
    intro v _
    have hv : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv.le)
  let d (t : Aₛ) := ENNReal.ofReal (c / n t)
  have hd : Measurable d := (measurable_const.div hm.measurable).ennreal_ofReal
  simp_rw [hn]
  rw [← ho.measurableEmbedding.integral_map (μ := μₛ) (fun t ↦ (n t : ℂ) * a t),
    sLocalTrace_measure_density]
  change (∫ t, (n t : ℂ) * a t ∂((νₛ).restrict _).withDensity d) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ha, ← integral_const_mul]
  apply integral_congr_ae
  apply (ae_restrict_iff' ho.isOpen_range.measurableSet).2
  apply ae_of_all
  rintro _ ⟨t, rfl⟩
  have hpos : 0 < n t.val := (hn t) ▸ NNReal.coe_pos.mpr (Units.zero_lt (sIdeleNorm F S t))
  simp only [d, ENNReal.toReal_ofReal (div_nonneg hc hpos.le), Complex.real_smul,
    Complex.ofReal_div]
  change (c : ℂ) / _ * (_ * _) = (c : ℂ) * _
  field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']

private theorem boundedCutoff_diagonal_frequency (f : BruhatCompactSupport Iₛ) (x : Iₛ) (u : Aₛ) :
    sLocalTraceDilationKernel f (fun z ↦ (ψₛ ((z - x.val) * u) : ℂ)) x.val =
      (sLocalTraceMeasureFactor S : ℂ) * fourierₛ (sLocalTraceEta f (1 : Hₛ)) (-(x.val * u)) := by
  have : BorelSpace Aₛ := sAdeleRing_borelSpace
  have : BorelSpace Iₛ := sIdeleGroup_borelSpace
  let : (νₛ).IsAddHaarMeasure := boundedCutoff_additiveHaar
  let : (μₛ).Regular := sMultiplicativeTamagawaMeasure_regular
  let : (μₛ).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Aₛ := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology Iₛ := (sIdeleGroup_description F S).1.secondCountableTopology
  let : T2Space Aₛ := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : LocallyCompactSpace Aₛ := inferInstanceAs (LocallyCompactSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  obtain ⟨e, he, -⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let char := e (Multiplicative.ofAdd (1 : Aₛ))
  have hchar (z : Aₛ) : char (Multiplicative.ofAdd z) = ψₛ z := by
    simpa only [one_mul] using he 1 z
  have hneg (z : Aₛ) : star (ψₛ (-z) : ℂ) = (ψₛ z : ℂ) := by
    rw [← hchar, ofAdd_neg, map_inv, Circle.coe_inv_eq_conj,
      ← Complex.star_def, star_star, hchar]
  let k (z : Aₛ) := sLocalTraceEta f (1 : Hₛ) z * (ψₛ (z * (x.val * u)) : ℂ)
  let j (t : Iₛ) := (normS(t) : ℂ) * k (t.val - 1)
  have hj (g : Iₛ) : j g⁻¹ = f.val g / (Real.sqrt (normS(g)) : ℂ) *
      (ψₛ (((g⁻¹).val * x.val - x.val) * u) : ℂ) := by
    have ht (t : Iₛ) : (1 : Aₛ) + (t.val - 1) = t.val := by abel
    simp only [j, k, sLocalTraceEta, ht, Units.val_injective.extend_apply,
      Subgroup.coe_one, inv_one, one_mul, inv_inv, map_inv, Units.val_inv_eq_inv_val,
      NNReal.coe_inv, Real.sqrt_inv, Complex.ofReal_inv, div_inv_eq_mul]
    rw [show ((g⁻¹).val - 1) * (x.val * u) = ((g⁻¹).val * x.val - x.val) * u by ring]
    have hs : (Real.sqrt (normS(g)) : ℂ) ^ 2 = (normS(g) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (NNReal.coe_nonneg _)
    rw [← hs]
    have hne : (Real.sqrt (normS(g)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (Units.zero_lt _))).ne'
    field_simp [hne]
  unfold sLocalTraceDilationKernel
  simp_rw [← hj]
  rw [integral_inv_eq_self j μₛ]
  change (∫ t : Iₛ, (normS(t) : ℂ) * k (t.val - 1) ∂μₛ) = _
  rw [boundedCutoff_integral_units (fun t ↦ k (t - 1)) (by
    intro t ht
    simp [k, sLocalTraceEta, show (1 : Aₛ) + (t - 1) = t by abel, Function.extend_apply' _ _ _ ht]),
    integral_sub_right_eq_self]
  unfold tamagawaFourier
  simp only [mul_neg, hneg, k]

/-- Paper: Step II, p. 517. Pairing the semilocal cutoff kernel with an additive
Schwartz–Bruhat test gives the Fourier gate followed by dilation and spatial
multiplication. The frequency symbol can be bounded and measurable. -/
theorem integrable_sLocalTraceCutoffKernel_test_and_eq_bounded
    (f : BruhatCompactSupport Iₛ) (ρ : Iₛ → ℂ) (b : Aₛ → ℂ)
    (hb : Measurable b) {C : ℝ} (hC : ∀ u, ‖b u‖ ≤ C)
    (x : Iₛ) (φ : testₛ) :
    let k (y : Aₛ) := sLocalTraceCutoffKernel f ρ b x y * testAt(φ, y)
    Integrable k νₛ ∧ (∫ y, k y ∂νₛ) =
      ρ x * sLocalTraceDilationKernel f (sLocalTraceFourierCutoff b φ) x.val := by
  classical
  have : BorelSpace Aₛ := sAdeleRing_borelSpace
  have : BorelSpace Iₛ := sIdeleGroup_borelSpace
  let : (νₛ).IsAddHaarMeasure := boundedCutoff_additiveHaar
  let : (μₛ).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : S) : LocallyCompactSpace (v.val.adicCompletion F) := locallyCompactSpace_adicCompletion _
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Aₛ := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology Iₛ := (sIdeleGroup_description F S).1.secondCountableTopology
  let : T2Space Aₛ := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : LocallyCompactSpace Aₛ := inferInstanceAs (LocallyCompactSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  let G := Multiplicative Aₛ
  let ν : Measure G := νₛ
  have hν : (νₛ).IsAddHaarMeasure := boundedCutoff_additiveHaar
  let : ν.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hν.toIsFiniteMeasureOnCompacts
      toIsOpenPosMeasure := hν.toIsOpenPosMeasure
      map_mul_left_eq_self := fun y ↦ hν.map_add_left_eq_self y.toAdd }
  let : T2Space G := inferInstanceAs (T2Space Aₛ)
  let : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace Aₛ)
  let : BorelSpace G := sAdeleRing_borelSpace
  obtain ⟨e, he, -⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let char := e (Multiplicative.ofAdd (1 : Aₛ))
  let p (z : Aₛ) : ℂ := ψₛ z
  have hp (z : Aₛ) : char (Multiplicative.ofAdd z) = ψₛ z := by
    simpa only [one_mul] using he 1 z
  have hpadd (v w : Aₛ) : p (v + w) = p v * p w := by
    simp only [p, ← hp, ofAdd_add, map_mul, Circle.coe_mul]
  have hpstar (v : Aₛ) : star (p (-v)) = p v := by
    rw [show p (-v) = (ψₛ (-v) : ℂ) from rfl, ← hp, ofAdd_neg, map_inv,
      Circle.coe_inv_eq_conj, ← Complex.star_def, star_star, hp]
  have hpnorm (v : Aₛ) : ‖p v‖ = 1 := Circle.norm_coe _
  have hpcont : Continuous p := by
    dsimp [p]
    simp_rw [← hp]
    exact continuous_subtype_val.comp ((map_continuous char).comp continuous_ofAdd)
  let φ0 (y : Aₛ) := testAt(φ, y)
  let φhat (u : Aₛ) := testAt(sAdeleSchwartzFourier φ, u)
  have hφ0 : Integrable φ0 νₛ := SchwartzBruhat.integrable ν φ
  have hφhat : Integrable φhat νₛ := SchwartzBruhat.integrable ν (sAdeleSchwartzFourier φ)
  have hFourier (u : Aₛ) : φhat u = ∫ y, φ0 y * star (p (y * u)) ∂νₛ := rfl
  let ω (g : Iₛ) := f.val g / (Real.sqrt (normS(g)) : ℂ)
  have hω : Integrable ω μₛ := (sLocalTraceDilationKernel_apply_zero f 0).1
  let Φ (u : Aₛ) :=
    sLocalTraceDilationKernel f (fun z ↦ p ((z - x.val) * u)) x.val
  have hΦ : Integrable Φ νₛ := by
    have h := (sLocalTraceCutoffKernel_skew f (fun _ ↦ 1) (fun _ ↦ 1)
      measurable_const ⟨1, fun _ ↦ norm_one.le⟩ (fun _ ↦ rfl) (1 : Hₛ) (-x)).1
    have hm : Integrable (fun u ↦ fourierₛ (sLocalTraceEta f (1 : Hₛ)) (-(x.val * u))) νₛ := by
      simpa only [one_mul, Units.val_neg, neg_mul] using h
    simpa only [Φ, p, boundedCutoff_diagonal_frequency] using hm.const_mul (sLocalTraceMeasureFactor S : ℂ)
  have hPhase (z y u : Aₛ) :
      p ((z - y) * u) = p ((z - x.val) * u) * p ((x.val - y) * u) := by
    rw [← hpadd]
    congr 1
    ring
  have hK (y : Aₛ) : sLocalTraceCutoffKernel f ρ b x y =
      ρ x * ∫ u, (b u * Φ u) * p ((x.val - y) * u) ∂νₛ := by
    unfold sLocalTraceCutoffKernel
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro u
    change b u * sLocalTraceDilationKernel f (fun z ↦ p ((z - y) * u)) x.val =
      (b u * Φ u) * p ((x.val - y) * u)
    rw [mul_assoc]
    congr 1
    simp only [Φ, sLocalTraceDilationKernel]
    rw [← integral_mul_const]
    apply integral_congr_ae
    apply ae_of_all
    intro g
    change ω g * p (((g⁻¹).val * x.val - y) * u) =
      (ω g * p (((g⁻¹).val * x.val - x.val) * u)) * p ((x.val - y) * u)
    rw [hPhase, mul_assoc]
  let U (u y : Aₛ) := (b u * Φ u) * φ0 y * p ((x.val - y) * u)
  have hbΦ : Integrable (fun u ↦ b u * Φ u) νₛ :=
    hΦ.bdd_mul hb.aestronglyMeasurable (ae_of_all _ hC)
  have hU : Integrable (uncurry U) ((νₛ).prod νₛ) := by
    have hp' : Continuous fun q : Aₛ × Aₛ ↦ p ((x.val - q.2) * q.1) :=
      hpcont.comp ((continuous_const.sub continuous_snd).mul continuous_fst)
    exact (hbΦ.mul_prod hφ0).mul_bdd hp'.aestronglyMeasurable
      (ae_of_all _ fun q ↦ (hpnorm _).le)
  have hApply (y : Aₛ) : sLocalTraceCutoffKernel f ρ b x y * φ0 y =
      ρ x * ∫ u, U u y ∂νₛ := by
    rw [hK, mul_assoc, ← integral_mul_const]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun u ↦ by dsimp [U]; ring
  have hApplyInt : Integrable (fun y ↦ sLocalTraceCutoffKernel f ρ b x y * φ0 y) νₛ :=
    ((hU.integral_prod_right).const_mul (ρ x)).congr (ae_of_all _ fun y ↦ (hApply y).symm)
  have hInner (u : Aₛ) : (∫ y, U u y ∂νₛ) = (b u * Φ u * p (x.val * u)) * φhat u := by
    rw [hFourier, ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    have hxy : p ((x.val - y) * u) = p (x.val * u) * star (p (y * u)) := by
      rw [sub_mul, sub_eq_add_neg, hpadd, ← hpstar (-(y * u)), neg_neg]
    dsimp [U]
    rw [hxy]
    ac_rfl
  let L (u : Aₛ) (g : Iₛ) :=
    (b u * φhat u) * ω g * p (((g⁻¹).val * x.val) * u)
  have hbφhat : Integrable (fun u ↦ b u * φhat u) νₛ :=
    hφhat.bdd_mul hb.aestronglyMeasurable (ae_of_all _ hC)
  have hL : Integrable (uncurry L) ((νₛ).prod μₛ) := by
    have hp' : Continuous fun q : Aₛ × Iₛ ↦ p (((q.2⁻¹).val * x.val) * q.1) :=
      hpcont.comp (((Units.continuous_val.comp continuous_snd.inv).mul continuous_const).mul
        continuous_fst)
    exact (hbφhat.mul_prod hω).mul_bdd hp'.aestronglyMeasurable
      (ae_of_all _ fun q ↦ (hpnorm _).le)
  have hΦ' (u : Aₛ) : Φ u * p (x.val * u) =
      ∫ g : Iₛ, ω g * p (((g⁻¹).val * x.val) * u) ∂μₛ := by
    change (∫ g : Iₛ, ω g * p (((g⁻¹).val * x.val - x.val) * u) ∂μₛ) *
      p (x.val * u) = _
    rw [← integral_mul_const]
    apply integral_congr_ae
    apply ae_of_all
    intro g
    change (ω g * p (((g⁻¹).val * x.val - x.val) * u)) * p (x.val * u) =
      ω g * p (((g⁻¹).val * x.val) * u)
    rw [mul_assoc, ← hpadd]
    congr 2
    ring
  have hMiddle (u : Aₛ) : (b u * Φ u * p (x.val * u)) * φhat u = ∫ g, L u g ∂μₛ := by
    calc
      _ = (b u * φhat u) * (Φ u * p (x.val * u)) := by ring
      _ = _ := by
        rw [hΦ', ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun g ↦ by dsimp [L]; ring
  have hLast (g : Iₛ) : (∫ u, L u g ∂νₛ) =
      ω g * sLocalTraceFourierCutoff b φ ((g⁻¹).val * x.val) := by
    unfold sLocalTraceFourierCutoff tamagawaFourier
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    change (b u * φhat u) * ω g * p (((g⁻¹).val * x.val) * u) =
      ω g * ((b u * φhat u) * star (p (u * -((g⁻¹).val * x.val))))
    rw [mul_neg, hpstar, mul_comm u ((g⁻¹).val * x.val)]
    ring
  refine ⟨hApplyInt, ?_⟩
  change (∫ y, sLocalTraceCutoffKernel f ρ b x y * φ0 y ∂νₛ) =
    ρ x * sLocalTraceDilationKernel f (sLocalTraceFourierCutoff b φ) x.val
  have hIntegrate :
      (∫ y, sLocalTraceCutoffKernel f ρ b x y * φ0 y ∂νₛ) =
        ρ x * ∫ y, ∫ u, U u y ∂νₛ ∂νₛ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hApply)
  rw [hIntegrate]
  congr 1
  calc
    (∫ y, ∫ u, U u y ∂νₛ ∂νₛ) = ∫ u, ∫ y, U u y ∂νₛ ∂νₛ :=
      (integral_integral_swap hU).symm
    _ = ∫ u, ∫ g, L u g ∂μₛ ∂νₛ := by simp only [hInner, hMiddle]
    _ = ∫ g, ∫ u, L u g ∂νₛ ∂μₛ := integral_integral_swap hL
    _ = sLocalTraceDilationKernel f (sLocalTraceFourierCutoff b φ) x.val := by
      simp only [hLast, ω, sLocalTraceDilationKernel]

end SemilocalCutoffTestAction

section SeparatedCutoffConvergence

open Filter
open scoped Topology

private theorem separatedCutoff_trace_left_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H) (T : nuclearEndomorphisms H)
    (hA : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (B x))) :
    Tendsto (fun n ↦ hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (A n) T⟩) atTop
      (𝓝 (hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left B T⟩)) := by
  let L (S : H →L[ℂ] H) : nuclearEndomorphisms H :=
    ⟨S * T.val, mul_mem_nuclearEndomorphisms_left S T⟩
  let S : schattenClass H H 1 le_rfl :=
    ⟨T.val, (mem_traceClassOperators_iff_isNuclearOperator T.val).mpr T.property⟩
  obtain ⟨hseq, hlim, hnorm⟩ := tendsto_schattenNorm_comp_left S A B hA
  have htraceNorm : Tendsto (fun n ↦ traceNorm (L (A n) - L B)) atTop (𝓝 0) := by
    apply hnorm.congr
    intro n
    exact schattenNorm_one_eq_traceNorm (L (A n) - L B)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htraceNorm
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  change ‖hilbertTrace (L (A n)) - hilbertTrace (L B)‖ ≤ _
  rw [← htr _, ← htr _, ← map_sub, htr]
  exact norm_hilbertTrace_le _

/-- Paper: (12.4.1.8)–(12.4.1.10), pp. 516–517, and (12.5.1.4), p. 520.
The single-width projected trace converges along any simultaneous exhaustion
by separated cutoffs. The strong limits only concern the two multipliers. -/
theorem separatedCutoff_trace_projectedConvolution_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P C : H →L[ℂ] H) (M B : ℕ → H →L[ℂ] H)
    (hP : P * P = P) (hPCP : P * (C * P) = P * C) (hCP : IsNuclearOperator (C * P))
    (hMC : ∀ n, IsNuclearOperator (M n * C - C * M n))
    (hBC : ∀ n, IsNuclearOperator (B n * C - C * B n))
    (hseparated : ∀ n, (M n * C - C * M n) * B n = M n * C - C * M n)
    (hM : ∀ x, Tendsto (fun n ↦ M n x) atTop (𝓝 x))
    (hB : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 x))
    (hMnorm : ∀ n, ‖M n‖ ≤ 1) :
    ∃ hT : ∀ n, IsNuclearOperator (M n * C * B n * P),
      Tendsto (fun n ↦ hilbertTrace ⟨_, hT n⟩) atTop (𝓝 (hilbertTrace ⟨_, hCP⟩)) := by
  let CP : nuclearEndomorphisms H := ⟨C * P, hCP⟩
  have hPC : IsNuclearOperator (P * C) :=
    hPCP ▸ mul_mem_nuclearEndomorphisms_left P CP
  let PC : nuclearEndomorphisms H := ⟨P * C, hPC⟩
  choose hPC' hT heq using fun n ↦
    separatedCutoff_trace_projectedConvolution P C (M n) (B n) hP hPCP hCP
      (hMC n) (hBC n) (hseparated n)
  refine ⟨hT, ?_⟩
  have hOut := separatedCutoff_trace_left_tendsto M 1 CP hM
  have hIn : ∀ x, Tendsto (fun n ↦ (M n * (1 - B n)) x) atTop (𝓝 ((0 : H →L[ℂ] H) x)) := by
    intro x
    simp only [zero_apply]
    have hg : Tendsto (fun n ↦ (1 - B n) x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x)).sub (hB x)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hg)
    change ‖M n ((1 - B n) x)‖ ≤ ‖(1 - B n) x‖
    exact ((M n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hMnorm n))
  have hErr := separatedCutoff_trace_left_tendsto (fun n ↦ M n * (1 - B n)) 0 PC hIn
  have hone : (⟨_, mul_mem_nuclearEndomorphisms_left (1 : H →L[ℂ] H) CP⟩ :
      nuclearEndomorphisms H) = CP := Subtype.ext (one_mul _)
  rw [hone] at hOut
  have hzero : (⟨_, mul_mem_nuclearEndomorphisms_left (0 : H →L[ℂ] H) PC⟩ :
      nuclearEndomorphisms H) = 0 := Subtype.ext (zero_mul _)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  rw [hzero, ← htr 0, map_zero] at hErr
  simpa only [heq, sub_zero] using hOut.sub hErr

local notation "StripSpace(" α ", " s ")" =>
  CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s

/-- Paper: (12.5.1.4), p. 520. On the actual weighted strip space, the separated
two-cutoff traces of convolution after spectral projection tend to its uncut trace.
The commutator and separation assumptions concern the cutoff operators. -/
theorem separatedCutoff_stripTestAction_trace_tendsto (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (M B : ℕ → StripSpace(α, s) →L[ℂ] StripSpace(α, s)) :
    let C : StripSpace(α, s) →L[ℂ] StripSpace(α, s) :=
      hardySobolevTestAction μ𝔽 m𝔽 (-α) α s ((neg_nonpos.mpr hα).trans hα) hs φ
    let P := spectralProjection (F := F) a hα hs
    (∀ n, IsNuclearOperator (M n * C - C * M n)) →
    (∀ n, IsNuclearOperator (B n * C - C * B n)) →
    (∀ n, (M n * C - C * M n) * B n = M n * C - C * M n) →
    (∀ x, Tendsto (fun n ↦ M n x) atTop (𝓝 x)) →
    (∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 x)) →
    (∀ n, ‖M n‖ ≤ 1) →
    ∃ (hCP : IsNuclearOperator (C * P)) (hT : ∀ n, IsNuclearOperator (M n * C * B n * P)),
      Tendsto (fun n ↦ hilbertTrace ⟨_, hT n⟩) atTop (𝓝 (hilbertTrace ⟨_, hCP⟩)) := by
  intro C P hMC hBC hseparated hM hB hMnorm
  have hP : P * P = P := by
    dsimp only [P, spectralProjection]
    exact Submodule.isIdempotentElem_starProjection _
  have hPCP : P * (C * P) = P * C :=
    spectralProjection_convolution_spectralProjection (F := F) a hα hs φ
  have hCP : IsNuclearOperator (C * P) :=
    (kernelLocalization_nuclear_iff hα hs _).mp
      (stripTestAction_spectralProjection_has_projectiveKernel a hα hs φ)
  exact ⟨hCP, separatedCutoff_trace_projectedConvolution_tendsto P C M B hP hPCP hCP
    hMC hBC hseparated hM hB hMnorm⟩

end SeparatedCutoffConvergence

section ObservedSourceTransport

/-- Keep the same spatial aperture in the transported and spectral traces in the comparison
of §12.3, p. 514, and (12.5.1.4), p. 520. Here T(1 − P) is the source-gated transport
on the theta space, V its bare source-plateau part, and G the convolution restored
away from the source wall. The omitted transport reduces to its separated error and
the spatial commutator with the outside filter D. -/
theorem observedSourceCutoff_trace_defect {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P T V G M D : H →L[ℂ] H)
    (hPD : P * D = P * D * P) (hPT : P * T * (1 - P) = 0) (hDG : D * G = G * D)
    (obs bare dp gp : nuclearEndomorphisms H)
    (hobs : obs.val = M * T * (1 - P)) (hbare : bare.val = M * V * D)
    (hdp : dp.val = D * P) (hgp : gp.val = G * P) :
    ∃ wall : nuclearEndomorphisms H,
      wall.val = M * (T - V) * D * (1 - P) ∧
      hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left D obs⟩ +
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (M * G) dp⟩ =
        hilbertTrace bare + hilbertTrace wall +
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (M * (G - V)) dp⟩ -
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left
            ((1 - M) * (T - G) * (1 - P)) dp⟩ -
          hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left ((1 - M) * D - D * (1 - M)) gp⟩ := by
  let left (A : H →L[ℂ] H) (X : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨A * X.val, mul_mem_nuclearEndomorphisms_left A X⟩
  let right (X : nuclearEndomorphisms H) (A : H →L[ℂ] H) : nuclearEndomorphisms H :=
    ⟨X.val * A, mul_mem_nuclearEndomorphisms_right A X⟩
  have hcycle (A : H →L[ℂ] H) (X : nuclearEndomorphisms H) :
      hilbertTrace (left A X) = hilbertTrace (right X A) :=
    spectralRestriction_cyclic A X
  let Q : H →L[ℂ] H := 1 - P
  let L : H →L[ℂ] H := 1 - M
  have hsplit (X : nuclearEndomorphisms H) : X = right X Q + right X P := Subtype.ext (by
    change X.val = X.val * (1 - P) + X.val * P
    noncomm_ring)
  have hPDQ : P * D * Q = 0 := by
    change P * D * (1 - P) = 0
    rw [mul_sub, mul_one, ← hPD, sub_self]
  have hQDQ : Q * D * Q = D * Q := by
    change (1 - P) * D * Q = D * Q
    rw [sub_mul, one_mul, sub_mul, hPDQ, sub_zero]
  let wall := right (right obs D) Q - right bare Q
  have hwall : wall.val = M * (T - V) * D * Q := by
    change obs.val * D * Q - bare.val * Q = _
    rw [hobs, hbare]
    change M * T * Q * D * Q - M * V * D * Q = _
    calc
      _ = M * T * (Q * D * Q) - M * V * D * Q := by noncomm_ring
      _ = _ := by rw [hQDQ]; noncomm_ring
  refine ⟨wall, hwall, ?_⟩
  change hilbertTrace (left D obs) + hilbertTrace (left (M * G) dp) =
    hilbertTrace bare + hilbertTrace wall + hilbertTrace (left (M * (G - V)) dp) -
      hilbertTrace (left (L * (T - G) * Q) dp) -
      hilbertTrace (left (L * D - D * L) gp)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have hObsP : right (right obs D) P = left (M * T * Q) dp := Subtype.ext (by
    change obs.val * D * P = (M * T * Q) * dp.val
    rw [hobs, hdp]
    change M * T * Q * D * P = M * T * Q * (D * P)
    noncomm_ring)
  have hBareP : right bare P = left (M * V) dp := Subtype.ext (by
    change bare.val * P = (M * V) * dp.val
    rw [hbare, hdp]
    noncomm_ring)
  have hBareQ : hilbertTrace (right bare Q) =
      hilbertTrace bare - hilbertTrace (left (M * V) dp) := by
    have hsum : hilbertTrace bare =
        hilbertTrace (right bare Q) + hilbertTrace (right bare P) := by
      rw [← htr _, ← htr _, ← htr _, ← map_add, ← hsplit bare]
    rw [hBareP] at hsum
    linear_combination - hsum
  have hObsSplit : hilbertTrace (left D obs) =
      hilbertTrace wall + hilbertTrace (right bare Q) +
        hilbertTrace (left (M * T * Q) dp) := by
    have hc : hilbertTrace (left D obs) = hilbertTrace (right obs D) :=
      hcycle D obs
    rw [hc, hsplit (right obs D), hObsP]
    simp only [← htr, wall, map_add, map_sub]
    ring
  let all := left (T * Q) dp
  have hright : right dp (T * Q) = 0 := Subtype.ext (by
    change dp.val * (T * Q) = 0
    rw [hdp, mul_assoc, ← mul_assoc P]
    change D * (P * T * (1 - P)) = 0
    rw [hPT, mul_zero])
  have hall : hilbertTrace all = 0 := by
    change hilbertTrace (left (T * Q) dp) = 0
    rw [hcycle (T * Q) dp, hright, ← htr 0, map_zero]
  have hOmitted : left (M * T * Q) dp =
      all - left (L * (T - G) * Q) dp - left (L * G * Q) dp := Subtype.ext (by
    change M * T * Q * dp.val =
      T * Q * dp.val - (L * (T - G) * Q) * dp.val - (L * G * Q) * dp.val
    dsimp only [L]
    noncomm_ring)
  have hMDiff : left (M * G) dp - left (M * V) dp = left (M * (G - V)) dp := Subtype.ext (by
    change (M * G) * dp.val - (M * V) * dp.val = M * (G - V) * dp.val
    noncomm_ring)
  have hComm : left (L * G * Q) dp =
      left (L * D) gp - right (left L gp) D := Subtype.ext (by
    change (L * G * Q) * dp.val = (L * D) * gp.val - (L * gp.val) * D
    rw [hdp, hgp]
    calc
      _ = L * (G * D) * P - L * G * (P * D * P) := by
        dsimp only [Q]
        noncomm_ring
      _ = _ := by rw [← hPD, ← hDG]; noncomm_ring)
  have hCommDiff : left (L * D) gp - left D (left L gp) =
      left (L * D - D * L) gp := Subtype.ext (by
    change (L * D) * gp.val - D * (L * gp.val) = (L * D - D * L) * gp.val
    noncomm_ring)
  have hCommTr : hilbertTrace (left (L * G * Q) dp) =
      hilbertTrace (left (L * D - D * L) gp) := by
    calc
      _ = hilbertTrace (left (L * D) gp) - hilbertTrace (right (left L gp) D) := by
        rw [hComm]
        simp only [← htr, map_sub]
      _ = hilbertTrace (left (L * D) gp - left D (left L gp)) := by
        rw [← hcycle D (left L gp)]
        simp only [← htr, map_sub]
      _ = _ := congrArg hilbertTrace hCommDiff
  have hm : hilbertTrace (left (M * G) dp) - hilbertTrace (left (M * V) dp) =
      hilbertTrace (left (M * (G - V)) dp) := by
    rw [← htr _, ← htr _, ← map_sub, htr, hMDiff]
  rw [hObsSplit, hBareQ, hOmitted]
  simp only [← htr, map_sub] at hm hall hCommTr ⊢
  linear_combination hm + hall - hCommTr

open scoped InnerProductSpace in
/-- Paper: (12.5.1.4), p. 520.
Reconstruction: after removing the old Euler rows, suppose the supported truncations of
the global rows belong to the remaining flag. The difference between the flag projection
and the compressed global row projection is the positive compression of global theta
to that flag. -/
theorem supportedJetDefect_eq_thetaCompression {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (support extra globalRows : Submodule ℂ H)
    [support.HasOrthogonalProjection] [extra.HasOrthogonalProjection]
    [globalRows.HasOrthogonalProjection] (hExtra : extra ≤ support)
    (hRows : ∀ x, support.starProjection (globalRows.starProjection x) ∈ extra) :
    let defect := extra.starProjection -
      support.starProjection * globalRows.starProjection * support.starProjection
    defect = extra.starProjection * globalRowsᗮ.starProjection * extra.starProjection ∧
      defect.IsPositive := by
  let E := support.starProjection
  let P := extra.starProjection
  let G := globalRows.starProjection
  have hEP : E * P = P := by
    ext x
    exact support.starProjection_eq_self_iff.mpr (hExtra (extra.starProjection_apply_mem x))
  have hPE : P * E = P := by
    change extra.starProjection.comp support.starProjection = extra.starProjection
    exact Submodule.starProjection_comp_starProjection_of_le hExtra
  have hRange : P * (E * G * E) = E * G * E := by
    ext x
    exact extra.starProjection_eq_self_iff.mpr (hRows (E x))
  have hRangeRight : (E * G * E) * P = E * G * E := by
    have hStarE : star E = E := isSelfAdjoint_starProjection support
    have hStarP : star P = P := isSelfAdjoint_starProjection extra
    have hStarG : star G = G := isSelfAdjoint_starProjection globalRows
    simpa only [star_mul, hStarE, hStarP, hStarG, mul_assoc] using congrArg star hRange
  have hComp : P * G * P = E * G * E := by
    calc
      P * G * P = (P * E) * G * (E * P) := by rw [hPE, hEP]
      _ = P * (E * G * E) * P := by simp only [mul_assoc]
      _ = E * G * E := by rw [hRange, hRangeRight]
  have hEq : P - E * G * E = P * globalRowsᗮ.starProjection * P := by
    rw [Submodule.starProjection_orthogonal', mul_sub, sub_mul, mul_one, hComp]
    rw [show P * P = P from extra.isIdempotentElem_starProjection]
  refine ⟨hEq, ?_⟩
  change (P - E * G * E).IsPositive
  rw [hEq]
  exact (ContinuousLinearMap.IsPositive.of_isStarProjection
    (isStarProjection_starProjection (U := globalRowsᗮ))).conj_starProjection extra

end ObservedSourceTransport

end RiemannMasullo.Isolated

/-! ## Contractive transport between strip widths

The narrowing map preserves the closed theta spaces. The resulting change of
spectral projection energy splits into the weight change and an orthogonal loss.
This is a global comparison for the strip projections in Theorem 12.5.1.1.
-/

namespace RiemannMasullo.Isolated

open scoped InnerProductSpace

section AbstractTransport

variable {𝕜 H₀ H₁ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  (Θ₀ : Submodule 𝕜 H₀) (Θ₁ : Submodule 𝕜 H₁)
  [Θ₀.HasOrthogonalProjection] [Θ₁.HasOrthogonalProjection]
  (J : H₁ →L[𝕜] H₀)

/-- Transport that preserves the theta spaces can discard the wider theta
component before taking the narrower complementary projection. -/
private theorem starProjection_orthogonal_transport_apply (hJ : ∀ x ∈ Θ₁, J x ∈ Θ₀) (x : H₁) :
    Θ₀ᗮ.starProjection (J x) = Θ₀ᗮ.starProjection (J (Θ₁ᗮ.starProjection x)) := by
  have hx : x - Θ₁ᗮ.starProjection x ∈ Θ₁ := by
    rw [Θ₁.starProjection_orthogonal_val, sub_sub_cancel]
    exact (Θ₁.orthogonalProjectionOnto x).property
  have hzero := Θ₀.starProjection_orthogonal_apply_eq_zero (hJ _ hx)
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  exact hzero

/-- The change of complementary projection energy splits into the norm change
under transport and the squared part removed by the narrower projection. -/
private theorem starProjection_orthogonal_transport_norm_sq_sub
    (hJ : ∀ x ∈ Θ₁, J x ∈ Θ₀) (x : H₁) :
    let P₀ := Θ₀ᗮ.starProjection
    let P₁ := Θ₁ᗮ.starProjection
    ‖P₁ x‖ ^ 2 - ‖P₀ (J x)‖ ^ 2 =
      (‖P₁ x‖ ^ 2 - ‖J (P₁ x)‖ ^ 2) + ‖J (P₁ x) - P₀ (J (P₁ x))‖ ^ 2 := by
  intro P₀ P₁
  have heq : P₀ (J x) = P₀ (J (P₁ x)) :=
    starProjection_orthogonal_transport_apply Θ₀ Θ₁ J hJ x
  have hpyth := Θ₀ᗮ.norm_sq_eq_add_norm_sq_starProjection (J (P₁ x))
  rw [Θ₀ᗮ.starProjection_orthogonal_val] at hpyth
  change ‖J (P₁ x)‖ ^ 2 = ‖P₀ (J (P₁ x))‖ ^ 2 + ‖J (P₁ x) - P₀ (J (P₁ x))‖ ^ 2 at hpyth
  rw [heq]
  linarith

/-- Under contractive transport, the orthogonal loss is a lower bound for the
whole decrease in complementary projection energy. -/
private theorem starProjection_orthogonal_transport_norm_sq_sub_ge
    (hJ : ∀ x ∈ Θ₁, J x ∈ Θ₀) (hcontract : ‖J‖ ≤ 1) (x : H₁) :
    let P₀ := Θ₀ᗮ.starProjection
    let P₁ := Θ₁ᗮ.starProjection
    ‖J (P₁ x) - P₀ (J (P₁ x))‖ ^ 2 ≤ ‖P₁ x‖ ^ 2 - ‖P₀ (J x)‖ ^ 2 := by
  intro P₀ P₁
  have hnorm : ‖J (P₁ x)‖ ≤ ‖P₁ x‖ :=
    (J.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hcontract)
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [starProjection_orthogonal_transport_norm_sq_sub Θ₀ Θ₁ J hJ x]
  linarith

/-- A test vector from the narrower theta space gives a Cauchy–Schwarz lower
bound for the compression loss, without division by its squared norm. -/
private theorem starProjection_orthogonal_transport_inner_norm_sq_le
    (hJ : ∀ x ∈ Θ₁, J x ∈ Θ₀) (hcontract : ‖J‖ ≤ 1) (x : H₁) {u : H₀} (hu : u ∈ Θ₀) :
    let P₀ := Θ₀ᗮ.starProjection
    let P₁ := Θ₁ᗮ.starProjection
    ‖⟪u, J (P₁ x)⟫_𝕜‖ ^ 2 ≤ ‖u‖ ^ 2 * (‖P₁ x‖ ^ 2 - ‖P₀ (J x)‖ ^ 2) := by
  intro P₀ P₁
  let y := J (P₁ x)
  have hz : ⟪u, P₀ y⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal hu (Θ₀ᗮ.starProjection_apply_mem y)
  have heq : ⟪u, y - P₀ y⟫_𝕜 = ⟪u, y⟫_𝕜 := by rw [inner_sub_right, hz, sub_zero]
  calc
    ‖⟪u, y⟫_𝕜‖ ^ 2 ≤ (‖u‖ * ‖y - P₀ y‖) ^ 2 := by
      rw [← heq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = ‖u‖ ^ 2 * ‖y - P₀ y‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (starProjection_orthogonal_transport_norm_sq_sub_ge Θ₀ Θ₁ J hJ hcontract x)
      (sq_nonneg _)

end AbstractTransport

section GlobalStripTransport

open Filter Function MeasureTheory NumberField Set
open scoped ENNReal

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "W(" c ", " s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-c) c s
local notation "ν(" c ", " s ")" => intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-c) c s
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "Θ(" a ", " hc ", " hs ")" => globalThetaSobolev F a (neg_le_self hc) hs

private theorem intervalDensity_symmetric_mono {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (s t : ℝ) :
    intervalSobolevDensity (-α) α s t ≤ intervalSobolevDensity (-β) β s t := by
  have hβ := hα.trans hαβ
  unfold intervalSobolevDensity
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  rcases le_total t 0 with ht | ht
  · have hneg : 2 * (-α) * t ≤ 2 * (-β) * t :=
      mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left (neg_le_neg hαβ) zero_le_two) ht
    have hpos : 2 * α * t ≤ 2 * (-β) * t :=
      mul_le_mul_of_nonpos_right (by linarith) ht
    exact max_le ((Real.exp_le_exp.mpr hneg).trans (le_max_left _ _))
      ((Real.exp_le_exp.mpr hpos).trans (le_max_left _ _))
  · have hneg : 2 * (-α) * t ≤ 2 * β * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht
    have hpos : 2 * α * t ≤ 2 * β * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαβ zero_le_two) ht
    exact max_le ((Real.exp_le_exp.mpr hneg).trans (le_max_right _ _))
      ((Real.exp_le_exp.mpr hpos).trans (le_max_right _ _))

/-- Narrowing the symmetric strip at fixed order and twist preserves the
weighted theta generators of Definition 10.1.1.1(1), p. 434, and their closure. -/
theorem exists_globalThetaSobolev_widthTransport (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hs : 0 ≤ s) :
    ∃ J : W(β, s) →L[ℂ] W(α, s), ‖J‖ ≤ 1 ∧
      (∀ x, (J x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ)) ∧
      ∀ x ∈ Θ(a, hα.trans hαβ, hs), J x ∈ Θ(a, hα, hs) := by
  have hβ := hα.trans hαβ
  have hle : ν(α, s) ≤ ν(β, s) :=
    withDensity_mono (ae_of_all _ fun g ↦ ENNReal.ofReal_le_ofReal
      (intervalDensity_symmetric_mono hα hαβ s (logIdeleClassNorm F g)))
  have hle' : ν(α, s) ≤ (1 : ℝ≥0∞) • ν(β, s) := by simpa only [one_smul] using hle
  let L : W(β, s) →L[ℝ] W(α, s) :=
    Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top hle'
  have hL (x : W(β, s)) : (L x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle' x
  let J : W(β, s) →L[ℂ] W(α, s) :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c x ↦ Lp.ext <|
        (hL (c • x)).trans (Filter.EventuallyEq.trans (ae_mono hle (Lp.coeFn_smul c x))
          (((hL x).symm.fun_comp (c • ·)).trans (Lp.coeFn_smul c (L x)).symm))
      cont := L.continuous }
  have hJ (x : W(β, s)) : (J x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ) := hL x
  refine ⟨J, ?_, hJ, ?_⟩
  · rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) J]
    change ‖L‖ ≤ 1
    simpa only [ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2) ENNReal.one_ne_top hle'
  · let Eα := (existsUnique_globalThetaSobolevEmbedding (F := F) a (-α) α s
      (neg_le_self hα) hs).exists.choose
    let Eβ := (existsUnique_globalThetaSobolevEmbedding (F := F) a (-β) β s
      (neg_le_self hβ) hs).exists.choose
    have hgen (q) : J (Eβ q) = Eα q := by
      induction q using Submodule.Quotient.induction_on with
      | _ f =>
        have hfα := (existsUnique_globalThetaSobolevEmbedding (F := F) a (-α) α s
          (neg_le_self hα) hs).exists.choose_spec.2 f
        have hfβ := (existsUnique_globalThetaSobolevEmbedding (F := F) a (-β) β s
          (neg_le_self hβ) hs).exists.choose_spec.2 f
        exact Lp.ext ((hJ _).trans ((withDensity_absolutelyContinuous _ _).ae_eq
          (hfβ.trans hfα.symm)))
    intro x hx
    change x ∈ closure (Set.range Eβ) at hx
    change J x ∈ closure (Set.range Eα)
    have himage : J '' Set.range Eβ ⊆ Set.range Eα := by
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, (hgen q).symm⟩
    exact closure_mono himage
      (image_closure_subset_closure_image J.continuous (Set.mem_image_of_mem J hx))

/-- The spectral projections of Definition 10.4.1.1(2), p. 456, satisfy a
two-term energy identity under the canonical narrowing transport. The orthogonal
loss and the pairing with a narrower theta vector give lower bounds for the
energy decrease. -/
theorem exists_spectralProjection_widthTransport_norm_sq_sub (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hs : 0 ≤ s) :
    ∃ J : W(β, s) →L[ℂ] W(α, s), ‖J‖ ≤ 1 ∧
      (∀ x, (J x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ)) ∧
      ∀ x, let Pα := spectralProjection (F := F) a hα hs
           let Pβ := spectralProjection (F := F) a (hα.trans hαβ) hs
           (‖Pβ x‖ ^ 2 - ‖Pα (J x)‖ ^ 2 =
             (‖Pβ x‖ ^ 2 - ‖J (Pβ x)‖ ^ 2) + ‖J (Pβ x) - Pα (J (Pβ x))‖ ^ 2) ∧
           ‖J (Pβ x) - Pα (J (Pβ x))‖ ^ 2 ≤ ‖Pβ x‖ ^ 2 - ‖Pα (J x)‖ ^ 2 ∧
           ∀ u ∈ Θ(a, hα, hs),
             ‖⟪u, J (Pβ x)⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * (‖Pβ x‖ ^ 2 - ‖Pα (J x)‖ ^ 2) := by
  have hβ := hα.trans hαβ
  obtain ⟨J, hJ, hrep, hmap⟩ := exists_globalThetaSobolev_widthTransport (F := F) a hα hαβ hs
  let : CompleteSpace Θ(a, hα, hs) :=
    (globalThetaSobolev_closed_complete_separable (F := F) a (neg_le_self hα) hs).2.1
  let : CompleteSpace Θ(a, hβ, hs) :=
    (globalThetaSobolev_closed_complete_separable (F := F) a (neg_le_self hβ) hs).2.1
  exact ⟨J, hJ, hrep, fun x ↦ ⟨
    starProjection_orthogonal_transport_norm_sq_sub Θ(a, hα, hs) Θ(a, hβ, hs) J hmap x,
    starProjection_orthogonal_transport_norm_sq_sub_ge Θ(a, hα, hs) Θ(a, hβ, hs) J hmap hJ x,
    fun _u hu ↦ starProjection_orthogonal_transport_inner_norm_sq_le
      Θ(a, hα, hs) Θ(a, hβ, hs) J hmap hJ x hu⟩⟩

local notation "Q(" a ", " hc ", " hs ")" => spectralSobolevQuotient F a (neg_le_self hc) hs
local notation "A(" hc ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_le_self hc) hs φ
local notation "B(" a ", " hc ", " hs ", " φ ")" =>
  spectralConvolution (F := F) a (neg_le_self hc) hs φ

private theorem continuous_widthDensity (c s : ℝ) :
    Continuous fun g : C𝔽 ↦ intervalSobolevDensity (-c) c s (logIdeleClassNorm F g) := by
  have ht : Continuous (logIdeleClassNorm F) :=
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous))).log fun g ↦
        ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt _))
  have hw : Continuous (intervalSobolevDensity (-c) c s) := by
    unfold intervalSobolevDensity
    refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl ?_)
    positivity
  exact hw.comp ht

private theorem widthMeasure_haar_ac (c s : ℝ) :
    ν(c, s) ≪ μ𝔽 ∧ μ𝔽 ≪ ν(c, s) := by
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact (continuous_widthDensity (F := F) c s).measurable.ennreal_ofReal.aemeasurable
  · exact .of_forall fun x ↦ (ENNReal.ofReal_pos.mpr
      (mul_pos (lt_max_of_lt_left (Real.exp_pos _))
        (Real.rpow_pos_of_pos (by positivity) _))).ne'

private theorem widthTransport_denseRange {α β s : ℝ}
    (I : W(β, s) →L[ℂ] W(α, s))
    (hI : ∀ x, (I x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ)) : DenseRange I := by
  let : IsLocallyFiniteMeasure ν(α, s) := sobolevKernelWeight_locallyFinite (F := F) α s
  let : IsLocallyFiniteMeasure ν(β, s) := sobolevKernelWeight_locallyFinite (F := F) β s
  have hαβ := (widthMeasure_haar_ac (F := F) α s).1.trans (widthMeasure_haar_ac (F := F) β s).2
  intro u
  apply EMetric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨g, hgc, hgδ, hg, hmem⟩ :=
    (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ.ne'
  have hgβ : MemLp g 2 ν(β, s) := hg.memLp_of_hasCompactSupport hgc
  have heq : I (hgβ.toLp g) = hmem.toLp g := Lp.ext
    ((hI _).trans ((hαβ.ae_eq hgβ.coeFn_toLp).trans hmem.coeFn_toLp.symm))
  refine ⟨hmem.toLp g, ⟨_, heq⟩, ?_⟩
  rw [Lp.edist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub hmem.coeFn_toLp)]
  exact hgδ.trans_lt hδε

private theorem lcaConvolution_ae_right (f u v : C𝔽 → ℂ) (h : u =ᵐ[μ𝔽] v) :
    lcaConvolution μ𝔽 f u = lcaConvolution μ𝔽 f v := by
  let : (μ𝔽).Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  funext g
  unfold lcaConvolution
  apply integral_congr_ae
  have hy := (Measure.measurePreserving_div_left μ𝔽 g).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hy] with y heq
  change u (g / y) = v (g / y) at heq
  rw [div_eq_mul_inv, mul_comm (g : C𝔽) (y⁻¹ : C𝔽)] at heq
  exact congrArg (fun z : ℂ ↦ f y * z) heq

private theorem widthTransport_conv {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (I : W(β, s) →L[ℂ] W(α, s))
    (hI : ∀ x, (I x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ))
    (φ : BruhatCompactSupport C𝔽) (x : W(β, s)) :
    I (A(hβ, hs, φ) x) = A(hα, hs, φ) (I x) := by
  obtain ⟨hνμ, hμν⟩ := widthMeasure_haar_ac (F := F) α s
  have hx : (x : C𝔽 → ℂ) =ᵐ[μ𝔽] (I x : C𝔽 → ℂ) := hμν.ae_eq (hI x).symm
  have hconv := lcaConvolution_ae_right (F := F) φ.val (x : C𝔽 → ℂ) (I x : C𝔽 → ℂ) hx
  have hbaseβ : -β ≤ β := neg_le_self hβ
  have hbaseα : -α ≤ α := neg_le_self hα
  have hwide := hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ hbaseβ hs φ
  have hnarrow := hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ hbaseα hs φ
  have hw := hwide x
  have hn := hnarrow (I x)
  apply Lp.ext
  filter_upwards [hI (A(hβ, hs, φ) x), hνμ.ae_eq hw, hνμ.ae_eq hn] with g h₁ h₂ h₃
  exact h₁.trans (h₂.trans ((congrFun hconv g).trans h₃.symm))

/-- The difference of width transport followed or preceded by the complementary
spectral projection takes values in the narrow theta space. -/
theorem exists_mixedWidthProjection_narrowTheta
    (twist : ℝ) {β γ s : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s) :
    let hγ := hβ.trans hβγ
    let Θβ := Θ(twist, hβ, hs)
    let Pβ : W(β, s) →L[ℂ] W(β, s) := spectralProjection (F := F) twist hβ hs
    let Pγ : W(γ, s) →L[ℂ] W(γ, s) := spectralProjection (F := F) twist hγ hs
    ∃ (I : W(γ, s) →L[ℂ] W(β, s)) (D : W(γ, s) →L[ℂ] Θβ),
      (∀ u, (I u : C𝔽 → ℂ) =ᵐ[ν(β, s)] (u : C𝔽 → ℂ)) ∧
      Θβ.subtypeL.comp D = I.comp Pγ - Pβ.comp I := by
  intro hγ Θβ Pβ Pγ
  obtain ⟨I, -, hI, hmap⟩ := exists_globalThetaSobolev_widthTransport (F := F) twist hβ hβγ hs
  let Θγ := Θ(twist, hγ, hs)
  let : CompleteSpace Θβ := (globalThetaSobolev_closed_complete_separable (F := F)
    twist (neg_le_self hβ) hs).2.1
  let : CompleteSpace Θγ := (globalThetaSobolev_closed_complete_separable (F := F)
    twist (neg_le_self hγ) hs).2.1
  let D := I.comp Pγ - Pβ.comp I
  have hΘ (u : W(γ, s)) : D u ∈ Θβ := by
    have hP : Pβ (I u) = Pβ (I (Pγ u)) :=
      starProjection_orthogonal_transport_apply Θβ Θγ I hmap u
    change I (Pγ u) - Pβ (I u) ∈ Θβ
    rw [hP]
    change I (Pγ u) - Θβᗮ.starProjection (I (Pγ u)) ∈ Θβ
    rw [Θβ.starProjection_orthogonal_val, sub_sub_cancel]
    exact (Θβ.orthogonalProjectionOnto (I (Pγ u))).property
  exact ⟨I, D.codRestrict Θβ hΘ, hI, ContinuousLinearMap.subtypeL_comp_codRestrict ..⟩

/-- A nuclear return of the mixed-width map has zero trace when its range lies
in the wide theta space. The narrowing map preserves theta spaces, so the return
vanishes on the wide theta space. -/
theorem hilbertTrace_mixedWidthReturn_eq_zero
    (twist : ℝ) {β γ s : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (I : W(γ, s) →L[ℂ] W(β, s))
    (hI : ∀ x, (I x : C𝔽 → ℂ) =ᵐ[ν(β, s)] (x : C𝔽 → ℂ))
    (L : W(β, s) →L[ℂ] W(γ, s)) (D : nuclearEndomorphisms W(γ, s))
    (hD : D.val = L.comp (I.comp (spectralProjection (F := F) twist (hβ.trans hβγ) hs) -
      (spectralProjection (F := F) twist hβ hs).comp I))
    (hRange : ∀ x, D.val x ∈ Θ(twist, hβ.trans hβγ, hs)) : hilbertTrace D = 0 := by
  let Θβ := Θ(twist, hβ, hs)
  let Θγ := Θ(twist, hβ.trans hβγ, hs)
  let : CompleteSpace Θβ := (globalThetaSobolev_closed_complete_separable (F := F)
    twist (neg_le_self hβ) hs).2.1
  let : CompleteSpace Θγ := (globalThetaSobolev_closed_complete_separable (F := F)
    twist (neg_le_self (hβ.trans hβγ)) hs).2.1
  obtain ⟨J, _, hJ, hJΘ⟩ := exists_globalThetaSobolev_widthTransport (F := F) twist hβ hβγ hs
  have hIΘ (x : W(γ, s)) (hx : x ∈ Θγ) : I x ∈ Θβ := by
    have hEq : I x = J x := Lp.ext ((hI x).trans (hJ x).symm)
    rw [hEq]
    exact hJΘ x hx
  let P := Θγ.starProjection
  have hPD : P * D.val = D.val := by
    apply ContinuousLinearMap.ext
    intro x
    exact Θγ.starProjection_eq_self_iff.mpr (hRange x)
  have hDP : D.val * P = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : P x ∈ Θγ := Θγ.starProjection_apply_mem x
    change D.val (P x) = 0
    rw [hD]
    change L (I (Θγᗮ.starProjection (P x)) - Θβᗮ.starProjection (I (P x))) = 0
    rw [Θγ.starProjection_orthogonal_apply_eq_zero hx,
      Θβ.starProjection_orthogonal_apply_eq_zero (hIΘ _ hx), map_zero, sub_self, map_zero]
  have hLeft : (⟨P * D.val, mul_mem_nuclearEndomorphisms_left P D⟩ :
      nuclearEndomorphisms W(γ, s)) = D := Subtype.ext hPD
  have hRight : (⟨D.val * P, mul_mem_nuclearEndomorphisms_right P D⟩ :
      nuclearEndomorphisms W(γ, s)) = 0 := Subtype.ext hDP
  have hTrace := spectralRestriction_cyclic P D
  rw [hLeft, hRight] at hTrace
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := W(γ, s))
  exact hTrace.trans ((htr 0).symm.trans tr.map_zero)

private theorem mixedWidth_nuclear_postcomp {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {A : X →L[ℂ] Y} (hA : IsNuclearOperator A) (B : Y →L[ℂ] Z) :
    IsNuclearOperator (B.comp A) := by
  obtain ⟨c, φ, y, hc, hφ, hy, hsum⟩ := (isNuclearOperator_iff_isBanachNuclear A).mp hA
  refine (isNuclearOperator_iff_isBanachNuclear _).mpr
    ⟨c, φ, B ∘ y, hc, hφ, (B.continuous.tendsto' 0 0 (map_zero B)).comp hy, fun x ↦ ?_⟩
  change HasSum (fun n ↦ (c n * φ n x) • B (y n)) (B (A x))
  simpa only [map_smul] using B.hasSum (hsum x)

open scoped Topology in
private theorem mixedWidth_nuclear_precomp {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {A : Y →L[ℂ] Z} (hA : IsNuclearOperator A) (B : X →L[ℂ] Y) :
    IsNuclearOperator (A.comp B) := by
  obtain ⟨c, φ, y, hc, hφ, hy, hsum⟩ := (isNuclearOperator_iff_isBanachNuclear A).mp hA
  let pre := (ContinuousLinearMap.compL ℂ X Y ℂ).flip B
  have hp : Tendsto (fun n ↦ (φ n).comp B) atTop (𝓝 0) := by
    change Tendsto (⇑pre ∘ φ) atTop (𝓝 0)
    simpa only [map_zero] using (pre.continuous.tendsto 0).comp hφ
  exact (isNuclearOperator_iff_isBanachNuclear _).mpr
    ⟨c, fun n ↦ (φ n).comp B, y, hc, hp, hy, fun x ↦ hsum (B x)⟩

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul in
private theorem mixedWidth_nuclear_sub {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A B : X →L[ℂ] Y} (hA : IsNuclearOperator A) (hB : IsNuclearOperator B) :
    IsNuclearOperator (A - B) := by
  let S := (completedProjectiveTensorToOperators (E := X) (F := Y)).toLinearMap.range
  have hmem (T : X →L[ℂ] Y) : IsNuclearOperator T ↔ T ∈ S :=
    (isNuclearOperator_iff_isBanachNuclear T).trans (isBanachNuclear_iff_mem_range T)
  exact (hmem (A - B)).mpr (S.sub_mem ((hmem A).mp hA) ((hmem B).mp hB))

/-- Compact test convolution of the mixed-width projection is nuclear
from the wide strip to the narrow strip. -/
theorem isNuclearOperator_comp_mixedWidthProjection (twist : ℝ) {β γ s : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (I : W(γ, s) →L[ℂ] W(β, s))
    (hI : ∀ u, (I u : C𝔽 → ℂ) =ᵐ[ν(β, s)] (u : C𝔽 → ℂ))
    (φ : BruhatCompactSupport C𝔽) :
    let Pβ : W(β, s) →L[ℂ] W(β, s) := spectralProjection (F := F) twist hβ hs
    let Pγ : W(γ, s) →L[ℂ] W(γ, s) := spectralProjection (F := F) twist hγ hs
    IsNuclearOperator (A(hβ, hs, φ).comp (I.comp Pγ - Pβ.comp I)) := by
  intro Pβ Pγ
  have hEq : A(hβ, hs, φ).comp (I.comp Pγ - Pβ.comp I) =
      I.comp (A(hγ, hs, φ).comp Pγ) - (A(hβ, hs, φ).comp Pβ).comp I := by
    apply ContinuousLinearMap.ext
    intro x
    change A(hβ, hs, φ) (I (Pγ x) - Pβ (I x)) =
      I (A(hγ, hs, φ) (Pγ x)) - A(hβ, hs, φ) (Pβ (I x))
    rw [map_sub, widthTransport_conv hβ hγ hs I hI φ]
  have hn (a : ℝ) (ha : 0 ≤ a) :
      IsNuclearOperator (A(ha, hs, φ).comp (spectralProjection (F := F) twist ha hs)) :=
    (kernelLocalization_nuclear_iff ha hs _).mp
      (stripTestAction_spectralProjection_has_projectiveKernel twist ha hs φ)
  rw [hEq]
  exact mixedWidth_nuclear_sub
    (mixedWidth_nuclear_postcomp (hn γ hγ) I)
    (mixedWidth_nuclear_precomp (hn β hβ) I)

private theorem exists_factor_of_core_norm_bound {V Y Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (D : Submodule ℂ V) (C : V →L[ℂ] Y) (R₀ : D →ₗ[ℂ] Z)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ d : D, ‖R₀ d‖ ≤ M * ‖C d‖) :
    ∃ A : Y →L[ℂ] Z, ‖A‖ ≤ M ∧ ∀ d : D, A (C d) = R₀ d := by
  let c : D →ₗ[ℂ] Y := C.toLinearMap.comp D.subtype
  let K := (LinearMap.range c).topologicalClosure
  let e : D →ₗ[ℂ] K := c.codRestrict K (fun d ↦ subset_closure (LinearMap.mem_range_self c d))
  let : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hd : DenseRange e := by
    intro x
    rw [closure_subtype]
    rw [← Set.range_comp]
    change (x : Y) ∈ closure (range c)
    exact x.property
  have hb (d : D) : ‖R₀ d‖ ≤ M * ‖e d‖ := hbound d
  let R := R₀.extendOfNorm e
  let A := R.comp K.orthogonalProjectionOnto
  refine ⟨A, ?_, fun d ↦ ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) K.orthogonalProjectionOnto_norm_le).trans
        (LinearMap.opNorm_extendOfNorm_le hd hM hb))
  · change R (K.orthogonalProjectionOnto (C d)) = R₀ d
    rw [show C d = ((e d : K) : Y) from rfl, K.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq hd ⟨M, hb⟩ d

private theorem exists_traceNorm_comp_nuclear_bound {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (B : X →L[ℂ] Y) (hB : IsNuclearOperator B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : Y →L[ℂ] X,
      ∃ hR : IsNuclearOperator (R.comp B),
        traceNorm ⟨R.comp B, hR⟩ ≤ ‖R‖ * K := by
  obtain ⟨c, φ, y, hc, hφ, hy, hsum⟩ := (isNuclearOperator_iff_isBanachNuclear B).mp hB
  obtain ⟨C, hC, hφC⟩ := (Metric.isBounded_range_of_tendsto φ hφ).exists_pos_norm_le
  obtain ⟨D, hD, hyD⟩ := (Metric.isBounded_range_of_tendsto y hy).exists_pos_norm_le
  let cost (n : ℕ) := ‖c n‖ * (‖φ n‖ * ‖y n‖)
  have hnonneg (n : ℕ) : 0 ≤ cost n := by dsimp [cost]; positivity
  have hcost : Summable cost :=
    (hc.mul_right (C * D)).of_nonneg_of_le hnonneg fun n ↦
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hφC _ (mem_range_self n)) (hyD _ (mem_range_self n))
          (norm_nonneg _) hC.le) (norm_nonneg _)
  refine ⟨∑' n, cost n, tsum_nonneg hnonneg, fun R ↦ ?_⟩
  let U (n : ℕ) : X →L[ℂ] X := (c n • φ n).smulRight (R (y n))
  let V (n : ℕ) : nuclearEndomorphisms X :=
    ⟨U n, smulRight_mem_nuclearEndomorphisms _ _⟩
  have hterm (n : ℕ) : traceNorm (V n) ≤ ‖R‖ * cost n := by
    change traceNorm ⟨(c n • φ n).smulRight (R (y n)), _⟩ ≤ _
    rw [traceNorm_smulRight, norm_smul]
    exact (mul_le_mul_of_nonneg_left (R.le_opNorm (y n))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (le_of_eq (by dsimp [cost]; ring))
  have hNorm (n : ℕ) : ‖U n‖ = traceNorm (V n) := by
    change ‖(c n • φ n).smulRight (R (y n))‖ =
      traceNorm ⟨(c n • φ n).smulRight (R (y n)), _⟩
    rw [ContinuousLinearMap.norm_smulRight_apply, traceNorm_smulRight]
  have hscaled : Summable (fun n ↦ ‖R‖ * cost n) := hcost.mul_left _
  have hU : Summable U := hscaled.of_norm_bounded fun n ↦ (hNorm n).trans_le (hterm n)
  have heq : (∑' n, U n) = R.comp B := by
    apply ContinuousLinearMap.ext
    intro x
    have h := (ContinuousLinearMap.apply ℂ X x).hasSum hU.hasSum
    have hn := R.hasSum (hsum x)
    exact h.unique (by
      simpa only [U, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, map_smul] using hn)
  obtain ⟨hR, hle⟩ := traceNorm_le_of_hasSum V (R.comp B) (heq ▸ hU.hasSum) _ hscaled hterm
  exact ⟨hR, by simpa only [tsum_mul_left] using hle⟩

/-- A bound on the observed action on a dense narrow theta core, measured
after one compact convolution, gives a nuclear action of the mixed-width
projection. Agreement on the core determines the completed action, and the
trace-norm bound has a constant fixed by the smoothed projection. -/
theorem exists_nuclear_mixedWidthCoreAction
    (twist : ℝ) {β γ s : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) :
    let hγ := hβ.trans hβγ
    let Pβ : W(β, s) →L[ℂ] W(β, s) := spectralProjection (F := F) twist hβ hs
    let Pγ : W(γ, s) →L[ℂ] W(γ, s) := spectralProjection (F := F) twist hγ hs
    let C : W(β, s) →L[ℂ] W(β, s) := A(hβ, hs, φ)
    ∃ (I : W(γ, s) →L[ℂ] W(β, s)) (K : ℝ),
      (∀ v, (I v : C𝔽 → ℂ) =ᵐ[ν(β, s)] (v : C𝔽 → ℂ)) ∧ 0 ≤ K ∧
      ∀ (D : Submodule ℂ Θ(twist, hβ, hs)) (_hcore : Dense (D : Set Θ(twist, hβ, hs)))
          (R₀ : D →ₗ[ℂ] W(γ, s)) {M : ℝ}, 0 ≤ M →
        (∀ d : D, ‖R₀ d‖ ≤ M * ‖C (d.val : W(β, s))‖) →
        ∃ (R : W(β, s) →L[ℂ] W(γ, s)) (T : nuclearEndomorphisms W(γ, s)),
          ‖R‖ ≤ M ∧ traceNorm T ≤ M * K ∧
          (∀ d : D, R (C (d.val : W(β, s))) = R₀ d) ∧
          T.val = R.comp (C.comp (I.comp Pγ - Pβ.comp I)) ∧
          ∀ R' : W(β, s) →L[ℂ] W(γ, s),
            (∀ d : D, R' (C (d.val : W(β, s))) = R₀ d) →
            R'.comp (C.comp (I.comp Pγ - Pβ.comp I)) = T.val := by
  intro hγ Pβ Pγ C
  obtain ⟨I, J, hI, hJ⟩ := exists_mixedWidthProjection_narrowTheta (F := F) twist hβ hβγ hs
  have hN : IsNuclearOperator (C.comp (I.comp Pγ - Pβ.comp I)) :=
    isNuclearOperator_comp_mixedWidthProjection twist hβ hγ hs I hI φ
  obtain ⟨K, hK, htrace⟩ := exists_traceNorm_comp_nuclear_bound _ hN
  refine ⟨I, K, hI, hK, ?_⟩
  intro D hcore R₀ M hM hbound
  let c : Θ(twist, hβ, hs) →L[ℂ] W(β, s) := C.comp Θ(twist, hβ, hs).subtypeL
  obtain ⟨R, hR, hR₀⟩ := exists_factor_of_core_norm_bound D c R₀ hM hbound
  obtain ⟨hNR, htraceR⟩ := htrace R
  refine ⟨R, ⟨_, hNR⟩, hR, htraceR.trans (mul_le_mul_of_nonneg_right hR hK), hR₀, rfl, ?_⟩
  intro R' hR'
  have hEq (v : Θ(twist, hβ, hs)) : R' (c v) = R (c v) :=
    hcore.induction (fun d hd ↦ (hR' ⟨d, hd⟩).trans (hR₀ ⟨d, hd⟩).symm)
      (isClosed_eq (R'.continuous.comp c.continuous) (R.continuous.comp c.continuous)) v
  apply ContinuousLinearMap.ext
  intro v
  have hv : (J v : W(β, s)) = (I.comp Pγ - Pβ.comp I) v := DFunLike.congr_fun hJ v
  change R' (C ((I.comp Pγ - Pβ.comp I) v)) = R (C ((I.comp Pγ - Pβ.comp I) v))
  rw [← hv]
  exact hEq (J v)

/-- The weighted strip of half-width `β` maps contractively to the order-zero
line of exponent `β` by keeping the same representatives. -/
theorem exists_stripSobolev_rightLineTransport {β s : ℝ} (hs : 0 ≤ s) :
    let νβ := (μ𝔽).withDensity fun g ↦
      ENNReal.ofReal (lineSobolevDensity β 0 (logIdeleClassNorm F g))
    ∃ J : W(β, s) →L[ℂ] LineSobolev μ𝔽 (logIdeleClassNorm F) β 0,
      ‖J‖ ≤ 1 ∧ ∀ u, (J u : C𝔽 → ℂ) =ᵐ[νβ] (u : C𝔽 → ℂ) := by
  intro νβ
  have hle : νβ ≤ ν(β, s) := by
    apply withDensity_mono
    filter_upwards with g
    apply ENNReal.ofReal_le_ofReal
    rw [lineSobolevDensity_order_zero, intervalSobolevDensity]
    apply (le_max_right _ _).trans
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  have hle' : νβ ≤ (1 : ℝ≥0∞) • ν(β, s) := by simpa only [one_smul] using hle
  let L : W(β, s) →L[ℝ] LineSobolev μ𝔽 (logIdeleClassNorm F) β 0 :=
    Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top hle'
  have hL (u : W(β, s)) : (L u : C𝔽 → ℂ) =ᵐ[νβ] (u : C𝔽 → ℂ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle' u
  let J : W(β, s) →L[ℂ] LineSobolev μ𝔽 (logIdeleClassNorm F) β 0 :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c u ↦ Lp.ext <|
        (hL (c • u)).trans (Filter.EventuallyEq.trans (ae_mono hle (Lp.coeFn_smul c u))
          (((hL u).symm.fun_comp (c • ·)).trans (Lp.coeFn_smul c (L u)).symm))
      cont := L.continuous }
  refine ⟨J, ?_, hL⟩
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) J]
  change ‖L‖ ≤ 1
  simpa only [ENNReal.toReal_one, Real.one_rpow] using
    Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2) ENNReal.one_ne_top hle'

/-- Narrowing the strip at fixed order and twist induces a densely ranged contraction on
the spectral quotients. It intertwines the descended convolution by every compact Bruhat test. -/
theorem exists_spectralSobolevQuotient_widthTransport (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hs : 0 ≤ s) :
    ∃ (I : W(β, s) →L[ℂ] W(α, s))
      (J : Q(a, hα.trans hαβ, hs) →L[ℂ] Q(a, hα, hs)),
      ‖I‖ ≤ 1 ∧ (∀ x, (I x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ)) ∧
      (∀ x, J (Θ(a, hα.trans hαβ, hs).mkQ x) = Θ(a, hα, hs).mkQ (I x)) ∧
      ‖J‖ ≤ 1 ∧ DenseRange J ∧
      ∀ φ : BruhatCompactSupport C𝔽,
        J.comp B(a, hα.trans hαβ, hs, φ) = B(a, hα, hs, φ).comp J := by
  let hβ := hα.trans hαβ
  obtain ⟨I, hI, hrep, hmap⟩ := exists_globalThetaSobolev_widthTransport (F := F) a hα hαβ hs
  have hker : Θ(a, hβ, hs) ≤ (Θ(a, hα, hs).mkQL.comp I).ker :=
    fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hmap x hx)
  let J := Θ(a, hβ, hs).liftQL (Θ(a, hα, hs).mkQL.comp I) hker
  have hJ (x : W(β, s)) : J (Θ(a, hβ, hs).mkQ x) = Θ(a, hα, hs).mkQ (I x) := by
    rw [Submodule.liftQL_apply]
    rfl
  refine ⟨I, J, hI, hrep, hJ, ?_, ?_, ?_⟩
  · let : CompleteSpace Θ(a, hβ, hs) :=
      (globalThetaSobolev_closed_complete_separable (F := F) a (neg_le_self hβ) hs).2.1
    let e := Θ(a, hβ, hs).quotientEquivOrthogonal
    apply J.opNorm_le_bound zero_le_one
    intro y
    let x : W(β, s) := e y
    have hy : Θ(a, hβ, hs).mkQ x = y := e.symm_apply_apply y
    calc
      ‖J y‖ = ‖Θ(a, hα, hs).mkQ (I x)‖ := by rw [← hy, hJ]
      _ ≤ ‖I x‖ := Submodule.Quotient.norm_mk_le _ _
      _ ≤ ‖x‖ := (I.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hI)
      _ = 1 * ‖y‖ := by rw [one_mul]; exact e.norm_map y
  · have hd := (Θ(a, hα, hs).mkQ_surjective).denseRange.comp
      (widthTransport_denseRange I hrep) Θ(a, hα, hs).mkQL.continuous
    refine hd.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨Θ(a, hβ, hs).mkQ x, hJ x⟩
  · intro φ
    ext y
    obtain ⟨x, rfl⟩ := Θ(a, hβ, hs).mkQ_surjective y
    change J (B(a, hβ, hs, φ) (Θ(a, hβ, hs).mkQ x)) =
      B(a, hα, hs, φ) (J (Θ(a, hβ, hs).mkQ x))
    rw [spectralConvolution_mkQ, hJ, hJ, spectralConvolution_mkQ, widthTransport_conv hα hβ hs I hrep]

/-- The quotient maps defined by keeping the same weighted representative
compose across an intermediate strip. -/
theorem spectralSobolevQuotient_widthTransport_comp (a : ℝ) {α β γ s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (Iαβ : W(β, s) →L[ℂ] W(α, s))
    (Iβγ : W(γ, s) →L[ℂ] W(β, s))
    (Iαγ : W(γ, s) →L[ℂ] W(α, s))
    (Jαβ : Q(a, hβ, hs) →L[ℂ] Q(a, hα, hs))
    (Jβγ : Q(a, hγ, hs) →L[ℂ] Q(a, hβ, hs))
    (Jαγ : Q(a, hγ, hs) →L[ℂ] Q(a, hα, hs))
    (hIαβ : ∀ x, (Iαβ x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ))
    (hIβγ : ∀ x, (Iβγ x : C𝔽 → ℂ) =ᵐ[ν(β, s)] (x : C𝔽 → ℂ))
    (hIαγ : ∀ x, (Iαγ x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ))
    (hJαβ : ∀ x, Jαβ (Θ(a, hβ, hs).mkQ x) = Θ(a, hα, hs).mkQ (Iαβ x))
    (hJβγ : ∀ x, Jβγ (Θ(a, hγ, hs).mkQ x) = Θ(a, hβ, hs).mkQ (Iβγ x))
    (hJαγ : ∀ x, Jαγ (Θ(a, hγ, hs).mkQ x) = Θ(a, hα, hs).mkQ (Iαγ x)) :
    Jαγ = Jαβ.comp Jβγ := by
  have hν : ν(α, s) ≪ ν(β, s) :=
    (widthMeasure_haar_ac (F := F) α s).1.trans (widthMeasure_haar_ac (F := F) β s).2
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨x, rfl⟩ := Θ(a, hγ, hs).mkQ_surjective u
  have hcomp : Iαγ x = Iαβ (Iβγ x) :=
    Lp.ext ((hIαγ x).trans ((hIαβ (Iβγ x)).trans (hν.ae_eq (hIβγ x))).symm)
  rw [ContinuousLinearMap.comp_apply, hJαγ x, hJβγ x, hJαβ (Iβγ x), hcomp]

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The narrowing map isolates the
strip trace difference in its kernel.
Reconstruction: The quotient transport identifies the two trace class actions
on the part visible in both strips. The signed trace on the remaining kernel
is the scalar still to be controlled in the width comparison. -/
theorem exists_spectralSobolevQuotient_widthTraceDifference (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hs : 0 ≤ s) :
    ∃ J : Q(a, hα.trans hαβ, hs) →L[ℂ] Q(a, hα, hs),
      ‖J‖ ≤ 1 ∧ DenseRange J ∧
      ∀ (φ : BruhatCompactSupport C𝔽)
        (T : nuclearEndomorphisms (Q(a, hα.trans hαβ, hs)))
        (S : nuclearEndomorphisms (Q(a, hα, hs))),
        T.val = B(a, hα.trans hαβ, hs, φ) → S.val = B(a, hα, hs, φ) →
          hilbertTrace T - hilbertTrace S =
            hilbertTrace ⟨J.ker.starProjection * T.val,
              mul_mem_nuclearEndomorphisms_left J.ker.starProjection T⟩ := by
  have transport := exists_spectralSobolevQuotient_widthTransport (F := F) a hα hαβ hs
  let J := transport.choose_spec.choose
  have h := transport.choose_spec.choose_spec.2.2.2
  refine ⟨J, h.1, h.2.1, fun φ T S hT hS ↦ ?_⟩
  have hIntertwine : J.comp T.val = S.val.comp J := by
    rw [hT, hS]
    exact h.2.2 φ
  exact hilbertTrace_sub_eq_kernelProjection_of_denseRange J h.1 h.2.1 T S hIntertwine

local notation "T(" hc ", " hs ", " g ")" =>
  hardySobolevTranslation μ𝔽 m𝔽 _ _ _ (neg_le_self hc) hs g

/-- The full idèle class action on the spectral Sobolev quotient from §10.2. -/
def spectralWidthQuotientTranslation (a : ℝ) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    C𝔽 →* (Q(a, hc, hs) →L[ℂ] Q(a, hc, hs)) :=
  (spectralSobolevIsotypeQuotient_isometry (F := F) a (neg_le_self hc) hs
    (1 : PontryaginDual (ideleClassNorm F).ker)).choose

local notation "ρ(" a ", " hc ", " hs ")" => spectralWidthQuotientTranslation (F := F) a hc hs

private theorem widthTransport_translation {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (I : W(β, s) →L[ℂ] W(α, s))
    (hI : ∀ x, (I x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ))
    (g : C𝔽) (x : W(β, s)) :
    I (T(hβ, hs, g) x) = T(hα, hs, g) (I x) := by
  obtain ⟨hνμ, hμν⟩ := widthMeasure_haar_ac (F := F) α s
  have hx : (x : C𝔽 → ℂ) =ᵐ[μ𝔽] (I x : C𝔽 → ℂ) := hμν.ae_eq (hI x).symm
  have hcomp := (measurePreserving_mul_left μ𝔽 g⁻¹).quasiMeasurePreserving.ae_eq_comp hx
  have hwide := hardySobolevTranslation_apply μ𝔽 m𝔽 _ _ _ (neg_le_self hβ) hs g
  have hnarrow := hardySobolevTranslation_apply μ𝔽 m𝔽 _ _ _ (neg_le_self hα) hs g
  have hw := hwide x
  have hn := hnarrow (I x)
  apply Lp.ext
  filter_upwards [hI (T(hβ, hs, g) x), hνμ.ae_eq hw, hνμ.ae_eq hcomp, hνμ.ae_eq hn]
    with y h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

private theorem spectralWidthTranslation_mkQ (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (g : C𝔽) (x : W(α, s)) :
    ρ(a, hα, hs) g (Θ(a, hα, hs).mkQ x) = Θ(a, hα, hs).mkQ (T(hα, hs, g) x) :=
  (spectralSobolevIsotypeQuotient_isometry (F := F) a (neg_le_self hα) hs
    (1 : PontryaginDual (ideleClassNorm F).ker)).choose_spec.1 g x

/-- On each quotient vector, spectral convolution integrates the idèle-class
translations against the test and the class Tamagawa measure. -/
theorem spectralConvolution_apply_eq_integral_translation (a : ℝ) {β s : ℝ}
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽) (y : Q(a, hβ, hs)) :
    spectralConvolution (F := F) a (neg_le_self hβ) hs φ y =
      ∫ g, φ.val g • ρ(a, hβ, hs) g y ∂μ𝔽 := by
  obtain ⟨x, rfl⟩ := Θ(a, hβ, hs).mkQ_surjective y
  let τ := hardySobolevTranslation μ𝔽 m𝔽 (-β) β s (neg_le_self hβ) hs
  have hτ : Continuous (fun p : C𝔽 × W(β, s) ↦ τ p.1 p.2) :=
    (exists_hardySobolevTranslation μ𝔽 m𝔽 (-β) β s (neg_le_self hβ) hs).choose_spec.2
  have hφ : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)
  have hi : Integrable (fun g ↦ φ.val g • τ g x) μ𝔽 :=
    (hφ.smul (hτ.comp (Continuous.prodMk_left x))).integrable_of_hasCompactSupport
      (φ.property.2.smul_right)
  have horbit : hardySobolevTestAction μ𝔽 m𝔽 (-β) β s (neg_le_self hβ) hs φ x =
      ∫ g, φ.val g • τ g x ∂μ𝔽 :=
    (bruhatRegularizedAction_apply μ𝔽 τ hτ φ x).unique (Integrable.hasPettisIntegral hi)
  rw [spectralConvolution_mkQ, horbit]
  change Θ(a, hβ, hs).mkQL (∫ g, φ.val g • τ g x ∂μ𝔽) = _
  rw [← Θ(a, hβ, hs).mkQL.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  change Θ(a, hβ, hs).mkQL (φ.val g • τ g x) =
    φ.val g • ρ(a, hβ, hs) g (Θ(a, hβ, hs).mkQ x)
  calc
    _ = φ.val g • Θ(a, hβ, hs).mkQ (τ g x) := (Θ(a, hβ, hs).mkQL.map_smul _ _)
    _ = _ := congrArg (φ.val g • ·) (spectralWidthTranslation_mkQ a hβ hs g x).symm

/-- The same-representative narrowing map intertwines the quotient translations by idèle classes. -/
theorem spectralSobolevQuotient_widthTransport_translation (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (I : W(β, s) →L[ℂ] W(α, s)) (J : Q(a, hβ, hs) →L[ℂ] Q(a, hα, hs))
    (hI : ∀ x, (I x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ))
    (hJ : ∀ x, J (Θ(a, hβ, hs).mkQ x) = Θ(a, hα, hs).mkQ (I x))
    (g : C𝔽) :
    J.comp (ρ(a, hβ, hs) g) = (ρ(a, hα, hs) g).comp J := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Θ(a, hβ, hs).mkQ_surjective y
  change J (ρ(a, hβ, hs) g (Θ(a, hβ, hs).mkQ x)) =
    ρ(a, hα, hs) g (J (Θ(a, hβ, hs).mkQ x))
  have hwide := spectralWidthTranslation_mkQ (F := F) a hβ hs g x
  have hnarrow := spectralWidthTranslation_mkQ (F := F) a hα hs g (I x)
  have htrans := widthTransport_translation hα hβ hs I hI g x
  calc
    _ = J (Θ(a, hβ, hs).mkQ (T(hβ, hs, g) x)) := congrArg J hwide
    _ = Θ(a, hα, hs).mkQ (I (T(hβ, hs, g) x)) := hJ _
    _ = Θ(a, hα, hs).mkQ (T(hα, hs, g) (I x)) := congrArg (Θ(a, hα, hs).mkQ) htrans
    _ = ρ(a, hα, hs) g (Θ(a, hα, hs).mkQ (I x)) := hnarrow.symm
    _ = _ := congrArg (ρ(a, hα, hs) g) (hJ x).symm

/-- Translating the compact Bruhat test postcomposes its spectral convolution with the
quotient translation. -/
theorem spectralSobolevQuotient_convolution_translate (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (g : C𝔽)
    (φ ψ : BruhatCompactSupport C𝔽) (hψ : ∀ x, ψ.val x = φ.val (g⁻¹ * x)) :
    B(a, hα, hs, ψ) = (ρ(a, hα, hs) g).comp B(a, hα, hs, φ) := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Θ(a, hα, hs).mkQ_surjective y
  change B(a, hα, hs, ψ) (Θ(a, hα, hs).mkQ x) =
    ρ(a, hα, hs) g (B(a, hα, hs, φ) (Θ(a, hα, hs).mkQ x))
  let Aφ := hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_le_self hα) hs φ
  let Aψ := hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_le_self hα) hs ψ
  have htranslate := stripTestAction_translate hα hs g φ ψ hψ
  have hφ := spectralConvolution_mkQ (F := F) a (neg_le_self hα) hs φ x
  have hψ' := spectralConvolution_mkQ (F := F) a (neg_le_self hα) hs ψ x
  have htr := spectralWidthTranslation_mkQ (F := F) a hα hs g
  calc
    _ = Θ(a, hα, hs).mkQ (Aψ x) := hψ'
    _ = Θ(a, hα, hs).mkQ (T(hα, hs, g) (Aφ x)) :=
      congrArg (fun S : W(α, s) →L[ℂ] W(α, s) ↦ Θ(a, hα, hs).mkQ (S x)) htranslate
    _ = ρ(a, hα, hs) g (Θ(a, hα, hs).mkQ (Aφ x)) := (htr (Aφ x)).symm
    _ = _ := congrArg (ρ(a, hα, hs) g) hφ.symm

/-- The kernel of the same-representative narrowing map is invariant under the
arithmetic idèle class translations used for the signed comparison. -/
theorem spectralSobolevQuotient_widthTransport_ker_translation (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (I : W(β, s) →L[ℂ] W(α, s)) (J : Q(a, hβ, hs) →L[ℂ] Q(a, hα, hs))
    (hI : ∀ x, (I x : C𝔽 → ℂ) =ᵐ[ν(α, s)] (x : C𝔽 → ℂ))
    (hJ : ∀ x, J (Θ(a, hβ, hs).mkQ x) = Θ(a, hα, hs).mkQ (I x))
    (g : C𝔽) {x : Q(a, hβ, hs)} (hx : x ∈ J.ker) : ρ(a, hβ, hs) g x ∈ J.ker := by
  have hintertwine := DFunLike.congr_fun
    (spectralSobolevQuotient_widthTransport_translation a hα hβ hs I J hI hJ g) x
  change J (ρ(a, hβ, hs) g x) = ρ(a, hα, hs) g (J x) at hintertwine
  change J x = 0 at hx
  change J (ρ(a, hβ, hs) g x) = 0
  rw [hintertwine, hx, map_zero]

open scoped TensorProduct in
/-- A bounded physical observer pairs with the Haar-smoothed projective
kernel diagonal by multiplication on the weighted strip. The observer acts
on the output of the kernel. -/
theorem integral_mul_smoothenedProjectiveKernel_diagonal {a s : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s)
    (K : UniformSpace.Completion (ProjectiveTensor
      (CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-a) a s true) W(a, s)))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    (ρ : C𝔽 → ℝ) (hρ : Measurable ρ) (hb : ∀ x, |ρ x| ≤ 1) :
    let k := sobolevProjectiveKernelClass (F := F) ha hs K
    let M := lpCutoffMultiplier ν(a, s) ρ hρ hb
    let T := sobolevProjectiveKernelOperator (F := F) ha hs K
    ∃ N : nuclearEndomorphisms W(a, s), N.val = M.comp T ∧
      Integrable (fun x ↦ (ρ x : ℂ) * dSequenceKernelSmoothening μ𝔽 U k (x, x)) μ𝔽 ∧
      (∫ x, (ρ x : ℂ) * dSequenceKernelSmoothening μ𝔽 U k (x, x) ∂μ𝔽) =
        hilbertTrace N ∧
      ∀ᵐ x ∂μ𝔽, (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽)
        (fun n ↦ U n ×ˢ U n) k := by
  intro k M T
  let w (x : C𝔽) := intervalSobolevDensity (-a) a s (logIdeleClassNorm F x)
  let ν := ν(a, s)
  let κ (p : C𝔽 × C𝔽) : ℂ := ((w p.2)⁻¹ : ℝ) • k p
  have hw : Continuous w := continuous_widthDensity (F := F) a s
  have hwpos (x : C𝔽) : 0 < w x :=
    mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)
  let wNN (x : C𝔽) : ℝ≥0 := ⟨w x, (hwpos x).le⟩
  have hwNN : Continuous wNN := hw.subtype_mk _
  have hν : ν = (μ𝔽).withDensity (fun x ↦ (wNN x : ℝ≥0∞)) :=
    congrArg (μ𝔽).withDensity (funext fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hwpos x).le)
  let : IsLocallyFiniteMeasure ν := sobolevKernelWeight_locallyFinite (F := F) a s
  obtain ⟨hk, hkT⟩ : ∃ hk : MemLp κ 2 (ν.prod ν),
      (integralKernelOperator ν (hk.toLp κ)).val = T :=
    sobolevProjectiveKernelClass_hilbertSchmidt (F := F) ha hs K
  have hκ : κ =ᵐ[ν.prod ν] hk.toLp κ := hk.coeFn_toLp.symm
  have hT : IsNuclearOperator T := (kernelLocalization_nuclear_iff ha hs T).mp ⟨K, rfl⟩
  have hKnuc : IsNuclearOperator (integralKernelOperator ν (hk.toLp κ)).val := by
    rw [hkT]
    exact hT
  have hρL : MemLp (fun x : C𝔽 ↦ (ρ x : ℂ)) ∞ ν :=
    memLp_top_of_bound (Complex.measurable_ofReal.comp hρ).aestronglyMeasurable 1
      (.of_forall fun x ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb x)
  let p : Lp ℂ ∞ ν := hρL.toLp (fun x ↦ (ρ x : ℂ))
  let Mp := (ContinuousLinearMap.mul ℂ ℂ).holderL ν ∞ 2 2 p
  have hMp : Mp = M := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) p v,
      lpCutoffMultiplier_apply ν ρ hρ hb v, hρL.coeFn_toLp] with x hp hM hpx
    change ((ContinuousLinearMap.mul ℂ ℂ).holder (r := 2) p v) x =
      (lpCutoffMultiplier ν ρ hρ hb v) x
    rw [hp, hM]
    change p x * v x = (ρ x : ℂ) * v x
    exact congrArg (fun z : ℂ ↦ z * v x) hpx
  obtain ⟨hint, htrace⟩ :=
    integral_mul_dSequenceKernelSmoothening_diagonal hκ hU hBorel hwNN hwpos hν hKnuc p
  have hraw (q : C𝔽 × C𝔽) : (wNN q.2 : ℂ) * κ q = k q := by
    change (w q.2 : ℂ) * (((w q.2)⁻¹ : ℝ) • k q) = k q
    rw [Complex.real_smul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hwpos q.2).ne')]
  have hd := dSequenceKernelSmoothening_mul_continuous_snd_diagonal
    hU hBorel hwNN hwpos hν hκ hKnuc (fun x ↦ (wNN x : ℂ))
      (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp hwNN))
  rw [show (fun q : C𝔽 × C𝔽 ↦ (wNN q.2 : ℂ) * κ q) = k from funext hraw] at hd
  have hpμ := (widthMeasure_haar_ac (F := F) a s).2.ae_eq hρL.coeFn_toLp
  have hpair : (fun x ↦ wNN x • (p x * dSequenceKernelSmoothening μ𝔽 U κ (x, x))) =ᵐ[μ𝔽]
      fun x ↦ (ρ x : ℂ) * dSequenceKernelSmoothening μ𝔽 U k (x, x) := by
    filter_upwards [hd, hpμ] with x hx hp
    change (w x : ℝ) • (p x * dSequenceKernelSmoothening μ𝔽 U κ (x, x)) = _
    rw [hp, hx.2, Complex.real_smul]
    change (w x : ℂ) * ((ρ x : ℂ) * _) = (ρ x : ℂ) * ((w x : ℂ) * _)
    ring
  have hIntegrable (f : C𝔽 → ℂ) : Integrable f ν ↔
      Integrable (fun x ↦ wNN x • f x) μ𝔽 := by
    rw [hν, integrable_withDensity_iff_integrable_smul hwNN.measurable]
  let N : nuclearEndomorphisms W(a, s) :=
    ⟨M.comp T, mul_mem_nuclearEndomorphisms_left M ⟨T, hT⟩⟩
  refine ⟨N, rfl, ((hIntegrable _).mp hint).congr hpair, ?_, hd.mono fun _ hx ↦ hx.1⟩
  have hchange (f : C𝔽 → ℂ) : (∫ x, f x ∂ν) = ∫ x, wNN x • f x ∂μ𝔽 := by
    rw [hν, integral_withDensity_eq_integral_smul hwNN.measurable]
  refine (integral_congr_ae hpair.symm).trans ((hchange _).symm.trans (htrace.trans ?_))
  apply congrArg hilbertTrace
  apply Subtype.ext
  change Mp.comp (integralKernelOperator ν (hk.toLp κ)).val = M.comp T
  rw [hMp, hkT]

open scoped Pointwise Topology in
private theorem smoothened_convolution_sub_of_regular
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0) (U : ℕ → Set C𝔽)
    (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    (k : C𝔽 × C𝔽 → ℂ) (x : C𝔽)
    (hreg : (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n) k) :
    dSequenceKernelSmoothening μ𝔽 U (fun p ↦ φ.val (p.1 * p.2⁻¹) - k p) (x, x) =
      -dSequenceKernelSmoothening μ𝔽 U k (x, x) := by
  let μ := (μ𝔽).prod μ𝔽
  let rects : ℕ → Set (C𝔽 × C𝔽) := fun n ↦ U n ×ˢ U n
  let f : C𝔽 × C𝔽 → ℂ := fun y ↦ φ.val (y.1 * y.2⁻¹)
  let p : C𝔽 × C𝔽 := (x, x)
  change dSequenceSmootheningOrZero μ rects (fun y ↦ f y - k y) p =
    -dSequenceSmootheningOrZero μ rects k p
  obtain ⟨hf, hlim⟩ := diagonal_mem_convolutionKernelRegularSet_averages hU hBorel φ x
  change ∀ᶠ n in atTop, IntegrableOn f (p • rects n) μ at hf
  change Tendsto (fun n ↦ dSequenceAverage μ (rects n) f p) atTop (𝓝 (φ.val 1)) at hlim
  rw [hφ] at hlim
  have hsum : Tendsto (fun n ↦
      dSequenceAverage μ (rects n) (fun y ↦ f y - k y) p +
        dSequenceAverage μ (rects n) k p) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hlim.norm)
    filter_upwards [hf] with n hn
    by_cases hk : IntegrableOn k (p • rects n) μ
    · change ‖(⨍ y in p • rects n, f y - k y ∂μ) +
          (⨍ y in p • rects n, k y ∂μ)‖ ≤ ‖⨍ y in p • rects n, f y ∂μ‖
      rw [setAverage_fun_sub hn hk, sub_add_cancel]
    · have hfk : ¬ IntegrableOn (fun y ↦ f y - k y) (p • rects n) μ := by
        intro h
        apply hk
        simpa only [Pi.sub_def, sub_sub_cancel] using hn.sub h
      have hzero : dSequenceAverage μ (rects n) k p = 0 := by
        rw [dSequenceAverage, setAverage_eq, integral_undef hk, smul_zero]
      have hsubzero : dSequenceAverage μ (rects n) (fun y ↦ f y - k y) p = 0 := by
        rw [dSequenceAverage, setAverage_eq, integral_undef hfk, smul_zero]
      rw [hzero, hsubzero, zero_add, norm_zero]
      exact norm_nonneg _
  have hkr : p ∈ dSequenceRegularSet μ rects k := hreg
  obtain ⟨v, hv⟩ := hreg
  change Tendsto (fun n ↦ dSequenceAverage μ (rects n) k p) atTop (𝓝 v) at hv
  have hsub : Tendsto (fun n ↦
      dSequenceAverage μ (rects n) (fun y ↦ f y - k y) p) atTop (𝓝 (-v)) := by
    simpa only [add_sub_cancel_right, zero_sub] using hsum.sub hv
  have hrs : p ∈ dSequenceRegularSet μ rects (fun y ↦ f y - k y) := ⟨-v, hsub⟩
  simp only [dSequenceSmootheningOrZero, dite_eq_left hrs, dite_eq_left hkr,
    dSequenceSmoothening, hsub.limUnder_eq, hv.limUnder_eq]

open scoped TensorProduct in
/-- Paper: (12.5.1.4), p. 520.
Reconstruction: When the test vanishes at the identity, the Haar integral
of the smoothened geometric diagonal against a bounded observer is minus
the trace of the observed convolution after spectral projection. -/
theorem integral_mul_smoothenedProjectiveGeometricKernel_diagonal
    (twist : ℝ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0)
    (K : UniformSpace.Completion (ProjectiveTensor
      (CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-a) a s true) W(a, s)))
    (hK : sobolevProjectiveKernelOperator (F := F) ha hs K =
      A(ha, hs, φ).comp (spectralProjection (F := F) twist ha hs))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    (ρ : C𝔽 → ℝ) (hρ : Measurable ρ) (hb : ∀ x, |ρ x| ≤ 1) :
    let k := sobolevProjectiveKernelClass (F := F) ha hs K
    let d (x : C𝔽) := dSequenceKernelSmoothening μ𝔽 U
      (fun p ↦ φ.val (p.1 * p.2⁻¹) - k p) (x, x)
    let M := lpCutoffMultiplier ν(a, s) ρ hρ hb
    ∃ N : nuclearEndomorphisms W(a, s),
      N.val = M.comp (A(ha, hs, φ).comp (spectralProjection (F := F) twist ha hs)) ∧
      Integrable (fun x ↦ (ρ x : ℂ) * d x) μ𝔽 ∧
      (∫ x, (ρ x : ℂ) * d x ∂μ𝔽) = -hilbertTrace N := by
  intro k d M
  obtain ⟨N, hN, hi, ht, hr⟩ :=
    integral_mul_smoothenedProjectiveKernel_diagonal ha hs K U hU hBorel ρ hρ hb
  have he : (fun x ↦ (ρ x : ℂ) * d x) =ᵐ[μ𝔽]
      fun x ↦ -((ρ x : ℂ) * dSequenceKernelSmoothening μ𝔽 U k (x, x)) := by
    filter_upwards [hr] with x hx
    change (ρ x : ℂ) * dSequenceKernelSmoothening μ𝔽 U
      (fun p ↦ φ.val (p.1 * p.2⁻¹) - k p) (x, x) = _
    rw [smoothened_convolution_sub_of_regular φ hφ U hU hBorel k x hx, mul_neg]
  refine ⟨N, ?_, hi.neg.congr he.symm, (integral_congr_ae he).trans ?_⟩
  · rw [hN, hK]
  · rw [integral_neg, ht]

end GlobalStripTransport

section SharpTwoGateTrace

open Filter Function
open scoped ENNReal Topology

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "ℓ" => logIdeleClassNorm F
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 ℓ (-α) α s
local notation "ν(" α ", " s ")" => intervalSobolevMeasure μ𝔽 ℓ (-α) α s
local notation "C(" ha ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_le_self ha) hs φ

private theorem twoGate_log_quotient (x y : C𝔽) : ℓ (y⁻¹ * x) = ℓ x - ℓ y := by
  change Real.log (((ideleClassNorm F (y⁻¹ * x)).val : ℝ)) =
    Real.log (((ideleClassNorm F x).val : ℝ)) - Real.log (((ideleClassNorm F y).val : ℝ))
  have hx : 0 < ((ideleClassNorm F x).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hy : 0 < ((ideleClassNorm F y).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, NNReal.coe_mul,
    NNReal.coe_inv, Real.log_mul (inv_ne_zero hy.ne') hx.ne', Real.log_inv]
  ring

private theorem twoGate_convolution_zero_of_support {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽)
    (X Y : W(a, s) →L[ℂ] W(a, s)) (f g : C𝔽 → ℝ)
    (hX : ∀ u, (X u : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ (f x : ℂ) * u x)
    (hY : ∀ u, (Y u : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ (g x : ℂ) * u x)
    (hsep : ∀ x y, φ.val y ≠ 0 → f x * g (y⁻¹ * x) = 0) :
    (X.comp (C(ha, hs, φ))).comp Y = 0 := by
  let C : W(a, s) →L[ℂ] W(a, s) := C(ha, hs, φ)
  have hAC := widthMeasure_haar_ac (F := F) a s
  apply ContinuousLinearMap.ext
  intro u
  change X (C (Y u)) = 0
  apply Lp.ext
  filter_upwards [hX (C (Y u)), hAC.1.ae_eq
    (hardySobolevTestAction_apply μ𝔽 m𝔽 (-a) a s (neg_le_self ha) hs φ (Y u)),
    Lp.coeFn_zero ℂ 2 ν(a, s)] with x hx hc hz
  change (C (Y u) : C𝔽 → ℂ) x = lcaConvolution μ𝔽 φ.val (Y u) x at hc
  rw [hx, hc, hz]
  change (f x : ℂ) * lcaConvolution μ𝔽 φ.val (Y u) x = 0
  by_cases hf : f x = 0
  · simp [hf]
  have hY' := hAC.2.ae_eq (hY u)
  have hshift : (fun y ↦ (Y u : C𝔽 → ℂ) (y⁻¹ * x)) =ᵐ[μ𝔽]
      fun y ↦ (g (y⁻¹ * x) : ℂ) * u (y⁻¹ * x) := by
    have hy := (Measure.measurePreserving_div_left μ𝔽 x).quasiMeasurePreserving.ae_eq_comp hY'
    simpa only [Function.comp_def, div_eq_mul_inv, mul_comm x] using hy
  have hzero : lcaConvolution μ𝔽 φ.val (Y u) x = 0 := by
    unfold lcaConvolution
    rw [← integral_zero C𝔽 ℂ]
    apply integral_congr_ae
    filter_upwards [hshift] with y hy
    rw [hy]
    by_cases hφ : φ.val y = 0
    · simp [hφ]
    · have hg := (mul_eq_zero.mp (hsep x y hφ)).resolve_left hf
      simp [hg]
  rw [hzero, mul_zero]

private theorem twoGate_nuclear_cutoffConvolution {a s R ε : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽)
    {ρ : C𝔽 → ℝ} (hρ : IsModulatedCutoff m𝔽 R ε ρ)
    (hband : 0 < R⁻¹ + ε ∧ R⁻¹ + ε < R - ε) :
    IsNuclearOperator ((modulatedCutoffOperator m𝔽 ν(a, s) hρ).comp C(ha, hs, φ)) := by
  have hφs : IsBruhatSmooth φ.val := (mem_bruhatSmoothSubmodule_iff _).mp φ.property.1
  have hc := continuous_of_bruhatSmooth hφs
  have hb := hc.bounded_above_of_compact_support (show HasCompactSupport φ.val from φ.property.2)
  have hm : IsModulation m𝔽 := ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
  have hms : Function.Surjective m𝔽 := fun t ↦ ⟨QuotientGroup.mk (canonicalIdeleNormSection F t),
    canonicalIdeleNormSection_rightInverse F t⟩
  obtain ⟨hT, _, _⟩ := truncatedHardySobolevConvolution_trace μ𝔽 m𝔽 (-a) a s (neg_le_self ha) hs φ.val
    hc.aemeasurable φ.property.2 hb hm hms hφs hρ hband
  rw [hardySobolevConvolution_eq_testAction μ𝔽 m𝔽 (-a) a s (neg_le_self ha) hs φ
    hc.aemeasurable hb] at hT
  exact hT

/-- A full spatial cutoff agrees with its upper part on the source-gated
convolution. The upper part fixes the complementary source convolution.
Both equalities follow from the logarithmic lag and plateau bounds. -/
theorem twoGate_stripTestAction_support
    {a s R ε L d lower upper : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (hLag : ∀ y, φ.val y ≠ 0 → |ℓ y| ≤ d)
    {ρ u b : C𝔽 → ℝ} (hρ : IsModulatedCutoff m𝔽 R ε ρ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ 1)
    (hb : Measurable b) (hbb : ∀ x, |b x| ≤ 1)
    (huρ : ∀ x, -L ≤ ℓ x → u x = ρ x)
    (hu₁ : ∀ x, ℓ x ≤ L → u x = 1)
    (hb₀ : ∀ x, ℓ x < lower → b x = 0)
    (hb₁ : ∀ x, upper < ℓ x → b x = 1)
    (hleft : -L + d ≤ lower) (hright : upper + d ≤ L) :
    let C : W(a, s) →L[ℂ] W(a, s) := C(ha, hs, φ)
    let M : W(a, s) →L[ℂ] W(a, s) := modulatedCutoffOperator m𝔽 ν(a, s) hρ
    let U : W(a, s) →L[ℂ] W(a, s) := lpCutoffMultiplier ν(a, s) u hu hub
    let B : W(a, s) →L[ℂ] W(a, s) := lpCutoffMultiplier ν(a, s) b hb hbb
    M * C * B = U * C * B ∧ U * C * (1 - B) = C * (1 - B) := by
  intro C M U B
  have hM (v : W(a, s)) : (M v : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ (ρ x : ℂ) * v x :=
    modulatedCutoffOperator_apply m𝔽 ν(a, s) hρ v
  have hU (v : W(a, s)) : (U v : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ (u x : ℂ) * v x :=
    lpCutoffMultiplier_apply ν(a, s) u hu hub v
  have hB (v : W(a, s)) : (B v : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ (b x : ℂ) * v x :=
    lpCutoffMultiplier_apply ν(a, s) b hb hbb v
  have hdiff (v : W(a, s)) :
      ((M - U) v : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ ((ρ x - u x : ℝ) : ℂ) * v x := by
    filter_upwards [hM v, hU v, Lp.coeFn_sub (M v) (U v)] with x hx hy hz
    change (M v - U v) x = _
    rw [hz, Pi.sub_apply, hx, hy, Complex.ofReal_sub, sub_mul]
  have hUdiff (v : W(a, s)) :
      ((U - 1) v : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ ((u x - 1 : ℝ) : ℂ) * v x := by
    filter_upwards [hU v, Lp.coeFn_sub (U v) v] with x hx hz
    change (U v - v) x = _
    rw [hz, Pi.sub_apply, hx, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have hBdiff (v : W(a, s)) :
      ((1 - B) v : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ ((1 - b x : ℝ) : ℂ) * v x := by
    filter_upwards [hB v, Lp.coeFn_sub v (B v)] with x hx hz
    change (v - B v) x = _
    rw [hz, Pi.sub_apply, hx, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have hleftZero : (M - U) * C * B = 0 := by
    apply twoGate_convolution_zero_of_support ha hs φ _ _ (fun x ↦ ρ x - u x) b hdiff hB
    intro x y hy
    by_cases hx : -L ≤ ℓ x
    · simp [huρ x hx]
    have hlag := (abs_le.mp (hLag y hy)).1
    have hx' := lt_of_not_ge hx
    have hlt : ℓ (y⁻¹ * x) < lower := by rw [twoGate_log_quotient]; linarith
    rw [hb₀ _ hlt, mul_zero]
  have hrightZero : (U - 1) * C * (1 - B) = 0 := by
    apply twoGate_convolution_zero_of_support ha hs φ _ _ (fun x ↦ u x - 1)
      (fun x ↦ 1 - b x) hUdiff hBdiff
    intro x y hy
    by_cases hx : ℓ x ≤ L
    · simp [hu₁ x hx]
    have hlag := (abs_le.mp (hLag y hy)).2
    have hx' := lt_of_not_ge hx
    have hlt : upper < ℓ (y⁻¹ * x) := by rw [twoGate_log_quotient]; linarith
    simp [hb₁ _ hlt]
  have hleftEq : M * C * B = U * C * B := by
    simpa only [sub_mul, sub_eq_zero] using hleftZero
  have hrightEq : U * C * (1 - B) = C * (1 - B) := by
    simpa only [sub_mul, one_mul, sub_eq_zero] using hrightZero
  exact ⟨hleftEq, hrightEq⟩

/-- Paper: (12.5.1.4), p. 520. For a compact physical aperture and a
separated lower source floor, the trace on the actual weighted strip has a
two-term support formula. Nuclearity of the output-localized convolution
suffices, with no separate trace-ideal condition on either commutator.
Deviation: This isolates the projected native trace with both cutoffs in place. -/
theorem sharpTwoGate_stripTestAction_trace
    (twist : ℝ) {a s R ε L d lower upper : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (hLag : ∀ y, φ.val y ≠ 0 → |ℓ y| ≤ d)
    {ρ u b : C𝔽 → ℝ} (hρ : IsModulatedCutoff m𝔽 R ε ρ)
    (hband : 0 < R⁻¹ + ε ∧ R⁻¹ + ε < R - ε)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ 1)
    (hb : Measurable b) (hbb : ∀ x, |b x| ≤ 1)
    (huρ : ∀ x, -L ≤ ℓ x → u x = ρ x)
    (hu₁ : ∀ x, ℓ x ≤ L → u x = 1)
    (hb₀ : ∀ x, ℓ x < lower → b x = 0)
    (hb₁ : ∀ x, upper < ℓ x → b x = 1)
    (hleft : -L + d ≤ lower) (hright : upper + d ≤ L) :
    let C : W(a, s) →L[ℂ] W(a, s) := C(ha, hs, φ)
    let P : W(a, s) →L[ℂ] W(a, s) := spectralProjection (F := F) twist ha hs
    let M : W(a, s) →L[ℂ] W(a, s) := modulatedCutoffOperator m𝔽 ν(a, s) hρ
    let U : W(a, s) →L[ℂ] W(a, s) := lpCutoffMultiplier ν(a, s) u hu hub
    let B : W(a, s) →L[ℂ] W(a, s) := lpCutoffMultiplier ν(a, s) b hb hbb
    ∃ (hCP : IsNuclearOperator (C * P)) (hPC : IsNuclearOperator (P * C))
      (hT : IsNuclearOperator (M * C * B * P)),
      hilbertTrace ⟨_, hT⟩ =
        hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left U ⟨_, hCP⟩⟩ -
        hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (1 - B) ⟨_, hPC⟩⟩ := by
  intro C P M U B
  obtain ⟨hleftEq, hrightEq⟩ := twoGate_stripTestAction_support ha hs φ hLag hρ
    hu hub hb hbb huρ hu₁ hb₀ hb₁ hleft hright
  have hP : P * P = P := by
    dsimp only [P, spectralProjection]
    exact Submodule.isIdempotentElem_starProjection _
  have hPCP : P * (C * P) = P * C :=
    spectralProjection_convolution_spectralProjection (F := F) twist ha hs φ
  have hCP : IsNuclearOperator (C * P) :=
    (kernelLocalization_nuclear_iff ha hs _).mp
      (stripTestAction_spectralProjection_has_projectiveKernel twist ha hs φ)
  have hMC : IsNuclearOperator (M * C) := twoGate_nuclear_cutoffConvolution ha hs φ hρ hband
  have hN : IsNuclearOperator (M * C * B) :=
    mul_mem_nuclearEndomorphisms_right B ⟨M * C, hMC⟩
  let A₀ : nuclearEndomorphisms W(a, s) := ⟨M * C * B, hN⟩
  let A : nuclearEndomorphisms W(a, s) := ⟨A₀.val * P, mul_mem_nuclearEndomorphisms_right P A₀⟩
  obtain ⟨hPC, htrace⟩ := fullMaskCutoff_trace_projectedConvolution P C M U B
    hP hPCP hCP hleftEq hrightEq A rfl
  exact ⟨hCP, hPC, A.property, htrace⟩


private theorem twoGate_multiplier_tendsto (ν : Measure C𝔽)
    (b : ℕ → C𝔽 → ℝ) (hb : ∀ n, Measurable (b n)) (hbb : ∀ n x, |b n x| ≤ 1)
    (hlim : ∀ x, ∀ᶠ n in atTop, b n x = 1) (u : Lp ℂ 2 ν) :
    Tendsto (fun n ↦ lpCutoffMultiplier ν (b n) (hb n) (hbb n) u) atTop (𝓝 u) := by
  let B (n : ℕ) := lpCutoffMultiplier ν (b n) (hb n) (hbb n)
  let f (n : ℕ) (x : C𝔽) := (b n x : ℂ) * u x - u x
  have hu := Lp.aestronglyMeasurable u
  have hm (n : ℕ) : AEStronglyMeasurable (f n) ν :=
    (((Complex.measurable_ofReal.comp (hb n)).aestronglyMeasurable.mul hu).sub hu)
  have hterm (n x) : ‖(b n x : ℂ) * u x‖ ≤ ‖u x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbb n x)
  have hbnd (n x) : ‖f n x‖ ≤ 2 * ‖u x‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith [hterm n x]
  have hint : Integrable (fun x ↦ 4 * ‖u x‖ ^ 2) ν :=
    ((memLp_two_iff_integrable_sq_norm hu).mp (Lp.memLp u)).const_mul 4
  have hconv : Tendsto (fun n ↦ ∫ x, ‖f n x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
      (F := fun n : ℕ ↦ fun x : C𝔽 ↦ ‖f n x‖ ^ 2) (f := fun _ : C𝔽 ↦ (0 : ℝ))
      (fun x ↦ 4 * ‖u x‖ ^ 2) (.of_forall fun n ↦ (hm n).norm.pow 2)
      (.of_forall fun n ↦ .of_forall fun x ↦ ?_) hint ?_
    · simpa using h
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hbnd n x, norm_nonneg (f n x), norm_nonneg (u x)]
    · refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [hlim x] with n hn
      simp [f, hn]
  have heq (n : ℕ) : ‖B n u - u‖ ^ 2 = ∫ x, ‖f n x‖ ^ 2 ∂ν := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [lpCutoffMultiplier_apply ν (b n) (hb n) (hbb n) u,
      Lp.coeFn_sub (B n u) u] with x hb' hsub
    have h := (norm_sq_eq_re_inner (𝕜 := ℂ) ((B n u - u) x)).symm
    refine h.trans ?_
    rw [hsub, Pi.sub_apply]
    change ‖B n u x - u x‖ ^ 2 = ‖f n x‖ ^ 2
    change (B n u : C𝔽 → ℂ) x = (b n x : ℂ) * u x at hb'
    rw [hb']
  have hsq : Tendsto (fun n ↦ ‖B n u - u‖ ^ 2) atTop (𝓝 0) := by
    simpa only [heq] using hconv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using hsq.sqrt

/-- Paper: (12.5.1.4), p. 520. Compact radial apertures and lower source
floors converging pointwise eventually to the identity give the uncut trace
on the genuine strip, with no assumptions on the cutoff commutators.
Deviation: The two cutoffs are separated by the support of the convolution. -/
theorem sharpTwoGate_stripTestAction_trace_tendsto
    (twist : ℝ) {a s d : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽)
    (hLag : ∀ y, φ.val y ≠ 0 → |ℓ y| ≤ d)
    (R ε L lower upper : ℕ → ℝ) (ρ u b : ℕ → C𝔽 → ℝ)
    (hρ : ∀ n, IsModulatedCutoff m𝔽 (R n) (ε n) (ρ n))
    (hband : ∀ n, 0 < (R n)⁻¹ + ε n ∧ (R n)⁻¹ + ε n < R n - ε n)
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, |u n x| ≤ 1)
    (hb : ∀ n, Measurable (b n)) (hbb : ∀ n x, |b n x| ≤ 1)
    (huρ : ∀ n x, -L n ≤ ℓ x → u n x = ρ n x)
    (hu₁ : ∀ n x, ℓ x ≤ L n → u n x = 1)
    (hb₀ : ∀ n x, ℓ x < lower n → b n x = 0)
    (hb₁ : ∀ n x, upper n < ℓ x → b n x = 1)
    (hleft : ∀ n, -L n + d ≤ lower n) (hright : ∀ n, upper n + d ≤ L n)
    (hL : Tendsto L atTop atTop) (hupper : Tendsto upper atTop atBot) :
    let C : W(a, s) →L[ℂ] W(a, s) := C(ha, hs, φ)
    let P : W(a, s) →L[ℂ] W(a, s) := spectralProjection (F := F) twist ha hs
    let M n : W(a, s) →L[ℂ] W(a, s) := modulatedCutoffOperator m𝔽 ν(a, s) (hρ n)
    let B n : W(a, s) →L[ℂ] W(a, s) := lpCutoffMultiplier ν(a, s) (b n) (hb n) (hbb n)
    ∃ (hCP : IsNuclearOperator (C * P)) (hT : ∀ n, IsNuclearOperator (M n * C * B n * P)),
      Tendsto (fun n ↦ hilbertTrace ⟨_, hT n⟩) atTop (𝓝 (hilbertTrace ⟨_, hCP⟩)) := by
  intro C P M B
  let U n : W(a, s) →L[ℂ] W(a, s) := lpCutoffMultiplier ν(a, s) (u n) (hu n) (hub n)
  choose hCP hPC hT htr using fun n ↦
    sharpTwoGate_stripTestAction_trace twist ha hs φ hLag (hρ n) (hband n)
      (hu n) (hub n) (hb n) (hbb n) (huρ n) (hu₁ n) (hb₀ n) (hb₁ n) (hleft n) (hright n)
  refine ⟨hCP 0, hT, ?_⟩
  let CP : nuclearEndomorphisms (W(a, s)) := ⟨C * P, hCP 0⟩
  let PC : nuclearEndomorphisms (W(a, s)) := ⟨P * C, hPC 0⟩
  have hUlim (x : W(a, s)) : Tendsto (fun n ↦ U n x) atTop (𝓝 x) :=
    twoGate_multiplier_tendsto ν(a, s) u hu hub
      (fun g ↦ ((tendsto_atTop.mp hL) (ℓ g)).mono fun n hn ↦ hu₁ n g hn) x
  have hBlim (x : W(a, s)) : Tendsto (fun n ↦ B n x) atTop (𝓝 x) :=
    twoGate_multiplier_tendsto ν(a, s) b hb hbb
      (fun g ↦ (hupper.eventually (eventually_lt_atBot (ℓ g))).mono fun n hn ↦ hb₁ n g hn) x
  have hIn (x : W(a, s)) : Tendsto (fun n ↦ (1 - B n) x) atTop (𝓝 ((0 : W(a, s) →L[ℂ] W(a, s)) x)) := by
    simpa using (tendsto_const_nhds (x := x)).sub (hBlim x)
  have hOut := separatedCutoff_trace_left_tendsto U 1 CP hUlim
  have hErr := separatedCutoff_trace_left_tendsto (fun n ↦ 1 - B n) 0 PC hIn
  have hOne : (⟨_, mul_mem_nuclearEndomorphisms_left (1 : W(a, s) →L[ℂ] W(a, s)) CP⟩ :
      nuclearEndomorphisms (W(a, s))) = CP := Subtype.ext (one_mul _)
  have hZero : (⟨_, mul_mem_nuclearEndomorphisms_left (0 : W(a, s) →L[ℂ] W(a, s)) PC⟩ :
      nuclearEndomorphisms (W(a, s))) = 0 := Subtype.ext (zero_mul _)
  obtain ⟨tr, ht⟩ := hilbertTrace_linear (H := W(a, s))
  rw [hOne] at hOut
  rw [hZero, ← ht 0, map_zero] at hErr
  have heq (n : ℕ) : hilbertTrace (⟨_, hT n⟩ : nuclearEndomorphisms (W(a, s))) =
      hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (U n) CP⟩ -
      hilbertTrace ⟨_, mul_mem_nuclearEndomorphisms_left (1 - B n) PC⟩ :=
    htr n
  have hsum := hOut.sub hErr
  rw [sub_zero] at hsum
  exact hsum.congr fun n ↦ (heq n).symm


/-- Paper: (12.5.1.4), p. 520. With an exhausting compact physical aperture,
the literal sharp lower source floor at minus half the log plateau radius gives
the uncut projected trace on the actual native strip.
Deviation: The source cutoff is the sharp logarithmic half-line. -/
theorem sharpLowerFloor_stripTestAction_trace_tendsto
    (twist : ℝ) {a s d : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (φ : BruhatCompactSupport C𝔽) (hLag : ∀ y, φ.val y ≠ 0 → |ℓ y| ≤ d)
    (R ε L : ℕ → ℝ) (ρ : ℕ → C𝔽 → ℝ)
    (hρ : ∀ n, IsModulatedCutoff m𝔽 (R n) (ε n) (ρ n))
    (hband : ∀ n, 0 < (R n)⁻¹ + ε n ∧ (R n)⁻¹ + ε n < R n - ε n)
    (hplateau : ∀ n g, |ℓ g| ≤ L n → ρ n g = 1)
    (hsize : ∀ n, 2 * d ≤ L n) (hL : Tendsto L atTop atTop) :
    let C : W(a, s) →L[ℂ] W(a, s) := C(ha, hs, φ)
    let P : W(a, s) →L[ℂ] W(a, s) := spectralProjection (F := F) twist ha hs
    let M n : W(a, s) →L[ℂ] W(a, s) := modulatedCutoffOperator m𝔽 ν(a, s) (hρ n)
    let b (n : ℕ) (g : C𝔽) : ℝ := if -L n / 2 ≤ ℓ g then 1 else 0
    ∃ B : ℕ → W(a, s) →L[ℂ] W(a, s),
      (∀ n v, (B n v : C𝔽 → ℂ) =ᵐ[ν(a, s)] fun x ↦ (b n x : ℂ) * v x) ∧
      ∃ (hCP : IsNuclearOperator (C * P)) (hT : ∀ n, IsNuclearOperator (M n * C * B n * P)),
        Tendsto (fun n ↦ hilbertTrace ⟨_, hT n⟩) atTop (𝓝 (hilbertTrace ⟨_, hCP⟩)) := by
  intro C P M b
  let u (n : ℕ) (g : C𝔽) : ℝ := if ℓ g < 0 then 1 else ρ n g
  have hlog : Continuous ℓ :=
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous))).log fun g ↦
        ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt _))
  have hb (n : ℕ) : Measurable (b n) :=
    Measurable.ite (measurableSet_le measurable_const hlog.measurable)
      measurable_const measurable_const
  have hbb (n : ℕ) (g : C𝔽) : |b n g| ≤ 1 := by
    dsimp [b]
    split_ifs <;> norm_num
  have hu (n : ℕ) : Measurable (u n) :=
    Measurable.ite (measurableSet_lt hlog.measurable measurable_const)
      measurable_const (hρ n).measurable
  have hub (n : ℕ) (g : C𝔽) : |u n g| ≤ 1 := by
    dsimp [u]
    split_ifs
    · norm_num
    · exact (hρ n).abs_le_one _
  have huρ (n : ℕ) (g : C𝔽) (hg : -L n ≤ ℓ g) : u n g = ρ n g := by
    dsimp [u]
    split_ifs with h
    · exact (hplateau n g (abs_le.mpr ⟨hg, h.le.trans (by linarith [hsize n])⟩)).symm
    · rfl
  have hu₁ (n : ℕ) (g : C𝔽) (hg : ℓ g ≤ L n) : u n g = 1 := by
    dsimp [u]
    split_ifs with h
    · rfl
    · exact hplateau n g (abs_le.mpr ⟨by linarith [le_of_not_gt h, hsize n], hg⟩)
  let floor (n : ℕ) := -L n / 2
  let B n : W(a, s) →L[ℂ] W(a, s) := lpCutoffMultiplier ν(a, s) (b n) (hb n) (hbb n)
  refine ⟨B, fun n v ↦ lpCutoffMultiplier_apply ν(a, s) (b n) (hb n) (hbb n) v,
    sharpTwoGate_stripTestAction_trace_tendsto twist ha hs φ hLag
      R ε L floor floor ρ u b hρ hband hu hub hb hbb huρ hu₁ ?_ ?_ ?_ ?_ hL ?_⟩
  · intro n x hx
    exact ite_eq_right (not_le_of_gt hx)
  · intro n x hx
    exact ite_eq_left hx.le
  · intro n
    dsimp [floor]
    linarith [hsize n]
  · intro n
    dsimp [floor]
    linarith [hsize n]
  · exact (tendsto_neg_atTop_atBot.comp hL).atBot_div_const (by norm_num : 0 < (2 : ℝ))


end SharpTwoGateTrace

section CenteredPrimeCoefficients

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Paper: Theorem 12.5.1.1, pp. 519–520. The rational Möbius expansion of
a centered prime coefficient. The subtraction contributes only at the unit.
Deviation: This is the finite coefficient identity for the translated
radial probe, before using any analytic estimate on the prime terms. -/
theorem sum_centered_moebius_divisors (n : ℕ) (w w₀ : ℝ) :
    (∑ a ∈ n.divisors, (μ a : ℝ) * (Real.log (n / a : ℕ) * w - w₀)) =
      ArithmeticFunction.vonMangoldt n * w - if n = 1 then w₀ else 0 := by
  have hΛ : (∑ a ∈ n.divisors, (μ a : ℝ) * Real.log (n / a : ℕ)) = ArithmeticFunction.vonMangoldt n := by
    rw [← Nat.sum_divisorsAntidiagonal (fun a b ↦ (μ a : ℝ) * Real.log (b : ℕ))]
    change ((μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) n = ArithmeticFunction.vonMangoldt n
    rw [moebius_mul_log_eq_vonMangoldt]
  have hμ : (∑ a ∈ n.divisors, (μ a : ℝ)) = if n = 1 then 1 else 0 := by
    have h : (∑ a ∈ n.divisors, μ a) = if n = 1 then (1 : ℤ) else 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    exact_mod_cast h
  simp_rw [mul_sub, ← mul_assoc]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hΛ, hμ]
  split <;> simp_all

/-- Paper: Theorem 12.5.1.1, pp. 519–520. When the cofactor is at most the
inverse cutoff and the prime is above it, only divisors containing that
prime remain in the rational centered sum.
Deviation: This is the finite arithmetic sector of the translated probe. -/
theorem sum_centered_moebius_large_prime_sector {p k Y : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hkY : k ≤ Y) (hYp : Y < p) (w w₀ : ℝ) :
    (∑ a ∈ ((p * k).divisors.filter (Y < ·)),
      (μ a : ℝ) * (Real.log (p * k / a : ℕ) * w - w₀)) =
      (if k = 1 then w₀ else 0) - ArithmeticFunction.vonMangoldt k * w := by
  have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr
    fun h ↦ (not_lt_of_ge (Nat.le_of_dvd hk h)) (hkY.trans_lt hYp)
  classical
  let f : ℕ → ℝ := fun a ↦
    if Y < a then (μ a : ℝ) * (Real.log (p * k / a : ℕ) * w - w₀) else 0
  rw [sum_filter]
  change (∑ a ∈ (p * k).divisors, f a) = _
  rw [hcop.divisors_mul, sum_map]
  change (∑ x ∈ (p.divisors ×ˢ k.divisors).attach, f (x.val.1 * x.val.2)) = _
  rw [sum_attach (f := fun x : ℕ × ℕ ↦ f (x.1 * x.2)), sum_product, hp.divisors,
    sum_insert (by simpa using hp.ne_one.symm), sum_singleton]
  simp only [f]
  simp only [one_mul]
  have hsmall : (∑ d ∈ k.divisors,
      if Y < d then (μ d : ℝ) * (Real.log (p * k / d : ℕ) * w - w₀) else 0) = 0 := by
    apply sum_eq_zero
    intro d hd
    rw [ite_eq_right (not_lt_of_ge ((Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd)).trans hkY))]
  rw [hsmall, zero_add]
  calc
    _ = ∑ d ∈ k.divisors, -((μ d : ℝ) * (Real.log (k / d : ℕ) * w - w₀)) := by
      refine sum_congr rfl fun d hd ↦ ?_
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hpd : Y < p * d := hYp.trans_le (Nat.le_mul_of_pos_right p hdpos)
      rw [ite_eq_left hpd, Nat.mul_div_mul_left _ _ hp.pos,
        isMultiplicative_moebius.map_mul_of_coprime (hcop.of_dvd_right
          (Nat.dvd_of_mem_divisors hd)), moebius_apply_prime hp]
      push_cast
      ring
    _ = _ := by
      rw [sum_neg_distrib, sum_centered_moebius_divisors, neg_sub]

/-- For a nonunit product, the sharp forward divisor cutoff is the negative
of the complementary inverse-divisor sum. This is the grouped coefficient
of the rational rough Dirichlet commutator on the absolute line. -/
theorem sum_cutoff_moebius_eq_neg_inverse_complement {r : ℕ} (hr : 1 < r) (M : ℕ) :
    (∑ m ∈ r.divisors, if m ≤ M then μ (r / m) else 0) =
      -(∑ n ∈ r.divisors, if M < r / n then μ n else 0) := by
  have hn : r ≠ 0 := by omega
  have hchange : (∑ m ∈ r.divisors, if m ≤ M then μ (r / m) else 0) =
      ∑ n ∈ r.divisors, if r / n ≤ M then μ n else 0 := by
    rw [← Nat.sum_div_divisors r (fun n ↦ if r / n ≤ M then μ n else 0)]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hm) hn]
  have hzero : (∑ n ∈ r.divisors, μ n) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply, ite_eq_right hr.ne']
  have hsum : (∑ n ∈ r.divisors, if r / n ≤ M then μ n else 0) +
      (∑ n ∈ r.divisors, if M < r / n then μ n else 0) = 0 := by
    calc
      _ = ∑ n ∈ r.divisors, μ n := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun n _ ↦ ?_
        by_cases h : r / n ≤ M
        · simp [h, not_lt_of_ge h]
        · simp [h, lt_of_not_ge h]
      _ = 0 := hzero
  rw [hchange]
  exact eq_neg_of_add_eq_zero_left hsum

/-- When the product stays below the cutoff times the least possible
nonunit inverse divisor, only the unit inverse divisor can remain. -/
theorem sum_cutoff_moebius_eq_neg_indicator_of_rough_bound {r M Y : ℕ}
    (hr : 1 < r) (hrough : ∀ n : ℕ, n ∣ r → n ≠ 1 → Y ≤ n)
    (hcut : r ≤ M * Y) :
    (∑ m ∈ r.divisors, if m ≤ M then μ (r / m) else 0) =
      if M < r then -1 else 0 := by
  classical
  rw [sum_cutoff_moebius_eq_neg_inverse_complement hr]
  have hsum : (∑ n ∈ r.divisors, if M < r / n then μ n else 0) =
      ∑ n ∈ r.divisors, if n = 1 then (if M < r then (1 : ℤ) else 0) else 0 := by
    refine sum_congr rfl fun n hn ↦ ?_
    by_cases h1 : n = 1
    · subst n
      simp
    · have hle : r ≤ M * n :=
        hcut.trans (Nat.mul_le_mul_left M (hrough n (Nat.dvd_of_mem_divisors hn) h1))
      have hdiv : r / n ≤ M := Nat.div_le_of_le_mul (by rwa [Nat.mul_comm n M])
      simp [h1, not_lt_of_ge hdiv]
  rw [hsum, sum_ite_eq']
  have h1 : 1 ∈ r.divisors := Nat.one_mem_divisors.mpr (by omega)
  simp only [h1, ite_true]
  split <;> simp_all

/-- Summing the rational rough Dirichlet inverse against the full rough count
leaves exactly the unit. This is the total primitive before the input cut
in the rational comparison on pp. 519–520. -/
private theorem sum_coprime_moebius_mul_count (q U : ℕ) :
    (∑ n ∈ Finset.Ioc 0 U, if n.Coprime q then μ n *
      (((Finset.Ioc 0 (U / n)).filter (·.Coprime q)).card : ℤ) else 0) =
      if 0 < U then 1 else 0 := by
  let pairs := (Finset.Ioc 0 U ×ˢ Finset.Ioc 0 U).filter fun z ↦ z.1 * z.2 ≤ U
  let weight (z : ℕ × ℕ) : ℤ := if (z.1 * z.2).Coprime q then μ z.1 else 0
  have mapsTo : ∀ z ∈ pairs, z.1 * z.2 ∈ Finset.Ioc 0 U := by
    intro z hz
    obtain ⟨hzrect, hle⟩ := mem_filter.mp hz
    obtain ⟨ha, hb⟩ := mem_product.mp hzrect
    exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos (Finset.mem_Ioc.mp ha).1 (Finset.mem_Ioc.mp hb).1, hle⟩
  have fiber (r : ℕ) (hr : r ∈ Finset.Ioc 0 U) :
      pairs.filter (fun z ↦ z.1 * z.2 = r) = r.divisorsAntidiagonal := by
    obtain ⟨hrpos, hrle⟩ := Finset.mem_Ioc.mp hr
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hrpos.ne' hrle]
    ext z
    simp only [pairs, mem_filter]
    constructor
    · exact fun hz ↦ ⟨hz.1.1, hz.2⟩
    · exact fun hz ↦ ⟨⟨hz.1, hz.2 ▸ hrle⟩, hz.2⟩
  have total : (∑ z ∈ pairs, weight z) = ∑ r ∈ Finset.Ioc 0 U, if r = 1 then 1 else 0 := by
    rw [← sum_fiberwise_of_maps_to mapsTo weight]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [fiber r hr]
    calc
      _ = ∑ z ∈ r.divisorsAntidiagonal, if r.Coprime q then μ z.1 else 0 := by
        refine sum_congr rfl fun z hz ↦ ?_
        simp only [weight, (Nat.mem_divisorsAntidiagonal.mp hz).1]
      _ = _ := by
        rw [sum_ite_irrel, sum_const_zero, Nat.sum_divisorsAntidiagonal (fun a _ ↦ μ a),
          ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
        by_cases h : r = 1 <;> simp [h]
  have hrows :
      (∑ z ∈ pairs, weight z) =
        ∑ n ∈ Finset.Ioc 0 U, if n.Coprime q then μ n *
          (((Finset.Ioc 0 (U / n)).filter (·.Coprime q)).card : ℤ) else 0 := by
    simp only [pairs, sum_filter, sum_product]
    refine sum_congr rfl fun n hn ↦ ?_
    have hnpos := (Finset.mem_Ioc.mp hn).1
    have hcut : (Finset.Ioc 0 U).filter (fun m ↦ n * m ≤ U) = Finset.Ioc 0 (U / n) := by
      ext m
      rw [mem_filter, Finset.mem_Ioc, Finset.mem_Ioc, Nat.le_div_iff_mul_le hnpos, Nat.mul_comm m n]
      constructor
      · exact fun h ↦ ⟨h.1.1, h.2⟩
      · intro h
        have hle : m ≤ U / n :=
          (Nat.le_div_iff_mul_le hnpos).mpr (by simpa only [Nat.mul_comm m n] using h.2)
        exact ⟨⟨h.1, hle.trans (Nat.div_le_self _ _)⟩, h.2⟩
    simp only [weight, Nat.coprime_mul_iff_left]
    rw [← sum_filter, hcut]
    simp_rw [ite_and]
    rw [sum_ite_irrel, sum_const_zero]
    congr 1
    rw [← sum_filter]
    simp [sum_const, mul_comm]
  rw [← hrows, total, sum_ite_eq']
  simp [Nat.succ_le_iff]

/-- The centered rational rough-count primitive for the finite source
interval on pp. 519–520. The principal density is integrated over the whole inverse prefix,
including indices where the product count is zero. -/
theorem sum_coprime_moebius_centered_cutoff (q U L : ℕ) (main : ℝ) :
    let count (M : ℕ) : ℝ := ((Finset.Ioc 0 M).filter (·.Coprime q)).card
    (∑ n ∈ (Finset.Ioc 0 L).filter (·.Coprime q), (μ n : ℝ) * (count (U / n) - main / n)) -
        (if 0 < U then 1 else 0) =
      -(∑ n ∈ (Finset.Ioc L U).filter (·.Coprime q), (μ n : ℝ) * count (U / n)) -
        main * ∑ n ∈ (Finset.Ioc 0 L).filter (·.Coprime q), (μ n : ℝ) / n := by
  intro count
  let weight (n : ℕ) : ℝ := if n.Coprime q then (μ n : ℝ) * count (U / n) else 0
  have full : (∑ n ∈ Finset.Ioc 0 U, weight n) = if 0 < U then 1 else 0 := by
    dsimp [weight, count]
    exact_mod_cast sum_coprime_moebius_mul_count q U
  have splitCount : (∑ n ∈ Finset.Ioc 0 L, weight n) + (∑ n ∈ Finset.Ioc L U, weight n) =
      ∑ n ∈ Finset.Ioc 0 U, weight n := by
    by_cases h : L ≤ U
    · exact sum_Ioc_consecutive weight (Nat.zero_le L) h
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge h), sum_empty, add_zero]
      symm
      refine sum_subset (Finset.Ioc_subset_Ioc_right (le_of_not_ge h)) fun n hn hnu ↦ ?_
      have hnU : U < n := lt_of_not_ge fun hle ↦ hnu (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, hle⟩)
      simp [weight, count, Nat.div_eq_of_lt hnU]
  have centered :
      (∑ n ∈ (Finset.Ioc 0 L).filter (·.Coprime q), (μ n : ℝ) * (count (U / n) - main / n)) =
        (∑ n ∈ Finset.Ioc 0 L, weight n) -
          main * ∑ n ∈ (Finset.Ioc 0 L).filter (·.Coprime q), (μ n : ℝ) / n := by
    rw [mul_sum, sum_filter (p := (·.Coprime q)) (f := fun n ↦ main * ((μ n : ℝ) / n)),
      ← sum_sub_distrib,
      sum_filter (p := (·.Coprime q)) (f := fun n ↦ (μ n : ℝ) * (count (U / n) - main / n))]
    refine sum_congr rfl fun n _ ↦ ?_
    unfold weight
    split_ifs <;> ring
  rw [centered, sum_filter (p := (·.Coprime q)) (f := fun n ↦ (μ n : ℝ) * count (U / n))]
  change _ = -(∑ n ∈ Finset.Ioc L U, weight n) - _
  linarith

/-- At each finite product, the rough harmonic counting measure and its rough
Möbius inverse convolve to the unit coefficient. -/
private theorem sum_coprime_moebius_harmonic_antidiagonal (q r : ℕ) :
    (∑ z ∈ r.divisorsAntidiagonal,
      if z.1.Coprime q ∧ z.2.Coprime q then (μ z.1 : ℝ) / z.1 / z.2 else 0) =
      if r = 1 then 1 else 0 := by
  calc
    _ = ∑ z ∈ r.divisorsAntidiagonal, (if r.Coprime q then (μ z.1 : ℝ) else 0) / r := by
      refine sum_congr rfl fun z hz ↦ ?_
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hz).1
      simp only [← Nat.coprime_mul_iff_left, hprod]
      split_ifs with h
      · rw [div_div, ← Nat.cast_mul, hprod]
      · simp
    _ = ((∑ z ∈ r.divisorsAntidiagonal, if r.Coprime q then μ z.1 else 0 : ℤ) : ℝ) / r := by
      rw [← Finset.sum_div, Int.cast_sum]
      refine congrArg (· / (r : ℝ)) ?_
      refine sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    _ = _ := by
      rw [sum_ite_irrel, sum_const_zero, Nat.sum_divisorsAntidiagonal (fun a _ ↦ μ a),
        ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      by_cases h : r = 1 <;> simp [h]

/-- Restricting the rough harmonic convolution to a product prefix evaluates a
test at the unit when the prefix contains it. For the smooth source gate
in the rational comparison on pp. 519–520, the test is its shifted lag
profile as a function of the product. -/
theorem sum_coprime_moebius_harmonic_prefix (q U : ℕ) (η : ℕ → ℝ) :
    (∑ r ∈ Finset.Ioc 0 U, ∑ z ∈ r.divisorsAntidiagonal,
      if z.1.Coprime q ∧ z.2.Coprime q then (μ z.1 : ℝ) / z.1 / z.2 * η r else 0) =
      if 0 < U then η 1 else 0 := by
  calc
    _ = ∑ r ∈ Finset.Ioc 0 U, (if r = 1 then 1 else 0) * η r := by
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← sum_coprime_moebius_harmonic_antidiagonal q r, sum_mul]
      refine sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    _ = ∑ r ∈ Finset.Ioc 0 U, if r = 1 then η r else 0 := by
      refine sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    _ = _ := by
      rw [sum_ite_eq']
      simp [Nat.succ_le_iff]

end CenteredPrimeCoefficients

section LogWidthAnnulus

/-- At the two faces of an input annulus, dilation subtracts the rescaled
width profile. Integration with the logarithmic width measure leaves the
profile on the interval between the two scales. -/
theorem integral_div_dilation_sub_eq_integral_Ioc (f : ℝ → ℝ)
    {a c : ℝ} (ha : 0 < a) (hc : 1 ≤ c)
    (hf : IntegrableOn (fun x ↦ f x / x) (Set.Ioi a)) :
    (∫ x in Set.Ioi a, (f x - f (c * x)) / x) =
      ∫ x in Set.Ioc a (c * a), f x / x := by
  let g (x : ℝ) := f x / x
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hac : a ≤ c * a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc ha.le
  have htail : IntegrableOn g (Set.Ioi (c * a)) :=
    hf.mono_set (Set.Ioi_subset_Ioi hac)
  have hcInt := (integrableOn_Ioi_comp_mul_left_iff g a hcpos).mpr htail
  have hscale : (∫ x in Set.Ioi a, c * g (c * x)) = ∫ x in Set.Ioi (c * a), g x := by
    rw [integral_const_mul]
    exact integral_comp_mul_left_Ioi' g a hcpos
  have hsplit := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set (show Set.Ioc a (c * a) ⊆ Set.Ioi a from fun _ hx ↦ hx.1)) htail
  rw [Set.Ioc_union_Ioi_eq_Ioi hac] at hsplit
  calc
    _ = ∫ x in Set.Ioi a, (g x - c * g (c * x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hxpos : 0 < x := ha.trans hx
      dsimp [g]
      field_simp [hxpos.ne', hcpos.ne']
    _ = _ := by
      rw [integral_sub hf (hcInt.const_mul c), hscale, hsplit, add_sub_cancel_right]

end LogWidthAnnulus

section VerticalBoundaryDecay

open Filter Complex.HadamardThreeLines
open scoped Topology

/-- Subexponential bounds on the left boundary and exponential decay on the
right propagate decay to every fixed point inside the strip. This is the
vertical-line criterion for the analytic one-row comparison on pp. 519–520. -/
theorem tendsto_zero_of_subexponential_vertical_boundary
    (f : ℕ → ℂ → ℂ) (scale : ℕ → ℝ) {a b c : ℝ} (hc : 0 < c)
    (hscale : Tendsto scale atTop atTop)
    (hhol : ∀ n, DiffContOnCl ℂ (f n) (verticalStrip a b))
    (hbounded : ∀ n, BddAbove ((norm ∘ f n) '' verticalClosedStrip a b))
    (hleft : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ z : ℂ, z.re = a → ‖f n z‖ ≤ Real.exp (ε * scale n))
    (hright : ∀ᶠ n in atTop, ∀ z : ℂ, z.re = b → ‖f n z‖ ≤ Real.exp (-c * scale n))
    {w : ℂ} (hwa : a < w.re) (hwb : w.re < b) :
    Tendsto (fun n ↦ f n w) atTop (𝓝 0) := by
  let t := (w.re - a) / (b - a)
  have hab := hwa.trans hwb
  have htpos : 0 < t := div_pos (sub_pos.mpr hwa) (sub_pos.mpr hab)
  have htlt : t < 1 := (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)
  let ε := c * t / 2
  have hε : 0 < ε := div_pos (mul_pos hc htpos) zero_lt_two
  have hbound : ∀ᶠ n in atTop, ‖f n w‖ ≤ Real.exp (-ε * scale n) := by
    filter_upwards [hleft ε hε, hright, hscale.eventually (eventually_ge_atTop (0 : ℝ))]
      with n hleftn hrightn hscalen
    have h := norm_le_interp_of_mem_verticalClosedStrip' hab
      (show w ∈ verticalClosedStrip a b from ⟨hwa.le, hwb.le⟩) (hhol n) (hbounded n)
      (fun z hz ↦ hleftn z hz) (fun z hz ↦ hrightn z hz)
    change ‖f n w‖ ≤ (Real.exp (ε * scale n)) ^ (1 - t) *
      (Real.exp (-c * scale n)) ^ t at h
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h
    apply h.trans
    apply Real.exp_le_exp.mpr
    have htε : (1 - t) * ε ≤ ε :=
      mul_le_of_le_one_left hε.le (sub_le_self 1 htpos.le)
    have hcoef : ε * (1 - t) - c * t ≤ -ε := by
      rw [mul_comm ε]
      dsimp [ε] at *
      linarith
    calc
      _ = (ε * (1 - t) - c * t) * scale n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hscalen
  have hdecay : Tendsto (fun n ↦ Real.exp (-ε * scale n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hscale.const_mul_atTop_of_neg (neg_neg_of_pos hε))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hdecay

end VerticalBoundaryDecay

section GaussianEdgePeak

open Filter
open scoped Topology

/-- A rescaled local profile with an integrable Gaussian bound contributes its Gaussian
mass to the normalized integral. This is the local integration step for a zero on the
closed edge of the strip in the comparison on pp. 519–520. -/
theorem tendsto_scaled_integral_of_local_gaussian
    (scale : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (center amplitude rate bound boundRate : ℝ)
    (hscale : ∀ n, 0 < scale n) (hboundRate : 0 < boundRate)
    (hf : ∀ n, Measurable (f n))
    (hbound : ∀ n x, ‖f n (center + x / scale n)‖ ≤
      bound * Real.exp (-boundRate * x ^ 2))
    (hlim : ∀ x, Tendsto (fun n ↦ f n (center + x / scale n)) atTop
      (𝓝 (amplitude * Real.exp (-rate * x ^ 2)))) :
    Tendsto (fun n ↦ scale n * ∫ v : ℝ, f n v) atTop
      (𝓝 (amplitude * √(Real.pi / rate))) := by
  let profile (n : ℕ) (x : ℝ) := f n (center + x / scale n)
  have hmeas (n : ℕ) : AEStronglyMeasurable (profile n) volume :=
    ((hf n).comp (by fun_prop)).aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence
    (fun x : ℝ ↦ bound * Real.exp (-boundRate * x ^ 2)) hmeas
    ((integrable_exp_neg_mul_sq hboundRate).const_mul bound)
    (fun n ↦ ae_of_all _ (hbound n)) (ae_of_all _ hlim)
  have hintegral (n : ℕ) :
      (∫ x : ℝ, profile n x) = scale n * ∫ v : ℝ, f n v := by
    calc
      _ = |scale n| • ∫ t : ℝ, f n (center + t) :=
        Measure.integral_comp_div (fun t : ℝ ↦ f n (center + t)) (scale n)
      _ = _ := by
        rw [abs_of_pos (hscale n), smul_eq_mul, integral_add_left_eq_self]
  simpa only [hintegral, integral_const_mul, integral_gaussian] using h

end GaussianEdgePeak

section TaperMoments

/-- Averaging translates against a probability measure preserves the first moment
of a real profile of mass zero. This applies to the primitive of a pole-killing
packet when the distributional derivative of the taper is the averaging measure. -/
theorem integral_translate_average_zero_and_mul_eq
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (J : ℝ → ℝ)
    (hJ : Integrable J) (hMoment : Integrable (fun x ↦ x * J x))
    (hzero : ∫ x, J x = 0)
    (hprod : Integrable (fun p : ℝ × ℝ ↦ J (p.1 - p.2)) (volume.prod ν))
    (hprodMoment : Integrable (fun p : ℝ × ℝ ↦ p.1 * J (p.1 - p.2)) (volume.prod ν)) :
    (∫ x, ∫ s, J (x - s) ∂ν) = 0 ∧
      (∫ x, x * ∫ s, J (x - s) ∂ν) = ∫ x, x * J x := by
  constructor
  · have hshift (s : ℝ) : (∫ x, J (x - s)) = 0 := by
      simpa only [sub_eq_add_neg, hzero] using
        (integral_add_right_eq_self (μ := volume) J (-s))
    calc
      _ = ∫ s, ∫ x, J (x - s) ∂volume ∂ν := integral_integral_swap hprod
      _ = _ := by simp_rw [hshift, integral_zero]
  · have hshift (s : ℝ) : (∫ x, x * J (x - s)) = ∫ x, x * J x := by
      calc
        _ = ∫ x, (x + s) * J x := by
          simpa [sub_eq_add_neg, add_assoc] using
            (integral_add_right_eq_self (μ := volume) (fun x ↦ (x + s) * J x) (-s))
        _ = _ := by
          simp_rw [add_mul]
          rw [integral_add hMoment (hJ.const_mul s), integral_const_mul, hzero, mul_zero,
            add_zero]
    calc
      _ = ∫ x, ∫ s, x * J (x - s) ∂ν := by simp_rw [integral_const_mul]
      _ = ∫ s, ∫ x, x * J (x - s) ∂volume ∂ν :=
        integral_integral_swap hprodMoment
      _ = _ := by simp_rw [hshift]; simp

/-- A nonzero first moment of a mass-zero profile supported in a symmetric interval
forces positive mass. Applying the same bound to the negated profile forces
negative mass as well. -/
theorem abs_integral_mul_le_two_mul_integral_positive_part_of_support
    (f : ℝ → ℝ) (hf : Integrable f) (hzero : ∫ x, f x = 0)
    {R : ℝ} (hsupport : ∀ x ∉ Icc (-R) R, f x = 0) :
    |∫ x, x * f x| ≤ 2 * R * ∫ x, max (f x) 0 := by
  have hpoint (x : ℝ) : |x * f x| ≤ R * |f x| := by
    by_cases hx : x ∈ Icc (-R) R
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hx) (abs_nonneg _)
    · rw [hsupport x hx, mul_zero, abs_zero, mul_zero]
  have hmajorant : Integrable (fun x ↦ R * |f x|) := hf.abs.const_mul R
  have hmoment : Integrable (fun x ↦ x * f x) := by
    refine hmajorant.mono' (continuous_id.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hpoint x
  have hpos : Integrable (fun x ↦ max (f x) 0) := hf.sup (integrable_zero ℝ ℝ volume)
  have habs : (∫ x, |f x|) = 2 * ∫ x, max (f x) 0 := by
    have hdecomp (x : ℝ) : |f x| = 2 * max (f x) 0 - f x := by
      by_cases hx : 0 ≤ f x
      · rw [abs_of_nonneg hx, max_eq_left hx]
        ring
      · rw [abs_of_nonpos (not_le.mp hx).le, max_eq_right (not_le.mp hx).le]
        ring
    simp_rw [hdecomp]
    rw [integral_sub (hpos.const_mul 2) hf, integral_const_mul, hzero, sub_zero]
  calc
    _ ≤ ∫ x, |x * f x| := by simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (fun x : ℝ ↦ x * f x) (μ := volume))
    _ ≤ ∫ x, R * |f x| := integral_mono hmoment.abs hmajorant hpoint
    _ = _ := by rw [integral_const_mul, habs]; ring

end TaperMoments

section CutoffBand

/-- Mass at positive delay gives a quantitative bound on the difference
between a unit atom and the Laplace transform of a causal probability measure. -/
theorem measureReal_Ici_mul_one_sub_exp_le_norm_sub_laplace
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (z : ℂ) (hz : 0 ≤ z.re) (r : ℝ) :
    ν.real (Ici r) * (1 - Real.exp (-z.re * r)) ≤
      ‖1 - ∫ x, Complex.exp (-z * (x : ℂ)) ∂ν‖ := by
  let f (x : ℝ) : ℂ := Complex.exp (-z * (x : ℂ))
  have hf_norm (x : ℝ) : ‖f x‖ = Real.exp (-z.re * x) := by
    simp [f, Complex.norm_exp, Complex.mul_re]
  have hf : Integrable f ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hν] with x hx
    rw [hf_norm]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hz hx])
  have hg : Integrable (fun x ↦ 1 - ‖f x‖) ν := (integrable_const 1).sub hf.norm
  let c := 1 - Real.exp (-z.re * r)
  have hc : Integrable ((Ici r).indicator (fun _ : ℝ ↦ c)) ν :=
    (integrable_const c).indicator measurableSet_Ici
  calc
    _ = ∫ x, (Ici r).indicator (fun _ : ℝ ↦ c) x ∂ν := by
      rw [integral_indicator_const c measurableSet_Ici, smul_eq_mul]
    _ ≤ ∫ x, 1 - ‖f x‖ ∂ν := by
      apply integral_mono_ae hc hg
      filter_upwards [hν] with x hx
      rw [hf_norm]
      by_cases hxr : x ∈ Ici r
      · rw [indicator_of_mem hxr]
        exact sub_le_sub_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hxr (neg_nonpos.mpr hz))) 1
      · rw [indicator_of_notMem hxr]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hz hx]))
    _ = 1 - ∫ x, ‖f x‖ ∂ν := by rw [integral_sub (integrable_const 1) hf.norm]; simp
    _ ≤ 1 - ‖∫ x, f x ∂ν‖ := sub_le_sub_left (norm_integral_le_integral_norm _) 1
    _ ≤ _ := by
      simpa only [norm_one] using (norm_sub_norm_le (1 : ℂ) (∫ x, f x ∂ν))

/-- Real integration by parts on the band between two sharp cutoffs. The two
endpoints and the derivative of the band weight are the Stieltjes terms in
the causal inverse for the full packet. -/
theorem integral_cutoff_band_mul_translated_derivative
    (G G' : ℝ → ℝ) (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (a c u k : ℝ) :
    (∫ x in a..c, G x * (k * G (u + c - x) - G' (u + c - x))) =
      G c * G u - G a * G (u + c - a) -
        ∫ x in a..c, (G' x - k * G x) * G (u + c - x) := by
  let V (x : ℝ) := G (u + c - x)
  let V' (x : ℝ) := -G' (u + c - x)
  have hD (x : ℝ) : HasDerivAt V (V' x) x := by
    have harg : HasDerivAt (fun y : ℝ ↦ u + c - y) (-1) x :=
      (hasDerivAt_id x).const_sub (u + c)
    convert (hG (u + c - x)).comp x harg using 1 <;> simp [V, V', Function.comp_def]
  have hcontG : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  have hcontV : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hD x).continuousAt
  have hcontV' : Continuous V' := by dsimp [V']; fun_prop
  have hleft : Continuous (fun x ↦ G x * (k * V x + V' x)) :=
    hcontG.mul ((hcontV.const_mul k).add hcontV')
  have hright : Continuous (fun x ↦ (G' x - k * G x) * V x) :=
    (hG'.sub (hcontG.const_mul k)).mul hcontV
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hcontG.continuousOn hcontV.continuousOn (fun x _ ↦ hG x) (fun x _ ↦ hD x)
    (hG'.intervalIntegrable a c) (hcontV'.intervalIntegrable a c)
  have hsplit (x : ℝ) : G' x * V x + G x * V' x =
      G x * (k * V x + V' x) + (G' x - k * G x) * V x := by ring
  simp_rw [hsplit] at hparts
  rw [intervalIntegral.integral_add (hleft.intervalIntegrable a c)
    (hright.intervalIntegrable a c)] at hparts
  simpa only [V, V', ← sub_eq_add_neg, add_sub_cancel_right] using (eq_sub_of_add_eq hparts)

end CutoffBand

section BinarySubmean

/-- A bounded nonnegative submean profile vanishes if repeating one branch
reaches zero within a uniformly bounded number of steps. -/
theorem eq_zero_of_bddAbove_binary_submean_of_iterate_left_zero
    {X : Type*} [Nonempty X] (f : X → ℝ) (left right : X → X) (n : ℕ)
    (hbound : BddAbove (Set.range f)) (hpos : ∀ x, 0 ≤ f x)
    (hmean : ∀ x, f x ≤ (f (left x) + f (right x)) / 2)
    (hstop : ∀ x, f ((left^[n]) x) = 0) : f = 0 := by
  let M := sSup (Set.range f)
  have hM (x : X) : f x ≤ M := le_csSup hbound (Set.mem_range_self x)
  have hhalf (x : X) : f x ≤ (f (left x) + M) / 2 := by
    exact (hmean x).trans (by linarith [hM (right x)])
  have hiter (k : ℕ) (x : X) :
      f x ≤ (1 / 2 : ℝ)^k * f ((left^[k]) x) + (1 - (1 / 2 : ℝ)^k) * M := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
        calc
          _ ≤ (f (left x) + M) / 2 := hhalf x
          _ ≤ ((1 / 2 : ℝ)^k * f ((left^[k]) (left x)) +
              (1 - (1 / 2 : ℝ)^k) * M + M) / 2 := by linarith [ih (left x)]
          _ = _ := by rw [Function.iterate_succ_apply, pow_succ]; ring
  have htight : M ≤ (1 - (1 / 2 : ℝ)^n) * M := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨x, rfl⟩
    simpa [hstop x] using hiter n x
  have hm : M ≤ 0 := by
    have hprod : (1 / 2 : ℝ)^n * M ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod (by positivity)
  funext x
  exact le_antisymm ((hM x).trans hm) (hpos x)

end BinarySubmean

section PositiveAbelPrefix

open scoped ENNReal

private theorem lintegral_abelDensity_Ioi {e : ℝ} (he : 0 < e) (t : ℝ) :
    (∫⁻ u in Ioi t, ENNReal.ofReal (e * Real.exp (-e * u))) =
      ENNReal.ofReal (Real.exp (-e * t)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos he) t).const_mul e)
    (ae_of_all _ fun _ ↦ mul_nonneg he.le (Real.exp_nonneg _))]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos he)]
  congr 1
  field_simp

/-- The exponentially weighted mass of the prefixes of a positive profile equals its
Abel transform. The identity applies before assuming that either integral is finite. -/
theorem lintegral_exp_neg_mul_prefix_Ioi (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {e : ℝ} (he : 0 < e) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (e * Real.exp (-e * u)) *
      ∫⁻ t in Ioc (0 : ℝ) u, f t) =
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-e * t)) * f t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let weight (u : ℝ) := ENNReal.ofReal (e * Real.exp (-e * u))
  have hw : Measurable weight := by unfold weight; fun_prop
  let kernel (u t : ℝ) := if t ≤ u then weight u * f t else 0
  have hm : Measurable (Function.uncurry kernel) := by
    change Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then weight p.1 * f p.2 else 0)
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((hw.comp measurable_fst).mul (hf.comp measurable_snd)) measurable_const
  have htail (t : ℝ) : (∫⁻ u in Ici t, weight u) = ENNReal.ofReal (Real.exp (-e * t)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact lintegral_abelDensity_Ioi he t
  change (∫⁻ u, weight u * ∫⁻ t in Ioc (0 : ℝ) u, f t ∂volume ∂μ) =
    ∫⁻ t, ENNReal.ofReal (Real.exp (-e * t)) * f t ∂μ
  calc
    _ = ∫⁻ u, ∫⁻ t, kernel u t ∂μ ∂μ := by
      apply lintegral_congr
      intro u
      have hcut : (fun t ↦ kernel u t) = (Iic u).indicator (fun t ↦ weight u * f t) := by
        ext t
        by_cases ht : t ≤ u <;> simp [kernel, Set.indicator, ht]
      rw [hcut, lintegral_indicator measurableSet_Iic]
      rw [show μ.restrict (Iic u) = volume.restrict (Ioc 0 u) by
        dsimp [μ]
        rw [Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]]
      rw [lintegral_const_mul _ hf]
    _ = ∫⁻ t, ∫⁻ u, kernel u t ∂μ ∂μ := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      change (∫⁻ u, kernel u t ∂μ) = ENNReal.ofReal (Real.exp (-e * t)) * f t
      have hcut : (fun u ↦ kernel u t) = (Ici t).indicator (fun u ↦ weight u * f t) := by
        ext u
        by_cases hu : t ≤ u <;> simp [kernel, Set.indicator, hu]
      rw [hcut, lintegral_indicator measurableSet_Ici]
      rw [show μ.restrict (Ici t) = volume.restrict (Ici t) by
        exact Measure.restrict_restrict_of_subset
          (fun u hu ↦ (mem_Ioi.mp ht).trans_le (mem_Ici.mp hu))]
      rw [lintegral_mul_const _ hw, htail]

/-- A linear bound on the mass of each positive prefix bounds the corresponding Abel mean.
The intercept is multiplied by the Abel parameter and the slope is unchanged. -/
theorem ofReal_mul_lintegral_exp_neg_mul_le_of_prefix
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) {e C L : ℝ} (he : 0 < e)
    (hprefix : ∀ u > 0, (∫⁻ t in Ioc (0 : ℝ) u, f t) ≤
      ENNReal.ofReal C + ENNReal.ofReal L * ENNReal.ofReal u) :
    ENNReal.ofReal e * (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-e * t)) * f t) ≤
      ENNReal.ofReal e * ENNReal.ofReal C + ENNReal.ofReal L := by
  let weight (u : ℝ) := ENNReal.ofReal (e * Real.exp (-e * u))
  have hw : Measurable weight := by unfold weight; fun_prop
  have hmass : (∫⁻ u in Ioi (0 : ℝ), weight u) = 1 := by
    simpa [weight] using lintegral_abelDensity_Ioi he 0
  have hexp : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-e * u))) =
      ENNReal.ofReal e⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _), integral_exp_mul_Ioi (neg_neg_of_pos he)]
    simp [div_eq_mul_inv]
  have hlinear : (∫⁻ u in Ioi (0 : ℝ), weight u * ENNReal.ofReal u) =
      ENNReal.ofReal e⁻¹ := by
    have h := lintegral_exp_neg_mul_prefix_Ioi (fun _ ↦ (1 : ℝ≥0∞)) measurable_const he
    simpa [weight, setLIntegral_const, Real.volume_Ioc] using h.trans (by simpa using hexp)
  rw [← lintegral_exp_neg_mul_prefix_Ioi f hf he]
  change ENNReal.ofReal e * (∫⁻ u in Ioi (0 : ℝ), weight u * ∫⁻ t in Ioc 0 u, f t) ≤ _
  calc
    _ ≤ ENNReal.ofReal e * ∫⁻ u in Ioi (0 : ℝ),
        weight u * (ENNReal.ofReal C + ENNReal.ofReal L * ENNReal.ofReal u) := by
      refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
      exact ae_restrict_of_forall_mem measurableSet_Ioi
        (fun u hu ↦ mul_le_mul' le_rfl (hprefix u hu))
    _ = _ := by
      have hdis (u : ℝ) : weight u * (ENNReal.ofReal C + ENNReal.ofReal L * ENNReal.ofReal u) =
          ENNReal.ofReal C * weight u + ENNReal.ofReal L * (weight u * ENNReal.ofReal u) := by
        rw [mul_add]
        ac_rfl
      simp_rw [hdis]
      rw [lintegral_add_left (f := fun u ↦ ENNReal.ofReal C * weight u)
        (measurable_const.mul hw) (fun u ↦ ENNReal.ofReal L * (weight u * ENNReal.ofReal u)),
        lintegral_const_mul _ hw, lintegral_const_mul (f := fun u ↦ weight u * ENNReal.ofReal u) _ (hw.mul (by fun_prop)),
        hmass, hlinear, mul_one, mul_add]
      congr 1
      calc
        _ = ENNReal.ofReal L * (ENNReal.ofReal e * ENNReal.ofReal e⁻¹) := by ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul he.le, mul_inv_cancel₀ he.ne', ENNReal.ofReal_one, mul_one]

end PositiveAbelPrefix

section ForwardAbel

open scoped ENNReal

/-- A nonnegative forward shift on the positive half-line costs only its
exponential weight. The translated integration interval stays in the half-line. -/
theorem lintegral_exp_neg_mul_forwardShift_Ioi_le
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (s d : ℝ) (hd : 0 ≤ d) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) * f (t + d)) ≤
      ENNReal.ofReal (Real.exp (s * d)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) * f t := by
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (-s * t)) * f t
  have hw : Measurable w := (by fun_prop : Measurable (fun t : ℝ ↦
    ENNReal.ofReal (Real.exp (-s * t)))).mul hf
  let shift (t : ℝ) := t + d
  have hpreimage : shift ⁻¹' Ioi d = Ioi (0 : ℝ) := by
    ext t
    simp [shift]
  have hpreserving : MeasurePreserving shift volume volume :=
    measurePreserving_add_right volume d
  have hrestrict := hpreserving.restrict_preimage (s := Ioi d) measurableSet_Ioi
  rw [hpreimage] at hrestrict
  have hsplit (t : ℝ) : ENNReal.ofReal (Real.exp (-s * t)) * f (t + d) =
      ENNReal.ofReal (Real.exp (s * d)) * w (shift t) := by
    dsimp [w, shift]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [show s * d + -s * (t + d) = -s * t by ring]
  simp_rw [hsplit]
  have hcomp : Measurable (fun t ↦ w (shift t)) := hw.comp hpreserving.measurable
  have hpush : (∫⁻ t in Ioi (0 : ℝ), w (shift t)) = ∫⁻ t in Ioi d, w t :=
    hrestrict.lintegral_comp hw
  rw [lintegral_const_mul _ hcomp, hpush]
  exact mul_le_mul' le_rfl
    (lintegral_mono' (Measure.restrict_mono_set _ (Ioi_subset_Ioi hd)) le_rfl)

/-- Averaging forward shifts against a positive measure costs only its
exponential moment in the Abel integral. -/
theorem lintegral_exp_neg_mul_forwardAverage_Ioi_le
    (ν : Measure ℝ) [SFinite ν] (hν : ∀ᵐ d ∂ν, 0 ≤ d)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (s : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) *
        ∫⁻ d, f (t + d) ∂ν) ≤
      (∫⁻ d, ENNReal.ofReal (Real.exp (s * d)) ∂ν) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * t)) * f t := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let w (t : ℝ) := ENNReal.ofReal (Real.exp (-s * t))
  have hw : Measurable w := by unfold w; fun_prop
  have hprod : Measurable (fun p : ℝ × ℝ ↦ w p.1 * f (p.1 + p.2)) :=
    (hw.comp measurable_fst).mul (hf.comp (by fun_prop))
  change (∫⁻ t, w t * ∫⁻ d, f (t + d) ∂ν ∂μ) ≤ _
  calc
    _ = ∫⁻ t, ∫⁻ d, w t * f (t+d) ∂ν ∂μ := by
      apply lintegral_congr
      intro t
      have hcomp : Measurable (fun d ↦ f (t + d)) := hf.comp (by fun_prop)
      exact (lintegral_const_mul _ hcomp).symm
    _ = ∫⁻ d, ∫⁻ t, w t * f (t+d) ∂μ ∂ν :=
      lintegral_lintegral_swap hprod.aemeasurable
    _ ≤ ∫⁻ d, ENNReal.ofReal (Real.exp (s*d)) * ∫⁻ t, w t * f t ∂μ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hν] with d hd
      exact lintegral_exp_neg_mul_forwardShift_Ioi_le f hf s d hd
    _ = _ := by rw [lintegral_mul_const _ (by fun_prop)]

/-- A positive average is dominated on its negative side by the average of
the input negative parts. -/
theorem ofReal_negativePart_integral_le_lintegral (ν : Measure ℝ)
    (f : ℝ → ℝ) (hf : Integrable f ν) :
    ENNReal.ofReal (max (-(∫ x, f x ∂ν)) 0) ≤
      ∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂ν := by
  let fneg (x : ℝ) := max (-f x) 0
  have hp : Integrable fneg ν := hf.neg.sup (integrable_zero ℝ ℝ ν)
  have hpos (x : ℝ) : 0 ≤ fneg x := le_max_right _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ hpos)]
  apply ENNReal.ofReal_le_ofReal
  apply max_le _ (integral_nonneg hpos)
  rw [← integral_neg]
  exact integral_mono hf.neg hp (fun _ ↦ le_max_left _ _)

/-- A forward positive majorant transfers the negative-part Abel integral,
including integrability at the receiving end. -/
theorem integrableOn_and_integral_negativeAbel_le_of_forward_majorant
    (ν : Measure ℝ) [SFinite ν] (hν : ∀ᵐ d ∂ν, 0 ≤ d)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (s K : ℝ) (hK : 0 ≤ K)
    (hweight : (∫⁻ d, ENNReal.ofReal (Real.exp (s*d)) ∂ν) ≤ ENNReal.ofReal K)
    (hdom : ∀ t > 0, ENNReal.ofReal (max (-g t) 0) ≤
      ∫⁻ d, ENNReal.ofReal (max (-f (t+d)) 0) ∂ν)
    (hfi : IntegrableOn (fun t ↦ Real.exp (-s*t) * max (-f t) 0) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s*t) * max (-g t) 0) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-s*t) * max (-g t) 0) ≤
        K * ∫ t in Ioi (0 : ℝ), Real.exp (-s*t) * max (-f t) 0 := by
  let F (t : ℝ) := Real.exp (-s*t) * max (-f t) 0
  let G (t : ℝ) := Real.exp (-s*t) * max (-g t) 0
  have hF (t : ℝ) : 0 ≤ F t := mul_nonneg (Real.exp_nonneg _) (le_max_right ..)
  have hG (t : ℝ) : 0 ≤ G t := mul_nonneg (Real.exp_nonneg _) (le_max_right ..)
  have hmajor : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G t)) ≤
      ENNReal.ofReal K * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F t) := by
    simp only [F, G, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s*t)) *
          ∫⁻ d, ENNReal.ofReal (max (-f (t+d)) 0) ∂ν := by
        apply lintegral_mono_ae
        exact ae_restrict_of_forall_mem measurableSet_Ioi
          (fun t ht ↦ mul_le_mul' le_rfl (hdom t ht))
      _ ≤ _ := (lintegral_exp_neg_mul_forwardAverage_Ioi_le ν hν
        (fun t ↦ ENNReal.ofReal (max (-f t) 0)) (by fun_prop) s).trans
          (mul_le_mul' hweight le_rfl)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hF),
    ← ENNReal.ofReal_mul hK] at hmajor
  have hGi : IntegrableOn G (Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable (by dsimp [G]; fun_prop)
      (ae_of_all _ hG)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmajor)
  refine ⟨hGi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG)] at hmajor
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (integral_nonneg hF))).mp hmajor

end ForwardAbel

section CausalPrefixNorm

open scoped ENNReal

/-- A finite sum of nonnegative delays acts on a left half-line with the
usual sum-of-coefficient-norms bound. The same left cutoff can be used
on the input and output in the rough-ideal comparison on pp. 519–520. -/
theorem eLpNorm_finset_causal_shift_Iic_le {ι : Type*}
    (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    (s : Finset ι) (c : ι → ℂ) (delay : ι → ℝ) (U : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f (μ.restrict (Iic U)))
    (hdelay : ∀ i ∈ s, 0 ≤ delay i) :
    eLpNorm (∑ i ∈ s, c i • (f ∘ fun x ↦ x - delay i)) p
        (μ.restrict (Iic U)) ≤
      (∑ i ∈ s, ‖c i‖ₑ) * eLpNorm f p (μ.restrict (Iic U)) := by
  refine (eLpNorm_sum_le hp).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [eLpNorm_const_smul]
  gcongr
  let shift (x : ℝ) := x - delay i
  have hpreimage : shift ⁻¹' Iic (U - delay i) = Iic U := by
    ext x
    simp [shift]
  have hshift : MeasurePreserving shift μ μ := by
    simpa [shift, sub_eq_add_neg] using
      measurePreserving_add_right μ (-delay i)
  have hrestrict := hshift.restrict_preimage (s := Iic (U - delay i)) measurableSet_Iic
  rw [hpreimage] at hrestrict
  have hμ : μ.restrict (Iic (U - delay i)) ≤
      μ.restrict (Iic U) :=
    μ.restrict_mono_set (Iic_subset_Iic.mpr (sub_le_self _ (hdelay i hi)))
  change eLpNorm (f ∘ shift) p (μ.restrict (Iic U)) ≤ _
  rw [eLpNorm_comp_measurePreserving (hf.mono_measure hμ) hrestrict]
  exact eLpNorm_mono_measure _ hμ

/-- The exponentially weighted product of two causally shifted profiles on a left half-line
is bounded by the unshifted weighted square. Each delay supplies its own half-power of the
exponential weight, as in the coprime-pair comparison on pp. 519–520. -/
theorem lintegral_weighted_causal_product_Iic_le
    (μ : Measure ℝ) [μ.IsAddHaarMeasure] (U rate s t : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫⁻ x in Iic U, ENNReal.ofReal (Real.exp (-rate * x)) *
        f (x - s) * f (x - t) ∂μ) ≤
      ENNReal.ofReal (Real.exp (-rate * (s + t) / 2)) *
        ∫⁻ x in Iic U, ENNReal.ofReal (Real.exp (-rate * x)) * f x ^ 2 ∂μ := by
  let w (x : ℝ) := ENNReal.ofReal (Real.exp (-rate * x / 2))
  let g (x : ℝ) := w x * f x
  have hw : Measurable w := by unfold w; fun_prop
  have hg : Measurable g := hw.mul hf
  have hw_mul (x y : ℝ) : w x * w y = w (x + y) := by
    dsimp [w]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hw_sq (x : ℝ) : w x ^ 2 = ENNReal.ofReal (Real.exp (-rate * x)) := by
    rw [pow_two, hw_mul]
    dsimp [w]
    congr 2
    ring
  have hshift (d : ℝ) (hd : 0 ≤ d) :
      (∫⁻ x in Iic U, g (x - d) ^ (2 : ℝ) ∂μ) ≤
        ∫⁻ x in Iic U, g x ^ (2 : ℝ) ∂μ := by
    let shift (x : ℝ) := x - d
    have hpreimage : shift ⁻¹' Iic (U - d) = Iic U := by
      ext x
      simp [shift]
    have hpreserving : MeasurePreserving shift μ μ := by
      simpa [shift, sub_eq_add_neg] using measurePreserving_add_right μ (-d)
    have hrestrict := hpreserving.restrict_preimage (s := Iic (U - d)) measurableSet_Iic
    rw [hpreimage] at hrestrict
    have heq := hrestrict.lintegral_comp (f := fun x ↦ g x ^ (2 : ℝ)) (by fun_prop)
    change (∫⁻ x in Iic U, g (shift x) ^ (2 : ℝ) ∂μ) ≤ _
    rw [heq]
    exact lintegral_mono' (μ.restrict_mono_set (Iic_subset_Iic.mpr (sub_le_self U hd))) le_rfl
  have hproduct (x : ℝ) :
      ENNReal.ofReal (Real.exp (-rate * x)) * f (x - s) * f (x - t) =
        w (s + t) * (g (x - s) * g (x - t)) := by
    rw [← hw_sq, pow_two]
    calc
      _ = (w s * w (x - s)) * (w t * w (x - t)) * f (x - s) * f (x - t) := by
        simp only [hw_mul, add_sub_cancel]
      _ = _ := by
        rw [← hw_mul]
        dsimp [g]
        ac_rfl
  have hdiag (x : ℝ) :
      g x ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (-rate * x)) * f x ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
    rw [show g x = w x * f x from rfl, mul_pow, hw_sq]
  simp_rw [hproduct]
  rw [lintegral_const_mul _ (by fun_prop)]
  change w (s + t) * _ ≤ w (s + t) * _
  refine mul_le_mul' le_rfl ?_
  calc
    _ ≤ (∫⁻ x in Iic U, g (x - s) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x in Iic U, g (x - t) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        (f := fun x ↦ g (x - s)) (g := fun x ↦ g (x - t))
        (hg.comp (by fun_prop)).aemeasurable (hg.comp (by fun_prop)).aemeasurable
    _ ≤ (∫⁻ x in Iic U, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x in Iic U, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul'
        (ENNReal.rpow_le_rpow (hshift s hs) (by norm_num))
        (ENNReal.rpow_le_rpow (hshift t ht) (by norm_num))
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / (2 : ℝ) + 1 / 2) = 1 by norm_num, ENNReal.rpow_one]
      simp_rw [hdiag]

/-- A finite family of causal two-delay perturbations has a weighted integral bound
by the tilted sum of coefficient norms times the diagonal mass. -/
theorem lintegral_weighted_finset_causal_product_Iic_le {ι : Type*}
    (μ : Measure ℝ) [μ.IsAddHaarMeasure] (U rate : ℝ)
    (indices : Finset ι) (c : ι → ℂ) (s t : ι → ℝ)
    (R : ι → ℝ → ℂ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hs : ∀ i ∈ indices, 0 ≤ s i) (ht : ∀ i ∈ indices, 0 ≤ t i)
    (hR : ∀ i ∈ indices, ∀ x : ℝ, ‖R i x‖ₑ ≤ f (x - s i) * f (x - t i)) :
    (∫⁻ x in Iic U, ENNReal.ofReal (Real.exp (-rate * x)) *
        ‖∑ i ∈ indices, c i * R i x‖ₑ ∂μ) ≤
      (∑ i ∈ indices, ‖c i‖ₑ * ENNReal.ofReal (Real.exp (-rate * (s i + t i) / 2))) *
        ∫⁻ x in Iic U, ENNReal.ofReal (Real.exp (-rate * x)) * f x ^ 2 ∂μ := by
  let w (x : ℝ) := ENNReal.ofReal (Real.exp (-rate * x))
  let majorant (i : ι) (x : ℝ) := w x * f (x - s i) * f (x - t i)
  have hmajorant (i : ι) : Measurable (majorant i) := by
    dsimp [majorant, w]
    fun_prop
  change (∫⁻ x in Iic U, w x * ‖∑ i ∈ indices, c i * R i x‖ₑ ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x in Iic U, ∑ i ∈ indices, ‖c i‖ₑ * majorant i x ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      calc
        _ ≤ w x * ∑ i ∈ indices, ‖c i * R i x‖ₑ :=
          mul_le_mul' le_rfl (eNorm_sum_le _ _)
        _ = ∑ i ∈ indices, w x * ‖c i * R i x‖ₑ := by rw [Finset.mul_sum]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [eNorm_mul]
          dsimp [majorant]
          calc
            _ ≤ w x * (‖c i‖ₑ * (f (x - s i) * f (x - t i))) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl (hR i hi x))
            _ = _ := by ac_rfl
    _ = ∑ i ∈ indices, ‖c i‖ₑ * ∫⁻ x in Iic U, majorant i x ∂μ := by
      rw [lintegral_finsetSum indices (f := fun i x ↦ ‖c i‖ₑ * majorant i x)
        (fun i _ ↦ measurable_const.mul (hmajorant i))]
      exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (hmajorant i)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl
        (lintegral_weighted_causal_product_Iic_le μ U rate (s i) (t i) f hf
          (hs i hi) (ht i hi))

end CausalPrefixNorm

section ResolventProduct

open scoped InnerProductSpace

/-- For a finite-dimensional Hilbert space, the modulus of the determinant of a
contraction is a lower bound for its least singular value. -/
theorem norm_det_mul_norm_le_norm_apply_of_contraction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (x : H) :
    ‖A.det‖ * ‖x‖ ≤ ‖A x‖ := by
  classical
  let S : H →L[ℂ] H := A.adjoint.comp A
  have hS : S.toLinearMap.IsSymmetric := by
    simpa only [S, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint] using
      (IsSelfAdjoint.star_mul_self A).isSymmetric
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  have hμ (i : Fin (Module.finrank ℂ H)) : μ i = ‖A (b i)‖ ^ 2 := by
    have h := A.apply_norm_sq_eq_inner_adjoint_right (b i)
    change ‖A (b i)‖ ^ 2 = RCLike.re ⟪b i, S (b i)⟫_ℂ at h
    have he : S (b i) = (μ i : ℂ) • b i := hS.apply_eigenvectorBasis rfl i
    rw [he, inner_smul_right] at h
    change ‖A (b i)‖ ^ 2 = ((μ i : ℂ) * ⟪b i, b i⟫_ℂ).re at h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    change ‖A (b i)‖ ^ 2 = μ i * RCLike.re ⟪b i, b i⟫_ℂ at h
    rw [inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow, mul_one] at h
    exact h.symm
  have hμ_nonneg i : 0 ≤ μ i := by rw [hμ]; positivity
  have hμ_le i : μ i ≤ 1 := by
    rw [hμ]
    have h := (A.le_opNorm (b i)).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
    rw [b.orthonormal.norm_eq_one i] at h
    nlinarith [norm_nonneg (A (b i))]
  have hdet : ‖A.det‖ ^ 2 = ∏ i, μ i := by
    have h := A.normDet_sq
    change ((A.toLinearMap.normDet ^ 2 : ℝ) : ℂ) = S.toLinearMap.det at h
    rw [A.toLinearMap.normDet_eq_norm_det, hS.det_eq_prod_eigenvalues rfl] at h
    change ((‖A.det‖ ^ 2 : ℝ) : ℂ) = ∏ i, (μ i : ℂ) at h
    have hcast : ((∏ i, μ i : ℝ) : ℂ) = ∏ i, (μ i : ℂ) :=
      map_prod Complex.ofRealHom μ Finset.univ
    rw [← hcast] at h
    exact Complex.ofReal_injective h
  have hprod i : (∏ j, μ j) ≤ μ i := by
    calc
      (∏ j, μ j) = (∏ j ∈ Finset.univ.erase i, μ j) * μ i :=
        (Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ i)).symm
      _ ≤ 1 * μ i := mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun j _ ↦ hμ_nonneg j) (fun j _ ↦ hμ_le j)) (hμ_nonneg i)
      _ = μ i := one_mul _
  have hnorm : ‖A x‖ ^ 2 = ∑ i, μ i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    rw [A.apply_norm_sq_eq_inner_adjoint_right]
    change RCLike.re ⟪x, S x⟫_ℂ = _
    rw [← b.sum_inner_mul_inner, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he : ⟪b i, S x⟫_ℂ = (μ i : ℂ) * ⟪b i, x⟫_ℂ := by
      rw [← b.repr_apply_apply, ← b.repr_apply_apply]
      exact hS.eigenvectorBasis_apply_self_apply rfl x i
    rw [he, ← mul_left_comm]
    change ((μ i : ℂ) * (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ)).re = _
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change μ i * RCLike.re (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = _
    rw [inner_mul_symm_re_eq_norm, norm_mul, norm_inner_symm (𝕜 := ℂ) x (b i), pow_two]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, hnorm, hdet, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hprod i) (sq_nonneg _)

/-- A real shift of an accretive resolvent is contractive when the shift is at most
twice the coefficient in its quadratic-form bound. -/
theorem norm_id_sub_smul_le_one_of_re_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (a κ : ℝ) (hκ : 0 ≤ κ) (hκa : κ ≤ 2 * a)
    (hR : ∀ y, a * ‖R y‖ ^ 2 ≤ (⟪y, R y⟫_ℂ).re) :
    ‖ContinuousLinearMap.id ℂ H - (κ : ℂ) • R‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  change ‖y - (κ : ℂ) • R y‖ ≤ ‖y‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right]
  change ‖y‖ ^ 2 - 2 * ((κ : ℂ) * ⟪y, R y⟫_ℂ).re + ‖(κ : ℂ) • R y‖ ^ 2 ≤ ‖y‖ ^ 2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ, mul_pow]
  have h₁ := mul_le_mul_of_nonneg_left (hR y) hκ
  have h₂ := mul_le_mul_of_nonneg_right hκa (sq_nonneg ‖R y‖)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hκ
  nlinarith only [h₁, h₃]

/-- A contraction whose adjoint preserves a dense family of finite spaces is
invertible if the determinants of the finite restrictions are bounded below.
The reciprocal lower bound controls the global inverse norm. -/
theorem exists_inverse_of_dense_adjoint_flags
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (hM : ‖M‖ ≤ 1) (E : ℕ → Submodule ℂ H)
    (hfinite : ∀ n, FiniteDimensional ℂ (E n))
    (hdense : Dense (⋃ n, (E n : Set H)))
    (hinv : ∀ n x, x ∈ E n → M.adjoint x ∈ E n)
    (C : ℝ≥0) (hdet : ∀ n, 1 ≤ (C : ℝ) * ‖(M.adjoint.restrict (hinv n)).det‖) :
    ∃ V : H →L[ℂ] H, V.comp M = ContinuousLinearMap.id ℂ H ∧
      M.comp V = ContinuousLinearMap.id ℂ H ∧ ‖V‖ ≤ C := by
  have hbound (n : ℕ) (x : E n) : ‖(x : H)‖ ≤ (C : ℝ) * ‖M.adjoint x‖ := by
    let : FiniteDimensional ℂ (E n) := hfinite n
    let : CompleteSpace (E n) := FiniteDimensional.completeSpace ℂ (E n)
    let A : E n →L[ℂ] E n := M.adjoint.restrict (hinv n)
    have hAc : ‖A‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro y
      change ‖M.adjoint (y : H)‖ ≤ 1 * ‖(y : H)‖
      have hMA : ‖M.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map M).trans_le hM
      exact (M.adjoint.le_opNorm (y : H)).trans
        (mul_le_mul_of_nonneg_right hMA (norm_nonneg _))
    have hAx : ‖A.det‖ * ‖x‖ ≤ ‖A x‖ :=
      norm_det_mul_norm_le_norm_apply_of_contraction A hAc x
    change ‖x‖ ≤ (C : ℝ) * ‖A x‖
    calc
      ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ ((C : ℝ) * ‖A.det‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hdet n) (norm_nonneg x)
      _ = (C : ℝ) * (‖A.det‖ * ‖x‖) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hAx C.coe_nonneg
  have hglobal (x : H) : ‖x‖ ≤ (C : ℝ) * ‖M.adjoint x‖ := by
    have hclosed : IsClosed {x : H | ‖x‖ ≤ (C : ℝ) * ‖M.adjoint x‖} :=
      isClosed_le continuous_norm (continuous_const.mul (M.adjoint.continuous.norm))
    have hsubset :
        (⋃ n, (E n : Set H)) ⊆ {x : H | ‖x‖ ≤ (C : ℝ) * ‖M.adjoint x‖} := by
      intro y hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
      exact hbound n ⟨y, hn⟩
    exact closure_minimal hsubset hclosed (hdense x)
  have hanti : AntilipschitzWith C M.adjoint := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    simpa only [dist_eq_norm, map_sub] using hglobal (x - y)
  have hDenseRange : DenseRange M.adjoint := by
    apply hdense.mono
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    let : FiniteDimensional ℂ (E n) := hfinite n
    let A : E n →L[ℂ] E n := M.adjoint.restrict (hinv n)
    have hAi : Function.Injective A := by
      intro y z h
      apply Subtype.ext
      apply hanti.injective
      exact congrArg Subtype.val h
    have hAs : Function.Surjective A := LinearMap.injective_iff_surjective.mp hAi
    obtain ⟨y, hy⟩ := hAs ⟨x, hn⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  have hsurj : Function.Surjective M.adjoint := by
    intro x
    change x ∈ Set.range M.adjoint
    rw [← (hanti.isClosed_range M.adjoint.uniformContinuous).closure_eq]
    exact hDenseRange x
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective M.adjoint
    (LinearMap.ker_eq_bot.mpr hanti.injective) (LinearMap.range_eq_top.mpr hsurj)
  let A : H →L[ℂ] H := e.symm
  have he : ∀ x, e x = M.adjoint x := fun x =>
    congrFun (ContinuousLinearEquiv.coeFn_ofBijective _ _ _) x
  have hA₁ : A.comp M.adjoint = ContinuousLinearMap.id ℂ H := by
    ext x
    change e.symm (M.adjoint x) = x
    rw [← he, e.symm_apply_apply]
  have hA₂ : M.adjoint.comp A = ContinuousLinearMap.id ℂ H := by
    ext x
    change M.adjoint (e.symm x) = x
    rw [← he, e.apply_symm_apply]
  refine ⟨A.adjoint, ?_, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_id] using congrArg ContinuousLinearMap.adjoint hA₂
  · simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_id] using congrArg ContinuousLinearMap.adjoint hA₁
  · rw [ContinuousLinearMap.adjoint.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
    intro x
    have h := hglobal (A x)
    change ‖A x‖ ≤ (C : ℝ) * ‖M.adjoint (A x)‖ at h
    have hx : M.adjoint (A x) = x := congrFun (congrArg DFunLike.coe hA₂) x
    rwa [hx] at h

open InnerProductSpace in
/-- For independent triangular dual rows, the adjoint preserves the span of their
Riesz representatives. Its determinant and trace are the product and sum of the conjugate
diagonal entries. -/
theorem exists_adjoint_restrict_det_trace_of_triangular_dual
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] [LinearOrder ι] (M : H →L[ℂ] H)
    (f : ι → H →L[ℂ] ℂ) (hf : LinearIndependent ℂ f)
    (μ : ι → ℂ) (a : ι → ι → ℂ)
    (htri : ∀ j, (f j).comp M = μ j • f j +
      ∑ i ∈ Finset.univ.filter (· < j), a j i • f i) :
    let V := Submodule.span ℂ (Set.range fun j => (toDual ℂ H).symm (f j))
    ∃ hV : ∀ x, x ∈ V → M.adjoint x ∈ V,
      (M.adjoint.restrict hV).det = (∏ j, star (μ j)) ∧
        LinearMap.trace ℂ V (M.adjoint.restrict hV).toLinearMap = ∑ j, star (μ j) := by
  classical
  intro V
  let v (j : ι) := (toDual ℂ H).symm (f j)
  have hvind : LinearIndependent ℂ v := by
    apply linearIndependent_iff'.mpr
    intro s c h i hi
    have h' := congrArg (toDual ℂ H) h
    simp only [map_sum, map_smulₛₗ, v, LinearIsometryEquiv.apply_symm_apply, map_zero] at h'
    have hc := linearIndependent_iff'.mp hf s _ h' i hi
    simpa using hc
  have hv (j : ι) : v j ∈ V := Submodule.subset_span (Set.mem_range_self j)
  have hpre (j : ι) : (toDual ℂ H) (M.adjoint (v j)) = (f j).comp M := by
    apply ContinuousLinearMap.ext
    intro x
    rw [toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    dsimp only [v]
    rw [toDual_symm_apply, ContinuousLinearMap.comp_apply]
  have hadjoint (j : ι) :
      M.adjoint (v j) = star (μ j) • v j +
        ∑ i ∈ Finset.univ.filter (· < j), star (a j i) • v i := by
    apply (toDual ℂ H).injective
    rw [hpre]
    simpa only [map_add, map_sum, map_smulₛₗ, v, LinearIsometryEquiv.apply_symm_apply,
      starRingEnd_apply, star_star] using htri j
  have hV : ∀ x, x ∈ V → M.adjoint x ∈ V := by
    have hle : V ≤ V.comap M.adjoint.toLinearMap := by
      apply Submodule.span_le.2
      rintro _ ⟨j, rfl⟩
      change M.adjoint (v j) ∈ V
      rw [hadjoint]
      exact V.add_mem (V.smul_mem _ (hv j)) (V.sum_mem fun i _ => V.smul_mem _ (hv i))
    exact fun _ hx => hle hx
  refine ⟨hV, ?_⟩
  let b : Module.Basis ι ℂ V := Module.Basis.span hvind
  let A := (M.adjoint.restrict hV).toLinearMap
  have hb (j : ι) : (b j : H) = v j := Module.Basis.coe_span_apply hvind j
  have hAb (j : ι) :
      A (b j) = star (μ j) • b j +
        ∑ i ∈ Finset.univ.filter (· < j), star (a j i) • b i := by
    apply Subtype.ext
    simpa only [A, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_restrict_apply,
      Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, hb] using hadjoint j
  have hcoordBasis (i k : ι) : b.coord i (b k) = if k = i then 1 else 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  have hcoord (i j : ι) : LinearMap.toMatrix b b A i j =
      star (μ j) * (if j = i then 1 else 0) +
        ∑ k ∈ Finset.univ.filter (· < j), star (a j k) * (if k = i then 1 else 0) := by
    rw [LinearMap.toMatrix_apply, hAb]
    change (b.coord i) _ = _
    simp only [map_add, map_sum, map_smul, hcoordBasis, smul_eq_mul]
  have hsum (i j : ι) (hji : j ≤ i) :
      (∑ k ∈ Finset.univ.filter (· < j), star (a j k) * (if k = i then 1 else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [ite_eq_right (ne_of_lt ((Finset.mem_filter.mp hk).2.trans_le hji)), mul_zero]
  have hUpper : (LinearMap.toMatrix b b A).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [hcoord, hsum i j hji.le, ite_eq_right (ne_of_lt hji), mul_zero, add_zero]
  have hdiag (j : ι) : LinearMap.toMatrix b b A j j = star (μ j) := by
    rw [hcoord, hsum j j le_rfl, ite_eq_left rfl, mul_one, add_zero]
  constructor
  · change A.det = _
    rw [← LinearMap.det_toMatrix b A, Matrix.det_of_isUpperTriangular hUpper]
    exact Finset.prod_congr rfl fun j _ ↦ hdiag j
  · change LinearMap.trace ℂ V A = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b A]
    exact Finset.sum_congr rfl fun j _ ↦ hdiag j

open InnerProductSpace in
/-- For independent triangular dual rows, the adjoint preserves the span of their
Riesz representatives and its determinant on that span is the product of the conjugate
diagonal entries. -/
theorem exists_adjoint_restrict_det_of_triangular_dual
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] [LinearOrder ι] (M : H →L[ℂ] H)
    (f : ι → H →L[ℂ] ℂ) (hf : LinearIndependent ℂ f)
    (μ : ι → ℂ) (a : ι → ι → ℂ)
    (htri : ∀ j, (f j).comp M = μ j • f j +
      ∑ i ∈ Finset.univ.filter (· < j), a j i • f i) :
    let V := Submodule.span ℂ (Set.range fun j => (toDual ℂ H).symm (f j))
    ∃ hV : ∀ x, x ∈ V → M.adjoint x ∈ V,
      (M.adjoint.restrict hV).det = ∏ j, star (μ j) := by
  intro V
  obtain ⟨hV, hdet, _⟩ :=
    exists_adjoint_restrict_det_trace_of_triangular_dual M f hf μ a htri
  exact ⟨hV, hdet⟩

open InnerProductSpace in
/-- With each dual row triangular modulo the span of rows of strictly lower rank,
the adjoint preserves the span of their Riesz representatives. Its determinant and trace
are the product and sum of the conjugate diagonal entries. -/
theorem exists_adjoint_restrict_det_trace_of_lower_rank_dual
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] (M : H →L[ℂ] H) (f : ι → H →L[ℂ] ℂ) (hf : LinearIndependent ℂ f)
    (rank : ι → ℕ) (μ : ι → ℂ)
    (htri : ∀ j, (f j).comp M - μ j • f j ∈
      Submodule.span ℂ (Set.range fun i : {i // rank i < rank j} ↦ f i.val)) :
    let V := Submodule.span ℂ (Set.range fun j => (toDual ℂ H).symm (f j))
    ∃ hV : ∀ x, x ∈ V → M.adjoint x ∈ V,
      (M.adjoint.restrict hV).det = (∏ j, star (μ j)) ∧
        LinearMap.trace ℂ V (M.adjoint.restrict hV).toLinearMap = ∑ j, star (μ j) := by
  classical
  let e := Fintype.equivFin ι
  let key (i : ι) : ℕ ×ₗ Fin (Fintype.card ι) := toLex (rank i, e i)
  have hkey : Function.Injective key := by
    intro i j hij
    exact e.injective (congrArg Prod.snd (toLex.injective hij))
  let : LinearOrder ι := LinearOrder.lift' key hkey
  have hlt {i j : ι} (hij : rank i < rank j) : i < j := by
    change key i < key j
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij)
  have hspan (j : ι) : (f j).comp M - μ j • f j ∈
      Submodule.span ℂ (Set.range fun i : {i // i < j} ↦ f i.val) := by
    apply (Submodule.span_mono ?_) (htri j)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, hlt i.property⟩, rfl⟩
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan j)
  let c (j i : ι) : ℂ := if h : i < j then a j ⟨i, h⟩ else 0
  refine exists_adjoint_restrict_det_trace_of_triangular_dual M f hf μ c fun j => ?_
  have hsum : (∑ i ∈ Finset.univ.filter (· < j), c j i • f i) =
      ∑ i : {i // i < j}, a j i • f i.val := by
    rw [Finset.sum_subtype (p := fun i => i < j) _ (by simp)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, dite_eq_left i.property]
  rw [hsum, ha j, add_comm, sub_add_cancel]

open InnerProductSpace in
/-- With each dual row triangular modulo the span of rows of strictly lower rank,
the adjoint preserves the span of the Riesz representatives. Its determinant there is the
product of the conjugate diagonal entries. -/
theorem exists_adjoint_restrict_det_of_lower_rank_dual
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] (M : H →L[ℂ] H) (f : ι → H →L[ℂ] ℂ) (hf : LinearIndependent ℂ f)
    (rank : ι → ℕ) (μ : ι → ℂ)
    (htri : ∀ j, (f j).comp M - μ j • f j ∈
      Submodule.span ℂ (Set.range fun i : {i // rank i < rank j} ↦ f i.val)) :
    let V := Submodule.span ℂ (Set.range fun j => (toDual ℂ H).symm (f j))
    ∃ hV : ∀ x, x ∈ V → M.adjoint x ∈ V,
      (M.adjoint.restrict hV).det = ∏ j, star (μ j) := by
  intro V
  obtain ⟨hV, hdet, _⟩ :=
    exists_adjoint_restrict_det_trace_of_lower_rank_dual M f hf rank μ htri
  exact ⟨hV, hdet⟩

open InnerProductSpace in
/-- An increasing finite exhaustion of dense, independent dual rows gives dense
finite-dimensional adjoint restrictions. At each stage their determinants and traces
are the products and sums of the conjugate diagonal entries. -/
theorem exists_dense_adjoint_flags_det_trace_of_lower_rank_dual
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (f : ι → H →L[ℂ] ℂ) (hf : LinearIndependent ℂ f)
    (hdense : Dense (Submodule.span ℂ (Set.range f) : Set (H →L[ℂ] ℂ)))
    (rank : ι → ℕ) (μ : ι → ℂ) (S : ℕ → Finset ι) (hmono : Monotone S)
    (hcover : ∀ i, ∃ n, i ∈ S n)
    (htri : ∀ n (j : S n), (f j.val).comp M - μ j.val • f j.val ∈
      Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦
        f i.val.val)) :
    ∃ E : ℕ → Submodule ℂ H, Monotone E ∧
      (∀ n, FiniteDimensional ℂ (E n)) ∧ Dense (⋃ n, (E n : Set H)) ∧
      ∃ hinv : ∀ n x, x ∈ E n → M.adjoint x ∈ E n,
        ∀ n, (M.adjoint.restrict (hinv n)).det = (∏ j ∈ S n, star (μ j)) ∧
          LinearMap.trace ℂ (E n) (M.adjoint.restrict (hinv n)).toLinearMap =
            ∑ j ∈ S n, star (μ j) := by
  classical
  let e := (toDual ℂ H).symm
  let E (n : ℕ) : Submodule ℂ H := Submodule.span ℂ (Set.range fun j : S n => e (f j.val))
  have hEmono : Monotone E := by
    intro n m hnm
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, hmono hnm j.property⟩, rfl⟩
  have hEfin (n : ℕ) : FiniteDimensional ℂ (E n) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hgen (i : ι) : e (f i) ∈ ⨆ n, E n := by
    obtain ⟨n, hn⟩ := hcover i
    exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨⟨i, hn⟩, rfl⟩)
  have hdenseImage : Dense (e '' (Submodule.span ℂ (Set.range f) : Set (H →L[ℂ] ℂ))) :=
    e.surjective.denseRange.dense_image e.continuous hdense
  have hdenseSup : Dense (↑(⨆ n, E n) : Set H) := by
    apply hdenseImage.mono
    apply (Submodule.image_span_subset e.toLinearEquiv.toLinearMap _ _).2
    rintro _ ⟨i, rfl⟩
    exact hgen i
  have hdenseUnion : Dense (⋃ n, (E n : Set H)) := by
    rwa [Submodule.coe_iSup_of_directed E hEmono.directed_le] at hdenseSup
  have hstage (n : ℕ) : ∃ hinv : ∀ x, x ∈ E n → M.adjoint x ∈ E n,
      (M.adjoint.restrict hinv).det = (∏ j ∈ S n, star (μ j)) ∧
        LinearMap.trace ℂ (E n) (M.adjoint.restrict hinv).toLinearMap =
          ∑ j ∈ S n, star (μ j) := by
    obtain ⟨hinv, hdet, htrace⟩ := exists_adjoint_restrict_det_trace_of_lower_rank_dual M
      (fun j : S n => f j.val) (hf.comp _ Subtype.val_injective)
      (fun j => rank j.val) (fun j => μ j.val) (htri n)
    exact ⟨hinv, hdet.trans (Finset.prod_finset_coe (fun j => star (μ j)) (S n)),
      htrace.trans (Finset.sum_finset_coe (fun j => star (μ j)) (S n))⟩
  choose hinv hs using hstage
  exact ⟨E, hEmono, hEfin, hdenseUnion, hinv, hs⟩

open InnerProductSpace in
/-- An increasing finite exhaustion of dense, independent dual rows gives dense
finite-dimensional adjoint restrictions. At each stage the determinant is the
product of the conjugate diagonal entries. -/
theorem exists_dense_adjoint_flags_of_lower_rank_dual
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) (f : ι → H →L[ℂ] ℂ) (hf : LinearIndependent ℂ f)
    (hdense : Dense (Submodule.span ℂ (Set.range f) : Set (H →L[ℂ] ℂ)))
    (rank : ι → ℕ) (μ : ι → ℂ) (S : ℕ → Finset ι) (hmono : Monotone S)
    (hcover : ∀ i, ∃ n, i ∈ S n)
    (htri : ∀ n (j : S n), (f j.val).comp M - μ j.val • f j.val ∈
      Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦
        f i.val.val)) :
    ∃ E : ℕ → Submodule ℂ H, Monotone E ∧
      (∀ n, FiniteDimensional ℂ (E n)) ∧ Dense (⋃ n, (E n : Set H)) ∧
      ∃ hinv : ∀ n x, x ∈ E n → M.adjoint x ∈ E n,
        ∀ n, (M.adjoint.restrict (hinv n)).det = ∏ j ∈ S n, star (μ j) := by
  obtain ⟨E, hmonoE, hfinE, hDenseE, hE, hstage⟩ :=
    exists_dense_adjoint_flags_det_trace_of_lower_rank_dual M f hf hdense
      rank μ S hmono hcover htri
  exact ⟨E, hmonoE, hfinE, hDenseE, hE, fun n ↦ (hstage n).1⟩

/-- The real quadratic-form bound of an accretive resolvent also holds for
its adjoint. The shift by twice the coefficient is a contraction, and
taking the adjoint preserves that contraction bound. -/
theorem adjoint_re_inner_ge_of_re_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (a : ℝ) (ha : 0 < a)
    (hR : ∀ x, a * ‖R x‖ ^ 2 ≤ (⟪x, R x⟫_ℂ).re) (x : H) :
    a * ‖R.adjoint x‖ ^ 2 ≤ (⟪x, R.adjoint x⟫_ℂ).re := by
  have h2a : 0 ≤ 2 * a := by positivity
  have h := norm_id_sub_smul_le_one_of_re_inner R a (2 * a) h2a le_rfl hR
  rw [← ContinuousLinearMap.adjoint.norm_map, map_sub, ContinuousLinearMap.adjoint_id,
    map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal] at h
  have hnorm := ((ContinuousLinearMap.id ℂ H - ((2 * a : ℝ) : ℂ) • R.adjoint).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  change ‖x - ((2 * a : ℝ) : ℂ) • R.adjoint x‖ ≤ 1 * ‖x‖ at hnorm
  rw [one_mul] at hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right] at hsq
  change ‖x‖ ^ 2 - 2 * (((2 * a : ℝ) : ℂ) * ⟪x, R.adjoint x⟫_ℂ).re +
    ‖((2 * a : ℝ) : ℂ) • R.adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 at hsq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsq
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2a, mul_pow] at hsq
  have hquad : (4 * a) * (a * ‖R.adjoint x‖ ^ 2) ≤
      (4 * a) * (⟪x, R.adjoint x⟫_ℂ).re := by
    nlinarith only [hsq]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * a)).mp hquad

open Filter in
open scoped Topology in
/-- A uniform upper bound on the real traces of dense finite adjoint flags
bounds the sum of the squared norms of the operator on any Hilbert basis. -/
theorem mem_hilbertSchmidtOperators_of_dense_adjoint_flags
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (a C : ℝ) (ha : 0 < a)
    (hR : ∀ x, a * ‖R x‖ ^ 2 ≤ (⟪x, R x⟫_ℂ).re)
    (E : ℕ → Submodule ℂ H) (hmono : Monotone E)
    (hfinite : ∀ n, FiniteDimensional ℂ (E n))
    (hdense : Dense (⋃ n, (E n : Set H)))
    (hinv : ∀ n x, x ∈ E n → R.adjoint x ∈ E n)
    (htrace : ∀ n, (LinearMap.trace ℂ (E n) (R.adjoint.restrict (hinv n)).toLinearMap).re ≤ C)
    (b : HilbertBasis ι ℂ H) :
    R ∈ hilbertSchmidtOperators H H ∧ (∑' i, ‖R (b i)‖ ^ 2) ≤ C / a := by
  classical
  let (n : ℕ) : CompleteSpace (E n) := FiniteDimensional.completeSpace ℂ (E n)
  let e (n : ℕ) := stdOrthonormalBasis ℂ (E n)
  let A (n : ℕ) : E n →L[ℂ] E n := R.adjoint.restrict (hinv n)
  have henergy (n : ℕ) : (∑ j, ‖R.adjoint (e n j : H)‖ ^ 2) ≤ C / a := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ j, (⟪e n j, A n (e n j)⟫_ℂ).re := by
        exact Finset.sum_le_sum fun j _ ↦ adjoint_re_inner_ge_of_re_inner R a ha hR _
      _ = (LinearMap.trace ℂ (E n) (A n).toLinearMap).re := by
        rw [LinearMap.trace_eq_sum_inner _ (e n), ← Complex.reCLM_apply, map_sum]
        simp only [Complex.reCLM_apply, ContinuousLinearMap.coe_coe]
      _ ≤ C := htrace n
  have hstage (n : ℕ) (s : Finset ι) :
      (∑ i ∈ s, ‖(E n).orthogonalProjectionOnto (R (b i))‖ ^ 2) ≤ C / a := by
    calc
      _ = ∑ i ∈ s, ∑ j, ‖⟪(e n j : H), R (b i)⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← (e n).sum_sq_norm_inner_right]
        simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      _ = ∑ j, ∑ i ∈ s, ‖⟪(e n j : H), R (b i)⟫_ℂ‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ j, ‖R.adjoint (e n j : H)‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          _ = ∑ i ∈ s, ‖⟪b i, R.adjoint (e n j : H)⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
          _ ≤ _ := b.orthonormal.sum_inner_products_le _
      _ ≤ C / a := henergy n
  have hproj (x : H) : Tendsto (fun n : ℕ ↦ (E n).starProjection x) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hdense x) ε hε
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [dist_comm, (E n).dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem (hmono hn hj)).trans_lt hxy
  have hsum (s : Finset ι) : (∑ i ∈ s, ‖R (b i)‖ ^ 2) ≤ C / a := by
    have ht : Tendsto (fun n ↦ ∑ i ∈ s, ‖(E n).starProjection (R (b i))‖ ^ 2)
        atTop (𝓝 (∑ i ∈ s, ‖R (b i)‖ ^ 2)) := by
      apply tendsto_finsetSum
      exact fun i _ ↦ ((hproj (R (b i))).norm.pow 2)
    exact le_of_tendsto ht (Eventually.of_forall fun n ↦ hstage n s)
  have hs := summable_of_sum_le (fun i ↦ sq_nonneg ‖R (b i)‖) hsum
  exact ⟨(mem_hilbertSchmidtOperators_iff_summable_basis b R).2 hs, hs.tsum_le_of_sum_le hsum⟩

/-- The accretive resolvent shift is invertible with the common bound from its
finite adjoint restrictions. -/
theorem exists_inverse_id_sub_smul_of_dense_adjoint_flags
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (a κ : ℝ) (hκ : 0 ≤ κ) (hκa : κ ≤ 2 * a)
    (hR : ∀ y, a * ‖R y‖ ^ 2 ≤ (⟪y, R y⟫_ℂ).re)
    (E : ℕ → Submodule ℂ H) (hfinite : ∀ n, FiniteDimensional ℂ (E n))
    (hdense : Dense (⋃ n, (E n : Set H))) (C : ℝ≥0) :
    let M := ContinuousLinearMap.id ℂ H - (κ : ℂ) • R
    ∀ (hinv : ∀ n x, x ∈ E n → M.adjoint x ∈ E n),
      (∀ n, 1 ≤ (C : ℝ) * ‖(M.adjoint.restrict (hinv n)).det‖) →
      ∃ V : H →L[ℂ] H, V.comp M = ContinuousLinearMap.id ℂ H ∧
        M.comp V = ContinuousLinearMap.id ℂ H ∧ ‖V‖ ≤ C := by
  intro M hinv hdet
  exact exists_inverse_of_dense_adjoint_flags M
    (norm_id_sub_smul_le_one_of_re_inner R a κ hκ hκa hR) E hfinite hdense hinv C hdet

open scoped Ring in
/-- The regularized resolvent factors through the square at the base point. -/
theorem mul_resolvent_shift_inverse_sub_eq
    {A : Type*} [Ring A] [Algebra ℂ A] (R : A) (c z : ℂ)
    (hunit : IsUnit (1 + (z - c) • R)) :
    let V := (1 + (z - c) • R)⁻¹ʳ
    R * V - R = (R * R) * ((c - z) • V) := by
  intro V
  have hcancel : V + (z - c) • (R * V) = 1 := by
    simpa only [add_mul, one_mul, smul_mul_assoc] using Ring.mul_inverse_cancel _ hunit
  have hsub : V - 1 = (c - z) • (R * V) := by
    rw [← hcancel, show c - z = -(z - c) by abel, neg_smul]
    abel
  calc
    _ = R * (V - 1) := by rw [mul_sub, mul_one]
    _ = _ := by rw [hsub, mul_smul_comm, mul_smul_comm, mul_assoc]

open scoped Ring in
/-- One subtraction at a center with a nuclear square gives a trace-class
resolvent difference, with only one factor of the shifted inverse in the bound. -/
theorem traceNorm_resolvent_sub_base_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsNuclearOperator (R.comp R)) (c z : ℂ)
    (hunit : IsUnit (1 + (z - c) • R)) :
    let V := (1 + (z - c) • R)⁻¹ʳ
    ∃ h : IsNuclearOperator (R * V - R),
      traceNorm ⟨R * V - R, h⟩ ≤ ‖z - c‖ * ‖V‖ * traceNorm ⟨R.comp R, hR⟩ := by
  intro V
  have hcancel : V + (z - c) • (R * V) = 1 := by
    simpa only [add_mul, one_mul, smul_mul_assoc] using Ring.mul_inverse_cancel _ hunit
  have hadd : V - 1 = (c - z) • (R * V) := by
    calc
      V - 1 = V - (V + (z - c) • (R * V)) := by rw [hcancel]
      _ = (c - z) • (R * V) := by
        rw [show c - z = -(z - c) by abel, neg_smul]
        abel
  let D := (c - z) • ContinuousLinearMap.id ℂ H
  have hform : R * V - R = D.comp ((R.comp R).comp V) := by
    change R * V - R = ((c - z) • (1 : H →L[ℂ] H)) * ((R * R) * V)
    calc
      _ = R * (V - 1) := by rw [mul_sub, mul_one]
      _ = _ := by rw [hadd, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
  rw [hform]
  obtain ⟨h, hN⟩ := traceNorm_sandwich_le (R.comp R) hR V D
  refine ⟨h, hN.trans ?_⟩
  have hD : ‖D‖ ≤ ‖z - c‖ := by
    change ‖(c - z) • ContinuousLinearMap.id ℂ H‖ ≤ _
    rw [norm_smul, norm_sub_rev c z]
    calc
      ‖z - c‖ * ‖ContinuousLinearMap.id ℂ H‖ ≤ ‖z - c‖ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = _ := mul_one _
  have hbase : 0 ≤ traceNorm (⟨R.comp R, hR⟩ : nuclearEndomorphisms H) :=
    (norm_nonneg _).trans (norm_hilbertTrace_le ⟨R.comp R, hR⟩)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) hbase

open InnerProductSpace in
open scoped InnerProductSpace in
/-- The Hilbert trace of an operator cut on the right by a finite orthogonal
projection is the conjugate of the trace of the adjoint on the invariant
finite-dimensional subspace. -/
theorem hilbertTrace_mul_starProjection_eq_star_trace_adjoint_restrict
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    [E.HasOrthogonalProjection]
    (hE : ∀ x, x ∈ E → T.adjoint x ∈ E)
    (hT : IsNuclearOperator (T * E.starProjection)) :
    hilbertTrace ⟨T * E.starProjection, hT⟩ =
      star (LinearMap.trace ℂ E (T.adjoint.restrict hE).toLinearMap) := by
  classical
  let b := stdOrthonormalBasis ℂ E
  let e (i : Fin (Module.finrank ℂ E)) : H := b i
  let Q : nuclearEndomorphisms H := ⟨T * E.starProjection, hT⟩
  let U (i : Fin (Module.finrank ℂ E)) : nuclearEndomorphisms H :=
    ⟨(innerSL ℂ (e i)).smulRight (T (e i)),
      smulRight_mem_nuclearEndomorphisms (innerSL ℂ (e i)) (T (e i))⟩
  have hQ : Q = ∑ i, U i := by
    apply Subtype.ext
    change T * E.starProjection = ((∑ i, U i : nuclearEndomorphisms H) : H →L[ℂ] H)
    rw [Submodule.coe_sum, b.starProjection_eq_sum_rankOne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    apply ContinuousLinearMap.ext
    intro x
    change T (⟪e i, x⟫_ℂ • e i) = ⟪e i, x⟫_ℂ • T (e i)
    exact map_smul T _ _
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  change hilbertTrace Q = _
  calc
    hilbertTrace Q = tr (∑ i, U i) := by rw [htr, hQ]
    _ = ∑ i, ⟪e i, T (e i)⟫_ℂ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [htr]
      simpa only [U, innerSL_apply_apply] using hilbertTrace_smulRight (innerSL ℂ (e i)) (T (e i))
    _ = _ := by
      rw [LinearMap.trace_eq_sum_inner _ b, star_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪e i, T (e i)⟫_ℂ = star ⟪e i, T.adjoint (e i)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (inner_conj_symm (𝕜 := ℂ) (e i) (T (e i))).symm

open Filter TopologicalSpace in
open scoped Topology in
/-- A nuclear operator with dense finite triangular dual flags has Hilbert
trace equal to the absolutely summable diagonal of its dual rows. -/
theorem hasSum_diagonal_hilbertTrace_of_triangular_dual
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : nuclearEndomorphisms H) (f : ι → H →L[ℂ] ℂ) (hf : LinearIndependent ℂ f)
    (hd : Dense (Submodule.span ℂ (Set.range f) : Set (H →L[ℂ] ℂ)))
    (rank : ι → ℕ) (μ : ι → ℂ) (S : ℕ → Finset ι) (hS : Monotone S)
    (hcover : ∀ i, ∃ n, i ∈ S n)
    (htri : ∀ n (j : S n), (f j.val).comp T.val - μ j.val • f j.val ∈
      Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦ f i.val.val))
    (habs : Summable (fun i ↦ ‖μ i‖)) : HasSum μ (hilbertTrace T) := by
  classical
  obtain ⟨E, hmono, hfinite, hdense, hinv, htrace⟩ :=
    exists_dense_adjoint_flags_det_trace_of_lower_rank_dual T.val f hf hd rank μ S hS hcover htri
  let (n : ℕ) : FiniteDimensional ℂ (E n) := hfinite n
  have hsep (n : ℕ) : IsSeparable (E n : Set H) := by
    let e : (E n) ≃L[ℂ] (Fin (Module.finrank ℂ (E n)) → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
    let : SeparableSpace (E n) := e.symm.surjective.denseRange.separableSpace e.symm.continuous
    exact IsSeparable.of_subtype _
  let : SeparableSpace H := hdense.isSeparable_iff.mp (isSeparable_iUnion.mpr hsep)
  let V (n : ℕ) : ClosedSubmodule ℂ H :=
    { toSubmodule := E n, isClosed' := Submodule.isClosed_of_finiteDimensional _ }
  have hV : Monotone V := fun _ _ h ↦ hmono h
  have hDenseV : Dense (⋃ n, (V n : Set H)) := hdense
  have ht := tendsto_hilbertTrace_mul_filtration_orthogonalProjections V hV hDenseV T
  have heq (n : ℕ) :
      hilbertTrace ⟨T.val * (V n : Submodule ℂ H).starProjection,
        mul_mem_nuclearEndomorphisms_right _ T⟩ = ∑ j ∈ S n, μ j := by
    change hilbertTrace ⟨T.val * (E n).starProjection,
      mul_mem_nuclearEndomorphisms_right _ T⟩ = _
    calc
      _ = star (LinearMap.trace ℂ (E n) (T.val.adjoint.restrict (hinv n)).toLinearMap) :=
        hilbertTrace_mul_starProjection_eq_star_trace_adjoint_restrict T.val (E n)
          (hinv n) (mul_mem_nuclearEndomorphisms_right (E n).starProjection T)
      _ = _ := by
        rw [(htrace n).2, star_sum]
        simp only [star_star]
  have hv : Tendsto (fun n ↦ ∑ j ∈ S n, μ j) atTop (𝓝 (hilbertTrace T)) := by
    simpa only [heq] using ht
  have hs : HasSum μ (∑' j, μ j) := habs.of_norm.hasSum
  have hu : Tendsto (fun n ↦ ∑ j ∈ S n, μ j) atTop (𝓝 (∑' j, μ j)) :=
    hs.comp (hS.tendsto_atTop_finset hcover)
  rwa [tendsto_nhds_unique hu hv] at hs

/-- Right composition with a shift inverse preserves triangularity
of finite dual rows. The row diagonal of the difference between the continued
operator and the original operator is the corresponding scalar difference. -/
theorem comp_shift_inverse_sub_diagonal_mem_lower_rank_span
    {H ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Fintype ι]
    (R V : H →L[ℂ] H) (u : ℂ) (f : ι → H →L[ℂ] ℂ) (rank : ι → ℕ) (μ : ι → ℂ)
    (htri : ∀ j, (f j).comp R - μ j • f j ∈
      Submodule.span ℂ (Set.range fun i : {i // rank i < rank j} ↦ f i.val))
    (hne : ∀ j, 1 + u * μ j ≠ 0) :
    let M := ContinuousLinearMap.id ℂ H + u • R
    M.comp V = ContinuousLinearMap.id ℂ H →
    ∀ j, (f j).comp (R.comp V - R) - (μ j * (1 + u * μ j)⁻¹ - μ j) • f j ∈
      Submodule.span ℂ (Set.range fun i : {i // rank i < rank j} ↦ f i.val) := by
  classical
  intro M hMV j
  let L := Submodule.span ℂ (Set.range fun i : {i // rank i < rank j} ↦ f i.val)
  let d (i : ι) := 1 + u * μ i
  let pre (B : H →L[ℂ] H) :=
    (ContinuousLinearMap.compL ℂ H H ℂ).flip B
  have hpre (B : H →L[ℂ] H) (g : H →L[ℂ] ℂ) : pre B g = g.comp B := rfl
  have hMrow (i : ι) : (f i).comp M - d i • f i ∈
      Submodule.span ℂ (Set.range fun k : {k // rank k < rank i} ↦ f k.val) := by
    have heq : (f i).comp M - d i • f i = u • ((f i).comp R - μ i • f i) := by
      apply ContinuousLinearMap.ext
      intro x
      change f i (x + u • R x) - d i * f i x = u * (f i (R x) - μ i * f i x)
      rw [map_add, map_smul, smul_eq_mul]
      dsimp only [d]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (htri i)
  have hpresM : ∀ g, g ∈ L → pre M g ∈ L := by
    have hle : L ≤ L.comap (pre M).toLinearMap := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      change (f i.val).comp M ∈ L
      have hsub : Submodule.span ℂ
          (Set.range fun k : {k // rank k < rank i.val} ↦ f k.val) ≤ L := by
        apply Submodule.span_mono
        rintro _ ⟨k, rfl⟩
        exact ⟨⟨k.val, k.property.trans i.property⟩, rfl⟩
      have hi : f i.val ∈ L := Submodule.subset_span (Set.mem_range_self i)
      simpa only [sub_add_cancel] using L.add_mem (hsub (hMrow i.val)) (L.smul_mem (d i.val) hi)
    exact fun _ hg ↦ hle hg
  let B : L →L[ℂ] L := (pre M).restrict hpresM
  let : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hBi : Function.Injective B := by
    intro x y hxy
    apply Subtype.ext
    have he : x.val.comp M = y.val.comp M := congrArg Subtype.val hxy
    simpa only [ContinuousLinearMap.comp_assoc, hMV, ContinuousLinearMap.comp_id] using
      congrArg (fun g : H →L[ℂ] ℂ ↦ g.comp V) he
  have hBs : Function.Surjective B := LinearMap.injective_iff_surjective.mp hBi
  have hpresV (g : H →L[ℂ] ℂ) (hg : g ∈ L) : pre V g ∈ L := by
    obtain ⟨y, hy⟩ := hBs ⟨g, hg⟩
    have he : y.val.comp M = g := congrArg Subtype.val hy
    have hV : y.val = g.comp V := by
      simpa only [ContinuousLinearMap.comp_assoc, hMV, ContinuousLinearMap.comp_id] using
        congrArg (fun q : H →L[ℂ] ℂ ↦ q.comp V) he
    change g.comp V ∈ L
    rw [← hV]
    exact y.property
  have hVmod : f j - d j • (f j).comp V ∈ L := by
    simpa only [hpre, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_assoc, hMV, ContinuousLinearMap.comp_id] using hpresV _ (hMrow j)
  have hVrow : (f j).comp V - (d j)⁻¹ • f j ∈ L := by
    have heq : (f j).comp V - (d j)⁻¹ • f j =
        (-(d j)⁻¹) • (f j - d j • (f j).comp V) := by
      apply ContinuousLinearMap.ext
      intro x
      change f j (V x) - (d j)⁻¹ * f j x = -(d j)⁻¹ * (f j x - d j * f j (V x))
      have hz : d j ≠ 0 := hne j
      field_simp [hz]
      ring
    rw [heq]
    exact L.smul_mem _ hVmod
  have heq : (f j).comp (R.comp V - R) - (μ j * (d j)⁻¹ - μ j) • f j =
      pre V ((f j).comp R - μ j • f j) +
        μ j • ((f j).comp V - (d j)⁻¹ • f j) - ((f j).comp R - μ j • f j) := by
    apply ContinuousLinearMap.ext
    intro x
    change f j (R (V x) - R x) - (μ j * (d j)⁻¹ - μ j) * f j x =
      f j (R (V x)) - μ j * f j (V x) +
        μ j * (f j (V x) - (d j)⁻¹ * f j x) - (f j (R x) - μ j * f j x)
    rw [map_sub]
    ring
  change (f j).comp (R.comp V - R) - (μ j * (d j)⁻¹ - μ j) • f j ∈ L
  rw [heq]
  exact L.sub_mem (L.add_mem (hpresV _ (htri j)) (L.smul_mem _ hVrow)) (htri j)

section StrongProjectionConvergence

open Filter
open scoped Topology

/-- Orthogonal projections onto antitone closed subspaces converge strongly to
the orthogonal projection onto their intersection. -/
theorem tendsto_starProjection_iInf_of_antitone
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Preorder ι] (K : ι → ClosedSubmodule 𝕜 H)
    (hK : Antitone K) (x : H) :
    Tendsto (fun i ↦ (K i).toSubmodule.starProjection x) atTop
      (𝓝 ((⨅ i, K i).toSubmodule.starProjection x)) := by
  let W (i : ι) : Submodule 𝕜 H := (K i).toSubmoduleᗮ
  have hW : Monotone W := fun _ _ hij ↦ Submodule.orthogonal_le (hK hij)
  have heq : (⨆ i, W i).topologicalClosure = (⨅ i, K i).toSubmoduleᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal,
      ClosedSubmodule.toSubmodule_iInf]
    simp only [W, Submodule.orthogonal_orthogonal]
  let (i : ι) : (W i).HasOrthogonalProjection := by dsimp only [W]; infer_instance
  let : CompleteSpace ((⨆ i, W i).topologicalClosure) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hh := Submodule.starProjection_tendsto_closure_iSup W hW x
  have hp : (⨆ i, W i).topologicalClosure.starProjection x =
      (⨅ i, K i).toSubmoduleᗮ.starProjection x := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · rw [heq]
      exact Submodule.starProjection_apply_mem _ x
    · intro w hw
      rw [heq] at hw
      exact Submodule.starProjection_inner_eq_zero x w hw
  rw [hp] at hh
  have hsub (T : ClosedSubmodule 𝕜 H) :
      x - T.toSubmoduleᗮ.starProjection x = T.toSubmodule.starProjection x := by
    rw [Submodule.starProjection_orthogonal, sub_apply,
      ContinuousLinearMap.id_apply, sub_sub_cancel]
  have hc : Tendsto (fun i : ι ↦ x - (W i).starProjection x) atTop
      (𝓝 (x - (⨅ i, K i).toSubmoduleᗮ.starProjection x)) :=
    (tendsto_const_nhds (x := x)).sub hh
  rw [hsub (⨅ i, K i)] at hc
  exact hc.congr fun i ↦ hsub (K i)

open scoped TensorProduct in
/-- Left multiplication by a uniformly bounded strongly null family converges
to zero in trace norm on a nuclear endomorphism. -/
theorem tendsto_traceNorm_mul_left_of_strong_zero
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : ι → H →L[ℂ] H) (M : ℝ) (hM : ∀ i, ‖P i‖ ≤ M)
    (hP : ∀ x, Tendsto (fun i ↦ P i x) atTop (𝓝 0)) (T : nuclearEndomorphisms H) :
    Tendsto (fun i ↦ traceNorm
      ⟨P i * T.val, mul_mem_nuclearEndomorphisms_left (P i) T⟩) atTop (𝓝 0) := by
  let product (i : ι) (B : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨P i * B.val, mul_mem_nuclearEndomorphisms_left (P i) B⟩
  change Tendsto (fun i ↦ traceNorm (product i T)) atTop (𝓝 0)
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have hcore := (traceNorm_normedSpaceCore (H := H)).toCore
  have hnonneg (B : nuclearEndomorphisms H) : 0 ≤ traceNorm B := hcore.norm_nonneg B
  let D := 1 + max 0 M
  have hD : 0 < D := by dsimp only [D]; positivity
  have hPD (i : ι) : ‖P i‖ ≤ D := (hM i).trans
    ((le_max_right (0 : ℝ) M).trans (le_add_of_nonneg_left zero_le_one))
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨z, hz⟩ := exists_tensorToFiniteRank_traceNorm_sub_lt T (div_pos (half_pos hε) hD)
  let S : nuclearEndomorphisms H := ⟨tensorToFiniteRank z, tensorToFiniteRank_mem_nuclearEndomorphisms z⟩
  have hfinite (u : StrongDual ℂ H ⊗[ℂ] H) :
      FiniteDimensional ℂ (tensorToFiniteRank u).toLinearMap.range := by
    induction u using TensorProduct.inductionOn with
    | tmul φ y =>
      have := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton y)
      apply Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ y)
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨φ x, (tensorToFiniteRank_tmul φ y x).symm⟩
    | add v w hv hw =>
      let : FiniteDimensional ℂ (tensorToFiniteRank v).toLinearMap.range := hv
      let : FiniteDimensional ℂ (tensorToFiniteRank w).toLinearMap.range := hw
      rw [map_add, ContinuousLinearMap.toLinearMap_add]
      exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le _ _)
  obtain ⟨_, hS⟩ := tendsto_traceNorm_mul_finiteRank P hP S.val (hfinite z)
  have hPS : Tendsto (fun i ↦ traceNorm (product i S)) atTop (𝓝 0) := hS
  filter_upwards [Metric.tendsto_nhds.mp hPS (ε / 2) (half_pos hε)] with i hi
  have hsplit : product i T = product i (T - S) + product i S := by
    apply Subtype.ext
    simp only [product, Submodule.coe_add, Submodule.coe_sub, mul_sub, sub_add_cancel]
  have hfirst : traceNorm (product i (T - S)) ≤ D * traceNorm (T - S) :=
    (traceNorm_mul_left_le (P i) (T - S)).trans
      (mul_le_mul_of_nonneg_right (hPD i) (hnonneg _))
  change traceNorm (T - S) < (ε / 2) / D at hz
  have hsmall : D * traceNorm (T - S) < ε / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hD).mp hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (product i S))] at hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg (product i T)), hsplit]
  have htriangle : traceNorm (product i (T - S) + product i S) ≤
      traceNorm (product i (T - S)) + traceNorm (product i S) :=
    hcore.norm_triangle _ _
  exact htriangle.trans_lt (by linarith only [hfirst, hsmall, hi])

/-- A uniformly bounded family whose adjoints are strongly null converges to
zero in trace norm after right multiplication of a nuclear endomorphism. -/
theorem tendsto_traceNorm_mul_right_of_strong_adjoint_zero
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (P : ι → H →L[ℂ] H) (M : ℝ) (hM : ∀ i, ‖P i‖ ≤ M)
    (hP : ∀ x, Tendsto (fun i ↦ (P i).adjoint x) atTop (𝓝 0))
    (T : nuclearEndomorphisms H) :
    Tendsto (fun i ↦ traceNorm
      ⟨T.val * P i, mul_mem_nuclearEndomorphisms_right (P i) T⟩) atTop (𝓝 0) := by
  obtain ⟨hT, _⟩ := traceNorm_adjoint_eq T.val T.property
  let U : nuclearEndomorphisms H := ⟨T.val.adjoint, hT⟩
  have hLeft := tendsto_traceNorm_mul_left_of_strong_zero (fun i ↦ (P i).adjoint) M
    (fun i ↦ (ContinuousLinearMap.adjoint.norm_map (P i)).le.trans (hM i)) hP U
  refine hLeft.congr fun i ↦ ?_
  obtain ⟨hi, he⟩ := traceNorm_adjoint_eq (T.val * P i)
    (mul_mem_nuclearEndomorphisms_right (P i) T)
  let V : nuclearEndomorphisms H := ⟨(T.val * P i).adjoint, hi⟩
  have hv : (⟨(P i).adjoint * U.val, mul_mem_nuclearEndomorphisms_left (P i).adjoint U⟩ :
      nuclearEndomorphisms H) = V := by
    apply Subtype.ext
    simp only [U, V, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
  exact (congrArg traceNorm hv).trans he

/-- A nuclear map takes bounded weakly null vectors to norm-null vectors.
The nuclear series converges uniformly under the bound on the inputs. -/
theorem tendsto_nuclear_apply_of_weak_zero
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {l : Filter ι}
    (N : E →L[ℂ] F) (hN : IsNuclearOperator N) (v : ι → E)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ i, ‖v i‖ ≤ M)
    (hv : ∀ φ : E →L[ℂ] ℂ, Tendsto (fun i ↦ φ (v i)) l (𝓝 0)) :
    Tendsto (fun i ↦ N (v i)) l (𝓝 0) := by
  obtain ⟨c, φ, y, hc, hφ, hy, hseries⟩ := (isNuclearOperator_iff_isBanachNuclear N).mp hN
  obtain ⟨C, hC, hφC⟩ := (Metric.isBounded_range_of_tendsto φ hφ).exists_pos_norm_le
  obtain ⟨D, _, hyD⟩ := (Metric.isBounded_range_of_tendsto y hy).exists_pos_norm_le
  have hterm (n : ℕ) : Tendsto (fun i ↦ (c n * φ n (v i)) • y n) l (𝓝 0) := by
    simpa only [mul_zero, zero_smul] using ((hv (φ n)).const_mul (c n)).smul_const (y n)
  have hdom (i : ι) (n : ℕ) : ‖(c n * φ n (v i)) • y n‖ ≤ ‖c n‖ * (C * M * D) := by
    have hentry : ‖φ n (v i)‖ ≤ C * M := ((φ n).le_opNorm _).trans
      (mul_le_mul (hφC _ (Set.mem_range_self n)) (hbound i) (norm_nonneg _) hC.le)
    rw [norm_smul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hentry (hyD _ (Set.mem_range_self n)) (norm_nonneg _) (mul_nonneg hC.le hM))
      (norm_nonneg _)
  have hlim : Tendsto (fun i ↦ ∑' n, (c n * φ n (v i)) • y n) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (g := fun _ ↦ (0 : F)) (hc.mul_right (C * M * D)) hterm (Eventually.of_forall hdom)
  exact hlim.congr fun i ↦ (hseries (v i)).tsum_eq

/-- If a translated adjoint approaches an operator with dense range, nuclearity
of the original product forces the other adjoint to vanish on the translated vectors. -/
theorem tendsto_adjoint_translate_of_nuclear_comp
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {l : Filter ι} (U : ι → H ≃ₗᵢ[ℂ] H)
    (hU : ∀ (x : H) (φ : H →L[ℂ] ℂ), Tendsto (fun i ↦ φ (U i x)) l (𝓝 0))
    (B K C : H →L[ℂ] H) (hBK : IsNuclearOperator (B.comp K))
    (hC : DenseRange C)
    (hB : ∀ x, Tendsto (fun i ↦ (U i).symm (B.adjoint (U i x))) l (𝓝 (C x))) :
    ∀ x, Tendsto (fun i ↦ K.adjoint (U i x)) l (𝓝 0) := by
  have hN : IsNuclearOperator (K.adjoint.comp B.adjoint) := by
    simpa only [ContinuousLinearMap.adjoint_comp] using
      (traceNorm_adjoint_eq (B.comp K) hBK).choose
  have hrange (x : H) : Tendsto (fun i ↦ K.adjoint (U i (C x))) l (𝓝 0) := by
    have hn := tendsto_nuclear_apply_of_weak_zero (K.adjoint.comp B.adjoint) hN
      (fun i ↦ U i x) ‖x‖ (norm_nonneg _) (fun i ↦ (U i).norm_map x |>.le) (hU x)
    have hbase : Tendsto (fun i ↦ ‖C x - (U i).symm (B.adjoint (U i x))‖) l (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := C x)).sub (hB x)).norm
    have herr : Tendsto (fun i ↦ K.adjoint (U i (C x) - B.adjoint (U i x))) l (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero
        (g := fun i ↦ ‖K.adjoint‖ * ‖C x - (U i).symm (B.adjoint (U i x))‖)
        (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ?_
      · have hnorm : ‖U i (C x) - B.adjoint (U i x)‖ =
            ‖C x - (U i).symm (B.adjoint (U i x))‖ := by
          rw [← (U i).norm_map (C x - (U i).symm (B.adjoint (U i x))), map_sub,
            LinearIsometryEquiv.apply_symm_apply]
        exact (K.adjoint.le_opNorm _).trans_eq (congrArg (‖K.adjoint‖ * ·) hnorm)
      · simpa only [mul_zero] using hbase.const_mul ‖K.adjoint‖
    simpa only [map_sub, ContinuousLinearMap.comp_apply, sub_add_cancel, add_zero] using herr.add hn
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let M : ℝ := ‖K.adjoint‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨y, hy⟩ := hC.exists_dist_lt x (div_pos (half_pos hε) hM)
  rw [dist_eq_norm] at hy
  have hsmall : M * ‖x - C y‖ < ε / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp hy
  filter_upwards [Metric.tendsto_nhds.mp (hrange y) (ε / 2) (half_pos hε)] with i hi
  rw [dist_zero_right] at hi ⊢
  have herror : ‖K.adjoint (U i x) - K.adjoint (U i (C y))‖ < ε / 2 := by
    have hle : ‖K.adjoint‖ ≤ M := le_add_of_nonneg_right zero_le_one
    calc
      ‖K.adjoint (U i x) - K.adjoint (U i (C y))‖ = ‖K.adjoint (U i (x - C y))‖ := by
        rw [map_sub, map_sub]
      _ ≤ ‖K.adjoint‖ * ‖x - C y‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using K.adjoint.le_opNorm (U i (x - C y))
      _ ≤ M * ‖x - C y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ < ε / 2 := hsmall
  calc
    ‖K.adjoint (U i x)‖ =
        ‖(K.adjoint (U i x) - K.adjoint (U i (C y))) + K.adjoint (U i (C y))‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖K.adjoint (U i x) - K.adjoint (U i (C y))‖ + ‖K.adjoint (U i (C y))‖ :=
      norm_add_le _ _
    _ < ε := (add_lt_add herror hi).trans_eq (add_halves ε)

set_option maxHeartbeats 2000000 in
/-- Reconstruction for the reflected cutoff in §12.3, p. 514. If the recentered
commutators converge in trace norm and the adjoint of the inherited map kills
the escaping translates, the cutoff inserted before the inherited map has
vanishing trace norm after convolution. -/
theorem exists_tendsto_traceNorm_cutoff_mul_of_recentered_commutator
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (B K : H →L[ℂ] H) (hBK : IsNuclearOperator (B * K))
    (D U : ι → H →L[ℂ] H) (M N : ℝ)
    (hD : ∀ i, ‖D i‖ ≤ M) (hU : ∀ i, ‖U i‖ ≤ N)
    (hDzero : ∀ x, Tendsto (fun i ↦ D i x) atTop (𝓝 0))
    (hEscape : ∀ x, Tendsto (fun i ↦ K.adjoint (U i x)) atTop (𝓝 0))
    (C : ι → nuclearEndomorphisms H) (C₀ : nuclearEndomorphisms H)
    (hC : Tendsto (fun i ↦ traceNorm (C i - C₀)) atTop (𝓝 0))
    (hComm : ∀ i, B * D i - D i * B = U i * (C i).val * (U i).adjoint) :
    ∃ T : ι → nuclearEndomorphisms H,
      (∀ i, (T i).val = B * D i * K) ∧
        Tendsto (fun i ↦ traceNorm (T i)) atTop (𝓝 0) := by
  let A : nuclearEndomorphisms H := ⟨B * K, hBK⟩
  let P (i : ι) : H →L[ℂ] H := (U i).adjoint * K
  let left (V : H →L[ℂ] H) (S : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨V * S.val, mul_mem_nuclearEndomorphisms_left V S⟩
  let right (i : ι) (S : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨S.val * P i, mul_mem_nuclearEndomorphisms_right (P i) S⟩
  have hP (i : ι) : ‖P i‖ ≤ N * ‖K‖ := calc
    ‖P i‖ ≤ ‖(U i).adjoint‖ * ‖K‖ := norm_mul_le _ _
    _ ≤ N * ‖K‖ := mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.adjoint.norm_map (U i)).trans_le (hU i)) (norm_nonneg _)
  have hPzero (x : H) : Tendsto (fun i ↦ (P i).adjoint x) atTop (𝓝 0) := by
    simpa only [P, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply] using hEscape x
  have hFixed : Tendsto (fun i ↦ traceNorm (right i C₀)) atTop (𝓝 0) :=
    tendsto_traceNorm_mul_right_of_strong_adjoint_zero P _ hP hPzero C₀
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have hcore := (traceNorm_normedSpaceCore (H := H)).toCore
  have hRight : Tendsto (fun i ↦ traceNorm (right i (C i))) atTop (𝓝 0) := by
    have hSum : Tendsto (fun i ↦ N * ‖K‖ * traceNorm (C i - C₀) +
        traceNorm (right i C₀)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hC.const_mul (N * ‖K‖)).add hFixed
    refine squeeze_zero (fun _ ↦ hcore.norm_nonneg _) (fun i ↦ ?_) hSum
    have hsplit : right i (C i) = right i (C i - C₀) + right i C₀ := by
      apply Subtype.ext
      simp only [right, Submodule.coe_add, Submodule.coe_sub, sub_mul, sub_add_cancel]
    rw [hsplit]
    exact (hcore.norm_triangle _ _).trans (add_le_add
      ((traceNorm_mul_right_le (P i) (C i - C₀)).trans
        (mul_le_mul_of_nonneg_right (hP i) (hcore.norm_nonneg _))) le_rfl)
  have hLeft : Tendsto (fun i ↦ traceNorm (left (D i) A)) atTop (𝓝 0) :=
    tendsto_traceNorm_mul_left_of_strong_zero D M hD hDzero A
  refine ⟨fun i ↦ left (D i) A + left (U i) (right i (C i)), ?_, ?_⟩
  · intro i
    have hsplit : B * D i = D i * B + U i * (C i).val * (U i).adjoint := by
      rw [add_comm, ← hComm, sub_add_cancel]
    change D i * (B * K) + U i * ((C i).val * ((U i).adjoint * K)) = B * D i * K
    rw [hsplit, add_mul]
    simp only [mul_assoc]
  have hSum : Tendsto (fun i ↦ traceNorm (left (D i) A) +
      N * traceNorm (right i (C i))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hLeft.add (hRight.const_mul N)
  refine squeeze_zero (fun _ ↦ hcore.norm_nonneg _) (fun i ↦ ?_) hSum
  exact (hcore.norm_triangle _ _).trans (add_le_add le_rfl
    ((traceNorm_mul_left_le (U i) (right i (C i))).trans
      (mul_le_mul_of_nonneg_right (hU i) (hcore.norm_nonneg _))))

open Filter in
open scoped Topology in
/-- A strongly exhausting, uniformly bounded output aperture and an antitone
family of closed input projections converge jointly in trace norm after a
fixed nuclear operator. -/
theorem tendsto_traceNorm_aperture_mul_projection_of_antitone
    {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [Preorder κ] [IsDirectedOrder κ] [Nonempty κ]
    (K : ι → ClosedSubmodule ℂ H) (hK : Antitone K)
    (M : κ → H →L[ℂ] H) (D : ℝ) (hD : ∀ r, ‖M r‖ ≤ D)
    (hM : ∀ x, Tendsto (fun r ↦ M r x) atTop (𝓝 x)) (A : nuclearEndomorphisms H) :
    let Q (i : ι) := (K i).toSubmodule.starProjection
    let Qlim := (⨅ i, K i).toSubmodule.starProjection
    let right (P : H →L[ℂ] H) : nuclearEndomorphisms H :=
      ⟨A.val * P, mul_mem_nuclearEndomorphisms_right P A⟩
    Tendsto (fun p : ι × κ ↦ traceNorm
      (⟨M p.2 * (right (Q p.1)).val, mul_mem_nuclearEndomorphisms_left (M p.2) (right (Q p.1))⟩ -
        right Qlim)) (atTop ×ˢ atTop) (𝓝 0) := by
  intro Q Qlim right
  let projectionDiff (i : ι) := Q i - Qlim
  let apertureDiff (r : κ) := M r - 1
  let left (P : H →L[ℂ] H) (B : nuclearEndomorphisms H) : nuclearEndomorphisms H :=
    ⟨P * B.val, mul_mem_nuclearEndomorphisms_left P B⟩
  have hQbound (i : ι) : ‖projectionDiff i‖ ≤ 2 := by
    have hQ₁ : ‖Q i‖ ≤ 1 := (K i).toSubmodule.starProjection_norm_le
    have hQ₂ : ‖Qlim‖ ≤ 1 := (⨅ i, K i).toSubmodule.starProjection_norm_le
    exact (norm_sub_le (Q i) Qlim).trans (by linarith)
  have hQadj (i : ι) : (projectionDiff i).adjoint = projectionDiff i := by
    have hQi : (Q i).adjoint = Q i := (isSelfAdjoint_starProjection (K i).toSubmodule).adjoint_eq
    have hQlim : Qlim.adjoint = Qlim :=
      (isSelfAdjoint_starProjection (⨅ i, K i).toSubmodule).adjoint_eq
    simp only [projectionDiff, map_sub, hQi, hQlim]
  have hQstrong (x : H) : Tendsto (fun i ↦ (projectionDiff i).adjoint x) atTop (𝓝 0) := by
    simp only [hQadj, projectionDiff, sub_apply]
    have hp : Tendsto (fun i ↦ Q i x) atTop (𝓝 (Qlim x)) :=
      tendsto_starProjection_iInf_of_antitone K hK x
    simpa only [sub_self] using hp.sub (tendsto_const_nhds (x := Qlim x))
  have hright : Tendsto (fun i ↦ traceNorm (right (projectionDiff i))) atTop (𝓝 0) :=
    tendsto_traceNorm_mul_right_of_strong_adjoint_zero projectionDiff 2 hQbound hQstrong A
  have hMbound (r : κ) : ‖apertureDiff r‖ ≤ D + 1 :=
    (norm_sub_le (M r) 1).trans (add_le_add (hD r) ContinuousLinearMap.norm_id_le)
  have hMstrong (x : H) : Tendsto (fun r ↦ apertureDiff r x) atTop (𝓝 0) := by
    simpa only [apertureDiff, sub_apply, one_apply_eq_self, sub_self] using
      (hM x).sub (tendsto_const_nhds (x := x))
  have hleft : Tendsto (fun r ↦ traceNorm (left (apertureDiff r) (right Qlim))) atTop (𝓝 0) :=
    tendsto_traceNorm_mul_left_of_strong_zero apertureDiff (D + 1) hMbound hMstrong (right Qlim)
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have hcore := (traceNorm_normedSpaceCore (H := H)).toCore
  change Tendsto (fun p : ι × κ ↦ traceNorm (left (M p.2) (right (Q p.1)) - right Qlim))
    (atTop ×ˢ atTop) (𝓝 0)
  have hbound (p : ι × κ) :
      traceNorm (left (M p.2) (right (Q p.1)) - right Qlim) ≤
        D * traceNorm (right (projectionDiff p.1)) +
          traceNorm (left (apertureDiff p.2) (right Qlim)) := by
    have hsplit : left (M p.2) (right (Q p.1)) - right Qlim =
        left (M p.2) (right (projectionDiff p.1)) + left (apertureDiff p.2) (right Qlim) := by
      apply Subtype.ext
      simp only [left, right, projectionDiff, apertureDiff, Submodule.coe_sub, Submodule.coe_add,
        mul_sub, sub_mul, one_mul]
      abel
    rw [hsplit]
    exact (hcore.norm_triangle _ _).trans (add_le_add
      ((traceNorm_mul_left_le _ _).trans
        (mul_le_mul_of_nonneg_right (hD p.2) (hcore.norm_nonneg _))) le_rfl)
  refine squeeze_zero (fun _ ↦ hcore.norm_nonneg _) hbound ?_
  simpa only [Function.comp_apply, mul_zero, add_zero] using
    ((hright.comp tendsto_fst).const_mul D).add (hleft.comp tendsto_snd)

end StrongProjectionConvergence

section NuclearTraceRightFactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Tracing a fixed nuclear operator multiplied on the right defines a bounded
linear functional on bounded operators. -/
def traceRightMulNuclear (T : nuclearEndomorphisms H) : (H →L[ℂ] H) →L[ℂ] ℂ := by
  let h := hilbertTrace_linear (H := H)
  let L : (H →L[ℂ] H) →ₗ[ℂ] nuclearEndomorphisms H :=
    { toFun := fun A ↦ ⟨T.val * A, mul_mem_nuclearEndomorphisms_right A T⟩
      map_add' := fun A B ↦ Subtype.ext (mul_add T.val A B)
      map_smul' := fun c A ↦ Subtype.ext (mul_smul_comm c T.val A) }
  refine (h.choose.comp L).mkContinuous (traceNorm T) fun A ↦ ?_
  change ‖h.choose ⟨T.val * A, mul_mem_nuclearEndomorphisms_right A T⟩‖ ≤ traceNorm T * ‖A‖
  rw [h.choose_spec, mul_comm (traceNorm T)]
  exact (norm_hilbertTrace_le _).trans (traceNorm_mul_right_le A T)

theorem traceRightMulNuclear_apply (T : nuclearEndomorphisms H) (A : H →L[ℂ] H) :
    traceRightMulNuclear T A = hilbertTrace ⟨T.val * A, mul_mem_nuclearEndomorphisms_right A T⟩ :=
  (hilbertTrace_linear (H := H)).choose_spec _

/-- A fixed nuclear factor can be traced through a Bochner integral of bounded
right factors. The integration takes place in the bounded-operator space. -/
theorem hilbertTrace_mul_integral_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : nuclearEndomorphisms H) (A : α → H →L[ℂ] H) (hA : Integrable A μ) :
    hilbertTrace ⟨T.val * (∫ x, A x ∂μ), mul_mem_nuclearEndomorphisms_right _ T⟩ =
      ∫ x, hilbertTrace ⟨T.val * A x, mul_mem_nuclearEndomorphisms_right _ T⟩ ∂μ := by
  simp_rw [← traceRightMulNuclear_apply]
  exact ((traceRightMulNuclear T).integral_comp_comm hA).symm

end NuclearTraceRightFactor

end ResolventProduct

/-! Bounded Laplace operators for the translation and Mellin jet argument for
Theorem 12.5.1.1, pp. 519–520. -/
section BoundedLaplace

open Filter
open scoped InnerProductSpace Topology

section OrbitLaplace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The weighted vector orbit for the right-half-plane Laplace transform. -/
def orbitLaplaceIntegrand (U : ℝ → H →L[ℂ] H) (c : ℂ) (x : H) (t : ℝ) : H :=
  Complex.exp (-(c * (t : ℂ))) • U t x

omit [CompleteSpace H] in
private theorem continuous_orbitLaplaceIntegrand (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ x, Continuous (fun t => U t x)) (c : ℂ) (x : H) :
    Continuous (orbitLaplaceIntegrand U c x) :=
  (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).smul
    (hcont x)

omit [CompleteSpace H] in
private theorem norm_orbitLaplaceIntegrand_le (U : ℝ → H →L[ℂ] H)
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c : ℂ) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖orbitLaplaceIntegrand U c x t‖ ≤ Real.exp ((B - c.re) * t) * ‖x‖ := by
  have hUx : ‖U t x‖ ≤ Real.exp (B * t) * ‖x‖ :=
    ((U t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg x))
  rw [orbitLaplaceIntegrand, norm_smul, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (-(c.re * t)) * (Real.exp (B * t) * ‖x‖) :=
      mul_le_mul_of_nonneg_left hUx (Real.exp_nonneg _)
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem ae_norm_orbitLaplaceIntegrand_le (U : ℝ → H →L[ℂ] H)
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c : ℂ) (x : H) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖orbitLaplaceIntegrand U c x t‖ ≤ Real.exp ((B - c.re) * t) * ‖x‖ :=
  (ae_restrict_iff' measurableSet_Ioi).2 <| Filter.Eventually.of_forall fun t ht =>
    norm_orbitLaplaceIntegrand_le U B hbound c x (t := t) (mem_Ioi.mp ht).le

theorem integrableOn_orbitLaplaceIntegrand (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    {c : ℂ} (hc : B < c.re) (x : H) :
    IntegrableOn (orbitLaplaceIntegrand U c x) (Ioi 0) := by
  have hExp : Integrable (fun t : ℝ => Real.exp ((B - c.re) * t))
      (volume.restrict (Ioi (0 : ℝ))) := integrableOn_exp_mul_Ioi (sub_neg.mpr hc) 0
  exact (hExp.mul_const ‖x‖).mono'
    (continuous_orbitLaplaceIntegrand U hcont c x).aestronglyMeasurable
    (ae_norm_orbitLaplaceIntegrand_le U B hbound c x)

/-- The norm bound for the integral of one weighted orbit. -/
theorem norm_integral_orbitLaplaceIntegrand_le
    (U : ℝ → H →L[ℂ] H)
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    {c : ℂ} (hc : B < c.re) (x : H) :
    ‖∫ t in Ioi (0 : ℝ), orbitLaplaceIntegrand U c x t‖ ≤ (c.re - B)⁻¹ * ‖x‖ := by
  have hExp : Integrable (fun t : ℝ => Real.exp ((B - c.re) * t))
      (volume.restrict (Ioi (0 : ℝ))) := integrableOn_exp_mul_Ioi (sub_neg.mpr hc) 0
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp ((B - c.re) * t) * ‖x‖ :=
      norm_integral_le_of_norm_le (hExp.mul_const ‖x‖)
        (ae_norm_orbitLaplaceIntegrand_le U B hbound c x)
    _ = _ := by
      rw [integral_mul_const, integral_exp_mul_Ioi (sub_neg.mpr hc), mul_zero, Real.exp_zero,
        neg_div, ← div_neg, neg_sub, one_div]

/-- The right-half-plane Laplace transform of a strongly continuous, exponentially bounded
operator family, constructed by Bochner integration on each vector. -/
def strongLaplace (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c : ℂ) (hc : B < c.re) : H →L[ℂ] H := by
  let R : H →ₗ[ℂ] H :=
    { toFun := fun x => ∫ t in Ioi (0 : ℝ), orbitLaplaceIntegrand U c x t
      map_add' := fun x y => by
        have h : orbitLaplaceIntegrand U c (x + y) =
            orbitLaplaceIntegrand U c x + orbitLaplaceIntegrand U c y := by
          ext t
          simp [orbitLaplaceIntegrand, smul_add]
        rw [h]
        exact integral_add (integrableOn_orbitLaplaceIntegrand U hcont B hbound hc x)
          (integrableOn_orbitLaplaceIntegrand U hcont B hbound hc y)
      map_smul' := fun z x => by
        have h : orbitLaplaceIntegrand U c (z • x) = z • orbitLaplaceIntegrand U c x := by
          ext t
          simp only [orbitLaplaceIntegrand, Pi.smul_apply, map_smul]
          exact smul_comm _ _ _
        rw [h]
        exact integral_smul z (orbitLaplaceIntegrand U c x) }
  exact R.mkContinuous (c.re - B)⁻¹
    (norm_integral_orbitLaplaceIntegrand_le U B hbound hc)

theorem strongLaplace_apply (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c : ℂ) (hc : B < c.re) (x : H) :
    strongLaplace U hcont B hbound c hc x = ∫ t in Ioi (0 : ℝ), orbitLaplaceIntegrand U c x t :=
  rfl

theorem norm_strongLaplace_le (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c : ℂ) (hc : B < c.re) :
    ‖strongLaplace U hcont B hbound c hc‖ ≤ (c.re - B)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hc.le))
    (norm_integral_orbitLaplaceIntegrand_le U B hbound hc)

/-- A time shift of the Laplace transform of a semigroup removes its initial interval. -/
theorem strongLaplace_sub_timeShift (U : ℝ → H →L[ℂ] H)
    (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (hsemigroup : ∀ s ≥ 0, ∀ t ≥ 0, U (s + t) = (U s).comp (U t))
    (c : ℂ) (hc : B < c.re) (x : H) {h : ℝ} (hh : 0 ≤ h) :
    strongLaplace U hcont B hbound c hc x -
      Complex.exp (-(c * (h : ℂ))) • U h (strongLaplace U hcont B hbound c hc x) =
      ∫ t in (0 : ℝ)..h, orbitLaplaceIntegrand U c x t := by
  have hF := integrableOn_orbitLaplaceIntegrand U hcont B hbound hc x
  have hEmbedding : MeasurableEmbedding (fun t : ℝ => t + h) :=
    (Homeomorph.addRight h).isClosedEmbedding.measurableEmbedding
  have hPreimage : (fun t : ℝ => t + h) ⁻¹' Ioi h = Ioi (0 : ℝ) := by
    ext t
    simp [Set.mem_Ioi]
  have hTail := hEmbedding.setIntegral_map (μ := volume) (orbitLaplaceIntegrand U c x) (Ioi h)
  rw [map_add_right_eq_self, hPreimage] at hTail
  rw [strongLaplace_apply, ← (U h).integral_comp_comm hF, ← integral_smul,
    ← intervalIntegral.integral_Ioi_sub_Ioi hF hh, hTail]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change Complex.exp (-(c * (h : ℂ))) • U h (orbitLaplaceIntegrand U c x t) =
    orbitLaplaceIntegrand U c x (t + h)
  rw [orbitLaplaceIntegrand, map_smul, smul_smul, add_comm t h, orbitLaplaceIntegrand,
    hsemigroup h hh t (mem_Ioi.mp ht).le, ContinuousLinearMap.comp_apply, ← Complex.exp_add]
  congr 2
  rw [Complex.ofReal_add]
  ring

/-- The Laplace transforms of a strongly continuous, exponentially bounded semigroup satisfy
the resolvent identity in the half-plane where the transforms converge. -/
theorem strongLaplace_resolvent_identity
    (U : ℝ → H →L[ℂ] H) (hU₀ : U 0 = ContinuousLinearMap.id ℂ H)
    (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (hsemigroup : ∀ s ≥ 0, ∀ t ≥ 0, U (s + t) = (U s).comp (U t))
    (c d : ℂ) (hc : B < c.re) (hd : B < d.re) :
    (d - c) • (strongLaplace U hcont B hbound c hc).comp
        (strongLaplace U hcont B hbound d hd) =
      strongLaplace U hcont B hbound c hc - strongLaplace U hcont B hbound d hd := by
  ext x
  let y := strongLaplace U hcont B hbound d hd x
  let F := orbitLaplaceIntegrand U d x
  let G := orbitLaplaceIntegrand U c y
  let g (t : ℝ) := Complex.exp ((d - c) * (t : ℂ)) • (y - ∫ s in 0..t, F s)
  have hscale (t : ℝ) (v : H) :
      Complex.exp ((d - c) * (t : ℂ)) • orbitLaplaceIntegrand U d v t =
        orbitLaplaceIntegrand U c v t := by
    simp only [orbitLaplaceIntegrand, smul_smul, ← Complex.exp_add]
    congr 2
    ring
  have hg (t : ℝ) (ht : 0 ≤ t) : G t = g t := by
    change G t = Complex.exp ((d - c) * (t : ℂ)) • (y - ∫ s in 0..t, F s)
    rw [show (∫ s in 0..t, F s) = y - orbitLaplaceIntegrand U d y t from
      (strongLaplace_sub_timeShift U hcont B hbound hsemigroup d hd x ht).symm,
      sub_sub_cancel]
    exact (hscale t y).symm
  have hF : Continuous F := continuous_orbitLaplaceIntegrand U hcont d x
  have hdiff (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt G ((d - c) • G t - orbitLaplaceIntegrand U c x t) t := by
    have hcoef : HasDerivAt (fun s : ℝ => Complex.exp ((d - c) * (s : ℂ)))
        (Complex.exp ((d - c) * (t : ℂ)) * (d - c)) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t).const_mul (d - c)).cexp
    have hprim : HasDerivAt (fun r => ∫ s in 0..r, F s) (F t) t :=
      intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
        hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
    have hlocal : HasDerivAt g
        ((d - c) • g t - Complex.exp ((d - c) * (t : ℂ)) • F t) t := by
      convert hcoef.smul ((hasDerivAt_const t y).sub hprim) using 1
      change (d - c) • (Complex.exp ((d - c) * (t : ℂ)) • (y - ∫ s in 0..t, F s)) -
          Complex.exp ((d - c) * (t : ℂ)) • F t =
        Complex.exp ((d - c) * (t : ℂ)) • (0 - F t) +
          (Complex.exp ((d - c) * (t : ℂ)) * (d - c)) • (y - ∫ s in 0..t, F s)
      rw [zero_sub, smul_neg, smul_smul, mul_comm (d - c)]
      exact sub_eq_neg_add _ _
    have hEq : G =ᶠ[𝓝 t] g := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      exact hg r (mem_Ioi.mp hr).le
    rw [← hg t (mem_Ioi.mp ht).le, show
      Complex.exp ((d - c) * (t : ℂ)) • F t = orbitLaplaceIntegrand U c x t from hscale t x] at hlocal
    exact hlocal.congr_of_eventuallyEq hEq
  have hGint : IntegrableOn G (Ioi 0) :=
    integrableOn_orbitLaplaceIntegrand U hcont B hbound hc y
  have hFcint := integrableOn_orbitLaplaceIntegrand U hcont B hbound hc x
  have hGsmul : IntegrableOn (fun t => (d - c) • G t) (Ioi 0) := hGint.smul (d - c)
  have hdiffInt : IntegrableOn (fun t => (d - c) • G t - orbitLaplaceIntegrand U c x t) (Ioi 0) :=
    hGsmul.sub hFcint
  have hGcont : Continuous G := continuous_orbitLaplaceIntegrand U hcont c y
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hGcont.continuousWithinAt hdiff hdiffInt
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hdiff hdiffInt hGint)
  rw [integral_sub hGsmul hFcint, integral_smul] at hFTC
  change (d - c) • strongLaplace U hcont B hbound c hc y -
    strongLaplace U hcont B hbound c hc x = 0 - G 0 at hFTC
  have hG₀ : G 0 = y := by simp [G, orbitLaplaceIntegrand, hU₀]
  rw [hG₀, zero_sub] at hFTC
  change (d - c) • strongLaplace U hcont B hbound c hc y =
    strongLaplace U hcont B hbound c hc x - y
  calc
    _ = -y + strongLaplace U hcont B hbound c hc x := sub_eq_iff_eq_add.mp hFTC
    _ = strongLaplace U hcont B hbound c hc x - y := (sub_eq_neg_add _ _).symm

end OrbitLaplace

section FourierLaplaceInversion

open scoped FourierTransform _root_.SchwartzMap

/-- The vertical Laplace line parametrized in Fourier frequency. -/
abbrev fourierLaplaceLine (a y : ℝ) : ℂ := ⟨a, 2 * Real.pi * y⟩

/-- The Fourier phase paired with the positive-time vector Laplace integral. -/
private def fourierLaplacePhase (y t : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * y * t : ℝ) : ℂ) * Complex.I)

private theorem norm_fourierLaplacePhase (y t : ℝ) : ‖fourierLaplacePhase y t‖ = 1 := by
  simp [fourierLaplacePhase, Complex.norm_exp, Complex.mul_re]

private theorem integral_fourierInv_mul_fourierLaplacePhase (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (∫ y, (𝓕⁻ g) y * fourierLaplacePhase y t) = g t := by
  let q := 𝓕⁻ g
  have h : (𝓕 q) t = g t := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f t)
    (FourierTransform.fourier_fourierInv_eq g)
  rw [_root_.SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at h
  simpa only [q, fourierLaplacePhase, smul_eq_mul, mul_comm] using h

/-- The part of a regularized line integral contributed by a constant operator
vanishes when the tilted time profile vanishes at zero. -/
theorem integral_fourierInv_smul_const_eq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (g : 𝓢(ℝ, ℂ)) (v : H) :
    (∫ y, (𝓕⁻ g) y • v) = g 0 • v := by
  have h := integral_fourierInv_mul_fourierLaplacePhase g 0
  rw [integral_smul_const]
  simpa only [fourierLaplacePhase, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one] using congrArg (fun a : ℂ ↦ a • v) h

/-- Inversion of a profile-weighted strong vector Laplace transform on its
initial vertical line, with frequencies parametrized by 2π. -/
theorem integrable_and_integral_fourierInv_smul_strongLaplace_eq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hcont : ∀ x, Continuous (fun t ↦ U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (a : ℝ) (ha : B < a) (g : 𝓢(ℝ, ℂ)) (x : H) :
    let f (y : ℝ) := (𝓕⁻ g) y • strongLaplace U hcont B hbound (fourierLaplaceLine a y) ha x
    Integrable f ∧ (∫ y, f y) =
      ∫ t in Ioi (0 : ℝ), g t • orbitLaplaceIntegrand U (a : ℂ) x t := by
  intro f
  let q := 𝓕⁻ g
  let A := orbitLaplaceIntegrand U (a : ℂ) x
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (y t : ℝ) : H := (q y * fourierLaplacePhase y t) • A t
  have hA : Integrable A μ :=
    integrableOn_orbitLaplaceIntegrand U hcont B hbound
      (by simpa only [Complex.ofReal_re] using ha) x
  have hAc : Continuous A := by
    dsimp [A, orbitLaplaceIntegrand]
    exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)).smul
      (hcont x)
  have hFc : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) := by
    have hp : Continuous (fun p : ℝ × ℝ ↦ fourierLaplacePhase p.1 p.2) := by
      unfold fourierLaplacePhase
      fun_prop
    exact ((q.continuous.comp continuous_fst).mul hp).smul (hAc.comp continuous_snd)
  have hF : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (q.integrable.norm.mul_prod hA.norm).mono' hFc.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      change ‖(q p.1 * fourierLaplacePhase p.1 p.2) • A p.2‖ ≤ ‖q p.1‖ * ‖A p.2‖
      rw [norm_smul, norm_mul, norm_fourierLaplacePhase, mul_one]
  have hsplit (y t : ℝ) :
      orbitLaplaceIntegrand U (fourierLaplaceLine a y) x t =
        fourierLaplacePhase y t • A t := by
    have hline : fourierLaplaceLine a y = (a : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im]
    dsimp only [A, orbitLaplaceIntegrand, fourierLaplacePhase]
    rw [smul_smul, ← Complex.exp_add, hline]
    congr 2
    push_cast
    ring
  have hp (y : ℝ) : f y = ∫ t, F y t ∂μ := by
    unfold f
    rw [strongLaplace_apply, ← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ by
      change q y • orbitLaplaceIntegrand U (fourierLaplaceLine a y) x t = F y t
      simp only [F, hsplit, smul_smul]
  have hg : Integrable (fun y ↦ ∫ t, F y t ∂μ) := hF.integral_prod_left
  refine ⟨hg.congr (Filter.Eventually.of_forall fun y ↦ (hp y).symm), ?_⟩
  change (∫ y, f y) = ∫ t, g t • A t ∂μ
  calc
    _ = ∫ y, ∫ t, F y t ∂μ := integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = ∫ t, (∫ y, F y t) ∂μ := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t ↦ by
        change (∫ y, (q y * fourierLaplacePhase y t) • A t) = g t • A t
        rw [integral_smul_const]
        change (∫ y, (𝓕⁻ g) y * fourierLaplacePhase y t) • A t = g t • A t
        rw [integral_fourierInv_mul_fourierLaplacePhase]

/-- Pairing one regularized jet resolvent with the inverse Fourier transform
on the starting line gives precisely its positive-time contribution. -/
theorem integral_fourierInv_mul_regularizedJet_eq
    (σ : ℝ) (w c : ℂ) (hwσ : w.re < σ)
    (g : 𝓢(ℝ, ℂ)) (hg₀ : g 0 = 0) :
    let f (y : ℝ) := (𝓕⁻ g) y * ((fourierLaplaceLine σ y - w)⁻¹ - (c - w)⁻¹)
    Integrable f ∧ (∫ y, f y) =
      ∫ t in Ioi (0 : ℝ), g t * Complex.exp ((w - (σ : ℂ)) * (t : ℂ)) := by
  intro f
  let U (t : ℝ) : ℂ →L[ℂ] ℂ := Complex.exp (w * (t : ℂ)) • ContinuousLinearMap.id ℂ ℂ
  have hcont (x : ℂ) : Continuous (fun t ↦ U t x) := by
    change Continuous (fun t : ℝ ↦ Complex.exp (w * (t : ℂ)) * x)
    fun_prop
  have hnorm (t : ℝ) (_ : 0 ≤ t) : ‖U t‖ ≤ Real.exp (w.re * t) := by
    change ‖Complex.exp (w * (t : ℂ)) • ContinuousLinearMap.id ℂ ℂ‖ ≤ _
    rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
  have horbit (z : ℂ) (t : ℝ) :
      orbitLaplaceIntegrand U z (1 : ℂ) t = Complex.exp ((w - z) * (t : ℂ)) := by
    change Complex.exp (-(z * (t : ℂ))) * (Complex.exp (w * (t : ℂ)) * 1) = _
    rw [mul_one, ← Complex.exp_add]
    congr 1
    ring
  have hlap (z : ℂ) (hz : w.re < z.re) :
      strongLaplace U hcont w.re hnorm z hz (1 : ℂ) = (z - w)⁻¹ := by
    rw [strongLaplace_apply]
    simp_rw [horbit]
    rw [integral_exp_mul_complex_Ioi (by simpa only [Complex.sub_re] using sub_neg.mpr hz),
      Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show w - z = -(z - w) by ring, div_neg, neg_div, neg_neg, one_div]
  have h := integrable_and_integral_fourierInv_smul_strongLaplace_eq
    U hcont w.re hnorm σ hwσ g (1 : ℂ)
  dsimp only at h
  simp_rw [hlap, horbit, smul_eq_mul] at h
  have hc : Integrable (fun y ↦ (𝓕⁻ g) y * (c - w)⁻¹) :=
    (𝓕⁻ g).integrable.mul_const _
  have hzero : (∫ y, (𝓕⁻ g) y * (c - w)⁻¹) = 0 := by
    simpa only [smul_eq_mul, hg₀, zero_mul] using integral_fourierInv_smul_const_eq g (c - w)⁻¹
  change Integrable (fun y ↦ (𝓕⁻ g) y * ((fourierLaplaceLine σ y - w)⁻¹ - (c - w)⁻¹)) ∧
    (∫ y, (𝓕⁻ g) y * ((fourierLaplaceLine σ y - w)⁻¹ - (c - w)⁻¹)) = _
  simp_rw [mul_sub]
  refine ⟨h.1.sub hc, ?_⟩
  rw [integral_sub h.1 hc, hzero, sub_zero, h.2]

/-- The scalar regularizing difference on the initial Laplace line is
dominated by the inverse-square height weight of the site. -/
theorem norm_sub_inv_sub_inv_le_of_re_gt_two
    (c : ℝ) (hc : 2 < c) (z w : ℂ) (hz : 2 < z.re) (hw : |w.re| ≤ 1 / 2) :
    ‖(z - w)⁻¹ - ((c : ℂ) - w)⁻¹‖ ≤
      (2 * (2 + |z.im|) * ‖(c : ℂ) - z‖) / (1 + |w.im|) ^ 2 := by
  have hden (u : ℂ) (hu : 2 < u.re) : 1 ≤ ‖u - w‖ := calc
    _ ≤ (u - w).re := by rw [Complex.sub_re]; linarith only [hu, (abs_le.mp hw).2]
    _ ≤ |(u - w).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _
  have hcden := hden (c : ℂ) (by simpa only [Complex.ofReal_re] using hc)
  have hzden := hden z hz
  have hcpos : 0 < ‖(c : ℂ) - w‖ := zero_lt_one.trans_le hcden
  have hzpos : 0 < ‖z - w‖ := zero_lt_one.trans_le hzden
  have hwc : |w.im| ≤ ‖(c : ℂ) - w‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((c : ℂ) - w)
  have hwz : |w.im| ≤ |z.im| + ‖z - w‖ := by
    calc
      _ = |z.im - (z - w).im| := by rw [Complex.sub_im, sub_sub_cancel]
      _ ≤ |z.im| + |(z - w).im| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le z.im (-(z - w).im)
      _ ≤ _ := add_le_add le_rfl (Complex.abs_im_le_norm _)
  have hC : 1 + |w.im| ≤ 2 * ‖(c : ℂ) - w‖ := by linarith only [hcden, hwc]
  have hZ : 1 + |w.im| ≤ (2 + |z.im|) * ‖z - w‖ := by
    have h := mul_le_mul_of_nonneg_left hzden (show 0 ≤ 1 + |z.im| by positivity)
    nlinarith only [hwz, h]
  have hprod : (1 + |w.im|) ^ 2 ≤
      ((2 + |z.im|) * ‖z - w‖) * (2 * ‖(c : ℂ) - w‖) := by
    rw [sq]
    exact mul_le_mul hZ hC (by positivity) (by positivity)
  have he : (z - w)⁻¹ - ((c : ℂ) - w)⁻¹ =
      ((c : ℂ) - z) / ((z - w) * ((c : ℂ) - w)) := by
    field_simp [norm_pos_iff.mp hzpos, norm_pos_iff.mp hcpos]
    ring
  rw [he, Complex.norm_div, norm_mul]
  apply (div_le_div_iff₀ (mul_pos hzpos hcpos) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hprod (norm_nonneg ((c : ℂ) - z))]

/-- Initial-line reciprocal differences may be integrated term by term. The
Schwartz weight absorbs the quadratic height dependence of the domination. -/
theorem hasSum_integral_fourierInv_mul_regularizedJets
    {ι : Type*} [Countable ι] (w : ι → ℂ) (hw : ∀ i, |(w i).re| ≤ 1 / 2)
    (hW : Summable (fun i ↦ 1 / (1 + |(w i).im|) ^ 2))
    (c σ : ℝ) (hc : 2 < c) (hσ : 2 < σ) (g : 𝓢(ℝ, ℂ)) (hg₀ : g 0 = 0) :
    HasSum (fun i ↦ ∫ t in Ioi (0 : ℝ), g t * Complex.exp ((w i - (σ : ℂ)) * (t : ℂ)))
      (∫ y, ∑' i, (𝓕⁻ g) y *
        ((fourierLaplaceLine σ y - w i)⁻¹ - ((c : ℂ) - w i)⁻¹)) := by
  let q : 𝓢(ℝ, ℂ) := 𝓕⁻ g
  let f (i : ι) (y : ℝ) := q y *
    ((fourierLaplaceLine σ y - w i)⁻¹ - ((c : ℂ) - w i)⁻¹)
  let u (i : ι) := 1 / (1 + |(w i).im|) ^ 2
  have hsingle (i : ι) : Integrable (f i) ∧ (∫ y, f i y) =
      ∫ t in Ioi (0 : ℝ), g t * Complex.exp ((w i - (σ : ℂ)) * (t : ℂ)) :=
    integral_fourierInv_mul_regularizedJet_eq σ (w i) (c : ℂ)
      (by linarith only [(abs_le.mp (hw i)).2, hσ]) g hg₀
  let A : ℝ := 2 + 2 * Real.pi
  let B : ℝ := |c - σ| + 2 * Real.pi
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let K (y : ℝ) := (4 * A * B) * ((1 + ‖y‖ ^ 2) * ‖q y‖)
  have hKI : Integrable K := by
    have hq : Integrable (fun y : ℝ ↦ (1 + ‖y‖ ^ 2) * ‖q y‖) := by
      simp_rw [add_mul, one_mul]
      exact q.integrable.norm.add (q.integrable_pow_mul volume 2)
    exact hq.const_mul _
  have hIm (y : ℝ) : |(fourierLaplaceLine σ y).im| = 2 * Real.pi * ‖y‖ := by
    change |2 * Real.pi * y| = _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity), Real.norm_eq_abs]
  have hAline (y : ℝ) : 2 + |(fourierLaplaceLine σ y).im| ≤ A * (1 + ‖y‖) := by
    rw [hIm]
    dsimp only [A]
    nlinarith only [Real.pi_nonneg, norm_nonneg y]
  have hBline (y : ℝ) : ‖(c : ℂ) - fourierLaplaceLine σ y‖ ≤ B * (1 + ‖y‖) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, hIm]
    change |c - σ| + 2 * Real.pi * ‖y‖ ≤ B * (1 + ‖y‖)
    dsimp only [B]
    nlinarith only [Real.pi_nonneg, mul_nonneg (abs_nonneg (c - σ)) (norm_nonneg y)]
  have hCoeff (y : ℝ) :
      2 * (2 + |(fourierLaplaceLine σ y).im|) * ‖(c : ℂ) - fourierLaplaceLine σ y‖ ≤
        (4 * A * B) * (1 + ‖y‖ ^ 2) := calc
    _ ≤ 2 * (A * (1 + ‖y‖)) * (B * (1 + ‖y‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hAline y) (by norm_num)) (hBline y)
        (norm_nonneg _) (by positivity)
    _ = (2 * A * B) * (1 + ‖y‖) ^ 2 := by ring
    _ ≤ (2 * A * B) * (2 * (1 + ‖y‖ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖y‖ - 1)]) (by positivity)
    _ = _ := by ring
  have hterm (i : ι) (y : ℝ) : ‖f i y‖ ≤ K y * u i := by
    have hs := norm_sub_inv_sub_inv_le_of_re_gt_two c hc (fourierLaplaceLine σ y) (w i)
      hσ (hw i)
    have hs' : ‖(fourierLaplaceLine σ y - w i)⁻¹ - ((c : ℂ) - w i)⁻¹‖ ≤
        (4 * A * B) * (1 + ‖y‖ ^ 2) * u i := by
      refine hs.trans ?_
      simpa only [u, div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right (hCoeff y) (show 0 ≤ u i by dsimp only [u]; positivity)
    change ‖q y * ((fourierLaplaceLine σ y - w i)⁻¹ - ((c : ℂ) - w i)⁻¹)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ ‖q y‖ * ((4 * A * B) * (1 + ‖y‖ ^ 2) * u i) :=
        mul_le_mul_of_nonneg_left hs' (norm_nonneg _)
      _ = _ := by dsimp only [K]; ring
  have hsum : Summable (fun i ↦ ∫ y, ‖f i y‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
      (hW.mul_left (∫ y, K y))
    intro i
    calc
      _ ≤ ∫ y, K y * u i := integral_mono (hsingle i).1.norm (hKI.mul_const _) (hterm i)
      _ = _ := integral_mul_const _ _
  exact (hasSum_integral_of_summable_integral_norm (fun i ↦ (hsingle i).1) hsum).congr_fun
    (fun i ↦ (hsingle i).2.symm)

end FourierLaplaceInversion

/-- The short-time contraction bound for a first-order displacement gives the
corresponding real-part inner product estimate. -/
private theorem re_inner_ge_mul_norm_sq_of_short_time_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℝ) (x y : H) (xₕ : ℝ → H)
    (havg : Tendsto xₕ (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hbound : ∀ (h : ℝ), 0 < h → ‖y - (h : ℂ) • xₕ h‖ ^ 2 ≤
      Real.exp (-2 * a * h) * ‖y‖ ^ 2) :
    a * ‖y‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
  have hExp : HasDerivAt (fun h : ℝ => Real.exp (-2 * a * h)) (-2 * a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * a)).exp
  have hslope : Tendsto (fun h : ℝ => (Real.exp (-2 * a * h) - 1) / h)
      (𝓝[>] 0) (𝓝 (-2 * a)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hExp.tendsto_slope_zero_right
  have hright : Tendsto (fun h : ℝ => (Real.exp (-2 * a * h) - 1) / h * ‖y‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((-2 * a) * ‖y‖ ^ 2)) :=
    hslope.mul_const _
  have hi : Tendsto (fun h => (⟪y, xₕ h⟫_ℂ).re) (𝓝[>] 0) (𝓝 (⟪y, x⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (continuous_inner.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds havg))
  have hh0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hleft : Tendsto (fun h : ℝ => -2 * (⟪y, xₕ h⟫_ℂ).re + h * ‖xₕ h‖ ^ 2)
      (𝓝[>] 0) (𝓝 (-2 * (⟪y, x⟫_ℂ).re)) := by
    simpa using (hi.const_mul (-2)).add (hh0.mul (havg.norm.pow 2))
  have hle := le_of_tendsto_of_tendsto hleft hright (by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have hb := hbound h hh'
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right] at hb
    change ‖y‖ ^ 2 - 2 * (((h : ℂ) * ⟪y, xₕ h⟫_ℂ).re) +
      ‖(h : ℂ) • xₕ h‖ ^ 2 ≤ Real.exp (-2 * a * h) * ‖y‖ ^ 2 at hb
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh'.le, mul_pow] at hb
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hh').2
    nlinarith only [hb])
  have hsym : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) y x
  rw [hsym] at hle
  linarith

/-- The short-time integral of a continuous vector-valued function gives the
displacement estimate with first-order term equal to the value at zero. -/
private theorem re_inner_ge_mul_norm_sq_of_intervalIntegral
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : ℝ) (F : ℝ → H) (hF : Continuous F) (y : H)
    (hbound : ∀ h > 0, ‖y - (∫ t in 0..h, F t)‖ ^ 2 ≤
      Real.exp (-2 * a * h) * ‖y‖ ^ 2) :
    a * ‖y‖ ^ 2 ≤ (⟪F 0, y⟫_ℂ).re := by
  let xₕ (h : ℝ) : H := h⁻¹ • (∫ t in 0..h, F t)
  have hderiv : HasDerivAt (fun h => ∫ t in 0..h, F t) (F 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have havg : Tendsto xₕ (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
    simpa [xₕ] using hderiv.tendsto_slope_zero_right
  apply re_inner_ge_mul_norm_sq_of_short_time_bound a (F 0) y xₕ havg
  intro h hh
  have hsmul : (h : ℂ) • xₕ h = ∫ t in 0..h, F t := by
    change h • (h⁻¹ • (∫ t in 0..h, F t)) = _
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  simpa only [hsmul] using hbound h hh

/-- The Laplace transform of a strongly continuous, exponentially bounded semigroup
satisfies the real-part inner product estimate used for a positive resolvent shift. -/
theorem strongLaplace_re_inner_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hU₀ : U 0 = ContinuousLinearMap.id ℂ H)
    (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (hsemigroup : ∀ s ≥ 0, ∀ t ≥ 0, U (s + t) = (U s).comp (U t))
    (c : ℂ) (hc : B < c.re) (x : H) :
    (c.re - B) * ‖strongLaplace U hcont B hbound c hc x‖ ^ 2 ≤
      (⟪x, strongLaplace U hcont B hbound c hc x⟫_ℂ).re := by
  let y := strongLaplace U hcont B hbound c hc x
  have hx : orbitLaplaceIntegrand U c x 0 = x := by
    simp [orbitLaplaceIntegrand, hU₀]
  change (c.re - B) * ‖y‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re
  nth_rw 1 [← hx]
  apply re_inner_ge_mul_norm_sq_of_intervalIntegral (c.re - B)
    (orbitLaplaceIntegrand U c x) (continuous_orbitLaplaceIntegrand U hcont c x) y
  intro h hh
  rw [← strongLaplace_sub_timeShift U hcont B hbound hsemigroup c hc x hh.le]
  change ‖y - (y - orbitLaplaceIntegrand U c y h)‖ ^ 2 ≤ _
  rw [sub_sub_cancel]
  calc
    ‖orbitLaplaceIntegrand U c y h‖ ^ 2 ≤ (Real.exp ((B - c.re) * h) * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_orbitLaplaceIntegrand_le U B hbound c y hh.le) 2
    _ = Real.exp (-2 * (c.re - B) * h) * ‖y‖ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      simp only [Nat.cast_ofNat]
      ring

/-- If a Mellin jet has a triangular action under translations with diagonal
`e^(z*t)`, the diagonal of its vector Laplace integral is `(c-z)⁻¹`.
The lower coefficients are the Laplace integrals of the original coefficients. -/
theorem apply_strongLaplace_jet
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (ℓ : ℕ → H →L[ℂ] ℂ) (a : ℕ → ℝ → ℂ)
    (c z : ℂ) (hc : B < c.re) (hcz : z.re < c.re) (j : ℕ)
    (hjet : ∀ (t : ℝ), 0 < t → ∀ x : H,
      ℓ j (U t x) = Complex.exp (z * (t : ℂ)) * ℓ j x +
        ∑ k ∈ Finset.range j, a k t * ℓ k x)
    (ha : ∀ k ∈ Finset.range j, IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(c * (t : ℂ))) * a k t) (Ioi (0 : ℝ)))
    (x : H) :
    ℓ j (strongLaplace U hcont B hbound c hc x) =
      (c - z)⁻¹ * ℓ j x +
        ∑ k ∈ Finset.range j,
          (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-(c * (t : ℂ))) * a k t) * ℓ k x := by
  rw [strongLaplace_apply]
  have hx := integrableOn_orbitLaplaceIntegrand U hcont B hbound hc x
  have hre : (z - c).re < 0 := by simpa only [Complex.sub_re] using sub_neg.mpr hcz
  have hd : IntegrableOn
      (fun t : ℝ ↦ Complex.exp ((z - c) * (t : ℂ)) * ℓ j x) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi hre 0).mul_const _
  have hl : ∀ k ∈ Finset.range j, IntegrableOn
      (fun t : ℝ ↦ (Complex.exp (-(c * (t : ℂ))) * a k t) * ℓ k x) (Ioi (0 : ℝ)) :=
    fun k hk ↦ (ha k hk).mul_const _
  calc
    _ = ∫ t : ℝ in Ioi (0 : ℝ),
        Complex.exp ((z - c) * (t : ℂ)) * ℓ j x +
          ∑ k ∈ Finset.range j, (Complex.exp (-(c * (t : ℂ))) * a k t) * ℓ k x := by
      rw [← (ℓ j).integral_comp_comm hx]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [orbitLaplaceIntegrand]
      rw [map_smul, smul_eq_mul, hjet t ht x, mul_add, ← mul_assoc, ← Complex.exp_add]
      rw [show -(c * (t : ℂ)) + z * (t : ℂ) = (z - c) * (t : ℂ) by ring]
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    _ = _ := by
      rw [integral_add hd (integrable_finsetSum _ hl), integral_mul_const,
        integral_finsetSum _ hl]
      rw [integral_exp_mul_complex_Ioi hre]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div,
        integral_mul_const]
      rw [← inv_neg, neg_sub]

/-- Continuations made from two points of a resolvent family agree at a common
shift whenever the two shifted operators are invertible. -/
theorem mul_inverse_shift_eq_of_resolvent_identity
    {A : Type*} [Ring A] [Algebra ℂ A] (R S V W : A) (c d z : ℂ)
    (hRS : (d - c) • (R * S) = R - S)
    (hV₁ : V * (1 + (z - c) • R) = 1)
    (hV₂ : (1 + (z - c) • R) * V = 1)
    (hW : (1 + (z - d) • S) * W = 1) : R * V = S * W := by
  let M := (1 : A) + (z - c) • R
  let N := (1 : A) + (z - d) • S
  have hcross : R * N = M * S := by
    simp only [N, M, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    calc
      _ = (R - S) + (S + (z - d) • (R * S)) := by abel
      _ = S + (z - c) • (R * S) := by
        rw [← hRS]
        calc
          _ = S + ((d - c) • (R * S) + (z - d) • (R * S)) := by abel
          _ = _ := by rw [← add_smul, show d - c + (z - d) = z - c by abel]
  have hcomm : M * R = R * M := by
    simp [M, add_mul, mul_add]
  calc
    R * V = (V * M) * (R * V) := by rw [hV₁, one_mul]
    _ = V * (M * R) * V := by simp only [mul_assoc]
    _ = V * R := by rw [hcomm, mul_assoc, mul_assoc, hV₂, mul_one]
    _ = V * R * (N * W) := by rw [hW, mul_one]
    _ = (V * (R * N)) * W := by simp only [mul_assoc]
    _ = S * W := by rw [hcross, ← mul_assoc V M S, hV₁, one_mul]

/-- A monomial times a decaying complex exponential is integrable on the positive ray. -/
private theorem integrableOn_cexp_neg_mul_pow_Ioi {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(a * (t : ℂ))) * (t : ℂ) ^ n)
      (Ioi (0 : ℝ)) := by
  let r : ℝ := a.re / 2
  have hr : 0 < r := half_pos ha
  let C : ℝ := (n.factorial : ℝ) / r ^ n
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const C).mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal).neg).mul
      (Complex.continuous_ofReal.pow n)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 ≤ t := (mem_Ioi.mp ht).le
    have hpow : t ^ n ≤ Real.exp (r * t) * C := by
      have h := (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp (r * t) (mul_nonneg hr.le ht₀) n)
      calc
        t ^ n = (r * t) ^ n / r ^ n := by
          rw [mul_pow, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero n hr.ne')]
        _ ≤ (Real.exp (r * t) * n.factorial) / r ^ n :=
          div_le_div_of_nonneg_right h (by positivity)
        _ = Real.exp (r * t) * C := mul_div_assoc _ _ _
    change ‖Complex.exp (-(a * (t : ℂ))) * (t : ℂ) ^ n‖ ≤ Real.exp (-r * t) * C
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht₀]
    calc
      _ ≤ Real.exp (-(a.re * t)) * (Real.exp (r * t) * C) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [r]
        ring

/-- The Laplace integral of a monomial on the positive ray. -/
private theorem integral_cexp_neg_mul_pow_Ioi {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (-(a * (t : ℂ))) * (t : ℂ) ^ n) =
      (n.factorial : ℂ) / a ^ (n + 1) := by
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact (lt_irrefl 0) ha
  induction n with
  | zero =>
    simpa [neg_mul] using integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
  | succ n ih =>
    let F (t : ℝ) := Complex.exp (-(a * (t : ℂ))) * (t : ℂ) ^ (n + 1)
    let G (t : ℝ) := Complex.exp (-(a * (t : ℂ))) * (t : ℂ) ^ n
    have hdiff (t : ℝ) (_ht : t ∈ Ici (0 : ℝ)) :
        HasDerivAt F (-a * F t + (n + 1 : ℂ) * G t) t := by
      have ht : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
        change HasDerivAt (⇑Complex.ofRealCLM) 1 t
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
          Complex.ofRealCLM.hasDerivAt (x := t)
      convert ((ht.const_mul (-a)).cexp.mul (ht.pow (n + 1))) using 1
      · funext x
        simp only [F, neg_mul, Pi.mul_apply, Pi.pow_apply]
      · simp only [F, G, neg_mul, mul_one, Nat.cast_succ, Nat.add_sub_cancel, Pi.pow_apply]
        ring
    have hF : IntegrableOn F (Ioi 0) := integrableOn_cexp_neg_mul_pow_Ioi ha (n + 1)
    have hG : IntegrableOn G (Ioi 0) := integrableOn_cexp_neg_mul_pow_Ioi ha n
    have hFin := hF.const_mul (-a)
    have hGin := hG.const_mul (n + 1 : ℂ)
    have hint : IntegrableOn (fun t => -a * F t + (n + 1 : ℂ) * G t) (Ioi 0) :=
      hFin.add hGin
    have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => hdiff t ((Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0) ht)) hint hF
    have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hdiff hint hlim
    have hF₀ : F 0 = 0 := by simp [F]
    rw [integral_add hFin hGin, integral_const_mul, integral_const_mul,
      hF₀, sub_zero, neg_mul, neg_add_eq_sub, sub_eq_zero] at hFTC
    have hGeval : (∫ t in Ioi (0 : ℝ), G t) = (n.factorial : ℂ) / a ^ (n + 1) := ih
    change (∫ t in Ioi (0 : ℝ), F t) = (n.succ.factorial : ℂ) / a ^ (n.succ + 1)
    calc
      _ = a⁻¹ * ((n + 1 : ℂ) * ((n.factorial : ℂ) / a ^ (n + 1))) := by
        rw [← hGeval, hFTC, ← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ a n.succ]
        field_simp

/-- Integrate the binomial action on a finite jet block with an explicit coefficient
for each lower jet. -/
private theorem apply_strongLaplace_binomial_block
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c z : ℂ) (hc : B < c.re) (hz : z.re < c.re) (n : ℕ)
    (L : Fin (n + 1) → H →L[ℂ] ℂ)
    (hjet : ∀ (t : ℝ), 0 < t → ∀ x : H,
      L (Fin.last n) (U t x) = ∑ i : Fin (n + 1),
        (Complex.exp (z * (t : ℂ)) * (t : ℂ) ^ (n - i.val) * (n.choose i.val : ℂ)) * L i x)
    (x : H) :
    L (Fin.last n) (strongLaplace U hcont B hbound c hc x) = ∑ i : Fin (n + 1),
      ((n.choose i.val : ℂ) * ((n - i.val).factorial : ℂ) /
        (c - z) ^ (n - i.val + 1)) * L i x := by
  let f (i : Fin (n + 1)) (t : ℝ) :=
    Complex.exp (-((c - z) * (t : ℂ))) * (t : ℂ) ^ (n - i.val) * (n.choose i.val : ℂ) * L i x
  have hcz : 0 < (c - z).re := by rwa [Complex.sub_re, sub_pos]
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), IntegrableOn (f i) (Ioi (0 : ℝ)) :=
    fun i _ ↦ ((integrableOn_cexp_neg_mul_pow_Ioi hcz (n - i.val)).mul_const _).mul_const _
  rw [strongLaplace_apply, ← (L (Fin.last n)).integral_comp_comm
    (integrableOn_orbitLaplaceIntegrand U hcont B hbound hc x)]
  calc
    _ = ∫ t : ℝ in Ioi (0 : ℝ), ∑ i : Fin (n + 1), f i t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only [orbitLaplaceIntegrand]
      rw [map_smul, smul_eq_mul, hjet t ht x, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : Complex.exp (-(c * (t : ℂ))) * Complex.exp (z * (t : ℂ)) =
          Complex.exp (-((c - z) * (t : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      dsimp only [f]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, he]
    _ = _ := by
      rw [integral_finsetSum _ hf]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f]
      rw [integral_mul_const, integral_mul_const, integral_cexp_neg_mul_pow_Ioi hcz]
      simp only [div_eq_mul_inv]
      ring


/-- Hahn–Banach transfers density of dual rows to their restrictions to a
subspace. Rows whose restrictions vanish can be omitted. -/
private theorem dense_span_restrictedDual_of_zero_outside
    {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : Submodule 𝕜 E) (Λ : ι → StrongDual 𝕜 E) (p : ι → Prop)
    (hΛ : Dense (Submodule.span 𝕜 (Set.range Λ) : Set (StrongDual 𝕜 E)))
    (hzero : ∀ i, ¬p i → (Λ i).comp K.subtypeL = 0) :
    Dense (Submodule.span 𝕜 (Set.range fun i : {i // p i} ↦ (Λ i).comp K.subtypeL) :
      Set (StrongDual 𝕜 K)) := by
  let r : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 K := K.subtypeL.precomp 𝕜
  have hr : Function.Surjective r := by
    intro f
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq K f
    exact ⟨g, ContinuousLinearMap.ext hg⟩
  have hmap : (Submodule.span 𝕜 (Set.range Λ)).map r.toLinearMap =
      Submodule.span 𝕜 (Set.range fun i ↦ (Λ i).comp K.subtypeL) := by
    rw [Submodule.map_span]
    change Submodule.span 𝕜 (r '' Set.range Λ) = _
    exact congrArg (Submodule.span 𝕜) (Set.range_comp r Λ).symm
  have hd : Dense (Submodule.span 𝕜 (Set.range fun i ↦ (Λ i).comp K.subtypeL) :
      Set (StrongDual 𝕜 K)) := by
    rw [← hmap]
    exact hr.denseRange.dense_image r.continuous hΛ
  refine hd.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  by_cases hi : p i
  · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · change (Λ i).comp K.subtypeL ∈ _
    rw [hzero i hi]
    exact (Submodule.span 𝕜 _).zero_mem

section LaplaceCommutation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- A bounded operator commuting with each nonnegative-time translation also commutes
with the vector Laplace operator. -/
theorem strongLaplace_comp_of_commute
    (U : ℝ → H →L[ℂ] H) (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c : ℂ) (hc : B < c.re) (A : H →L[ℂ] H)
    (hA : ∀ t ≥ 0, (U t).comp A = A.comp (U t)) :
    (strongLaplace U hcont B hbound c hc).comp A = A.comp (strongLaplace U hcont B hbound c hc) := by
  apply ContinuousLinearMap.ext
  intro x
  change strongLaplace U hcont B hbound c hc (A x) = A (strongLaplace U hcont B hbound c hc x)
  rw [strongLaplace_apply, strongLaplace_apply,
    ← A.integral_comp_comm (integrableOn_orbitLaplaceIntegrand U hcont B hbound hc x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [orbitLaplaceIntegrand]
  rw [map_smul]
  exact congrArg (Complex.exp (-(c * (t : ℂ))) • ·)
    (DFunLike.congr_fun (hA t (mem_Ioi.mp ht).le) x)

/-- A commuting action keeps its isotypes under the vector Laplace operator. -/
theorem strongLaplace_mem_actionIsotype {G : Type*} [Monoid G] [TopologicalSpace G]
    (U : ℝ → H →L[ℂ] H) (hcont : ∀ x, Continuous (fun t => U t x))
    (B : ℝ) (hbound : ∀ t ≥ 0, ‖U t‖ ≤ Real.exp (B * t))
    (c : ℂ) (hc : B < c.re) (ρ : G →* (H →L[ℂ] H))
    (hρ : ∀ g t, 0 ≤ t → (U t).comp (ρ g) = (ρ g).comp (U t))
    (ω : PontryaginDual G) {x : H} (hx : x ∈ actionIsotype ρ ω) :
    strongLaplace U hcont B hbound c hc x ∈ actionIsotype ρ ω := by
  apply (mem_actionIsotype _ _ _).2
  intro g
  have h := DFunLike.congr_fun (strongLaplace_comp_of_commute U hcont B hbound c hc (ρ g) (hρ g)) x
  change strongLaplace U hcont B hbound c hc (ρ g x) = ρ g (strongLaplace U hcont B hbound c hc x) at h
  rw [← h, (mem_actionIsotype _ _ _).1 hx g, map_smul]

end LaplaceCommutation

open scoped Ring in
/-- A unit shift at one center is a unit shift at any center related by the
two-parameter resolvent identity. -/
theorem isUnit_resolvent_shift_of_isUnit
    {A : Type*} [Ring A] [Algebra ℂ A] (R S : A) (c d z : ℂ)
    (hRS : (d - c) • (R * S) = R - S)
    (hSR : (c - d) • (S * R) = S - R)
    (hu : IsUnit (1 + (z - d) • S)) : IsUnit (1 + (z - c) • R) := by
  let M := (1 : A) + (d - c) • R
  let N := (1 : A) - (d - c) • S
  have hMS : M * S = R := by
    simp only [M, add_mul, one_mul, smul_mul_assoc, hRS]
    abel
  have hNR : N * R = S := by
    simp only [N, sub_mul, one_mul, smul_mul_assoc]
    rw [show d - c = -(c - d) by abel, neg_smul, hSR]
    abel
  have hMN : M * N = 1 := by
    rw [show N = (1 : A) - (d - c) • S by rfl, mul_sub, mul_one, mul_smul_comm, hMS]
    simp [M]
  have hNM : N * M = 1 := by
    rw [show M = (1 : A) + (d - c) • R by rfl, mul_add, mul_one, mul_smul_comm, hNR]
    simp [N]
  let U : Aˣ := ⟨M, N, hMN, hNM⟩
  have hprod : M * (1 + (z - d) • S) = 1 + (z - c) • R := by
    rw [mul_add, mul_one, mul_smul_comm, hMS]
    calc
      M + (z - d) • R = 1 + ((d - c) • R + (z - d) • R) := by dsimp [M]; abel
      _ = 1 + (z - c) • R := by rw [← add_smul, show d - c + (z - d) = z - c by abel]
  rw [← hprod]
  exact (show IsUnit M from ⟨U, rfl⟩).mul hu

open scoped Ring in
/-- The resolvent expressed in terms of one bounded base operator is holomorphic
wherever the affine shift is a unit. -/
theorem analyticOnNhd_mul_resolvent_shift_inverse
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (R : A) (c : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ R * (1 + (z - c) • R)⁻¹ʳ)
      {z | IsUnit (1 + (z - c) • R)} := by
  intro z hz
  have hAffine : AnalyticAt ℂ (fun z : ℂ ↦ (1 : A) + (z - c) • R) z :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  obtain ⟨U, hU⟩ := hz
  have hInv : AnalyticAt ℂ (Ring.inverse : A → A) (1 + (z - c) • R) := by
    rw [← hU]
    exact analyticAt_inverse U
  have h := hInv.comp (f := fun z : ℂ ↦ (1 : A) + (z - c) • R) hAffine
  exact (analyticAt_const (v := R)).mul h

open scoped Ring in
/-- Changing the center of an invertible resolvent shift costs at most the
norm of the affine inverse factor at the old center. The continued value
agrees at the two centers. -/
theorem inverse_resolvent_shift_eq_and_norm_le_of_inverse_at
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A] (hOne : ‖(1 : A)‖ ≤ 1)
    (R S W : A) (c d z : ℂ)
    (hRS : (d - c) • (R * S) = R - S)
    (hSR : (c - d) • (S * R) = S - R)
    (hW₁ : W * (1 + (z - d) • S) = 1)
    (hW₂ : (1 + (z - d) • S) * W = 1) :
    let M := (1 : A) + (z - c) • R
    IsUnit M ∧ M⁻¹ʳ = W * (1 + (c - d) • S) ∧
      ‖M⁻¹ʳ‖ ≤ ‖W‖ * (1 + ‖c - d‖ * ‖S‖) ∧ R * M⁻¹ʳ = S * W := by
  intro M
  let N := (1 : A) + (z - d) • S
  let U := (1 : A) + (d - c) • R
  let L := (1 : A) + (c - d) • S
  have hUnit : IsUnit M := isUnit_resolvent_shift_of_isUnit R S c d z hRS hSR
    ⟨⟨N, W, hW₂, hW₁⟩, rfl⟩
  have hUS : U * S = R := by
    simp only [U, add_mul, one_mul, smul_mul_assoc, hRS]
    abel
  have hUL : U * L = 1 := by
    simp only [L, mul_add, mul_one, mul_smul_comm, hUS]
    dsimp only [U]
    rw [add_assoc, ← add_smul, show d - c + (c - d) = 0 by abel, zero_smul, add_zero]
  have hprod : U * N = M := by
    change U * (1 + (z - d) • S) = _
    rw [mul_add, mul_one, mul_smul_comm, hUS]
    change 1 + (d - c) • R + (z - d) • R = 1 + (z - c) • R
    rw [add_assoc, ← add_smul, show d - c + (z - d) = z - c by abel]
  have hright : M * (W * L) = 1 := by
    calc
      M * (W * L) = U * (N * W) * L := by rw [← hprod]; simp only [mul_assoc]
      _ = 1 := by rw [show N * W = 1 from hW₂, mul_one, hUL]
  have hV : M⁻¹ʳ = W * L := by
    calc
      M⁻¹ʳ = M⁻¹ʳ * 1 := (mul_one _).symm
      _ = M⁻¹ʳ * (M * (W * L)) := by rw [hright]
      _ = W * L := by rw [← mul_assoc, Ring.inverse_mul_cancel M hUnit, one_mul]
  refine ⟨hUnit, hV, ?_, ?_⟩
  · have hL : ‖L‖ ≤ 1 + ‖c - d‖ * ‖S‖ := by
      calc
        _ ≤ ‖(1 : A)‖ + ‖(c - d) • S‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_smul]; exact add_le_add hOne le_rfl
    rw [hV]
    exact (norm_mul_le W L).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg W))
  · exact mul_inverse_shift_eq_of_resolvent_identity R S M⁻¹ʳ W c d z hRS
      (Ring.inverse_mul_cancel M hUnit) (Ring.mul_inverse_cancel M hUnit) hW₂

/-- Summability of the positive part of the logarithmic determinant loss gives
one positive lower bound for every finite determinant product. -/
theorem one_le_exp_tsum_max_neg_log_mul_norm_finset_prod
    {ι : Type*} (d : ι → ℂ) (hne : ∀ i, d i ≠ 0)
    (hs : Summable (fun i ↦ max 0 (-Real.log ‖d i‖))) (S : Finset ι) :
    1 ≤ Real.exp (∑' i, max 0 (-Real.log ‖d i‖)) * ‖∏ i ∈ S, d i‖ := by
  let τ := ∑' i, max 0 (-Real.log ‖d i‖)
  have hpos : 0 < ‖∏ i ∈ S, d i‖ := by
    rw [Complex.norm_prod]
    exact Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hne i)
  have hlog : -Real.log ‖∏ i ∈ S, d i‖ ≤ τ := by
    rw [Complex.norm_prod, Real.log_prod (fun i _ ↦ norm_ne_zero_iff.mpr (hne i)),
      ← Finset.sum_neg_distrib]
    calc
      (∑ i ∈ S, -Real.log ‖d i‖) ≤ ∑ i ∈ S, max 0 (-Real.log ‖d i‖) :=
        Finset.sum_le_sum fun i _ ↦ le_max_right 0 (-Real.log ‖d i‖)
      _ ≤ τ := hs.sum_le_tsum S (fun i _ ↦ le_max_left 0 (-Real.log ‖d i‖))
  change 1 ≤ Real.exp τ * ‖∏ i ∈ S, d i‖
  rw [← Real.exp_log hpos, ← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by linarith)

/-- A nonnegative function bounded by an inverse-square height weight away from
a fixed height is summable when the original height weight is summable. -/
theorem summable_of_far_height_inverse_sq {ι : Type*}
    (height : ι → ℝ) (t C : ℝ) (hC : 0 ≤ C) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i)
    (hheight : Summable (fun i ↦ 1 / (1 + |height i|) ^ 2))
    (hfar : ∀ i, 1 ≤ |t - height i| → g i ≤ C / (t - height i) ^ 2) :
    Summable g := by
  refine summable_of_isBigO hheight (Asymptotics.IsBigO.of_bound (C * (2 + |t|) ^ 2) ?_)
  have ht : 0 < (2 + |t|) ^ 2 := by positivity
  have htend := hheight.tendsto_cofinite_zero
  filter_upwards [htend.eventually (Iio_mem_nhds (one_div_pos.mpr ht))] with i hi
  change 1 / (1 + |height i|) ^ 2 < 1 / (2 + |t|) ^ 2 at hi
  have htriangle : |height i| ≤ |t| + |t - height i| := by
    simpa [abs_sub_comm (height i) t, add_comm] using abs_sub_le (height i) t 0
  have ha : 1 ≤ |t - height i| := by
    by_contra! h
    have hsize : 1 + |height i| < 2 + |t| := by linarith
    have hsq := pow_lt_pow_left₀ hsize (by positivity : 0 ≤ 1 + |height i|) (by decide : 2 ≠ 0)
    exact (not_lt_of_ge (one_div_lt_one_div_of_lt (by positivity) hsq).le) hi
  have hsize : 1 + |height i| ≤ (2 + |t|) * |t - height i| := by
    have h := mul_nonneg (by positivity : 0 ≤ 1 + |t|) (sub_nonneg.mpr ha)
    nlinarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |height i|) hsize 2
  rw [mul_pow, sq_abs] at hsq
  rw [Real.norm_of_nonneg (hg i), Real.norm_of_nonneg (by positivity)]
  calc
    g i ≤ C / (t - height i) ^ 2 := hfar i ha
    _ ≤ C * (2 + |t|) ^ 2 * (1 / (1 + |height i|) ^ 2) := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ ?_ (by positivity)).mpr
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq hC
      · rw [← sq_abs]
        positivity

/-- The positive logarithmic loss of a horizontal complex quotient is bounded by
the squared horizontal distance of its denominator divided by twice the squared
vertical separation. -/
theorem max_neg_log_norm_sub_div_le_of_im_eq
    (s c w : ℂ) (hc : c.im = s.im) (hfar : s.im ≠ w.im) :
    max 0 (-Real.log ‖(s - w) / (c - w)‖) ≤
      (c.re - w.re) ^ 2 / (2 * (s.im - w.im) ^ 2) := by
  have hsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hs : s - w ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    rw [Complex.sub_im, Complex.zero_im] at him
    exact hfar (sub_eq_zero.mp him)
  have hcn : c - w ≠ 0 := by
    intro h
    apply hfar
    rw [← hc]
    have him := congrArg Complex.im h
    rw [Complex.sub_im, Complex.zero_im] at him
    exact sub_eq_zero.mp him
  have hsnorm : 0 < ‖s - w‖ := norm_pos_iff.mpr hs
  have hcnorm : 0 < ‖c - w‖ := norm_pos_iff.mpr hcn
  have hy : 0 < (s.im - w.im) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hfar)
  have hden : (s.im - w.im) ^ 2 ≤ ‖s - w‖ ^ 2 := by
    rw [hsq, Complex.sub_im]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hdiff : ‖c - w‖ ^ 2 - ‖s - w‖ ^ 2 ≤ (c.re - w.re) ^ 2 := by
    simp only [hsq, Complex.sub_re, Complex.sub_im, hc]
    linarith [sq_nonneg (s.re - w.re)]
  have hlog : -Real.log ‖(s - w) / (c - w)‖ =
      Real.log (‖c - w‖ ^ 2 / ‖s - w‖ ^ 2) / 2 := by
    rw [Complex.norm_div, Real.log_div hsnorm.ne' hcnorm.ne',
      Real.log_div (pow_ne_zero _ hcnorm.ne') (pow_ne_zero _ hsnorm.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  refine max_le (by positivity) ?_
  calc
    _ = Real.log (‖c - w‖ ^ 2 / ‖s - w‖ ^ 2) / 2 := hlog
    _ ≤ (‖c - w‖ ^ 2 / ‖s - w‖ ^ 2 - 1) / 2 :=
      div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (by positivity)) (by norm_num)
    _ = ((‖c - w‖ ^ 2 - ‖s - w‖ ^ 2) / ‖s - w‖ ^ 2) / 2 := by
      rw [sub_div (‖c - w‖ ^ 2) (‖s - w‖ ^ 2) (‖s - w‖ ^ 2),
        div_self (pow_ne_zero _ hsnorm.ne')]
    _ ≤ ((c.re - w.re) ^ 2 / ‖s - w‖ ^ 2) / 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hdiff (sq_nonneg _)) (by norm_num)
    _ ≤ (c.re - w.re) ^ 2 / (2 * (s.im - w.im) ^ 2) := by
      rw [div_div, mul_comm (‖s - w‖ ^ 2)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))

/-- For sites in a bounded real strip, the positive logarithmic loss at a unit
vertical separation or more has a uniform squared reciprocal bound. -/
theorem max_neg_log_norm_sub_div_le_of_abs_re_le
    (s c w : ℂ) (R : ℝ) (hc : c.im = s.im) (hw : |w.re| ≤ R)
    (hfar : 1 ≤ |s.im - w.im|) :
    max 0 (-Real.log ‖(s - w) / (c - w)‖) ≤
      ((|c.re| + R) ^ 2 / 2) / (s.im - w.im) ^ 2 := by
  have hne : s.im ≠ w.im := by
    intro h
    rw [h, sub_self, abs_zero] at hfar
    norm_num at hfar
  have habs : |c.re - w.re| ≤ |c.re| + R := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by simpa only [abs_neg] using add_le_add le_rfl hw)
  refine (max_neg_log_norm_sub_div_le_of_im_eq s c w hc hne).trans ?_
  rw [div_div]
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr (habs.trans (le_abs_self _))) (by positivity)

/-- The difference of the reciprocal diagonals at two points off the sites is
absolutely summable under the inverse-square height condition. -/
theorem summable_norm_sub_reciprocal_of_summable_height
    {ι : Type*} (w : ι → ℂ) (c z : ℂ) (hc : ∀ i, c ≠ w i)
    (hz : ∀ i, z ≠ w i)
    (hw : Summable (fun i ↦ 1 / (1 + |(w i).im|) ^ 2)) :
    Summable (fun i ↦ ‖(z - w i)⁻¹ - (c - w i)⁻¹‖) := by
  have aux (s : ℂ) : Summable (fun i ↦ (‖s - w i‖⁻¹) ^ 2) := by
    refine summable_of_far_height_inverse_sq (fun i ↦ (w i).im) s.im 1
      (by norm_num) _ (fun _ ↦ sq_nonneg _) hw ?_
    intro i hi
    have hpos : 0 < |s.im - (w i).im| := zero_lt_one.trans_le hi
    have hnorm : |s.im - (w i).im| ≤ ‖s - w i‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (s - w i)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    rw [sq_abs] at hsq
    rw [inv_pow, one_div]
    exact inv_anti₀ (sq_pos_of_ne_zero (abs_pos.mp hpos)) hsq
  have h := ((aux z).add (aux c)).mul_left (‖c - z‖ / 2)
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have hdiff : (z - w i)⁻¹ - (c - w i)⁻¹ =
      (c - z) * (z - w i)⁻¹ * (c - w i)⁻¹ := by
    field_simp [sub_ne_zero.mpr (hz i), sub_ne_zero.mpr (hc i)]
    ring
  have hbound : 2 * (‖z - w i‖⁻¹ * ‖c - w i‖⁻¹) ≤
      (‖z - w i‖⁻¹) ^ 2 + (‖c - w i‖⁻¹) ^ 2 := by
    nlinarith only [sq_nonneg (‖z - w i‖⁻¹ - ‖c - w i‖⁻¹)]
  rw [hdiff, norm_mul, norm_mul, norm_inv, norm_inv, mul_assoc]
  calc
    _ = (‖c - z‖ / 2) * (2 * (‖z - w i‖⁻¹ * ‖c - w i‖⁻¹)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

/-- A logarithmic bound on the number of sites in each unit-radius height window
bounds the inverse-square loss away from a chosen height. The constant is
uniform in the chosen height and in finite subsets of sites. -/
theorem summable_and_tsum_inv_sq_far_height_le_log {ι : Type*}
    (y : ι → ℝ) {C X : ℝ} (hC : 0 ≤ C) (hX : 1 ≤ X)
    (hcount : ∀ (v : ℝ) (S : Finset ι), (∀ i ∈ S, |y i - v| ≤ 1) →
      (S.card : ℝ) ≤ C * Real.log (X + |v| + 2))
    (t : ℝ) :
    let P := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
    let g (i : ι) := if 1 ≤ |t - y i| then 1 / (t - y i) ^ 2 else 0
    let B := (16 * C * P) * (1 + Real.log (X + |t| + 2))
    Summable g ∧ (∑' i, g i) ≤ B ∧ ∀ S : Finset ι, ∑ i ∈ S, g i ≤ B := by
  classical
  intro P g B
  let u := X + |t| + 2
  let L := 1 + Real.log u
  have hu : 1 ≤ u := by dsimp [u]; linarith [abs_nonneg t]
  have hu₀ := zero_lt_one.trans_le hu
  have hlog (v : ℝ) (n : ℕ) (hv : |v| ≤ |t| + (n : ℝ)) :
      Real.log (X + |v| + 2) ≤ 2 * L * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    let z := (n : ℝ) + 1
    have hz : 1 ≤ z := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hz₀ := zero_lt_one.trans_le hz
    have hsize : X + |v| + 2 ≤ u * z := by
      have h := mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg (α := ℝ) n)
      dsimp [u, z] at h ⊢
      nlinarith
    have hsmall : Real.log z ≤ 2 * z ^ (1 / 2 : ℝ) := by
      have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz₀ (1 / 2 : ℝ))
      rw [Real.log_rpow hz₀] at he
      linarith
    have hroot : 1 ≤ z ^ (1 / 2 : ℝ) := Real.one_le_rpow hz (by norm_num)
    have hlogu := Real.log_nonneg hu
    calc
      _ ≤ Real.log (u * z) := Real.log_le_log (by linarith [abs_nonneg v]) hsize
      _ = Real.log u + Real.log z := Real.log_mul hu₀.ne' hz₀.ne'
      _ ≤ _ := by
        have h := mul_nonneg hlogu (sub_nonneg.mpr hroot)
        change Real.log u + Real.log z ≤ 2 * (1 + Real.log u) * z ^ (1 / 2 : ℝ)
        nlinarith only [hsmall, h, hlogu]
  have hbin (n : ℕ) (S : Finset ι) (hS : ∀ i ∈ S, ⌊|y i - t|⌋₊ = n) :
      ∑ _i ∈ S, (1 : ℝ) ≤ (4 * C * L) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    let pos (i : ι) := 0 ≤ y i - t
    have hfloor (i : ι) (hi : i ∈ S) : (n : ℝ) ≤ |y i - t| ∧ |y i - t| < (n : ℝ) + 1 := by
      rw [← hS i hi]
      exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
    have hpos (i : ι) (hi : i ∈ S.filter pos) : |y i - (t + (n : ℝ))| ≤ 1 := by
      obtain ⟨hi, hsign⟩ := Finset.mem_filter.mp hi
      obtain ⟨hlo, hhi⟩ := hfloor i hi
      rw [abs_of_nonneg (show 0 ≤ y i - t from hsign)] at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hneg (i : ι) (hi : i ∈ S.filter (fun i ↦ ¬ pos i)) : |y i - (t - (n : ℝ))| ≤ 1 := by
      obtain ⟨hi, hsign⟩ := Finset.mem_filter.mp hi
      obtain ⟨hlo, hhi⟩ := hfloor i hi
      rw [abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ y i - t from hsign))] at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htpos : |t + (n : ℝ)| ≤ |t| + (n : ℝ) := by
      simpa only [Nat.abs_cast] using abs_add_le t (n : ℝ)
    have htneg : |t - (n : ℝ)| ≤ |t| + (n : ℝ) := by
      simpa only [sub_eq_add_neg, abs_neg, Nat.abs_cast] using abs_add_le t (-(n : ℝ))
    have hplus := (hcount _ _ hpos).trans (mul_le_mul_of_nonneg_left (hlog _ n htpos) hC)
    have hminus := (hcount _ _ hneg).trans (mul_le_mul_of_nonneg_left (hlog _ n htneg) hC)
    have hsum := Finset.sum_filter_add_sum_filter_not S pos (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum ⊢
    rw [← hsum]
    calc
      _ ≤ C * (2 * L * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) +
          C * (2 * L * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) := add_le_add hplus hminus
      _ = _ := by ring
  let p (i : ι) := 1 / (1 + |y i - t|) ^ 2
  have hp : Summable p ∧ (∑' i, p i) ≤ (4 * C * L) * P :=
    tsum_zeroWeights_le_of_bins (fun i ↦ y i - t) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (4 * C * L) hbin
  have hp₄ : Summable (fun i ↦ 4 * p i) := hp.1.mul_left 4
  have hg₀ (i : ι) : 0 ≤ g i := by
    dsimp [g]
    split_ifs <;> positivity
  have hgp (i : ι) : g i ≤ 4 * p i := by
    dsimp only [g, p]
    split_ifs with h
    · have hpos : 0 < |t - y i| := zero_lt_one.trans_le h
      have hsq : (1 + |t - y i|) ^ 2 ≤ (2 * |t - y i|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [abs_sub_comm (y i) t, ← sq_abs (t - y i), mul_one_div]
      exact (div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity)).mpr (by nlinarith only [hsq])
    · positivity
  have hg := Summable.of_nonneg_of_le hg₀ hgp hp₄
  have hB : (∑' i, g i) ≤ B := calc
    _ ≤ ∑' i, 4 * p i := hg.tsum_le_tsum hgp hp₄
    _ = 4 * (∑' i, p i) := by rw [tsum_mul_left]
    _ ≤ 4 * ((4 * C * L) * P) := mul_le_mul_of_nonneg_left hp.2 (by norm_num)
    _ = _ := by dsimp only [B, L, u]; ring
  exact ⟨hg, hB, fun S ↦ (hg.sum_le_tsum S fun i _ ↦ hg₀ i).trans hB⟩

/-- Logarithmic height-window counts and a clearance from the nearby sites
bound the total positive log loss of the horizontal determinant ratios. The
bound applies to the whole series and to every finite subset of sites. -/
theorem summable_and_tsum_max_neg_log_norm_sub_div_le_log_height
    {ι : Type*} (w : ι → ℂ) {C X r : ℝ} (hC : 0 ≤ C) (hX : 1 ≤ X) (hr : 0 ≤ r)
    (hcount : ∀ (v : ℝ) (S : Finset ι), (∀ i ∈ S, |(w i).im - v| ≤ 1) →
      (S.card : ℝ) ≤ C * Real.log (X + |v| + 2))
    (s c : ℂ) (him : c.im = s.im) (hc : r < c.re)
    (hstrip : ∀ i, |(w i).re| ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i, |s.im - (w i).im| < 1 → δ ≤ ‖s - w i‖) :
    let P := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
    let D := (|c.re| + r) ^ 2 / 2
    let N := max 0 (-Real.log (δ / (|c.re| + r + 1)))
    let L := 1 + Real.log (X + |s.im| + 2)
    let B := (16 * C * P * D + C * N) * L
    let g (i : ι) := max 0 (-Real.log ‖(s - w i) / (c - w i)‖)
    Summable g ∧ (∑' i, g i) ≤ B ∧ ∀ S : Finset ι, ∑ i ∈ S, g i ≤ B := by
  classical
  intro P D N L B g
  let near (i : ι) := |s.im - (w i).im| < 1
  let f (i : ι) := if 1 ≤ |s.im - (w i).im| then 1 / (s.im - (w i).im) ^ 2 else 0
  let M := |c.re| + r + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hN : 0 ≤ N := le_max_left _ _
  have hnear (i : ι) (hi : near i) : g i ≤ N := by
    have hden : 0 < ‖c - w i‖ := by
      apply norm_pos_iff.mpr
      intro h
      have he := congrArg Complex.re h
      rw [Complex.sub_re, Complex.zero_re] at he
      linarith only [he, hc, (abs_le.mp (hstrip i)).2]
    have hcap : ‖c - w i‖ ≤ M := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, him]
      have hre : |c.re - (w i).re| ≤ |c.re| + r := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (by simpa only [abs_neg] using hstrip i))
      exact add_le_add hre (show |s.im - (w i).im| < 1 from hi).le
    have hratio : δ / M ≤ ‖(s - w i) / (c - w i)‖ := by
      rw [Complex.norm_div]
      exact (div_le_div_of_nonneg_left hδ.le hden hcap).trans
        (div_le_div_of_nonneg_right (hsep i hi) hden.le)
    exact max_le_max le_rfl (neg_le_neg (Real.log_le_log (div_pos hδ hM) hratio))
  have hfar (i : ι) (hi : ¬ near i) : g i ≤ D * f i := by
    have hi' : 1 ≤ |s.im - (w i).im| := le_of_not_gt hi
    rw [show f i = 1 / (s.im - (w i).im) ^ 2 from ite_eq_left hi', mul_one_div]
    exact max_neg_log_norm_sub_div_le_of_abs_re_le s c (w i) r him (hstrip i) hi'
  obtain ⟨_, _, hf⟩ :=
    summable_and_tsum_inv_sq_far_height_le_log (fun i ↦ (w i).im) hC hX hcount s.im
  have hbound (S : Finset ι) : ∑ i ∈ S, g i ≤ B := by
    let S₁ := S.filter near
    let S₂ := S.filter fun i ↦ ¬ near i
    have hcard : (S₁.card : ℝ) ≤ C * L := by
      refine (hcount s.im S₁ (fun i hi ↦ ?_)).trans ?_
      · rw [abs_sub_comm]
        exact (show |s.im - (w i).im| < 1 from (Finset.mem_filter.mp hi).2).le
      · dsimp [L]
        rw [mul_add, mul_one]
        exact le_add_of_nonneg_left hC
    have hfirst : ∑ i ∈ S₁, g i ≤ (C * L) * N := calc
      _ ≤ ∑ i ∈ S₁, N := Finset.sum_le_sum fun i hi ↦ hnear i (Finset.mem_filter.mp hi).2
      _ = (S₁.card : ℝ) * N := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hN
    have hsecond : ∑ i ∈ S₂, g i ≤ D * ((16 * C * P) * L) := calc
      _ ≤ ∑ i ∈ S₂, D * f i := Finset.sum_le_sum fun i hi ↦ hfar i (Finset.mem_filter.mp hi).2
      _ = D * (∑ i ∈ S₂, f i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf S₂) hD
    calc
      _ = (∑ i ∈ S₁, g i) + ∑ i ∈ S₂, g i :=
        (Finset.sum_filter_add_sum_filter_not S near g).symm
      _ ≤ (C * L) * N + D * ((16 * C * P) * L) := add_le_add hfirst hsecond
      _ = _ := by dsimp only [B]; ring
  have hs := summable_of_sum_le (show 0 ≤ g from fun _ ↦ le_max_left _ _) hbound
  exact ⟨hs, hs.tsum_le_of_sum_le hbound, hbound⟩

end BoundedLaplace

open Filter in
open scoped Topology in
/-- An ambient output aperture observed through an injective lifting and a
quotient map has the same trace as its compression to the quotient. -/
theorem hilbertTrace_compressedAperture_eq_ambient
    {X W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (i : X →L[ℂ] W) (hi : Function.Injective i) (q : W →L[ℂ] X)
    (P : W →L[ℂ] W) (A : nuclearEndomorphisms X) :
    let M := q.comp (P.comp i)
    let N := i.comp (A.val.comp q)
    ∃ hN : IsNuclearOperator N,
      hilbertTrace ⟨M * A.val, mul_mem_nuclearEndomorphisms_left M A⟩ =
        hilbertTrace ⟨P * N, mul_mem_nuclearEndomorphisms_left P ⟨N, hN⟩⟩ := by
  intro M N
  obtain ⟨hN, _⟩ := traceNorm_sandwich_le A.val A.property q i
  let B : nuclearEndomorphisms W := ⟨N, hN⟩
  let right := q.comp P
  let A₀ := A.val.comp right
  have hA₀ : IsNuclearOperator A₀ := by
    obtain ⟨a, φ, y, ha, hφ, hy, hseries⟩ :=
      (isNuclearOperator_iff_isBanachNuclear A.val).mp A.property
    let pre := (ContinuousLinearMap.compL ℂ W X ℂ).flip right
    have hpre : Tendsto (fun n ↦ (φ n).comp right) atTop (𝓝 0) := by
      change Tendsto (⇑pre ∘ φ) atTop (𝓝 0)
      simpa only [map_zero] using (pre.continuous.tendsto 0).comp hφ
    exact (isNuclearOperator_iff_isBanachNuclear A₀).mpr
      ⟨a, fun n ↦ (φ n).comp right, y, ha, hpre, hy, fun x ↦ hseries (right x)⟩
  have hfactor := isNuclearOperator_factor_comps i hi A₀ hA₀
  have hleft : A₀.comp i = A.val * M := by
    simp only [A₀, right, M, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hright : i.comp A₀ = B.val * P := by
    simp only [A₀, right, B, N, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  refine ⟨hN, ?_⟩
  calc
    hilbertTrace ⟨M * A.val, mul_mem_nuclearEndomorphisms_left M A⟩ =
        hilbertTrace ⟨A.val * M, mul_mem_nuclearEndomorphisms_right M A⟩ :=
      spectralRestriction_cyclic M A
    _ = hilbertTrace ⟨A₀.comp i, hfactor.1⟩ :=
      congrArg hilbertTrace (Subtype.ext hleft.symm)
    _ = hilbertTrace ⟨i.comp A₀, hfactor.2⟩ := by
      rw [hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
      exact nuclearTrace_factor_comps (hilbert_approximationProperty (H := X))
        (hilbert_approximationProperty (H := W)) i hi A₀ hA₀
    _ = hilbertTrace ⟨B.val * P, mul_mem_nuclearEndomorphisms_right P B⟩ :=
      congrArg hilbertTrace (Subtype.ext hright)
    _ = hilbertTrace ⟨P * B.val, mul_mem_nuclearEndomorphisms_left P B⟩ :=
      (spectralRestriction_cyclic P B).symm

/-- A nuclear action on a closed invariant subspace has the same trace as the
ambient action preceded by projection onto that subspace. -/
theorem hilbertTrace_mul_starProjection_eq_nuclearRestriction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Submodule ℂ H) [CompleteSpace K] (C : H →L[ℂ] H)
    (D : nuclearEndomorphisms K) (hD : ∀ x : K, (D.val x : H) = C x.val) :
    ∃ hC : IsNuclearOperator (C * K.starProjection),
      hilbertTrace ⟨C * K.starProjection, hC⟩ = hilbertTrace D := by
  let i := K.subtypeL
  let q := K.orthogonalProjectionOnto
  obtain ⟨hN, htrace⟩ := hilbertTrace_compressedAperture_eq_ambient i
    (show Function.Injective i from Subtype.val_injective) q 1 D
  have hM : q.comp ((1 : H →L[ℂ] H).comp i) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self]
    exact K.orthogonalProjectionOnto_mem_subspace_eq_self x
  have hfactor : i.comp (D.val.comp q) = C * K.starProjection := by
    ext x
    change (D.val (q x) : H) = C (K.starProjection x)
    rw [hD, K.starProjection_apply]
  let hC : IsNuclearOperator (C * K.starProjection) := hfactor ▸ hN
  refine ⟨hC, ?_⟩
  have hleft : (⟨(q.comp ((1 : H →L[ℂ] H).comp i)) * D.val,
      mul_mem_nuclearEndomorphisms_left _ D⟩ : nuclearEndomorphisms K) = D :=
    Subtype.ext ((congrArg (fun M ↦ M * D.val) hM).trans (one_mul _))
  have hright : (⟨1 * i.comp (D.val.comp q),
      mul_mem_nuclearEndomorphisms_left _ ⟨_, hN⟩⟩ : nuclearEndomorphisms H) =
      ⟨C * K.starProjection, hC⟩ := Subtype.ext ((one_mul _).trans hfactor)
  rw [hleft, hright] at htrace
  exact htrace.symm

section WidthKernelLaplace

set_option quotPrecheck false

open Function MeasureTheory NumberField Set
open scoped NNReal

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C[" K "]" => IdeleClassGroup (𝓞 K) K
local notation "μ[" K "]" => ideleClassTamagawaMeasure K
local notation "W[" K "; " c ", " s "]" => CompactIntervalSobolev μ[K] (logIdeleClassNorm K) (-c) c s
local notation "ν[" K "; " c ", " s "]" => intervalSobolevMeasure μ[K] (logIdeleClassNorm K) (-c) c s
local notation "m[" K "]" => (continuousIdeleClassNorm K : C[K] →ₜ* ℝ≥0ˣ)
local notation "Θ[" K "; " a ", " hc ", " hs "]" => globalThetaSobolev K a (neg_le_self hc) hs
local notation "Q[" K "; " a ", " hc ", " hs "]" => spectralSobolevQuotient K a (neg_le_self hc) hs
local notation "ρ[" K "; " a ", " hc ", " hs "]" => spectralWidthQuotientTranslation (F := K) a hc hs
local notation "T[" K "; " hc ", " hs ", " g "]" =>
  hardySobolevTranslation μ[K] m[K] _ _ _ (neg_le_self hc) hs g


/-- The closed width transport kernel for one norm-one character. -/
def spectralWidthFixedTypeKernel (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (J : Q[F; a, hβ, hs] →L[ℂ] Q[F; a, hα, hs])
    (ω : PontryaginDual (ideleClassNorm F).ker) : Submodule ℂ Q[F; a, hβ, hs] :=
  J.ker ⊓ actionIsotype ((ρ[F; a, hβ, hs]).comp (ideleClassNorm F).ker.subtype) ω

/-- The fixed type narrowing kernel inherits completeness from the wide quotient. -/
theorem isClosed_spectralWidthFixedTypeKernel (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (J : Q[F; a, hβ, hs] →L[ℂ] Q[F; a, hα, hs])
    (ω : PontryaginDual (ideleClassNorm F).ker) :
    IsClosed (spectralWidthFixedTypeKernel a hα hβ hs J ω : Set Q[F; a, hβ, hs]) :=
  J.isClosed_ker.inter (isClosed_actionIsotype _ ω)

/-- The fixed type narrowing kernel is a Hilbert space with the inherited structure. -/
instance completeSpace_spectralWidthFixedTypeKernel (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (J : Q[F; a, hβ, hs] →L[ℂ] Q[F; a, hα, hs])
    (ω : PontryaginDual (ideleClassNorm F).ker) :
    CompleteSpace (spectralWidthFixedTypeKernel a hα hβ hs J ω) :=
  (isClosed_spectralWidthFixedTypeKernel a hα hβ hs J ω).completeSpace_coe

/-- At fixed wide width, increasing the narrower width decreases the kernel
on each fixed norm-one character space. -/
theorem spectralWidthFixedTypeKernel_le_of_width_le (a : ℝ) {α β γ s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hαβ : α ≤ β) (hs : 0 ≤ s)
    (Iαγ : W[F; γ, s] →L[ℂ] W[F; α, s])
    (Iβγ : W[F; γ, s] →L[ℂ] W[F; β, s])
    (Jαγ : Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hα, hs])
    (Jβγ : Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hIαγ : ∀ x, (Iαγ x : C[F] → ℂ) =ᵐ[ν[F; α, s]] (x : C[F] → ℂ))
    (hIβγ : ∀ x, (Iβγ x : C[F] → ℂ) =ᵐ[ν[F; β, s]] (x : C[F] → ℂ))
    (hJαγ : ∀ x, Jαγ (Θ[F; a, hγ, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (Iαγ x))
    (hJβγ : ∀ x, Jβγ (Θ[F; a, hγ, hs].mkQ x) = Θ[F; a, hβ, hs].mkQ (Iβγ x))
    (ω : PontryaginDual (ideleClassNorm F).ker) :
    spectralWidthFixedTypeKernel a hβ hγ hs Jβγ ω ≤
      spectralWidthFixedTypeKernel a hα hγ hs Jαγ ω := by
  obtain ⟨Iαβ, Jαβ, _, hIαβ, hJαβ, _, _, _⟩ :=
    exists_spectralSobolevQuotient_widthTransport (F := F) a hα hαβ hs
  have heq := spectralSobolevQuotient_widthTransport_comp a hα hβ hγ hs
    Iαβ Iβγ Iαγ Jαβ Jβγ Jαγ hIαβ hIβγ hIαγ hJαβ hJβγ hJαγ
  intro x hx
  have hzero : Jβγ x = 0 := hx.1
  refine ⟨?_, hx.2⟩
  change Jαγ x = 0
  rw [heq, ContinuousLinearMap.comp_apply, hzero, map_zero]

open Filter in
open scoped Topology in
/-- In a single wide metric, the actual width-kernel projections and a strongly
exhausting output aperture converge jointly after a fixed nuclear operator. -/
theorem tendsto_traceNorm_aperture_mul_spectralWidthKernel
    {ι κ : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [Preorder κ] [IsDirectedOrder κ] [Nonempty κ]
    (a : ℝ) {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (width : ι → ℝ) (hwidth : Monotone width) (hpos : ∀ i, 0 ≤ width i)
    (I : ∀ i, W[F; γ, s] →L[ℂ] W[F; width i, s])
    (J : ∀ i, Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hpos i, hs])
    (hI : ∀ i x, (I i x : C[F] → ℂ) =ᵐ[ν[F; width i, s]] (x : C[F] → ℂ))
    (hJ : ∀ i x, J i (Θ[F; a, hγ, hs].mkQ x) = Θ[F; a, hpos i, hs].mkQ (I i x))
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (M : κ → Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hγ, hs]) (D : ℝ) (hD : ∀ r, ‖M r‖ ≤ D)
    (hM : ∀ x, Tendsto (fun r ↦ M r x) atTop (𝓝 x))
    (A : nuclearEndomorphisms (Q[F; a, hγ, hs])) :
    let K (i : ι) : ClosedSubmodule ℂ (Q[F; a, hγ, hs]) :=
      ⟨spectralWidthFixedTypeKernel a (hpos i) hγ hs (J i) ω,
        isClosed_spectralWidthFixedTypeKernel a (hpos i) hγ hs (J i) ω⟩
    let P (i : ι) := (K i).toSubmodule.starProjection
    let Plim := (⨅ i, K i).toSubmodule.starProjection
    let right (B : Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hγ, hs]) :
        nuclearEndomorphisms (Q[F; a, hγ, hs]) :=
      ⟨A.val * B, mul_mem_nuclearEndomorphisms_right B A⟩
    Tendsto (fun p : ι × κ ↦ traceNorm
      (⟨M p.2 * (right (P p.1)).val, mul_mem_nuclearEndomorphisms_left (M p.2) (right (P p.1))⟩ -
        right Plim)) (atTop ×ˢ atTop) (𝓝 0) := by
  intro K
  have hK : Antitone K := by
    intro i j hij
    change spectralWidthFixedTypeKernel a (hpos j) hγ hs (J j) ω ≤
      spectralWidthFixedTypeKernel a (hpos i) hγ hs (J i) ω
    exact spectralWidthFixedTypeKernel_le_of_width_le a (hpos i) (hpos j) hγ (hwidth hij) hs
      (I i) (I j) (J i) (J j) (hI i) (hI j) (hJ i) (hJ j) ω
  exact tendsto_traceNorm_aperture_mul_projection_of_antitone K hK M D hD hM A

/-- The canonical orthogonal representative of a class in the weighted strip
quotient, regarded as an element of the ambient weighted space. -/
@[no_expose] def spectralWidthQuotientOrthogonalLift (a : ℝ) {γ s : ℝ}
    (hγ : 0 ≤ γ) (hs : 0 ≤ s) : Q[F; a, hγ, hs] →L[ℂ] W[F; γ, s] := by
  let θ := Θ[F; a, hγ, hs]
  let : CompleteSpace θ :=
    (globalThetaSobolev_closed_complete_separable (F := F) a (neg_le_self hγ) hs).2.1
  exact θ.orthogonal.subtypeL.comp
    θ.quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap

open scoped InnerProductSpace in
/-- The orthogonal representative is isometric and its Hilbert adjoint is the
quotient map. -/
theorem spectralWidthQuotientOrthogonalLift_spec (a : ℝ) {γ s : ℝ}
    (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    let i := spectralWidthQuotientOrthogonalLift (F := F) a hγ hs
    (∀ x, ‖i x‖ = ‖x‖) ∧ i.adjoint = Θ[F; a, hγ, hs].mkQL := by
  intro i
  let θ := Θ[F; a, hγ, hs]
  let : CompleteSpace θ :=
    (globalThetaSobolev_closed_complete_separable (F := F) a (neg_le_self hγ) hs).2.1
  let e := θ.quotientEquivOrthogonal
  have hi (x : Q[F; a, hγ, hs]) : i x = (e x : W[F; γ, s]) := rfl
  refine ⟨fun x ↦ (congrArg norm (hi x)).trans (e.norm_map x), ?_⟩
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff θ.mkQL i).mpr
  intro u x
  have hp : e (θ.mkQL u) = θ.orthogonal.orthogonalProjectionOnto u := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    let p := θ.orthogonal.orthogonalProjectionOnto u
    change θ.mkQ u = e.symm p
    rw [show e.symm p = θ.mkQ (p : W[F; γ, s]) from
      θ.quotientEquivOrthogonal_symm_eq_mk _ p.property]
    apply (Submodule.Quotient.eq θ).2
    change u - θ.orthogonal.starProjection u ∈ θ
    have hu := θ.orthogonal.sub_starProjection_mem_orthogonal u
    rwa [θ.orthogonal_orthogonal] at hu
  calc
    ⟪θ.mkQL u, x⟫_ℂ = ⟪e (θ.mkQL u), e x⟫_ℂ := (e.inner_map_map _ _).symm
    _ = ⟪u, i x⟫_ℂ := by
      rw [hp, hi]
      exact θ.orthogonal.inner_orthogonalProjectionOnto_eq_of_mem_right (e x) u

private theorem symmetricWidthDensity_exp_abs {γ : ℝ} (hγ : 0 ≤ γ) (s t : ℝ) :
    intervalSobolevDensity (-γ) γ s t = Real.exp (2 * γ * |t|) * (1 + t ^ 2) ^ (s / 2) := by
  unfold intervalSobolevDensity
  congr 1
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_right]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [abs_of_nonpos ht, max_eq_left]
    · congr 1
      ring
    · exact Real.exp_le_exp.mpr (by nlinarith)

/-- At fixed Sobolev order the ratio of two symmetric strip densities is purely exponential. -/
theorem symmetricWidthDensity_eq_exp_mul {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (s t : ℝ) :
    intervalSobolevDensity (-β) β s t =
      Real.exp (-2 * (γ - β) * |t|) * intervalSobolevDensity (-γ) γ s t := by
  rw [symmetricWidthDensity_exp_abs hβ, symmetricWidthDensity_exp_abs hγ]
  have harg : 2 * β * |t| = -2 * (γ - β) * |t| + 2 * γ * |t| := by ring
  rw [harg, Real.exp_add, mul_assoc]

set_option maxHeartbeats 750000 in
open scoped ENNReal in
/-- Transporting a function supported outside a log interval from the wide metric
to the narrow metric reduces its norm by the exponential of the width gap. -/
theorem norm_widthTransport_le_of_log_support {β γ s L : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (hI : ∀ u, (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] (u : C[F] → ℂ))
    (u : W[F; γ, s]) (f : C[F] → ℂ)
    (hu : (u : C[F] → ℂ) =ᵐ[ν[F; γ, s]] f)
    (hf : Function.support f ⊆ {g | L ≤ |logIdeleClassNorm F g|}) :
    ‖I u‖ ≤ Real.exp (-(γ - β) * L) * ‖u‖ := by
  let d (w : ℝ) (g : C[F]) : ℝ := intervalSobolevDensity (-w) w s (logIdeleClassNorm F g)
  let outside : Set C[F] := {g | L ≤ |logIdeleClassNorm F g|}
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * (γ - β) * L))
  have hγ := hβ.trans hβγ
  have hpos (w : ℝ) (hw : 0 ≤ w) (g : C[F]) : 0 < d w g := by
    rw [show d w g = _ from symmetricWidthDensity_exp_abs hw s (logIdeleClassNorm F g)]
    positivity
  have hweight (g : C[F]) {L' : ℝ} (hg : L' ≤ |logIdeleClassNorm F g|) :
      d β g ≤ Real.exp (-2 * (γ - β) * L') * d γ g := by
    rw [show d β g = _ from symmetricWidthDensity_eq_exp_mul hβ hγ s (logIdeleClassNorm F g)]
    have hmul := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * (γ - β) by linarith)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (hpos γ hγ g).le
  have ht : Continuous (logIdeleClassNorm F) :=
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous))).log fun g ↦
        ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt _))
  have houtside : MeasurableSet outside := measurableSet_le measurable_const ht.abs.measurable
  have hν : ν[F; β, s] ≤ ν[F; γ, s] := by
    change (μ[F]).withDensity (fun g ↦ ENNReal.ofReal (d β g)) ≤
      (μ[F]).withDensity (fun g ↦ ENNReal.ofReal (d γ g))
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun g ↦ ENNReal.ofReal_le_ofReal (by
      simpa only [mul_zero, Real.exp_zero, one_mul] using hweight g (abs_nonneg _))
  have hdom : (ν[F; β, s]).restrict outside ≤ c • ν[F; γ, s] := by
    have hdom' : (ν[F; β, s]).restrict outside ≤ c • (ν[F; γ, s]).restrict outside := by
      change ((μ[F]).withDensity (fun g ↦ ENNReal.ofReal (d β g))).restrict outside ≤
        c • ((μ[F]).withDensity (fun g ↦ ENNReal.ofReal (d γ g))).restrict outside
      rw [restrict_withDensity houtside, restrict_withDensity houtside, ← withDensity_smul' _ _
        (show c ≠ ∞ from ENNReal.ofReal_ne_top)]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem houtside] with g hg
      change ENNReal.ofReal (d β g) ≤ c * ENNReal.ofReal (d γ g)
      rw [show c * ENNReal.ofReal (d γ g) =
        ENNReal.ofReal (Real.exp (-2 * (γ - β) * L) * d γ g) from
        (ENNReal.ofReal_mul (Real.exp_pos _).le).symm]
      exact ENNReal.ofReal_le_ofReal (hweight g hg)
    apply hdom'.trans
    gcongr
    exact Measure.restrict_le_self
  have huf : (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] f :=
    (hI u).trans ((Measure.absolutelyContinuous_of_le hν).ae_eq hu)
  have hfm := (Lp.aestronglyMeasurable (I u)).congr huf
  have hnorm := eLpNorm_le_of_measure_le_smul (f := f) (p := 2) hdom
  have hroot : c ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal (Real.exp (-(γ - β) * L)) := by
    have hexponent : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    dsimp only [c]
    rw [hexponent, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    ring
  rw [eLpNorm_restrict_eq_of_support_subset hfm hf, hroot, smul_eq_mul,
    ← eLpNorm_congr_ae huf, ← eLpNorm_congr_ae hu] at hnorm
  have hfin : ENNReal.ofReal (Real.exp (-(γ - β) * L)) *
      eLpNorm (u : C[F] → ℂ) 2 ν[F; γ, s] ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_ne_top
  rw [Lp.norm_def, Lp.norm_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono hfin hnorm

set_option maxHeartbeats 750000 in
/-- The exterior part of an actual ambient cutoff is exponentially small in the
narrow metric. -/
theorem norm_widthTransport_modulatedCutoff_complement_le {β γ s R ε L : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (hI : ∀ u, (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] (u : C[F] → ℂ))
    {ρ : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ)
    (hplateau : ∀ g, |logIdeleClassNorm F g| ≤ L → ρ g = 1)
    (u : W[F; γ, s]) :
    ‖I ((1 - modulatedCutoffOperator m[F] ν[F; γ, s] hρ) u)‖ ≤
      Real.exp (-(γ - β) * L) * ‖u‖ := by
  let P := modulatedCutoffOperator m[F] ν[F; γ, s] hρ
  let f : C[F] → ℂ := fun g ↦ (1 - (ρ g : ℂ)) * u g
  have hrep : ((u - P u : W[F; γ, s]) : C[F] → ℂ) =ᵐ[ν[F; γ, s]] f := by
    filter_upwards [Lp.coeFn_sub u (P u), modulatedCutoffOperator_apply m[F] ν[F; γ, s] hρ u]
      with g hsub hP
    change (u - P u : W[F; γ, s]) g = u g - (P u) g at hsub
    change (P u) g = (ρ g : ℂ) * u g at hP
    rw [hsub, hP]
    dsimp [f]
    ring
  have hsupport : Function.support f ⊆ {g | L ≤ |logIdeleClassNorm F g|} := by
    intro g hg
    by_contra h
    have hlt : |logIdeleClassNorm F g| < L := lt_of_not_ge h
    apply hg
    simp [f, hplateau g hlt.le]
  have hnorm : ‖u - P u‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hrep] with g hg
    have hle : ρ g ≤ 1 := (le_abs_self (ρ g)).trans (hρ.abs_le_one g)
    have hsymbol : ‖(1 : ℂ) - (ρ g : ℂ)‖ ≤ 1 := by
      rw [show (1 : ℂ) - (ρ g : ℂ) = ((1 - ρ g : ℝ) : ℂ) by simp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hρ.nonneg g]
    rw [hg]
    change ‖(1 - (ρ g : ℂ)) * u g‖ ≤ ‖u g‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hsymbol
  change ‖I ((1 - P) u)‖ ≤ _
  rw [sub_apply, one_apply_eq_self]
  exact (norm_widthTransport_le_of_log_support hβ hβγ I hI (u - P u) f hrep hsupport).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le)

set_option maxHeartbeats 750000 in
/-- The transported quotient aperture defect factors through its ambient weighted multiplier. -/
theorem spectralWidthQuotient_transport_aperture_complement
    (a : ℝ) {β γ s : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (J : Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hJ : ∀ u, J (Θ[F; a, hγ, hs].mkQ u) = Θ[F; a, hβ, hs].mkQ (I u))
    (P : W[F; γ, s] →L[ℂ] W[F; γ, s]) :
    let i := spectralWidthQuotientOrthogonalLift (F := F) a hγ hs
    let q := Θ[F; a, hβ, hs].mkQL
    J.comp (1 - i.adjoint.comp (P.comp i)) = q.comp (I.comp ((1 - P).comp i)) := by
  intro i q
  have hi : ∀ x, ‖i x‖ = ‖x‖ := (spectralWidthQuotientOrthogonalLift_spec a hγ hs).1
  have hleft : i.adjoint.comp i = 1 := (i.norm_map_iff_adjoint_comp_self).mp hi
  have hJ' (u : W[F; γ, s]) : J (i.adjoint u) = q (I u) := by
    rw [show i.adjoint = Θ[F; a, hγ, hs].mkQL from
      (spectralWidthQuotientOrthogonalLift_spec a hγ hs).2]
    exact hJ u
  apply ContinuousLinearMap.ext
  intro x
  have hix : i.adjoint (i x) = x := by
    simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using DFunLike.congr_fun hleft x
  change J (x - i.adjoint (P (i x))) = q (I (i x - P (i x)))
  calc
    _ = J (i.adjoint (i x - P (i x))) := congrArg J (by rw [map_sub, hix])
    _ = _ := hJ' _

set_option maxHeartbeats 750000 in
/-- In fixed wide and narrow Sobolev metrics, the actual output aperture defect
decays in the narrow operator norm over any symmetric log plateau. -/
theorem norm_spectralWidthQuotient_transport_modulatedAperture_complement_le
    (a : ℝ) {β γ s R ε L : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (J : Q[F; a, hβ.trans hβγ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hI : ∀ u, (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] (u : C[F] → ℂ))
    (hJ : ∀ u, J (Θ[F; a, hβ.trans hβγ, hs].mkQ u) = Θ[F; a, hβ, hs].mkQ (I u))
    {ρ : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ)
    (hplateau : ∀ g, |logIdeleClassNorm F g| ≤ L → ρ g = 1) :
    let i := spectralWidthQuotientOrthogonalLift (F := F) a (hβ.trans hβγ) hs
    let P := modulatedCutoffOperator m[F] ν[F; γ, s] hρ
    ‖J.comp (1 - i.adjoint.comp (P.comp i))‖ ≤ Real.exp (-(γ - β) * L) := by
  intro i P
  let q := Θ[F; a, hβ, hs].mkQL
  have hfactor : J.comp (1 - i.adjoint.comp (P.comp i)) =
      q.comp (I.comp ((1 - P).comp i)) :=
    spectralWidthQuotient_transport_aperture_complement a hβ (hβ.trans hβγ) hs I J hJ P
  rw [hfactor]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  change ‖q (I ((1 - P) (i x)))‖ ≤ _
  calc
    _ ≤ ‖I ((1 - P) (i x))‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ Real.exp (-(γ - β) * L) * ‖i x‖ :=
      norm_widthTransport_modulatedCutoff_complement_le hβ hβγ I hI hρ hplateau (i x)
    _ = _ := congrArg (_ * ·) ((spectralWidthQuotientOrthogonalLift_spec a (hβ.trans hβγ) hs).1 x)

set_option maxHeartbeats 750000 in
/-- The standard interval in the definition of the modulated cutoff provides an
explicit logarithmic plateau for the narrow operator norm bound. -/
theorem norm_spectralWidthQuotient_transport_modulatedAperture_complement_log_le
    (a : ℝ) {β γ s R ε : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (J : Q[F; a, hβ.trans hβγ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hI : ∀ u, (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] (u : C[F] → ℂ))
    (hJ : ∀ u, J (Θ[F; a, hβ.trans hβγ, hs].mkQ u) = Θ[F; a, hβ, hs].mkQ (I u))
    {ρ : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ)
    (hband : R⁻¹ + ε < R - ε) :
    let i := spectralWidthQuotientOrthogonalLift (F := F) a (hβ.trans hβγ) hs
    let P := modulatedCutoffOperator m[F] ν[F; γ, s] hρ
    let L := min (Real.log (R - ε)) (-Real.log (R⁻¹ + ε))
    ‖J.comp (1 - i.adjoint.comp (P.comp i))‖ ≤ Real.exp (-(γ - β) * L) := by
  intro i P L
  have hplateau (g : C[F]) (hg : |logIdeleClassNorm F g| ≤ L) : ρ g = 1 := by
    have hleft : 0 < R⁻¹ + ε := add_pos (inv_pos.mpr hρ.radius_pos) hρ.width_pos
    have hright : 0 < R - ε := hleft.trans hband
    have hgpos : 0 < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    have hlower : Real.log (R⁻¹ + ε) ≤ -L := by
      simpa only [neg_neg] using neg_le_neg (min_le_right (Real.log (R - ε)) (-Real.log (R⁻¹ + ε)))
    apply hρ.eq_one
    change ((ideleClassNorm F g).val : ℝ) ∈ Icc (R⁻¹ + ε) (R - ε)
    exact ⟨(Real.log_le_log_iff hleft hgpos).mp (hlower.trans (abs_le.mp hg).1),
      (Real.log_le_log_iff hgpos hright).mp ((abs_le.mp hg).2.trans (min_le_left _ _))⟩
  exact norm_spectralWidthQuotient_transport_modulatedAperture_complement_le
    (F := F) (L := L) a hβ hβγ hs I J hI hJ hρ hplateau

set_option maxHeartbeats 750000 in
/-- The wide aperture can reintroduce narrow-admitted components on the narrowing
kernel only at the logarithmic attenuation rate. -/
theorem norm_spectralWidthQuotient_transport_modulatedAperture_le_of_mem_ker
    (a : ℝ) {β γ s R ε : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (J : Q[F; a, hβ.trans hβγ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hI : ∀ u, (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] (u : C[F] → ℂ))
    (hJ : ∀ u, J (Θ[F; a, hβ.trans hβγ, hs].mkQ u) = Θ[F; a, hβ, hs].mkQ (I u))
    {ρ : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ)
    (hband : R⁻¹ + ε < R - ε) :
    let i := spectralWidthQuotientOrthogonalLift (F := F) a (hβ.trans hβγ) hs
    let P := modulatedCutoffOperator m[F] ν[F; γ, s] hρ
    let M := i.adjoint.comp (P.comp i)
    let L := min (Real.log (R - ε)) (-Real.log (R⁻¹ + ε))
    ∀ x ∈ J.ker, ‖J (M x)‖ ≤ Real.exp (-(γ - β) * L) * ‖x‖ := by
  intro i P M L x hx
  have hzero : J x = 0 := hx
  have hnorm : ‖J.comp (1 - M)‖ ≤ Real.exp (-(γ - β) * L) :=
    norm_spectralWidthQuotient_transport_modulatedAperture_complement_log_le
      (F := F) a hβ hβγ hs I J hI hJ hρ hband
  have herror : (J.comp (1 - M)) x = -J (M x) := by
    change J (x - M x) = _
    rw [map_sub, hzero, zero_sub]
  calc
    ‖J (M x)‖ = ‖(J.comp (1 - M)) x‖ := by rw [herror, norm_neg]
    _ ≤ ‖J.comp (1 - M)‖ * ‖x‖ := (J.comp (1 - M)).le_opNorm x
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

set_option maxHeartbeats 2000000 in
open scoped ENNReal in
/-- A compact modulated cutoff lifts narrow weighted representatives to
the wide space. Its operator norm is controlled by the outer log radius. -/
theorem exists_modulatedCutoff_widthLift {β γ s R ε : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) {ρ : C[F] → ℝ}
    (hρ : IsModulatedCutoff m[F] R ε ρ) :
    ∃ L : W[F; β, s] →L[ℂ] W[F; γ, s],
      ‖L‖ ≤ Real.exp ((γ - β) * Real.log R) ∧
      ∀ u, (L u : C[F] → ℂ) =ᵐ[ν[F; γ, s]] fun g ↦ (ρ g : ℂ) * u g := by
  let hγ := hβ.trans hβγ
  let S : Set C[F] := {g | |logIdeleClassNorm F g| ≤ Real.log R}
  let d (w : ℝ) (g : C[F]) : ℝ :=
    intervalSobolevDensity (-w) w s (logIdeleClassNorm F g)
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * (γ - β) * Real.log R))
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hS : MeasurableSet S := by
    have hlog : Continuous (logIdeleClassNorm F) :=
      (NNReal.continuous_coe.comp (Units.continuous_val.comp
        (isProperMap_ideleClassNorm F).continuous)).log fun g ↦
        ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt _))
    exact measurableSet_le hlog.abs.measurable measurable_const
  have hρS : Function.support ρ ⊆ S := by
    intro g hg
    have hg' := hρ.support_subset (subset_tsupport ρ hg)
    change ((ideleClassNorm F g).val : ℝ) ∈ Icc R⁻¹ R at hg'
    have hp : 0 < ((ideleClassNorm F g).val : ℝ) :=
      NNReal.coe_pos.mpr (Units.zero_lt _)
    change |Real.log ((ideleClassNorm F g).val : ℝ)| ≤ Real.log R
    refine abs_le.mpr ⟨?_, Real.log_le_log hp hg'.2⟩
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hρ.radius_pos) hg'.1
  have hdom : (ν[F; γ, s]).restrict S ≤ c • ν[F; β, s] := by
    have hr : (ν[F; γ, s]).restrict S ≤ c • (ν[F; β, s]).restrict S := by
      change ((μ[F]).withDensity (fun g ↦ ENNReal.ofReal (d γ g))).restrict S ≤
        c • ((μ[F]).withDensity (fun g ↦ ENNReal.ofReal (d β g))).restrict S
      rw [restrict_withDensity hS, restrict_withDensity hS, ← withDensity_smul' _ _ hc]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hS] with g hg
      change ENNReal.ofReal (d γ g) ≤ c * ENNReal.ofReal (d β g)
      rw [show d γ g = Real.exp (2 * (γ - β) * |logIdeleClassNorm F g|) * d β g by
        rw [show d β g = _ from symmetricWidthDensity_eq_exp_mul hβ hγ s
          (logIdeleClassNorm F g), ← mul_assoc, ← Real.exp_add]
        have hz : 2 * (γ - β) * |logIdeleClassNorm F g| +
            -2 * (γ - β) * |logIdeleClassNorm F g| = 0 := by ring
        rw [hz, Real.exp_zero, one_mul]]
      rw [show c * ENNReal.ofReal (d β g) =
        ENNReal.ofReal (Real.exp (2 * (γ - β) * Real.log R) * d β g) by
        exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm]
      apply ENNReal.ofReal_le_ofReal
      have hd : 0 ≤ d β g := by
        rw [show d β g = _ from symmetricWidthDensity_exp_abs hβ s (logIdeleClassNorm F g)]
        positivity
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hg (by linarith))) hd
    exact hr.trans (by gcongr; exact Measure.restrict_le_self)
  have hac : ν[F; γ, s] ≪ ν[F; β, s] :=
    (widthMeasure_haar_ac (F := F) γ s).1.trans (widthMeasure_haar_ac (F := F) β s).2
  let f (u : W[F; β, s]) (g : C[F]) : ℂ := (ρ g : ℂ) * u g
  have hfβ (u : W[F; β, s]) : MemLp (f u) 2 ν[F; β, s] :=
    (memLp_congr_ae (modulatedCutoffOperator_apply m[F] ν[F; β, s] hρ u)).mp
      (Lp.memLp (modulatedCutoffOperator m[F] ν[F; β, s] hρ u))
  have hfS (u : W[F; β, s]) : Function.support (f u) ⊆ S := fun g hg ↦
    hρS (fun hz ↦ hg (by simp [f, hz]))
  have hfγ (u : W[F; β, s]) : MemLp (f u) 2 ν[F; γ, s] := by
    have hm := (hfβ u).aestronglyMeasurable.mono_ac hac
    rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset hm (hfS u)]
    exact (hfβ u).of_measure_le_smul hc hdom
  let L₀ (u : W[F; β, s]) : W[F; γ, s] := (hfγ u).toLp (f u)
  have hL₀ (u : W[F; β, s]) : (L₀ u : C[F] → ℂ) =ᵐ[ν[F; γ, s]] f u :=
    (hfγ u).coeFn_toLp
  let A : W[F; β, s] →ₗ[ℂ] W[F; γ, s] :=
    { toFun := L₀
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hL₀ (u + v), hL₀ u, hL₀ v, Lp.coeFn_add (L₀ u) (L₀ v),
          hac.ae_eq (Lp.coeFn_add u v)] with g h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄]
        change (ρ g : ℂ) * (u + v) g = L₀ u g + L₀ v g
        rw [show (u + v) g = u g + v g from h₅, h₂, h₃]
        exact mul_add _ _ _
      map_smul' := by
        intro z u
        apply Lp.ext
        filter_upwards [hL₀ (z • u), hL₀ u, Lp.coeFn_smul z (L₀ u),
          hac.ae_eq (Lp.coeFn_smul z u)] with g h₁ h₂ h₃ h₄
        change L₀ (z • u) g = (z • L₀ u) g
        rw [h₁, h₃]
        change (ρ g : ℂ) * (z • u) g = z * L₀ u g
        rw [show (z • u) g = z * u g from h₄, h₂]
        exact mul_left_comm _ _ _ }
  have hbound (u : W[F; β, s]) : ‖A u‖ ≤ Real.exp ((γ - β) * Real.log R) * ‖u‖ := by
    have hsq : c ^ (1 / (2 : ℝ≥0∞)).toReal =
        ENNReal.ofReal (Real.exp ((γ - β) * Real.log R)) := by
      have hexponent : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
      dsimp only [c]
      rw [hexponent, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      ring
    have hr := eLpNorm_le_of_measure_le_smul (f := f u) (p := 2) hdom
    rw [eLpNorm_restrict_eq_of_support_subset (hfγ u).aestronglyMeasurable (hfS u),
      hsq, smul_eq_mul] at hr
    have hb' : eLpNorm (f u) 2 ν[F; β, s] ≤ eLpNorm (u : C[F] → ℂ) 2 ν[F; β, s] := by
      apply eLpNorm_mono_ae (hfβ u).aestronglyMeasurable
      exact .of_forall fun g ↦ by
        dsimp [f]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hρ.abs_le_one g)
    have hr' : eLpNorm (f u) 2 ν[F; γ, s] ≤
        ENNReal.ofReal (Real.exp ((γ - β) * Real.log R)) *
          eLpNorm (u : C[F] → ℂ) 2 ν[F; β, s] :=
      hr.trans (by gcongr)
    have hfin : ENNReal.ofReal (Real.exp ((γ - β) * Real.log R)) *
        eLpNorm (u : C[F] → ℂ) 2 ν[F; β, s] ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_ne_top
    change ‖L₀ u‖ ≤ _
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hL₀ u)]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono hfin hr'
  exact ⟨A.mkContinuous _ hbound, A.mkContinuous_norm_le (Real.exp_pos _).le hbound, hL₀⟩

set_option maxHeartbeats 1000000 in
/-- Paper: (12.5.1.4), p. 520. The bare mixed-width return with the full
physical aperture and a lower source floor has the difference of the two
gated strip traces. Compact lag separates opposite gates. The source
floor is retained inside both observed convolutions. -/
theorem exists_sharpTwoGate_bare_mixedWidthTrace
    (twist : ℝ) {β γ s R ε L₀ d lower upper : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (hs : 0 ≤ s) (φ : BruhatCompactSupport C[F])
    (hLag : ∀ y, φ.val y ≠ 0 → |logIdeleClassNorm F y| ≤ d)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (hI : ∀ v, (I v : C[F] → ℂ) =ᵐ[ν[F; β, s]] (v : C[F] → ℂ))
    {ρ u b : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ)
    (hband : 0 < R⁻¹ + ε ∧ R⁻¹ + ε < R - ε)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ 1)
    (hb : Measurable b) (hbb : ∀ x, |b x| ≤ 1)
    (huρ : ∀ x, -L₀ ≤ logIdeleClassNorm F x → u x = ρ x)
    (hu₁ : ∀ x, logIdeleClassNorm F x ≤ L₀ → u x = 1)
    (hb₀ : ∀ x, logIdeleClassNorm F x < lower → b x = 0)
    (hb₁ : ∀ x, upper < logIdeleClassNorm F x → b x = 1)
    (hleft : -L₀ + d ≤ lower) (hright : upper + d ≤ L₀) :
    let hγ := hβ.trans hβγ
    let Pβ : W[F; β, s] →L[ℂ] W[F; β, s] := spectralProjection (F := F) twist hβ hs
    let Pγ : W[F; γ, s] →L[ℂ] W[F; γ, s] := spectralProjection (F := F) twist hγ hs
    let Cβ : W[F; β, s] →L[ℂ] W[F; β, s] :=
      hardySobolevTestAction μ[F] m[F] (-β) β s (neg_le_self hβ) hs φ
    let Cγ : W[F; γ, s] →L[ℂ] W[F; γ, s] :=
      hardySobolevTestAction μ[F] m[F] (-γ) γ s (neg_le_self hγ) hs φ
    let M (a : ℝ) : W[F; a, s] →L[ℂ] W[F; a, s] :=
      modulatedCutoffOperator m[F] ν[F; a, s] hρ
    let B (a : ℝ) : W[F; a, s] →L[ℂ] W[F; a, s] :=
      lpCutoffMultiplier ν[F; a, s] b hb hbb
    ∃ (L : W[F; β, s] →L[ℂ] W[F; γ, s])
      (T Tγ : nuclearEndomorphisms (W[F; γ, s])) (Tβ : nuclearEndomorphisms (W[F; β, s])),
      (∀ v, (L v : C[F] → ℂ) =ᵐ[ν[F; γ, s]] fun x ↦ (ρ x : ℂ) * v x) ∧
      T.val = (L.comp (Cβ.comp (B β))).comp (I.comp Pγ - Pβ.comp I) ∧
      Tγ.val = M γ * Cγ * B γ * Pγ ∧
      Tβ.val = M β * Cβ * B β * Pβ ∧
      hilbertTrace T = hilbertTrace Tγ - hilbertTrace Tβ := by
  intro hγ Pβ Pγ Cβ Cγ M B
  obtain ⟨L, -, hL⟩ := exists_modulatedCutoff_widthLift (F := F) (s := s) hβ hβγ hρ
  have hAc (a c : ℝ) : ν[F; a, s] ≪ ν[F; c, s] :=
    (widthMeasure_haar_ac (F := F) a s).1.trans (widthMeasure_haar_ac (F := F) c s).2
  have hInject : Injective I := by
    intro v w heq
    apply Lp.ext
    have hv := hI v
    rw [heq] at hv
    exact (hAc γ β).ae_eq (hv.symm.trans (hI w))
  have hIL : I.comp L = M β := by
    apply ContinuousLinearMap.ext
    intro v
    change I (L v) = M β v
    exact Lp.ext ((hI (L v)).trans (((hAc β γ).ae_eq (hL v)).trans
      (modulatedCutoffOperator_apply m[F] ν[F; β, s] hρ v).symm))
  have hLI : L.comp I = M γ := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hL (I v), (hAc γ β).ae_eq (hI v),
      modulatedCutoffOperator_apply m[F] ν[F; γ, s] hρ v] with x h₁ h₂ h₃
    change L (I v) x = M γ v x
    rw [h₁, h₂, h₃]
  have hIB : I.comp (B γ) = (B β).comp I := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hI (B γ v), (hAc β γ).ae_eq (lpCutoffMultiplier_apply
      ν[F; γ, s] b hb hbb v), lpCutoffMultiplier_apply ν[F; β, s] b hb hbb (I v),
      hI v] with x h₁ h₂ h₃ h₄
    change I (B γ v) x = B β (I v) x
    rw [h₁, h₂, h₃, h₄]
  have hIC : I.comp Cγ = Cβ.comp I :=
    ContinuousLinearMap.ext (widthTransport_conv hβ hγ hs I hI φ)
  let U : W[F; β, s] →L[ℂ] W[F; β, s] := lpCutoffMultiplier ν[F; β, s] u hu hub
  obtain ⟨hSupport, hPlateau⟩ := twoGate_stripTestAction_support hβ hs φ hLag hρ
    hu hub hb hbb huρ hu₁ hb₀ hb₁ hleft hright
  obtain ⟨hCPβ, -, hTβ, -⟩ := sharpTwoGate_stripTestAction_trace twist hβ hs φ hLag hρ
    hband hu hub hb hbb huρ hu₁ hb₀ hb₁ hleft hright
  obtain ⟨-, -, hTγ, -⟩ := sharpTwoGate_stripTestAction_trace twist hγ hs φ hLag hρ
    hband hu hub hb hbb huρ hu₁ hb₀ hb₁ hleft hright
  let Tβ : nuclearEndomorphisms (W[F; β, s]) := ⟨M β * Cβ * B β * Pβ, hTβ⟩
  let Tγ : nuclearEndomorphisms (W[F; γ, s]) := ⟨M γ * Cγ * B γ * Pγ, hTγ⟩
  let CPβ : nuclearEndomorphisms (W[F; β, s]) := ⟨Cβ * Pβ, hCPβ⟩
  let UCPβ : nuclearEndomorphisms (W[F; β, s]) :=
    ⟨U * CPβ.val, mul_mem_nuclearEndomorphisms_left U CPβ⟩
  have hDiscard : (UCPβ - Tβ).val = Cβ * (1 - B β) * Pβ := by
    change U * (Cβ * Pβ) - (M β * Cβ * B β * Pβ) = _
    change M β * Cβ * B β = U * Cβ * B β at hSupport
    change U * Cβ * (1 - B β) = Cβ * (1 - B β) at hPlateau
    rw [hSupport, ← hPlateau]
    noncomm_ring
  have hGate : (CPβ - (UCPβ - Tβ)).val = Cβ * (B β * Pβ) := by
    change Cβ * Pβ - (UCPβ - Tβ).val = _
    rw [hDiscard]
    noncomm_ring
  have hGateN : IsNuclearOperator (Cβ * (B β * Pβ)) :=
    hGate ▸ (CPβ - (UCPβ - Tβ)).property
  let K := L.comp (Cβ.comp ((B β).comp Pβ))
  have hK : IsNuclearOperator K := mixedWidth_nuclear_postcomp hGateN L
  obtain ⟨hKI, hIK⟩ := isNuclearOperator_factor_comps I hInject K hK
  let Vγ : nuclearEndomorphisms (W[F; γ, s]) := ⟨K.comp I, hKI⟩
  let Vβ : nuclearEndomorphisms (W[F; β, s]) := ⟨I.comp K, hIK⟩
  have hVβ : Vβ = Tβ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change I (L (Cβ (B β (Pβ v)))) = M β (Cβ (B β (Pβ v)))
    exact DFunLike.congr_fun hIL _
  have hTrV : hilbertTrace Vγ = hilbertTrace Tβ := by
    rw [← hVβ, hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
    exact nuclearTrace_factor_comps hilbert_approximationProperty
      hilbert_approximationProperty I hInject K hK
  refine ⟨L, Tγ - Vγ, Tγ, Tβ, hL, ?_, rfl, rfl, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    change M γ (Cγ (B γ (Pγ v))) - L (Cβ (B β (Pβ (I v)))) =
      L (Cβ (B β (I (Pγ v) - Pβ (I v))))
    simp only [map_sub]
    congr 1
    calc
      M γ (Cγ (B γ (Pγ v))) = L (I (Cγ (B γ (Pγ v)))) :=
        (DFunLike.congr_fun hLI _).symm
      _ = L (Cβ (I (B γ (Pγ v)))) := congrArg L (DFunLike.congr_fun hIC _)
      _ = L (Cβ (B β (I (Pγ v)))) :=
        congrArg (fun w ↦ L (Cβ w)) (DFunLike.congr_fun hIB _)
  · obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := W[F; γ, s])
    rw [← htr, map_sub, htr, htr, hTrV]

set_option maxHeartbeats 1000000 in
open Filter in
open scoped Topology in
/-- Paper: (12.5.1.4), p. 520. The full-mask bare mixed-width trace converges
to the difference of the uncut strip traces. The lower and upper edges of
the source floor may move separately subject to the lag bounds. The retreat
of the upper edge gives eventual plateau coverage at every fixed class. -/
theorem exists_sharpTwoGate_bare_mixedWidthTrace_tendsto
    (twist : ℝ) {β γ s d : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (hs : 0 ≤ s) (φ : BruhatCompactSupport C[F])
    (hLag : ∀ y, φ.val y ≠ 0 → |logIdeleClassNorm F y| ≤ d)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (hI : ∀ v, (I v : C[F] → ℂ) =ᵐ[ν[F; β, s]] (v : C[F] → ℂ))
    (R ε L₀ lower upper : ℕ → ℝ) (ρ u b : ℕ → C[F] → ℝ)
    (hρ : ∀ n, IsModulatedCutoff m[F] (R n) (ε n) (ρ n))
    (hband : ∀ n, 0 < (R n)⁻¹ + ε n ∧ (R n)⁻¹ + ε n < R n - ε n)
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, |u n x| ≤ 1)
    (hb : ∀ n, Measurable (b n)) (hbb : ∀ n x, |b n x| ≤ 1)
    (huρ : ∀ n x, -L₀ n ≤ logIdeleClassNorm F x → u n x = ρ n x)
    (hu₁ : ∀ n x, logIdeleClassNorm F x ≤ L₀ n → u n x = 1)
    (hb₀ : ∀ n x, logIdeleClassNorm F x < lower n → b n x = 0)
    (hb₁ : ∀ n x, upper n < logIdeleClassNorm F x → b n x = 1)
    (hleft : ∀ n, -L₀ n + d ≤ lower n) (hright : ∀ n, upper n + d ≤ L₀ n)
    (hL : Tendsto L₀ atTop atTop) (hupper : Tendsto upper atTop atBot) :
    let hγ := hβ.trans hβγ
    let Pβ : W[F; β, s] →L[ℂ] W[F; β, s] := spectralProjection (F := F) twist hβ hs
    let Pγ : W[F; γ, s] →L[ℂ] W[F; γ, s] := spectralProjection (F := F) twist hγ hs
    let Cβ : W[F; β, s] →L[ℂ] W[F; β, s] :=
      hardySobolevTestAction μ[F] m[F] (-β) β s (neg_le_self hβ) hs φ
    let Cγ : W[F; γ, s] →L[ℂ] W[F; γ, s] :=
      hardySobolevTestAction μ[F] m[F] (-γ) γ s (neg_le_self hγ) hs φ
    let B n := lpCutoffMultiplier ν[F; β, s] (b n) (hb n) (hbb n)
    ∃ (L : ℕ → W[F; β, s] →L[ℂ] W[F; γ, s])
      (T : ℕ → nuclearEndomorphisms (W[F; γ, s]))
      (hCPγ : IsNuclearOperator (Cγ * Pγ)) (hCPβ : IsNuclearOperator (Cβ * Pβ)),
      (∀ n v, (L n v : C[F] → ℂ) =ᵐ[ν[F; γ, s]] fun x ↦ (ρ n x : ℂ) * v x) ∧
      (∀ n, (T n).val = ((L n).comp (Cβ.comp (B n))).comp (I.comp Pγ - Pβ.comp I)) ∧
      Tendsto (fun n ↦ hilbertTrace (T n)) atTop
        (𝓝 (hilbertTrace ⟨_, hCPγ⟩ - hilbertTrace ⟨_, hCPβ⟩)) := by
  intro hγ Pβ Pγ Cβ Cγ B
  choose L T Tγ Tβ hLrep hT hTγ hTβ htrace using fun n ↦
    exists_sharpTwoGate_bare_mixedWidthTrace twist hβ hβγ hs φ hLag I hI (hρ n) (hband n)
      (hu n) (hub n) (hb n) (hbb n) (huρ n) (hu₁ n) (hb₀ n) (hb₁ n) (hleft n) (hright n)
  obtain ⟨hCPγ, hNγ, hlimγ⟩ := sharpTwoGate_stripTestAction_trace_tendsto twist hγ hs φ hLag
    R ε L₀ lower upper ρ u b hρ hband hu hub hb hbb huρ hu₁ hb₀ hb₁ hleft hright hL hupper
  obtain ⟨hCPβ, hNβ, hlimβ⟩ := sharpTwoGate_stripTestAction_trace_tendsto twist hβ hs φ hLag
    R ε L₀ lower upper ρ u b hρ hband hu hub hb hbb huρ hu₁ hb₀ hb₁ hleft hright hL hupper
  refine ⟨L, T, hCPγ, hCPβ, hLrep, hT, (hlimγ.sub hlimβ).congr fun n ↦ ?_⟩
  have hwide : (⟨_, hNγ n⟩ : nuclearEndomorphisms (W[F; γ, s])) = Tγ n :=
    Subtype.ext (hTγ n).symm
  have hnarrow : (⟨_, hNβ n⟩ : nuclearEndomorphisms (W[F; β, s])) = Tβ n :=
    Subtype.ext (hTβ n).symm
  rw [hwide, hnarrow, htrace n]

private theorem mixedWidth_bareTrace_assemble {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (I : X →L[ℂ] Y) (L : Y →L[ℂ] X) (hI : Injective I)
    (Cγ Pγ Aγ : X →L[ℂ] X) (Cβ Pβ Aβ B : Y →L[ℂ] Y)
    (hγ : IsNuclearOperator (Cγ * Pγ)) (hβ : IsNuclearOperator (Cβ * Pβ))
    (hIC : I.comp Cγ = Cβ.comp I)
    (hIL : I.comp L = Aβ) (hLI : L.comp I = Aγ)
    (hFloor : L.comp (Cβ.comp B) = L.comp Cβ) :
    ∃ (hT : IsNuclearOperator ((L.comp (Cβ.comp B)).comp (I.comp Pγ - Pβ.comp I)))
      (hTγ : IsNuclearOperator (Aγ * (Cγ * Pγ))) (hTβ : IsNuclearOperator (Aβ * (Cβ * Pβ))),
      hilbertTrace ⟨_, hT⟩ = hilbertTrace ⟨_, hTγ⟩ - hilbertTrace ⟨_, hTβ⟩ := by
  let Tγ : nuclearEndomorphisms X := ⟨Cγ * Pγ, hγ⟩
  let Tβ : nuclearEndomorphisms Y := ⟨Cβ * Pβ, hβ⟩
  let Sγ : nuclearEndomorphisms X := ⟨Aγ * Tγ.val, mul_mem_nuclearEndomorphisms_left Aγ Tγ⟩
  let Sβ : nuclearEndomorphisms Y := ⟨Aβ * Tβ.val, mul_mem_nuclearEndomorphisms_left Aβ Tβ⟩
  let K := L.comp Tβ.val
  have hK : IsNuclearOperator K := mixedWidth_nuclear_postcomp Tβ.property L
  let Bγ : nuclearEndomorphisms X := ⟨K.comp I, (isNuclearOperator_factor_comps I hI K hK).1⟩
  have hSβ : Sβ.val = I.comp K := by
    change Aβ.comp Tβ.val = I.comp (L.comp Tβ.val)
    rw [← ContinuousLinearMap.comp_assoc, hIL]
  have hTraceβ : hilbertTrace Bγ = hilbertTrace Sβ := by
    let Sβ' : nuclearEndomorphisms Y := ⟨I.comp K, (isNuclearOperator_factor_comps I hI K hK).2⟩
    have h : Sβ' = Sβ := Subtype.ext hSβ.symm
    rw [← h, hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
    exact nuclearTrace_factor_comps hilbert_approximationProperty
      hilbert_approximationProperty I hI K hK
  have hT : (Sγ - Bγ).val = (L.comp (Cβ.comp B)).comp (I.comp Pγ - Pβ.comp I) := by
    rw [hFloor]
    change Aγ.comp (Cγ.comp Pγ) - (L.comp (Cβ.comp Pβ)).comp I =
      (L.comp Cβ).comp (I.comp Pγ - Pβ.comp I)
    ext x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
    have hICx := DFunLike.congr_fun hIC (Pγ x)
    change I (Cγ (Pγ x)) = Cβ (I (Pγ x)) at hICx
    have hA : Aγ (Cγ (Pγ x)) = L (Cβ (I (Pγ x))) :=
      (DFunLike.congr_fun hLI (Cγ (Pγ x))).symm.trans (congrArg L hICx)
    rw [hA]

  refine ⟨hT ▸ (Sγ - Bγ).property, Sγ.property, Sβ.property, ?_⟩
  have hEq : (⟨_, hT ▸ (Sγ - Bγ).property⟩ : nuclearEndomorphisms X) = Sγ - Bγ :=
    Subtype.ext hT.symm
  rw [hEq]
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := X)
  rw [← htr, map_sub, htr, htr, hTraceβ]

set_option maxHeartbeats 1000000 in
/-- Paper: (12.5.1.4), p. 520. The bare mixed-width term observed through a
compact aperture and a bounded physical mask has the difference of the
observed strip traces. The support hypothesis excludes the source floor
transition from every convolution input that can contribute. -/
theorem exists_maskedCutoff_bare_mixedWidthTrace
    (twist : ℝ) {β γ s R ε : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C[F])
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (hI : ∀ v, (I v : C[F] → ℂ) =ᵐ[ν[F; β, s]] (v : C[F] → ℂ))
    {ρ u b : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ 1)
    (hb : Measurable b) (hbb : ∀ x, |b x| ≤ 1)
    (hsep : ∀ x y, φ.val y ≠ 0 → u x * ρ x ≠ 0 → b (y⁻¹ * x) = 1) :
    let hγ := hβ.trans hβγ
    let Pβ : W[F; β, s] →L[ℂ] W[F; β, s] := spectralProjection (F := F) twist hβ hs
    let Pγ : W[F; γ, s] →L[ℂ] W[F; γ, s] := spectralProjection (F := F) twist hγ hs
    let Cβ : W[F; β, s] →L[ℂ] W[F; β, s] :=
      hardySobolevTestAction μ[F] m[F] (-β) β s (neg_le_self hβ) hs φ
    let Cγ : W[F; γ, s] →L[ℂ] W[F; γ, s] :=
      hardySobolevTestAction μ[F] m[F] (-γ) γ s (neg_le_self hγ) hs φ
    let A (a : ℝ) : W[F; a, s] →L[ℂ] W[F; a, s] :=
      (lpCutoffMultiplier ν[F; a, s] u hu hub).comp (modulatedCutoffOperator m[F] ν[F; a, s] hρ)
    let B : W[F; β, s] →L[ℂ] W[F; β, s] := lpCutoffMultiplier ν[F; β, s] b hb hbb
    ∃ (L : W[F; β, s] →L[ℂ] W[F; γ, s])
      (T Tγ : nuclearEndomorphisms (W[F; γ, s])) (Tβ : nuclearEndomorphisms (W[F; β, s])),
      (∀ v, (L v : C[F] → ℂ) =ᵐ[ν[F; γ, s]] fun x ↦ ((u x * ρ x : ℝ) : ℂ) * v x) ∧
      T.val = (L.comp (Cβ.comp B)).comp (I.comp Pγ - Pβ.comp I) ∧
      Tγ.val = (A γ).comp (Cγ.comp Pγ) ∧
      Tβ.val = (A β).comp (Cβ.comp Pβ) ∧
      hilbertTrace T = hilbertTrace Tγ - hilbertTrace Tβ := by
  intro hγ Pβ Pγ Cβ Cγ A B
  obtain ⟨Lρ, -, hLρ⟩ := exists_modulatedCutoff_widthLift (F := F) (s := s) hβ hβγ hρ
  let L : W[F; β, s] →L[ℂ] W[F; γ, s] := (lpCutoffMultiplier ν[F; γ, s] u hu hub).comp Lρ
  have hL (v : W[F; β, s]) : (L v : C[F] → ℂ) =ᵐ[ν[F; γ, s]]
      fun x ↦ ((u x * ρ x : ℝ) : ℂ) * v x := by
    filter_upwards [lpCutoffMultiplier_apply ν[F; γ, s] u hu hub (Lρ v), hLρ v]
      with x h₁ h₂
    change (lpCutoffMultiplier ν[F; γ, s] u hu hub (Lρ v) : C[F] → ℂ) x = _
    rw [h₁, h₂, Complex.ofReal_mul, mul_assoc]
  have hAc (a c : ℝ) : ν[F; a, s] ≪ ν[F; c, s] :=
    (widthMeasure_haar_ac (F := F) a s).1.trans (widthMeasure_haar_ac (F := F) c s).2
  have hInject : Injective I := by
    intro v w heq
    apply Lp.ext
    have hv := hI v
    rw [heq] at hv
    exact (hAc γ β).ae_eq (hv.symm.trans (hI w))
  have hA (a : ℝ) (v : W[F; a, s]) : (A a v : C[F] → ℂ) =ᵐ[ν[F; a, s]]
      fun x ↦ ((u x * ρ x : ℝ) : ℂ) * v x := by
    filter_upwards [lpCutoffMultiplier_apply ν[F; a, s] u hu hub
      (modulatedCutoffOperator m[F] ν[F; a, s] hρ v),
      modulatedCutoffOperator_apply m[F] ν[F; a, s] hρ v] with x h₁ h₂
    change (lpCutoffMultiplier ν[F; a, s] u hu hub
      (modulatedCutoffOperator m[F] ν[F; a, s] hρ v) : C[F] → ℂ) x = _
    rw [h₁, h₂, Complex.ofReal_mul, mul_assoc]
  have hIL : I.comp L = A β := by
    apply ContinuousLinearMap.ext
    intro v
    change I (L v) = A β v
    exact Lp.ext ((hI (L v)).trans (((hAc β γ).ae_eq (hL v)).trans (hA β v).symm))
  have hLI : L.comp I = A γ := by
    apply ContinuousLinearMap.ext
    intro v
    change L (I v) = A γ v
    apply Lp.ext
    filter_upwards [hL (I v), (hAc γ β).ae_eq (hI v), hA γ v] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hBdiff (v : W[F; β, s]) : ((1 - B) v : C[F] → ℂ) =ᵐ[ν[F; β, s]]
      fun x ↦ ((1 - b x : ℝ) : ℂ) * v x := by
    filter_upwards [lpCutoffMultiplier_apply ν[F; β, s] b hb hbb v,
      Lp.coeFn_sub v (B v)] with x hx hz
    change (v - B v) x = _
    rw [hz, Pi.sub_apply, hx, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  have hzero : ((A β).comp Cβ).comp (1 - B) = 0 := by
    apply twoGate_convolution_zero_of_support hβ hs φ _ _ (fun x ↦ u x * ρ x)
      (fun x ↦ 1 - b x) (hA β) hBdiff
    intro x y hy
    by_cases hx : u x * ρ x = 0
    · rw [hx, zero_mul]
    · rw [hsep x y hy hx, sub_self, mul_zero]
  have hFloor : L.comp (Cβ.comp B) = L.comp Cβ := by
    apply ContinuousLinearMap.ext
    intro v
    apply hInject
    change I (L (Cβ (B v))) = I (L (Cβ v))
    have hIL' (w : W[F; β, s]) : I (L w) = A β w := DFunLike.congr_fun hIL w
    rw [hIL', hIL']
    have hzero' := DFunLike.congr_fun hzero v
    change A β (Cβ (v - B v)) = 0 at hzero'
    rw [map_sub, map_sub, sub_eq_zero] at hzero'
    exact hzero'.symm
  have hIC : I.comp Cγ = Cβ.comp I :=
    ContinuousLinearMap.ext (widthTransport_conv hβ hγ hs I hI φ)
  have hnγ : IsNuclearOperator (Cγ * Pγ) := (kernelLocalization_nuclear_iff hγ hs _).mp
    (stripTestAction_spectralProjection_has_projectiveKernel twist hγ hs φ)
  have hnβ : IsNuclearOperator (Cβ * Pβ) := (kernelLocalization_nuclear_iff hβ hs _).mp
    (stripTestAction_spectralProjection_has_projectiveKernel twist hβ hs φ)
  obtain ⟨hT, hTγ, hTβ, hTr⟩ := mixedWidth_bareTrace_assemble I L hInject
    Cγ Pγ (A γ) Cβ Pβ (A β) B hnγ hnβ hIC hIL hLI hFloor
  exact ⟨L, ⟨_, hT⟩, ⟨_, hTγ⟩, ⟨_, hTβ⟩, hL, rfl, rfl, rfl, hTr⟩

open scoped TensorProduct in
/-- Paper: (12.5.1.4), p. 520.
Reconstruction: The bare mixed-width trace is the narrow smoothened geometric
diagonal integral minus the wide one, with the same physical observation
at both widths. Both observed diagonals are Haar integrable. -/
theorem exists_maskedCutoff_bare_mixedWidthTrace_eq_geometricDiagonal_sub
    (twist : ℝ) {β γ s R ε : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C[F]) (hφ : φ.val 1 = 0)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (hI : ∀ v, (I v : C[F] → ℂ) =ᵐ[ν[F; β, s]] (v : C[F] → ℂ))
    {ρ u b : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ)
    (hu : Measurable u) (hub : ∀ x, |u x| ≤ 1)
    (hb : Measurable b) (hbb : ∀ x, |b x| ≤ 1)
    (hsep : ∀ x y, φ.val y ≠ 0 → u x * ρ x ≠ 0 → b (y⁻¹ * x) = 1)
    (Kβ : UniformSpace.Completion (ProjectiveTensor
      (CompactIntervalSobolev μ[F] (logIdeleClassNorm F) (-β) β s true) W[F; β, s]))
    (Kγ : UniformSpace.Completion (ProjectiveTensor
      (CompactIntervalSobolev μ[F] (logIdeleClassNorm F) (-γ) γ s true) W[F; γ, s]))
    (hKβ : sobolevProjectiveKernelOperator (F := F) hβ hs Kβ =
      (hardySobolevTestAction μ[F] m[F] (-β) β s (neg_le_self hβ) hs φ).comp
        (spectralProjection (F := F) twist hβ hs))
    (hKγ : sobolevProjectiveKernelOperator (F := F) (hβ.trans hβγ) hs Kγ =
      (hardySobolevTestAction μ[F] m[F] (-γ) γ s (neg_le_self (hβ.trans hβγ)) hs φ).comp
        (spectralProjection (F := F) twist (hβ.trans hβγ) hs))
    (U : ℕ → Set C[F]) (hU : IsDPrimeSequence μ[F] U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let hγ := hβ.trans hβγ
    let Pβ := spectralProjection (F := F) twist hβ hs
    let Pγ := spectralProjection (F := F) twist hγ hs
    let Cβ := hardySobolevTestAction μ[F] m[F] (-β) β s (neg_le_self hβ) hs φ
    let B := lpCutoffMultiplier ν[F; β, s] b hb hbb
    let kβ := sobolevProjectiveKernelClass (F := F) hβ hs Kβ
    let kγ := sobolevProjectiveKernelClass (F := F) hγ hs Kγ
    let dβ (x : C[F]) := ((u x * ρ x : ℝ) : ℂ) * dSequenceKernelSmoothening μ[F] U
      (fun p ↦ φ.val (p.1 * p.2⁻¹) - kβ p) (x, x)
    let dγ (x : C[F]) := ((u x * ρ x : ℝ) : ℂ) * dSequenceKernelSmoothening μ[F] U
      (fun p ↦ φ.val (p.1 * p.2⁻¹) - kγ p) (x, x)
    ∃ (L : W[F; β, s] →L[ℂ] W[F; γ, s]) (T : nuclearEndomorphisms (W[F; γ, s])),
      (∀ v, (L v : C[F] → ℂ) =ᵐ[ν[F; γ, s]] fun x ↦ ((u x * ρ x : ℝ) : ℂ) * v x) ∧
      T.val = (L.comp (Cβ.comp B)).comp (I.comp Pγ - Pβ.comp I) ∧
      Integrable dβ μ[F] ∧ Integrable dγ μ[F] ∧
      hilbertTrace T = (∫ x, dβ x ∂μ[F]) - (∫ x, dγ x ∂μ[F]) := by
  intro hγ Pβ Pγ Cβ B kβ kγ dβ dγ
  let Cγ := hardySobolevTestAction μ[F] m[F] (-γ) γ s (neg_le_self hγ) hs φ
  let a : C[F] → ℝ := fun x ↦ u x * ρ x
  have ha : Measurable a := hu.mul hρ.measurable
  have hab (x : C[F]) : |a x| ≤ 1 := by
    rw [show a x = u x * ρ x from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hub x)).trans (hρ.abs_le_one x)
  have hA (w : ℝ) :
      (lpCutoffMultiplier ν[F; w, s] u hu hub).comp (modulatedCutoffOperator m[F] ν[F; w, s] hρ) =
        lpCutoffMultiplier ν[F; w, s] a ha hab := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [lpCutoffMultiplier_apply ν[F; w, s] u hu hub
      (modulatedCutoffOperator m[F] ν[F; w, s] hρ v),
      modulatedCutoffOperator_apply m[F] ν[F; w, s] hρ v,
      lpCutoffMultiplier_apply ν[F; w, s] a ha hab v] with x h₁ h₂ h₃
    change (lpCutoffMultiplier ν[F; w, s] u hu hub
      (modulatedCutoffOperator m[F] ν[F; w, s] hρ v) : C[F] → ℂ) x = _
    rw [h₁, h₂, h₃, show a x = u x * ρ x from rfl, Complex.ofReal_mul, mul_assoc]
  obtain ⟨L, T, Tγ, Tβ, hL, hT, hTγ, hTβ, hTr⟩ :=
    exists_maskedCutoff_bare_mixedWidthTrace twist hβ hβγ hs φ I hI hρ hu hub hb hbb hsep
  obtain ⟨Nβ, hNβ, hiβ, hdβ⟩ :=
    integral_mul_smoothenedProjectiveGeometricKernel_diagonal twist hβ hs φ hφ Kβ hKβ U hU
      hBorel a ha hab
  obtain ⟨Nγ, hNγ, hiγ, hdγ⟩ :=
    integral_mul_smoothenedProjectiveGeometricKernel_diagonal twist hγ hs φ hφ Kγ hKγ U hU
      hBorel a ha hab
  have hβN : Tβ = Nβ := Subtype.ext
    (hTβ.trans ((congrArg (fun M ↦ M.comp (Cβ.comp Pβ)) (hA β)).trans hNβ.symm))
  have hγN : Tγ = Nγ := Subtype.ext
    (hTγ.trans ((congrArg (fun M ↦ M.comp (Cγ.comp Pγ)) (hA γ)).trans hNγ.symm))
  refine ⟨L, T, hL, hT, hiβ, hiγ, ?_⟩
  change (∫ x, dβ x ∂μ[F]) = -hilbertTrace Nβ at hdβ
  change (∫ x, dγ x ∂μ[F]) = -hilbertTrace Nγ at hdγ
  rw [hTr, hβN, hγN, hdβ, hdγ]
  abel

/-- A bounded return map makes the compressed dense-intertwiner trace products equal. -/
theorem hilbertTrace_leftMul_transfer_of_denseRange
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (J : X →L[ℂ] Y) (hnorm : ‖J‖ ≤ 1) (hdense : DenseRange J)
    (T : nuclearEndomorphisms X) (S : nuclearEndomorphisms Y)
    (hIntertwine : J.comp T.val = S.val.comp J) (B : Y →L[ℂ] X) :
    hilbertTrace ⟨(B.comp J) * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩ =
      hilbertTrace ⟨(J.comp B) * S.val, mul_mem_nuclearEndomorphisms_left _ S⟩ := by
  let U : nuclearEndomorphisms X :=
    ⟨(B.comp J) * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩
  let V : nuclearEndomorphisms Y :=
    ⟨(J.comp B) * S.val, mul_mem_nuclearEndomorphisms_left _ S⟩
  have hinter : J.comp U.val = V.val.comp J := by
    ext x
    change J (B (J (T.val x))) = J (B (S.val (J x)))
    rw [show J (T.val x) = S.val (J x) from DFunLike.congr_fun hIntertwine x]
  let P := J.ker.starProjection
  have hz : U.val * P = 0 := by
    ext x
    change B (J (T.val (P x))) = 0
    have hk : J (P x) = 0 := J.ker.starProjection_apply_mem x
    rw [show J (T.val (P x)) = S.val (J (P x)) from DFunLike.congr_fun hIntertwine (P x),
      hk, map_zero, map_zero]
  have htr := hilbertTrace_sub_eq_kernelProjection_of_denseRange J hnorm hdense U V hinter
  have hz' : (⟨U.val * P, mul_mem_nuclearEndomorphisms_right P U⟩ : nuclearEndomorphisms X) =
      0 := Subtype.ext hz
  change hilbertTrace U - hilbertTrace V =
      hilbertTrace ⟨P * U.val, mul_mem_nuclearEndomorphisms_left P U⟩ at htr
  rw [spectralRestriction_cyclic P U, hz'] at htr
  obtain ⟨f, hf⟩ := hilbertTrace_linear (H := X)
  have h0 : hilbertTrace (0 : nuclearEndomorphisms X) = 0 := (hf 0).symm.trans f.map_zero
  exact sub_eq_zero.mp (htr.trans h0)

set_option maxHeartbeats 1000000 in
open scoped InnerProductSpace in
/-- The orthogonal lift followed by its adjoint acts on ambient representatives
as the projection onto the theta complement. -/
theorem spectralWidthQuotientOrthogonalLift_comp_adjoint (a : ℝ) {γ s : ℝ}
    (hγ : 0 ≤ γ) (hs : 0 ≤ s) :
    let i := spectralWidthQuotientOrthogonalLift (F := F) a hγ hs
    i.comp i.adjoint = 1 - (Θ[F; a, hγ, hs]).starProjection := by
  intro i
  let θ := Θ[F; a, hγ, hs]
  let : CompleteSpace θ :=
    (globalThetaSobolev_closed_complete_separable (F := F) a (neg_le_self hγ) hs).2.1
  have heq : i.comp i.adjoint = θ.orthogonal.starProjection := by
    rw [show i.adjoint = θ.mkQL from (spectralWidthQuotientOrthogonalLift_spec a hγ hs).2]
    apply ContinuousLinearMap.ext
    intro x
    let p := θ.orthogonal.starProjection x
    have hp : p ∈ θ.orthogonal := θ.orthogonal.starProjection_apply_mem x
    have hmk : θ.mkQL x = θ.mkQL p := by
      apply (Submodule.Quotient.eq θ).2
      change x - θ.orthogonal.starProjection x ∈ θ
      have hu := θ.orthogonal.sub_starProjection_mem_orthogonal x
      rwa [θ.orthogonal_orthogonal] at hu
    change (θ.quotientEquivOrthogonal (θ.mkQL x) : W[F; γ, s]) = p
    rw [hmk]
    exact congrArg Subtype.val (θ.quotientEquivOrthogonal_mk p hp)
  rw [heq]
  apply ContinuousLinearMap.ext
  intro x
  exact θ.starProjection_orthogonal_val x

set_option maxHeartbeats 2000000 in
/-- The same cutoff acting in the narrow and wide metrics is related by the
bounded return of cut representatives. The discrepancy is exactly the part
of the narrower representative in the narrow theta space. -/
theorem exists_spectralWidthQuotient_modulatedAperture_factorization
    (a : ℝ) {β γ s R ε : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (J : Q[F; a, hβ.trans hβγ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hI : ∀ u, (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] (u : C[F] → ℂ))
    (hJ : ∀ u, J (Θ[F; a, hβ.trans hβγ, hs].mkQ u) = Θ[F; a, hβ, hs].mkQ (I u))
    {ρ : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ) :
    let iγ := spectralWidthQuotientOrthogonalLift (F := F) a (hβ.trans hβγ) hs
    let iβ := spectralWidthQuotientOrthogonalLift (F := F) a hβ hs
    let Pγ := modulatedCutoffOperator m[F] ν[F; γ, s] hρ
    let Pβ := modulatedCutoffOperator m[F] ν[F; β, s] hρ
    let Mγ := iγ.adjoint.comp (Pγ.comp iγ)
    let Mβ := iβ.adjoint.comp (Pβ.comp iβ)
    ∃ L : W[F; β, s] →L[ℂ] W[F; γ, s],
      let B := iγ.adjoint.comp (L.comp iβ)
      ‖L‖ ≤ Real.exp ((γ - β) * Real.log R) ∧
      (∀ u, (L u : C[F] → ℂ) =ᵐ[ν[F; γ, s]] fun g ↦ (ρ g : ℂ) * u g) ∧
      J.comp B = Mβ ∧
      Mγ - B.comp J = iγ.adjoint.comp
        (L.comp ((Θ[F; a, hβ, hs]).starProjection.comp (I.comp iγ))) := by
  intro iγ iβ Pγ Pβ Mγ Mβ
  let hγ := hβ.trans hβγ
  obtain ⟨L, hnorm, hL⟩ := exists_modulatedCutoff_widthLift (F := F) (s := s) hβ hβγ hρ
  have hac (b c : ℝ) : ν[F; b, s] ≪ ν[F; c, s] :=
    (widthMeasure_haar_ac (F := F) b s).1.trans (widthMeasure_haar_ac (F := F) c s).2
  have hIL : I.comp L = Pβ := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hI (L u), (hac β γ).ae_eq (hL u),
      modulatedCutoffOperator_apply m[F] ν[F; β, s] hρ u] with g h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hLI : L.comp I = Pγ := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hL (I u), (hac γ β).ae_eq (hI u),
      modulatedCutoffOperator_apply m[F] ν[F; γ, s] hρ u] with g h₁ h₂ h₃
    exact h₁.trans ((congrArg ((ρ g : ℂ) * ·) h₂).trans h₃.symm)
  have hqJ : J.comp iγ.adjoint = iβ.adjoint.comp I := by
    rw [show iγ.adjoint = Θ[F; a, hγ, hs].mkQL from
      (spectralWidthQuotientOrthogonalLift_spec a hγ hs).2,
      show iβ.adjoint = Θ[F; a, hβ, hs].mkQL from
      (spectralWidthQuotientOrthogonalLift_spec a hβ hs).2]
    exact ContinuousLinearMap.ext hJ
  have hi : iγ.adjoint.comp iγ = 1 :=
    (iγ.norm_map_iff_adjoint_comp_self).mp (spectralWidthQuotientOrthogonalLift_spec a hγ hs).1
  have hrestrict : J = iβ.adjoint.comp (I.comp iγ) := by
    rw [← ContinuousLinearMap.comp_assoc iβ.adjoint I iγ, ← hqJ,
      ContinuousLinearMap.comp_assoc, hi]
    apply ContinuousLinearMap.ext
    intro x
    rfl
  refine ⟨L, hnorm, hL, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc J iγ.adjoint _, hqJ,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc I L _, hIL]
  · rw [hrestrict]
    ext x
    have hp (u : W[F; β, s]) :
        iβ (iβ.adjoint u) = u - (Θ[F; a, hβ, hs]).starProjection u :=
      DFunLike.congr_fun (spectralWidthQuotientOrthogonalLift_comp_adjoint a hβ hs) u
    have hw (u : W[F; γ, s]) : Pγ u = L (I u) := (DFunLike.congr_fun hLI u).symm
    change iγ.adjoint (Pγ (iγ x)) -
        iγ.adjoint (L (iβ (iβ.adjoint (I (iγ x))))) =
      iγ.adjoint (L ((Θ[F; a, hβ, hs]).starProjection (I (iγ x))))
    rw [hp, hw, map_sub, map_sub, sub_sub_cancel]

set_option maxHeartbeats 4500000 in
/-- At a finite physical aperture the difference between the two native
quotient traces is the trace of the lifted narrow theta component.
Both widths use the same cutoff. The supplied nuclear actions intertwine
under the representative-preserving width map. -/
theorem exists_hilbertTrace_modulatedAperture_width_sub_eq_theta
    (a : ℝ) {β γ s R ε : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hs : 0 ≤ s)
    (I : W[F; γ, s] →L[ℂ] W[F; β, s])
    (J : Q[F; a, hβ.trans hβγ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hI : ∀ u, (I u : C[F] → ℂ) =ᵐ[ν[F; β, s]] (u : C[F] → ℂ))
    (hJ : ∀ u, J (Θ[F; a, hβ.trans hβγ, hs].mkQ u) = Θ[F; a, hβ, hs].mkQ (I u))
    (hnorm : ‖J‖ ≤ 1) (hdense : DenseRange J)
    (T : nuclearEndomorphisms (Q[F; a, hβ.trans hβγ, hs]))
    (S : nuclearEndomorphisms (Q[F; a, hβ, hs]))
    (hIntertwine : J.comp T.val = S.val.comp J)
    {ρ : C[F] → ℝ} (hρ : IsModulatedCutoff m[F] R ε ρ) :
    let iγ := spectralWidthQuotientOrthogonalLift (F := F) a (hβ.trans hβγ) hs
    let iβ := spectralWidthQuotientOrthogonalLift (F := F) a hβ hs
    let Mγ := iγ.adjoint.comp ((modulatedCutoffOperator m[F] ν[F; γ, s] hρ).comp iγ)
    let Mβ := iβ.adjoint.comp ((modulatedCutoffOperator m[F] ν[F; β, s] hρ).comp iβ)
    ∃ L : W[F; β, s] →L[ℂ] W[F; γ, s],
      let D := iγ.adjoint.comp (L.comp ((Θ[F; a, hβ, hs]).starProjection.comp (I.comp iγ)))
      ‖L‖ ≤ Real.exp ((γ - β) * Real.log R) ∧
      (∀ u, (L u : C[F] → ℂ) =ᵐ[ν[F; γ, s]] fun g ↦ (ρ g : ℂ) * u g) ∧
      hilbertTrace ⟨Mγ * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩ -
        hilbertTrace ⟨Mβ * S.val, mul_mem_nuclearEndomorphisms_left _ S⟩ =
      hilbertTrace ⟨D * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩ := by
  intro iγ iβ Mγ Mβ
  obtain ⟨L, hnormL, hL, hMβ, hMγ⟩ :=
    exists_spectralWidthQuotient_modulatedAperture_factorization a hβ hβγ hs I J hI hJ hρ
  let B := iγ.adjoint.comp (L.comp iβ)
  let D := iγ.adjoint.comp (L.comp ((Θ[F; a, hβ, hs]).starProjection.comp (I.comp iγ)))
  change J.comp B = Mβ at hMβ
  change Mγ - B.comp J = D at hMγ
  have htrace := hilbertTrace_leftMul_transfer_of_denseRange J hnorm hdense T S hIntertwine B
  rw [hMβ] at htrace
  refine ⟨L, hnormL, hL, ?_⟩
  rw [← htrace]
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := Q[F; a, hβ.trans hβγ, hs])
  simp only [← htr, ← map_sub]
  apply congrArg tr
  apply Subtype.ext
  change Mγ * T.val - (B.comp J) * T.val = D * T.val
  rw [← sub_mul, hMγ]

open Filter in
open scoped Topology in
/-- Exhausting weighted spatial multipliers compress to contractions on the
spectral quotient and converge strongly there. -/
theorem exists_spectralWidthQuotient_modulatedAperture (a : ℝ) {γ s : ℝ}
    (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ε : ℝ → ℝ) (ρ : ℝ → C[F] → ℝ)
    (hε : Tendsto (fun R ↦ ε R * R) atTop (𝓝 0))
    (hρ : ∀ᶠ R in atTop, IsModulatedCutoff m[F] R (ε R) (ρ R) ∧
      0 < R⁻¹ + ε R ∧ R⁻¹ + ε R < R - ε R) :
    let i := spectralWidthQuotientOrthogonalLift (F := F) a hγ hs
    ∃ P : ℝ → W[F; γ, s] →L[ℂ] W[F; γ, s],
      (∀ R (hcut : IsModulatedCutoff m[F] R (ε R) (ρ R)),
        P R = modulatedCutoffOperator m[F] ν[F; γ, s] hcut) ∧
      (∀ R, ‖i.adjoint.comp ((P R).comp i)‖ ≤ 1) ∧
      ∀ x, Tendsto (fun R ↦ (i.adjoint.comp ((P R).comp i)) x) atTop (𝓝 x) := by
  intro i
  have hfamily : ∃ P : ℝ → W[F; γ, s] →L[ℂ] W[F; γ, s],
        (∀ R, ‖P R‖ ≤ 1) ∧ (∀ x, Tendsto (fun R ↦ P R x) atTop (𝓝 x)) ∧
        ∀ R (hcut : IsModulatedCutoff m[F] R (ε R) (ρ R)),
          P R = modulatedCutoffOperator m[F] ν[F; γ, s] hcut := by
    with_unfolding_all
      exact exists_stronglyConvergent_modulatedCutoffOperators C[F] m[F] ν[F; γ, s] ε ρ hε hρ
  obtain ⟨P, hPbound, hPstrong, hPagree⟩ := hfamily
  have hi : ∀ x, ‖i x‖ = ‖x‖ := (spectralWidthQuotientOrthogonalLift_spec a hγ hs).1
  have hbound : ‖i‖ ≤ 1 := i.opNorm_le_bound zero_le_one (fun x ↦ by rw [hi, one_mul])
  have hadj : ‖i.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map i).le.trans hbound
  refine ⟨P, hPagree, ?_, ?_⟩
  · intro R
    apply (i.adjoint.opNorm_comp_le _).trans
    have hcomp : ‖(P R).comp i‖ ≤ 1 := ((P R).opNorm_comp_le i).trans (by
      calc
        _ ≤ 1 * 1 := mul_le_mul (hPbound R) hbound (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _)
    simpa only [one_mul] using (mul_le_mul hadj hcomp (norm_nonneg _) zero_le_one)
  · intro x
    have hid : i.adjoint.comp i = 1 := (i.norm_map_iff_adjoint_comp_self).mp hi
    have hx : i.adjoint (i x) = x := by
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun hid x
    have hlim : Tendsto (fun R : ℝ ↦ i.adjoint (P R (i x))) atTop (𝓝 (i.adjoint (i x))) :=
      (i.adjoint.continuous.tendsto (i x)).comp (hPstrong (i x))
    rw [hx] at hlim
    exact hlim

set_option maxHeartbeats 7000000 in
open Filter in
open scoped Topology in
/-- The actual ambient modulated cutoff traces and their compressed quotient
traces have the same joint cofinal limit in the fixed wide metric. -/
theorem exists_modulatedAperture_spectralWidthKernel_trace_tendsto
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ℝ) {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (width : ι → ℝ) (hwidth : Monotone width) (hpos : ∀ i, 0 ≤ width i)
    (I : ∀ i, W[F; γ, s] →L[ℂ] W[F; width i, s])
    (J : ∀ i, Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hpos i, hs])
    (hI : ∀ i x, (I i x : C[F] → ℂ) =ᵐ[ν[F; width i, s]] (x : C[F] → ℂ))
    (hJ : ∀ i x, J i (Θ[F; a, hγ, hs].mkQ x) = Θ[F; a, hpos i, hs].mkQ (I i x))
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (A : nuclearEndomorphisms (Q[F; a, hγ, hs]))
    (ε : ℝ → ℝ) (ρ : ℝ → C[F] → ℝ)
    (hε : Tendsto (fun R ↦ ε R * R) atTop (𝓝 0))
    (hρ : ∀ᶠ R in atTop, IsModulatedCutoff m[F] R (ε R) (ρ R) ∧
      0 < R⁻¹ + ε R ∧ R⁻¹ + ε R < R - ε R) :
    let lift := spectralWidthQuotientOrthogonalLift (F := F) a hγ hs
    let K (j : ι) : ClosedSubmodule ℂ (Q[F; a, hγ, hs]) :=
      ⟨spectralWidthFixedTypeKernel a (hpos j) hγ hs (J j) ω,
        isClosed_spectralWidthFixedTypeKernel a (hpos j) hγ hs (J j) ω⟩
    let Qj (j : ι) := (K j).toSubmodule.starProjection
    let Qlim := (⨅ j, K j).toSubmodule.starProjection
    let right (B : Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hγ, hs]) :
        nuclearEndomorphisms (Q[F; a, hγ, hs]) :=
      ⟨A.val * B, mul_mem_nuclearEndomorphisms_right B A⟩
    let ambient (j : ι) := lift.comp ((right (Qj j)).val.comp lift.adjoint)
    ∃ (P : ℝ → W[F; γ, s] →L[ℂ] W[F; γ, s]),
      (∀ R (hcut : IsModulatedCutoff m[F] R (ε R) (ρ R)),
        P R = modulatedCutoffOperator m[F] ν[F; γ, s] hcut) ∧
      let M (R : ℝ) := lift.adjoint.comp ((P R).comp lift)
      let observed (p : ι × ℝ) : nuclearEndomorphisms (Q[F; a, hγ, hs]) :=
        ⟨M p.2 * (right (Qj p.1)).val, mul_mem_nuclearEndomorphisms_left (M p.2) (right (Qj p.1))⟩
      Tendsto (fun p ↦ traceNorm (observed p - right Qlim)) (atTop ×ˢ atTop) (𝓝 0) ∧
      ∃ hN : ∀ j, IsNuclearOperator (ambient j),
        let observedAmbient (p : ι × ℝ) : nuclearEndomorphisms W[F; γ, s] :=
          ⟨P p.2 * ambient p.1, mul_mem_nuclearEndomorphisms_left (P p.2) ⟨_, hN p.1⟩⟩
        (∀ p, hilbertTrace (observed p) = hilbertTrace (observedAmbient p)) ∧
        Tendsto (fun p ↦ hilbertTrace (observedAmbient p)) (atTop ×ˢ atTop)
          (𝓝 (hilbertTrace (right Qlim))) := by
  intro lift K Qj Qlim right ambient
  obtain ⟨P, hPagree, hbound, hstrong⟩ :=
    exists_spectralWidthQuotient_modulatedAperture (F := F) a hγ hs ε ρ hε hρ
  let M (R : ℝ) := lift.adjoint.comp ((P R).comp lift)
  let observed (p : ι × ℝ) : nuclearEndomorphisms (Q[F; a, hγ, hs]) :=
    ⟨M p.2 * (right (Qj p.1)).val, mul_mem_nuclearEndomorphisms_left (M p.2) (right (Qj p.1))⟩
  have hnorm : Tendsto (fun p ↦ traceNorm (observed p - right Qlim))
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_traceNorm_aperture_mul_spectralWidthKernel a hγ hs width hwidth hpos
      I J hI hJ ω M 1 hbound hstrong A
  refine ⟨P, hPagree, hnorm, ?_⟩
  have hlift : Function.Injective lift := by
    exact ((AddMonoidHomClass.isometry_iff_norm lift).mpr
      (spectralWidthQuotientOrthogonalLift_spec a hγ hs).1).injective
  have hN (j : ι) : IsNuclearOperator (ambient j) :=
    (hilbertTrace_compressedAperture_eq_ambient lift hlift lift.adjoint 1 (right (Qj j))).choose
  let observedAmbient (p : ι × ℝ) : nuclearEndomorphisms W[F; γ, s] :=
    ⟨P p.2 * ambient p.1, mul_mem_nuclearEndomorphisms_left (P p.2) ⟨_, hN p.1⟩⟩
  have heq (p : ι × ℝ) : hilbertTrace (observed p) = hilbertTrace (observedAmbient p) :=
    (hilbertTrace_compressedAperture_eq_ambient lift hlift lift.adjoint (P p.2)
      (right (Qj p.1))).choose_spec
  refine ⟨hN, heq, ?_⟩
  suffices h : Tendsto (fun p ↦ hilbertTrace (observed p)) (atTop ×ˢ atTop)
      (𝓝 (hilbertTrace (right Qlim))) from h.congr heq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hnorm
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := Q[F; a, hγ, hs])
  rw [← htr (observed p), ← htr (right Qlim), ← map_sub, htr]
  exact norm_hilbertTrace_le _

private theorem norm_traceRightMulNuclear_aperture_sub_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : nuclearEndomorphisms H) (M U P Q : H →L[ℂ] H) (hM : ‖M‖ ≤ 1) :
    let right (N : nuclearEndomorphisms H) (B : H →L[ℂ] H) :
        nuclearEndomorphisms H := ⟨N.val * B, mul_mem_nuclearEndomorphisms_right B N⟩
    ‖traceRightMulNuclear (right A P) (M * U) - traceRightMulNuclear (right A Q) U‖ ≤
      ‖U‖ * (traceNorm (right A (P - Q)) + traceNorm (right (right A Q) (M - 1))) := by
  intro right
  let D := right A (P * M - Q)
  have hsub : traceRightMulNuclear (right A P) (M * U) -
      traceRightMulNuclear (right A Q) U = traceRightMulNuclear D U := by
    obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
    simp only [traceRightMulNuclear_apply, ← htr, ← map_sub]
    apply congrArg tr
    apply Subtype.ext
    change A.val * P * (M * U) - A.val * Q * U = A.val * (P * M - Q) * U
    noncomm_ring
  have hsplit : D = right (right A (P - Q)) M + right (right A Q) (M - 1) := by
    apply Subtype.ext
    change A.val * (P * M - Q) = A.val * (P - Q) * M + A.val * Q * (M - 1)
    noncomm_ring
  have hD : traceNorm D ≤
      traceNorm (right A (P - Q)) + traceNorm (right (right A Q) (M - 1)) := by
    rw [hsplit]
    let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
    have hcore := (traceNorm_normedSpaceCore (H := H)).toCore
    exact (hcore.norm_triangle _ _).trans (add_le_add
      ((traceNorm_mul_right_le M (right A (P - Q))).trans
        (mul_le_of_le_one_left (hcore.norm_nonneg _) hM)) le_rfl)
  rw [hsub, traceRightMulNuclear_apply]
  exact (norm_hilbertTrace_le _).trans ((traceNorm_mul_right_le U D).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg U)))

/-- For an actual spatial aperture, moving the quotient translation through
the trace bounds the scalar error by the translation norm times separate
width and aperture errors in one fixed wide metric. -/
theorem norm_modulatedAperture_spectralWidthKernel_translated_trace_sub_le
    {ι : Type*} (a : ℝ) {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (width : ι → ℝ) (hpos : ∀ i, 0 ≤ width i)
    (J : ∀ i, Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hpos i, hs])
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (A : nuclearEndomorphisms (Q[F; a, hγ, hs])) (i : ι) (g : C[F])
    {R ε : ℝ} {ρ : C[F] → ℝ} (hcut : IsModulatedCutoff m[F] R ε ρ) :
    let lift := spectralWidthQuotientOrthogonalLift (F := F) a hγ hs
    let cutoff := modulatedCutoffOperator m[F] ν[F; γ, s] hcut
    let M := lift.adjoint.comp (cutoff.comp lift)
    let K (j : ι) : ClosedSubmodule ℂ (Q[F; a, hγ, hs]) :=
      ⟨spectralWidthFixedTypeKernel a (hpos j) hγ hs (J j) ω,
        isClosed_spectralWidthFixedTypeKernel a (hpos j) hγ hs (J j) ω⟩
    let P := (K i).toSubmodule.starProjection
    let Plim := (⨅ j, K j).toSubmodule.starProjection
    let U := spectralWidthQuotientTranslation (F := F) a hγ hs g
    let right (N : nuclearEndomorphisms (Q[F; a, hγ, hs]))
        (B : Q[F; a, hγ, hs] →L[ℂ] Q[F; a, hγ, hs]) :
        nuclearEndomorphisms (Q[F; a, hγ, hs]) :=
      ⟨N.val * B, mul_mem_nuclearEndomorphisms_right B N⟩
    ‖traceRightMulNuclear (right A P) (M * U) - traceRightMulNuclear (right A Plim) U‖ ≤
      ‖U‖ * (traceNorm (right A (P - Plim)) + traceNorm (right (right A Plim) (M - 1))) := by
  intro lift cutoff M K P Plim U right
  have hlift : ‖lift‖ ≤ 1 := lift.opNorm_le_bound zero_le_one fun x ↦ by
    rw [(spectralWidthQuotientOrthogonalLift_spec (F := F) a hγ hs).1 x, one_mul]
  have hadj : ‖lift.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map lift).le.trans hlift
  have hcutoff : ‖cutoff‖ ≤ 1 := by
    change ‖lpCutoffMultiplier ν[F; γ, s] ρ hcut.measurable hcut.abs_le_one‖ ≤ 1
    exact (exists_lpCutoffMultiplier ν[F; γ, s] ρ hcut.measurable hcut.abs_le_one).choose_spec.1
  have hcomp : ‖cutoff.comp lift‖ ≤ 1 := (cutoff.opNorm_comp_le lift).trans
    (by simpa only [one_mul] using mul_le_mul hcutoff hlift (norm_nonneg lift) zero_le_one)
  have hM : ‖M‖ ≤ 1 := (lift.adjoint.opNorm_comp_le _).trans
    (by simpa only [one_mul] using mul_le_mul hadj hcomp (norm_nonneg _) zero_le_one)
  exact norm_traceRightMulNuclear_aperture_sub_le A M U P Plim hM

private def widthRadialClass (τ : ℝ≥0ˣ →ₜ* C[F]) : ℝ → C[F] :=
  fun t ↦ τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t))

private theorem continuous_widthRadialClass (τ : ℝ≥0ˣ →ₜ* C[F]) :
    Continuous (widthRadialClass τ) :=
  τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd)

private theorem widthRadialClass_add (τ : ℝ≥0ˣ →ₜ* C[F]) (u v : ℝ) :
    widthRadialClass τ (u + v) = widthRadialClass τ u * widthRadialClass τ v := by
  change τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd u * Multiplicative.ofAdd v)) = _
  simp only [map_mul, widthRadialClass]

private theorem log_module_widthRadialClass (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (t : ℝ) :
    Real.log (((m[F] (widthRadialClass τ t)).val : ℝ≥0) : ℝ) = t := by
  change Real.log (((ideleClassNorm F (widthRadialClass τ t)).val : ℝ≥0) : ℝ) = t
  rw [widthRadialClass, hτ, ← positiveRealLogEquiv_apply,
    ContinuousMulEquiv.apply_symm_apply]
  rfl

private theorem ideleClassNormTwist_widthRadialClass_of_trivial (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (χ : PontryaginDual C[F])
    (hχ : ∀ u, χ (τ u) = 1) (z : ℂ) (t : ℝ) :
    ideleClassNormTwist χ z (widthRadialClass τ t) = Complex.exp (z * (t : ℂ)) := by
  let n : ℝ := ((ideleClassNorm F (widthRadialClass τ t)).val : ℝ≥0)
  have hn : 0 < n := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hlog : Real.log n = t := log_module_widthRadialClass τ hτ t
  have hunit : χ (widthRadialClass τ t) = 1 := hχ _
  change (χ (widthRadialClass τ t) : ℂ) * (n : ℂ) ^ z = _
  rw [hunit, Circle.coe_one, one_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_log hn.le, hlog, mul_comm]

/-- A radial translate of a Bruhat test multiplies its Mellin sample by the
exponential of the spectral parameter times the translation distance. The
character is normalized on the same norm section as the translation. -/
theorem modulatedFourierMellin_radial_translate
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C[F]) (hχ : ∀ u, χ (τ u) = 1)
    (φ ψ : BruhatCompactSupport C[F]) (L : ℝ)
    (hψ : ∀ x, ψ.val x =
      φ.val ((τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd L)))⁻¹ * x))
    (z : ℂ) :
    modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) ψ.val
      (ideleClassNormTwist χ z) =
    Complex.exp (z * (L : ℂ)) * modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist χ z) := by
  rw [(spectralConvolution_mellin_integrable ψ χ z).2,
    (spectralConvolution_mellin_integrable φ χ z).2]
  let g := widthRadialClass τ L
  let c := ideleClassNormTwist χ z
  change (∫ x, ψ.val x * c x ∂μ[F]) =
    Complex.exp (z * (L : ℂ)) * ∫ x, φ.val x * c x ∂μ[F]
  rw [← integral_mul_left_eq_self (μ := μ[F]) (fun x ↦ ψ.val x * c x) g,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have heval : c g = Complex.exp (z * (L : ℂ)) :=
    ideleClassNormTwist_widthRadialClass_of_trivial τ hτ χ hχ z L
  have hψ' (x : C[F]) : ψ.val x = φ.val (g⁻¹ * x) := hψ x
  simp only [hψ', mul_inv_cancel_left, map_mul, heval, mul_left_comm]

/-- The exponential section carries Lebesgue measure to `dt/t`, also for vector integrals. -/
private theorem integral_positiveRealHaar_eq_integral_log
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : ℝ≥0ˣ → E) :
    (∫ r, H r ∂positiveRealHaar) =
      ∫ t : ℝ, H (positiveRealLogEquiv.symm (Multiplicative.ofAdd t)) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have hmap : positiveRealHaar = volume.map e := by
    apply congrArg (fun f : ℝ → ℝ≥0ˣ ↦ volume.map f)
    funext y
    exact Units.ext (NNReal.eq (Real.coe_toNNReal _ (Real.exp_pos y).le))
  have he (t : ℝ) : e t = positiveRealLogEquiv.symm (Multiplicative.ofAdd t) := by
    apply positiveRealLogEquiv.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [positiveRealLogEquiv_apply, toAdd_ofAdd]
    change Real.log (Real.exp t) = t
    exact Real.log_exp t
  rw [hmap, e.isClosedEmbedding.measurableEmbedding.integral_map]
  simp only [he]

/-- The Tamagawa integral splits along a norm section into Lebesgue measure on the log
norm and the induced Tamagawa measure on norm-one classes. -/
private theorem integral_ideleClassTamagawa_normSection_log
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : Function.RightInverse τ (ideleClassNorm F))
    (H : C[F] → E) (hH : Integrable H (ideleClassTamagawaMeasure F)) :
    (∫ g, H g ∂ideleClassTamagawaMeasure F) =
      ∫ t : ℝ, ∫ u : (ideleClassNorm F).ker,
        H (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t)) * u.val)
          ∂normOneIdeleClassTamagawaMeasure F := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let : IsFiniteMeasure (normOneIdeleClassTamagawaMeasure F) :=
    ⟨by rw [normOneIdeleClassTamagawaMeasure_volume]; exact ENNReal.ofReal_lt_top⟩
  let j : ℝ≥0ˣ × (ideleClassNorm F).ker → C[F] := fun p ↦ τ p.1 * p.2.val
  have hjc : Continuous j :=
    (τ.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  -- The norm-one Tamagawa measure is defined on the subtype σ-algebra.
  let mK : MeasurableSpace (ideleClassNorm F).ker := Subtype.instMeasurableSpace
  have hO : @OpensMeasurableSpace (ideleClassNorm F).ker _ mK :=
    Subtype.opensMeasurableSpace (α := C[F]) _
  have hPO : @OpensMeasurableSpace (ℝ≥0ˣ × (ideleClassNorm F).ker) _
      (@Prod.instMeasurableSpace _ _ _ mK) :=
    @Prod.opensMeasurableSpace ℝ≥0ˣ (ideleClassNorm F).ker _ _ _ _ mK hO _
  have hj : @Measurable _ _ (@Prod.instMeasurableSpace _ _ _ mK) _ j :=
    @Continuous.measurable _ _ _ (@Prod.instMeasurableSpace _ _ _ mK) hPO _ _ _ j hjc
  have hprod := classTamagawa_normProduct (fun r ↦ τ r) τ.continuous hτ
  rw [← hprod] at hH
  have hH' : Integrable (H ∘ j)
      (positiveRealHaar.prod (normOneIdeleClassTamagawaMeasure F)) :=
    (integrable_map_measure hH.aestronglyMeasurable hj.aemeasurable).mp hH
  rw [← hprod, integral_map hj.aemeasurable hH.aestronglyMeasurable]
  exact (integral_prod (fun p ↦ H (j p)) hH').trans (integral_positiveRealHaar_eq_integral_log _)

private theorem log_norm_widthRadialClass_mul_normOne
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F)) (t : ℝ)
    (u : (ideleClassNorm F).ker) :
    Real.log (((ideleClassNorm F (widthRadialClass τ t * (u : C[F]))).val : ℝ≥0) : ℝ) = t := by
  rw [map_mul, MonoidHom.mem_ker.mp u.property, mul_one]
  exact log_module_widthRadialClass τ hτ t

open scoped _root_.SchwartzMap in
/-- A single norm-one character profile gives both the quotient convolution
and the Mellin samples, with the class Tamagawa normalization. -/
theorem exists_spectralConvolution_radialProfile
    (a : ℝ) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1) (φ : BruhatCompactSupport C[F]) :
    ∃ Φ : 𝓢(ℝ, ℂ), ExponentialDecay Φ ∧
      (∀ t, Φ t = ∫ u : (ideleClassNorm F).ker,
        φ.val (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t)) * (u : C[F])) *
          (χ ω (u : C[F]) : ℂ) ∂normOneIdeleClassTamagawaMeasure F) ∧
      (∀ x : Q[F; a, hβ, hs],
        x ∈ actionIsotype ((ρ[F; a, hβ, hs]).comp (ideleClassNorm F).ker.subtype) ω →
        spectralConvolution (F := F) a (neg_le_self hβ) hs φ x =
          ∫ t : ℝ, Φ t • ρ[F; a, hβ, hs]
            (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t))) x) ∧
      (∀ z : ℂ, modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
        (μ[F]) φ.val (ideleClassNormTwist (χ ω) z) =
          ∫ t : ℝ, Φ t * Complex.exp (z * (t : ℂ))) := by
  obtain ⟨Φ, hdecay, hΦ'⟩ := idelicExplicitFormula_radialProfile τ hτ φ (χ ω) 1
  have hΦ (t : ℝ) : Φ t = ∫ u : (ideleClassNorm F).ker,
      φ.val (widthRadialClass τ t * (u : C[F])) * (χ ω (u : C[F]) : ℂ)
        ∂normOneIdeleClassTamagawaMeasure F := by
    simpa only [widthRadialClass, one_mul] using hΦ' t
  refine ⟨Φ, hdecay, hΦ, ?_, ?_⟩
  · intro x hx
    let ρ := ρ[F; a, hβ, hs]
    have hρ : Continuous (fun p : C[F] × Q[F; a, hβ, hs] ↦ ρ p.1 p.2) :=
      (spectralSobolevIsotypeQuotient_isometry (F := F) a (neg_le_self hβ) hs
        (1 : PontryaginDual (ideleClassNorm F).ker)).choose_spec.2.1
    have hφ : Continuous φ.val :=
      continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)
    let H (g : C[F]) := φ.val g • ρ g x
    have hHi : Integrable H (μ[F]) :=
      (hφ.smul (hρ.comp (Continuous.prodMk_left x))).integrable_of_hasCompactSupport
        φ.property.2.smul_right
    rw [spectralConvolution_apply_eq_integral_translation]
    change (∫ g, H g ∂μ[F]) = ∫ t : ℝ, Φ t • ρ (widthRadialClass τ t) x
    rw [integral_ideleClassTamagawa_normSection_log τ hτ H hHi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change (∫ u : (ideleClassNorm F).ker, H (widthRadialClass τ t * (u : C[F]))
      ∂normOneIdeleClassTamagawaMeasure F) = Φ t • ρ (widthRadialClass τ t) x
    rw [hΦ t, ← integral_smul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have heig := (mem_actionIsotype
      (ρ.comp (ideleClassNorm F).ker.subtype) ω x).mp hx u
    change ρ (u : C[F]) x = (ω u : ℂ) • x at heig
    have hχu : χ ω (u : C[F]) = ω u := DFunLike.congr_fun (hχ ω) u
    change φ.val (widthRadialClass τ t * (u : C[F])) •
      ρ (widthRadialClass τ t * (u : C[F])) x =
        (φ.val (widthRadialClass τ t * (u : C[F])) * (χ ω (u : C[F]) : ℂ)) •
          ρ (widthRadialClass τ t) x
    rw [map_mul, mul_apply_eq_comp, heig, map_smul, smul_smul, hχu]
  · intro z
    let c := ideleClassNormTwist (χ ω) z
    let H (g : C[F]) := φ.val g * c g
    have hφ : Continuous φ.val :=
      continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)
    have hHi : Integrable H (μ[F]) := (hφ.mul c.continuous).integrable_of_hasCompactSupport
      φ.property.2.mul_right
    unfold modulatedFourierMellin
    rw [Set.indicator_of_mem]
    swap
    · exact Set.mem_univ _
    change (∫ g, H g ∂μ[F]) = ∫ t : ℝ, Φ t * Complex.exp (z * (t : ℂ))
    rw [integral_ideleClassTamagawa_normSection_log τ hτ H hHi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change (∫ u : (ideleClassNorm F).ker, H (widthRadialClass τ t * (u : C[F]))
      ∂normOneIdeleClassTamagawaMeasure F) = Φ t * Complex.exp (z * (t : ℂ))
    rw [hΦ t, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    have hcu : c (u : C[F]) = (χ ω (u : C[F]) : ℂ) := by
      change (χ ω (u : C[F]) : ℂ) *
        ((((ideleClassNorm F (u : C[F])).val : ℝ≥0) : ℝ) : ℂ) ^ z = _
      rw [MonoidHom.mem_ker.mp u.property]
      simp
    change φ.val (widthRadialClass τ t * (u : C[F])) *
      c (widthRadialClass τ t * (u : C[F])) = _
    have hct : c (widthRadialClass τ t) = Complex.exp (z * (t : ℂ)) :=
      ideleClassNormTwist_widthRadialClass_of_trivial τ hτ (χ ω) hτχ z t
    rw [map_mul, hct, hcu]
    ring

/-- An order-three jet on either narrow edge survives exactly when it has order zero
and the zero has positive multiplicity. -/
theorem lt_spectralStripMultiplicity_orderThree_boundary {β b : ℝ} (hβ : 0 ≤ β)
    (hb : b = -β ∨ b = β) (N k : ℕ) :
    k < spectralStripMultiplicity β 3 b N ↔ k = 0 ∧ 0 < N := by
  rw [spectralStripMultiplicity_boundary hβ hb, lt_spectralBoundaryMultiplicity]
  have horder : (k : ℝ) < (3 - 1) / 2 ↔ k = 0 := by
    constructor
    · intro hk
      have hk' : (k : ℝ) < 1 := by linarith
      have hk'' : k < 1 := by exact_mod_cast hk'
      omega
    · rintro rfl
      norm_num
  rw [horder]
  omega

/-- Every jet admitted by a narrower closed strip is admitted by the wider strip
at the same Sobolev order. Its zero and derivative order are preserved. -/
@[no_expose] def spectralStripJetIndex_widthEmbedding
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    {a α β s : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    SpectralStripJetIndex χ a α s ↪ SpectralStripJetIndex χ a β s where
  toFun j := ⟨j.val, by
    have hmem := (j.mem_strip_order_pos hα).1
    have hwide : j.val.2.1 ∈ Ioo (-β) β :=
      ⟨by linarith [hmem.1], hmem.2.trans_lt hαβ⟩
    rw [spectralStripMultiplicity_interior hwide]
    have h := j.property
    unfold spectralStripMultiplicity at h
    split_ifs at h
    · exact h
    · exact (lt_spectralBoundaryMultiplicity _ _ _).mp h |>.1
    · omega⟩
  inj' := by
    intro j k h
    exact Subtype.ext (congrArg (fun w : SpectralStripJetIndex χ a β s ↦ w.val) h)

/-- Every wide jet strictly inside the narrow strip is admitted by the narrow
index. An omitted jet therefore lies on or outside a narrow edge. -/
theorem le_abs_realOffset_of_not_mem_spectralStripJetIndex_widthEmbedding
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    {a α β s : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (j : SpectralStripJetIndex χ a β s)
    (hj : j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)) :
    α ≤ |j.val.2.1| := by
  by_contra! h
  have hinside : j.val.2.1 ∈ Ioo (-α) α := abs_lt.mp h
  have hwide : j.val.2.1 ∈ Ioo (-β) β := abs_lt.mp (h.trans hαβ)
  have horder := j.property
  rw [spectralStripMultiplicity_interior hwide] at horder
  let k : SpectralStripJetIndex χ a α s := ⟨j.val, by
    rw [spectralStripMultiplicity_interior hinside]
    exact horder⟩
  exact hj ⟨k, Subtype.ext rfl⟩

/-- Points with real part at least `δ` inside the narrow strip have distance
at least `δ` from every omitted jet site. -/
theorem le_norm_sub_omittedMellinRow_of_abs_re_add_le
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    {a α β s δ : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (j : SpectralStripJetIndex χ a β s)
    (hj : j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ))
    (z : ℂ) (hz : |z.re| + δ ≤ α) :
    let w : ℂ := (j.val.2.1 : ℂ) + (j.val.2.2.1 : ℂ) * Complex.I
    δ ≤ ‖z - w‖ := by
  intro w
  have hw : w.re = j.val.2.1 := by simp [w, Complex.add_re, Complex.mul_re]
  have hgap := le_abs_realOffset_of_not_mem_spectralStripJetIndex_widthEmbedding χ hα hαβ j hj
  calc
    δ ≤ |w.re| - |z.re| := by rw [hw]; linarith only [hgap, hz]
    _ ≤ |w.re - z.re| := abs_sub_abs_le_abs_sub _ _
    _ = |(z - w).re| := by rw [Complex.sub_re, abs_sub_comm]
    _ ≤ ‖z - w‖ := Complex.abs_re_le_norm _

open Filter in
open scoped Topology in
/-- Along widths cofinal below the target, the omitted samples in a fixed wide type
sum to the samples on the complement of the open target strip. In particular every
wide jet on either target edge contributes to the limit. -/
theorem hasSum_fixedWideOmittedRows_of_cofinalBelow
    {ι E : Type*} [Preorder ι] [NormedAddCommGroup E] [CompleteSpace E]
    {a α γ s : ℝ} (hαγ : α < γ)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (width : ι → ℝ) (hpos : ∀ i, 0 ≤ width i) (hlt : ∀ i, width i < α)
    (hmono : Monotone width) (hcofinal : ∀ b < α, ∃ i, b < width i)
    (q : {j : SpectralStripJetIndex χ a γ s // j.val.1 = ω} → E)
    (hq : Summable fun j ↦ ‖q j‖) :
    let W := {j : SpectralStripJetIndex χ a γ s // j.val.1 = ω}
    let omitted (i : ι) : Set W := {j | j.val ∉ Set.range
      (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlt i).trans hαγ))}
    let exterior : Set W := {j | α ≤ |j.val.val.2.1|}
    ∃ S : E, HasSum (fun j : exterior ↦ q j.val) S ∧
      Tendsto (fun i ↦ ∑' j : omitted i, q j.val) atTop (𝓝 S) := by
  classical
  intro W omitted exterior
  let embed (i : ι) := spectralStripJetIndex_widthEmbedding χ (a := a) (s := s)
    (hpos i) ((hlt i).trans hαγ)
  have hterm (j : W) :
      Tendsto (fun i ↦ (omitted i).indicator q j) atTop (𝓝 (exterior.indicator q j)) := by
    by_cases hj : |j.val.val.2.1| < α
    · have hje : j ∉ exterior := not_le.mpr hj
      rw [Set.indicator_of_notMem hje]
      apply tendsto_const_nhds.congr'
      obtain ⟨i₀, hi₀⟩ := hcofinal _ hj
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have hinside := hi₀.trans_le (hmono hi)
      have hadmit : j.val ∈ Set.range (embed i) := by
        by_contra hmiss
        exact (not_le.mpr hinside)
          (le_abs_realOffset_of_not_mem_spectralStripJetIndex_widthEmbedding χ (hpos i)
            ((hlt i).trans hαγ) j.val hmiss)
      have hjo : j ∉ omitted i := fun hmiss ↦ hmiss hadmit
      exact (Set.indicator_of_notMem hjo _).symm
    · have hje : j ∈ exterior := le_of_not_gt hj
      rw [Set.indicator_of_mem hje]
      apply tendsto_const_nhds.congr'
      filter_upwards with i
      have hjo : j ∈ omitted i := by
        change j.val ∉ Set.range (embed i)
        rintro ⟨k, hk⟩
        have hkbound : |j.val.val.2.1| ≤ width i := by
          rw [← hk]
          exact abs_le.mpr (k.mem_strip_order_pos (hpos i)).1
        exact (not_le_of_gt ((hlt i).trans_le (le_of_not_gt hj))) hkbound
      exact (Set.indicator_of_mem hjo _).symm
  have hconv : Tendsto (fun i ↦ ∑' j, (omitted i).indicator q j) atTop
      (𝓝 (∑' j, exterior.indicator q j)) :=
    tendsto_tsum_of_dominated_convergence hq hterm (Eventually.of_forall fun i j ↦ by
      by_cases hj : j ∈ omitted i <;> simp [Set.indicator, hj])
  let S := ∑' j : exterior, q j.val
  have hs : Summable (fun j : W ↦ q j) := hq.of_norm
  have hS : HasSum (fun j : exterior ↦ q j.val) S :=
    (hs.subtype (fun j : W ↦ j ∈ exterior)).hasSum
  have hSe : (∑' j, exterior.indicator q j) = S :=
    ((hasSum_subtype_iff_indicator (f := q) (s := exterior)).mp hS).tsum_eq
  rw [hSe] at hconv
  refine ⟨S, hS, hconv.congr' (Eventually.of_forall fun i ↦ ?_)⟩
  exact ((hasSum_subtype_iff_indicator (f := q) (s := omitted i)).mp
    (hs.subtype (fun j : W ↦ j ∈ omitted i)).hasSum).tsum_eq

open Filter in
open scoped Topology in
/-- After the normalization by `exp (-α * L)`, for any nonnegative translation
time the width error is bounded by the original absolute mass of the omitted
interior rows. The omitted set uses the native narrow jet index, so it includes
only the rows missing at a narrow boundary. Both target edges cancel in the
difference. The bound tends to zero independently of the translation time. -/
theorem tendsto_normalized_fixedWideOmittedRows_width_error
    {ι : Type*} [Preorder ι] {a α γ s : ℝ} (hαγ : α < γ)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (width : ι → ℝ) (hpos : ∀ i, 0 ≤ width i) (hlt : ∀ i, width i < α)
    (hmono : Monotone width) (hcofinal : ∀ b < α, ∃ i, b < width i)
    (q : {j : SpectralStripJetIndex χ a γ s // j.val.1 = ω} → ℂ)
    (hq : Summable fun j ↦ ‖q j‖) :
    let W := {j : SpectralStripJetIndex χ a γ s // j.val.1 = ω}
    let omitted (i : ι) : Set W := {j | j.val ∉ Set.range
      (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlt i).trans hαγ))}
    let exterior : Set W := {j | α ≤ |j.val.val.2.1|}
    let shell (i : ι) := omitted i \ exterior
    let mass (i : ι) := ∑' j : shell i, ‖q j.val‖
    let sample (L : ℝ) (j : W) :=
      Complex.exp (((j.val.val.2.1 : ℂ) + (j.val.val.2.2.1 : ℂ) * Complex.I - (α : ℂ)) *
        (L : ℂ)) * q j
    Tendsto mass atTop (𝓝 0) ∧
      ∀ i (L : ℝ), 0 ≤ L →
        ‖(∑' j : omitted i, sample L j.val) - (∑' j : exterior, sample L j.val)‖ ≤ mass i := by
  classical
  intro W omitted exterior shell mass sample
  have hloc (i : ι) {j : W} (hj : j ∈ omitted i) : width i ≤ |j.val.val.2.1| :=
    le_abs_realOffset_of_not_mem_spectralStripJetIndex_widthEmbedding χ (hpos i)
      ((hlt i).trans hαγ) j.val hj
  have hstay (i : ι) : exterior ⊆ omitted i := by
    intro j hj
    change j.val ∉ Set.range (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlt i).trans hαγ))
    rintro ⟨k, hk⟩
    have hb : |j.val.val.2.1| ≤ width i := by
      rw [← hk]
      exact abs_le.mpr (k.mem_strip_order_pos (hpos i)).1
    exact (not_le_of_gt ((hlt i).trans_le hj)) hb
  let cost (j : W) := ‖q j‖
  have hpoint (j : W) : Tendsto (fun i ↦ (shell i).indicator cost j) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    by_cases hj : j ∈ exterior
    · exact Eventually.of_forall fun i ↦ (Set.indicator_of_notMem
        (show j ∉ shell i from fun hk ↦ hk.2 hj) cost).symm
    · have hjα : |j.val.val.2.1| < α := lt_of_not_ge hj
      obtain ⟨i₀, hi₀⟩ := hcofinal _ hjα
      filter_upwards [eventually_ge_atTop i₀] with i hi
      exact (Set.indicator_of_notMem (show j ∉ shell i from fun hk ↦
        (not_le_of_gt (hi₀.trans_le (hmono hi))) (hloc i hk.1)) cost).symm
  constructor
  · have hmass : Tendsto (fun i ↦ ∑' j, (shell i).indicator cost j) atTop (𝓝 0) := by
      simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
        (g := fun _ ↦ (0 : ℝ)) hq hpoint (Eventually.of_forall fun i j ↦ by
          by_cases hj : j ∈ shell i <;> simp [Set.indicator, hj, cost])
    exact hmass.congr fun i ↦ (tsum_subtype (shell i) cost).symm
  · intro i L hL
    have hnorm (j : W) : ‖sample L j‖ =
        Real.exp ((j.val.val.2.1 - α) * L) * cost j := by
      simp [sample, cost, Complex.norm_exp, Complex.mul_re, Complex.add_re, Complex.sub_re]
    have hγ : 0 ≤ γ := (hpos i).trans ((hlt i).trans hαγ).le
    have hs : Summable (sample L) := by
      refine ((hq.mul_left (Real.exp ((γ - α) * L))).of_norm_bounded fun j ↦ ?_)
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (sub_le_sub_right (j.val.mem_strip_order_pos hγ).1.2 α) hL))
        (norm_nonneg _)
    rw [tsum_subtype (omitted i) (sample L), tsum_subtype exterior (sample L)]
    rw [← Summable.tsum_sub (hs.indicator (omitted i)) (hs.indicator exterior)]
    change ‖∑' j, ((omitted i).indicator (sample L) j - exterior.indicator (sample L) j)‖ ≤
      ∑' j : shell i, cost j.val
    rw [tsum_subtype (shell i) cost]
    refine tsum_of_norm_bounded (hq.indicator (shell i)).hasSum fun j ↦ ?_
    by_cases he : j ∈ exterior
    · have hj : j ∉ shell i := fun h ↦ h.2 he
      simp only [Set.indicator_of_mem (hstay i he), Set.indicator_of_mem he,
        Set.indicator_of_notMem hj, sub_self, norm_zero, le_refl]
    by_cases ho : j ∈ omitted i
    · have hj : j ∈ shell i := ⟨ho, he⟩
      rw [Set.indicator_of_mem ho, Set.indicator_of_notMem he, Set.indicator_of_mem hj,
        sub_zero, hnorm]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((le_abs_self _).trans (lt_of_not_ge he).le)) hL
    · have hj : j ∉ shell i := fun h ↦ ho h.1
      simp only [Set.indicator_of_notMem ho, Set.indicator_of_notMem he,
        Set.indicator_of_notMem hj, sub_zero, norm_zero, le_refl]

set_option maxHeartbeats 2500000 in
open Filter in
open scoped Topology in
/-- For a fixed type, both widths may approach their targets strictly from
below. The limiting omitted sum retains the two lower target edges and
excludes the two upper target edges, regardless of intermediate edge admission. -/
theorem hasSum_strictWideOmittedRows_of_cofinalBelow
    {ι E : Type*} [Preorder ι] [NormedAddCommGroup E] [CompleteSpace E]
    {a α γ s : ℝ}
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (lower upper : ι → ℝ) (hpos : ∀ i, 0 ≤ lower i)
    (hlower : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i)
    (hupper : ∀ i, upper i < γ)
    (hlmono : Monotone lower) (humono : Monotone upper)
    (hlcofinal : ∀ b < α, ∃ i, b < lower i)
    (hucofinal : ∀ b < γ, ∃ i, b < upper i)
    (q : {j : SpectralStripJetIndex χ a γ s // j.val.1 = ω} → E)
    (hq : Summable fun j ↦ ‖q j‖) :
    let W := {j : SpectralStripJetIndex χ a γ s // j.val.1 = ω}
    let hu (i : ι) := (hpos i).trans ((hlower i).le.trans (hsep i))
    let embed (i : ι) := spectralStripJetIndex_widthEmbedding χ (a := a) (s := s) (hu i) (hupper i)
    let omitted (i : ι) := {j : SpectralStripJetIndex χ a (upper i) s //
      j.val.1 = ω ∧ j ∉ Set.range
        (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlower i).trans_le (hsep i)))}
    let toWide (i : ι) (j : omitted i) : W := ⟨embed i j.val, by
      with_unfolding_all exact j.property.1⟩
    let exterior : Set W := {j | α ≤ |j.val.val.2.1| ∧ |j.val.val.2.1| < γ}
    ∃ S : E, HasSum (fun j : exterior ↦ q j.val) S ∧
      Tendsto (fun i ↦ ∑' j : omitted i, q (toWide i j)) atTop (𝓝 S) := by
  classical
  intro W hu embed omitted toWide exterior
  let liftLower (i : ι) := spectralStripJetIndex_widthEmbedding χ (a := a) (s := s)
    (hpos i) ((hlower i).trans ((hsep i).trans_lt (hupper i)))
  let liftMiddle (i : ι) := spectralStripJetIndex_widthEmbedding χ (a := a) (s := s)
    (hpos i) ((hlower i).trans_le (hsep i))
  let window (i : ι) : Set W := {j | j.val ∈ Set.range (embed i) ∧
    j.val ∉ Set.range (liftLower i)}
  have hcomp (i : ι) (k : SpectralStripJetIndex χ a (lower i) s) :
      embed i (liftMiddle i k) = liftLower i k := Subtype.ext rfl
  let f (i : ι) (j : omitted i) : window i :=
    ⟨toWide i j, ⟨j.val, rfl⟩, by
      rintro ⟨k, hk⟩
      exact j.property.2 ⟨k, (embed i).injective ((hcomp i k).trans hk)⟩⟩
  have hf (i : ι) : Function.Bijective (f i) := by
    constructor
    · intro j k he
      apply Subtype.ext
      apply (embed i).injective
      exact congrArg (fun w : window i ↦ w.val.val) he
    · intro j
      obtain ⟨k, hk⟩ := j.property.1
      have hkω : k.val.1 = ω := by
        have h : (embed i k).val.1 = ω := hk ▸ j.val.property
        with_unfolding_all exact h
      refine ⟨⟨k, hkω, ?_⟩, ?_⟩
      · rintro ⟨m, hm⟩
        exact j.property.2 ⟨m, (hcomp i m).symm.trans
          ((congrArg (embed i) hm).trans hk)⟩
      · exact Subtype.ext (Subtype.ext hk)
  have hsum_eq (i : ι) :
      (∑' j : omitted i, q (toWide i j)) =
        ∑' j, (window i).indicator q j := by
    let e := Equiv.ofBijective (f i) (hf i)
    rw [← tsum_subtype]
    exact Equiv.tsum_eq e (fun j : window i ↦ q j.val)
  have hterm (j : W) :
      Tendsto (fun i ↦ (window i).indicator q j) atTop (𝓝 (exterior.indicator q j)) := by
    apply tendsto_const_nhds.congr'
    by_cases hjα : |j.val.val.2.1| < α
    · obtain ⟨i₀, hi₀⟩ := hlcofinal _ hjα
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have hmem : j.val ∈ Set.range (liftLower i) := by
        by_contra hmiss
        exact (not_le.mpr (hi₀.trans_le (hlmono hi)))
          (le_abs_realOffset_of_not_mem_spectralStripJetIndex_widthEmbedding χ (hpos i)
            ((hlower i).trans ((hsep i).trans_lt (hupper i))) j.val hmiss)
      rw [Set.indicator_of_notMem (show j ∉ exterior from fun h ↦ (not_le.mpr hjα) h.1),
        Set.indicator_of_notMem (show j ∉ window i from fun h ↦ h.2 hmem)]
    by_cases hjγ : |j.val.val.2.1| < γ
    · obtain ⟨i₀, hi₀⟩ := hucofinal _ hjγ
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have hadmit : j.val ∈ Set.range (embed i) := by
        by_contra hmiss
        exact (not_le.mpr (hi₀.trans_le (humono hi)))
          (le_abs_realOffset_of_not_mem_spectralStripJetIndex_widthEmbedding χ (hu i)
            (hupper i) j.val hmiss)
      have homit : j.val ∉ Set.range (liftLower i) := by
        rintro ⟨k, hk⟩
        have hb : |j.val.val.2.1| ≤ lower i := by
          rw [← hk]
          exact abs_le.mpr (k.mem_strip_order_pos (hpos i)).1
        exact hjα (hb.trans_lt (hlower i))
      rw [Set.indicator_of_mem (show j ∈ exterior from ⟨le_of_not_gt hjα, hjγ⟩),
        Set.indicator_of_mem (show j ∈ window i from ⟨hadmit, homit⟩)]
    · filter_upwards with i
      have hmiss : j ∉ window i := by
        rintro ⟨⟨k, hk⟩, _⟩
        have hb : |j.val.val.2.1| ≤ upper i := by
          rw [← hk]
          exact abs_le.mpr (k.mem_strip_order_pos (hu i)).1
        exact hjγ (hb.trans_lt (hupper i))
      rw [Set.indicator_of_notMem (show j ∉ exterior from fun h ↦ hjγ h.2),
        Set.indicator_of_notMem hmiss]
  have hconv : Tendsto (fun i ↦ ∑' j, (window i).indicator q j) atTop
      (𝓝 (∑' j, exterior.indicator q j)) :=
    tendsto_tsum_of_dominated_convergence hq hterm (Eventually.of_forall fun i j ↦ by
      by_cases hj : j ∈ window i <;> simp [Set.indicator, hj])
  let S := ∑' j : exterior, q j.val
  have hs : HasSum (fun j : exterior ↦ q j.val) S :=
    (hq.of_norm.subtype (fun j : W ↦ j ∈ exterior)).hasSum
  rw [((hasSum_subtype_iff_indicator (f := q) (s := exterior)).mp hs).tsum_eq] at hconv
  exact ⟨S, hs, hconv.congr fun i ↦ (hsum_eq i).symm⟩

/-- The trace on the actual strip quotient, with nuclearity supplied by
the summable cluster estimates. -/
def spectralWidthQuotientHilbertTrace (a : ℝ) {b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (φ : BruhatCompactSupport C[F]) : ℂ :=
  hilbertTrace (⟨spectralConvolution (F := F) a (neg_le_self hb) hs φ,
    spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) a hb hs φ⟩ :
    nuclearEndomorphisms (Q[F; a, hb, hs]))

private theorem spectralStripMultiplicity_eq_zero_of_lt_abs {b x s : ℝ}
    (hb : 0 ≤ b) (hx : b < |x|) (m : ℕ) :
    spectralStripMultiplicity b s x m = 0 := by
  have hout (h : x ∈ Icc (-b) b) : False := (not_le_of_gt hx) (abs_le.mpr h)
  unfold spectralStripMultiplicity
  split_ifs with h h'
  · exact (hout ⟨h.1.le, h.2.le⟩).elim
  · rcases h' with rfl | rfl
    · exact (hout ⟨le_rfl, (neg_nonpos.mpr hb).trans hb⟩).elim
    · exact (hout ⟨(neg_nonpos.mpr hb).trans hb, le_rfl⟩).elim
  · rfl

private theorem spectralStripMultiplicity_le_full (b s x : ℝ) (m : ℕ) :
    spectralStripMultiplicity b s x m ≤ m := by
  unfold spectralStripMultiplicity spectralBoundaryMultiplicity
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
  · exact Nat.zero_le _

set_option maxHeartbeats 3000000 in
open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. The difference of the actual
spectral convolution traces converges when both widths approach from below.
The limiting zero sum includes the lower target edges and has full orders
strictly inside the upper target width. -/
theorem hasSum_strictWidthQuotientHilbertTrace_tendsto
    {ι : Type*} [Preorder ι] (a : ℝ) {α γ s : ℝ}
    (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (φ : BruhatCompactSupport C[F])
    (lower upper : ι → ℝ) (hlp : ∀ i, 0 ≤ lower i) (hup : ∀ i, 0 ≤ upper i)
    (hlt : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i)
    (hut : ∀ i, upper i < γ) (hlm : Monotone lower) (hum : Monotone upper)
    (hlc : ∀ b < α, ∃ i, b < lower i) (huc : ∀ b < γ, ∃ i, b < upper i) :
    let order (z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ) :=
      meromorphicOrderAt (continuedCompletedHeckeL (χ z.1)) (((a + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)
    let Z := {z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ //
      α ≤ |z.2.1| ∧ |z.2.1| < γ ∧ 0 < order z}
    let sample (z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ) :=
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist (χ z.1) ((z.2.1 : ℂ) + (z.2.2 : ℂ) * Complex.I))
    ∃ L : ℂ, HasSum (fun z : Z ↦ ((order z.val).untop₀.toNat : ℂ) * sample z.val) L ∧
      Tendsto (fun i ↦ spectralWidthQuotientHilbertTrace a (hup i) hs φ -
        spectralWidthQuotientHilbertTrace a (hlp i) hs φ) atTop (𝓝 L) := by
  classical
  intro order Z sample
  let Sites (b : ℝ) := {z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ //
    z.2.1 ∈ Icc (-b) b ∧ 0 < order z}
  let full (z : Sites γ) : ℂ := ((order z.val).untop₀.toNat : ℂ) * sample z.val
  let term (b : ℝ) (z : Sites γ) : ℂ :=
    (spectralStripMultiplicity b s z.val.2.1 (order z.val).untop₀.toNat : ℂ) * sample z.val
  let E : Set (Sites γ) := {z | α ≤ |z.val.2.1| ∧ |z.val.2.1| < γ}
  have htrace (b : ℝ) (hb : 0 ≤ b) (hbγ : b ≤ γ) :
      HasSum (term b) (spectralWidthQuotientHilbertTrace a hb hs φ) := by
    let e (z : Sites b) : Sites γ :=
      ⟨z.val, Icc_subset_Icc (neg_le_neg hbγ) hbγ z.property.1, z.property.2⟩
    have he : Function.Injective e := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : Sites γ ↦ z.val) h)
    have hz (z : Sites γ) (hz : z ∉ Set.range e) : term b z = 0 := by
      have hb' : b < |z.val.2.1| := by
        apply lt_of_not_ge
        intro h
        exact hz ⟨⟨z.val, abs_le.mp h, z.property.2⟩, Subtype.ext rfl⟩
      simp only [term, spectralStripMultiplicity_eq_zero_of_lt_abs hb hb',
        Nat.cast_zero, zero_mul]
    apply (he.hasSum_iff hz).mp
    exact (spectralStripConvolution_trace_nonnegativeOrder (F := F) a hb hs χ hχ φ _ rfl).2
  have hwide : Summable (fun z ↦ ‖term γ z‖) := by
    let T : nuclearEndomorphisms (Q[F; a, hγ, hs]) :=
      ⟨spectralConvolution (F := F) a (neg_le_self hγ) hs φ,
        spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) a hγ hs φ⟩
    exact (spectralStripConvolution_trace_nonnegativeOrder (F := F) a hγ hs χ hχ φ T rfl).1
  have hbound (z : Sites γ) {b : ℝ} (hb : 0 ≤ b) (hbγ : b < γ) :
      ‖term b z‖ ≤ ‖term γ z‖ := by
    by_cases h : |z.val.2.1| < γ
    · simp only [term, norm_mul, Complex.norm_natCast,
        spectralStripMultiplicity_interior (abs_lt.mp h)]
      have hm := spectralStripMultiplicity_le_full b s z.val.2.1 (order z.val).untop₀.toNat
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (norm_nonneg _)
    · simp only [term, spectralStripMultiplicity_eq_zero_of_lt_abs hb
        (hbγ.trans_le (le_of_not_gt h)), Nat.cast_zero, zero_mul, norm_zero, norm_nonneg]
  have hpoint (z : Sites γ) :
      Tendsto (fun i ↦ term (upper i) z - term (lower i) z) atTop (𝓝 (E.indicator full z)) := by
    apply tendsto_const_nhds.congr'
    by_cases hα : |z.val.2.1| < α
    · obtain ⟨i₀, hi₀⟩ := hlc _ hα
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have hl := hi₀.trans_le (hlm hi)
      have hu := hα.trans_le (hsep i)
      simp only [Set.indicator_of_notMem (show z ∉ E from fun h ↦ (not_le.mpr hα) h.1),
        term, full, spectralStripMultiplicity_interior (abs_lt.mp hl),
        spectralStripMultiplicity_interior (abs_lt.mp hu), sub_self]
    by_cases hγ' : |z.val.2.1| < γ
    · obtain ⟨i₀, hi₀⟩ := huc _ hγ'
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have hu := hi₀.trans_le (hum hi)
      have hl := (hlt i).trans_le (le_of_not_gt hα)
      simp only [Set.indicator_of_mem (show z ∈ E from ⟨le_of_not_gt hα, hγ'⟩),
        term, full, spectralStripMultiplicity_interior (abs_lt.mp hu),
        spectralStripMultiplicity_eq_zero_of_lt_abs (hlp i) hl, Nat.cast_zero, zero_mul, sub_zero]
    · filter_upwards with i
      have hu := (hut i).trans_le (le_of_not_gt hγ')
      have hl := (hlt i).trans ((hsep i).trans_lt hu)
      simp only [Set.indicator_of_notMem (show z ∉ E from fun h ↦ hγ' h.2),
        term, spectralStripMultiplicity_eq_zero_of_lt_abs (hlp i) hl,
        spectralStripMultiplicity_eq_zero_of_lt_abs (hup i) hu, Nat.cast_zero, zero_mul, sub_zero]
  have hlim : Tendsto (fun i ↦ ∑' z, (term (upper i) z - term (lower i) z)) atTop
      (𝓝 (∑' z, E.indicator full z)) := by
    apply tendsto_tsum_of_dominated_convergence (hwide.mul_left (2 : ℝ)) hpoint
    exact Eventually.of_forall fun i z ↦ (norm_sub_le _ _).trans (by
      rw [two_mul]
      exact add_le_add (hbound z (hup i) (hut i))
        (hbound z (hlp i) ((hlt i).trans ((hsep i).trans_lt (hut i)))))
  let e : E ≃ Z :=
    ⟨fun z ↦ ⟨z.val.val, z.property.1, z.property.2, z.val.property.2⟩,
      fun z ↦ ⟨⟨z.val, abs_le.mp z.property.2.1.le, z.property.2.2⟩,
        z.property.1, z.property.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfull : Summable (fun z : E ↦ full z.val) := by
    refine ((hwide.of_norm).subtype (fun z : Sites γ ↦ z ∈ E)).congr ?_
    intro z
    exact congrArg (fun n : ℕ ↦ (n : ℂ) * sample z.val.val)
      (spectralStripMultiplicity_interior (abs_lt.mp z.property.2) s _)
  have hS : HasSum (fun z : E ↦ full z.val) (∑' z, E.indicator full z) := by
    rw [← tsum_subtype]
    exact hfull.hasSum
  refine ⟨_, e.hasSum_iff.mp hS, hlim.congr fun i ↦ ?_⟩
  exact ((htrace (upper i) (hup i) (hut i).le).sub
    (htrace (lower i) (hlp i) ((hlt i).trans ((hsep i).trans_lt (hut i))).le)).tsum_eq

/-- A family whose linear span is dense in the continuous dual distinguishes
vectors by its evaluations. -/
private theorem eq_of_dense_dual_rows
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Λ : ι → StrongDual ℂ E)
    (hΛ : Dense (Submodule.span ℂ (Set.range Λ) : Set (StrongDual ℂ E)))
    {u v : E} (h : ∀ i, Λ i u = Λ i v) : u = v := by
  have heval : ContinuousLinearMap.apply ℂ ℂ u = ContinuousLinearMap.apply ℂ ℂ v := by
    apply ContinuousLinearMap.ext_on hΛ
    rintro _ ⟨i, rfl⟩
    exact h i
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro f
  simpa only [ContinuousLinearMap.apply_apply] using DFunLike.congr_fun heval f

section WidthJetTransport

local notation "rawJet[" χ "; " j "]" =>
  spectralZeroJet (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2

variable (a : ℝ) {α β s : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hs : 1 < s)

local notation "wideNonneg(" hα ", " hαβ ")" => (LE.le.trans hα (LT.lt.le hαβ))
local notation "orderNonneg(" hs ")" => (zero_lt_one.trans hs).le

variable (I : W[F; β, s] →L[ℂ] W[F; α, s])
    (J : Q[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)] →L[ℂ] Q[F; a, hα, orderNonneg(hs)])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, s]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)].mkQ x) = Θ[F; a, hα, orderNonneg(hs)].mkQ (I x))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (Ln : SpectralStripJetIndex χ a α s → StrongDual ℂ Q[F; a, hα, orderNonneg(hs)])
    (Lw : SpectralStripJetIndex χ a β s → StrongDual ℂ Q[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) (orderNonneg(hs)) (Ln j) =
      (spectralStripJet_memLp χ hα orderNonneg(hs) j).toLp (rawJet[χ; j]))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self (wideNonneg(hα, hαβ)))
      (orderNonneg(hs)) (Lw j) =
      (spectralStripJet_memLp χ wideNonneg(hα, hαβ) orderNonneg(hs) j).toLp (rawJet[χ; j]))

include hI hJ hn hw in
/-- The pullback of a narrow Mellin row by same-representative transport is the
wide Mellin row at the same zero and derivative order. -/
theorem spectralStripJet_eval_widthTransport (j : SpectralStripJetIndex χ a α s) :
    (Ln j).comp J = Lw (spectralStripJetIndex_widthEmbedding χ hα hαβ j) := by
  let k := spectralStripJetIndex_widthEmbedding χ hα hαβ j
  ext u
  obtain ⟨v, rfl⟩ := (Θ[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)]).mkQ_surjective u
  change Ln j (J ((Θ[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)]).mkQ v)) = Lw k ((Θ[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)]).mkQ v)
  rw [hJ]
  have h_narrow := (spectralStripConvolution_jet_eval (a := a) hα hs χ j (Ln j) (hn j) (I v)).2
  have h_wide := (spectralStripConvolution_jet_eval (a := a) wideNonneg(hα, hαβ) hs χ k (Lw k) (hw k) v).2
  change Ln j ((Θ[F; a, hα, orderNonneg(hs)]).mkQL (I v)) =
    Lw k ((Θ[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)]).mkQL v)
  rw [h_narrow, h_wide]
  apply integral_congr_ae
  filter_upwards [(widthMeasure_haar_ac (F := F) α s).2.ae_eq (hI v)] with g hg
  change I v g * rawJet[χ; j] g = v g * rawJet[χ; j] g
  rw [hg]

include hI hJ hn hw in
/-- On the narrowing kernel, the omitted Mellin rows separate vectors. The admitted
rows vanish there by same-representative transport, including the surviving edge rows. -/
theorem eq_zero_of_spectralStripJet_omitted_rows (u : Q[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)]) (hu : J u = 0)
    (hbasis : Dense (Submodule.span ℂ (Set.range Lw) : Set (StrongDual ℂ Q[F; a, wideNonneg(hα, hαβ), orderNonneg(hs)])))
    (hvanish : ∀ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ), Lw j u = 0) :
    u = 0 := by
  have hzero (j : SpectralStripJetIndex χ a β s) : Lw j u = 0 := by
    by_cases hj : j ∈ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)
    · obtain ⟨k, rfl⟩ := hj
      rw [← spectralStripJet_eval_widthTransport a hα hαβ hs I J hI hJ χ Ln Lw hn hw k,
        ContinuousLinearMap.comp_apply, hu, map_zero]
    · exact hvanish j hj
  exact eq_of_dense_dual_rows Lw hbasis (fun j ↦ (hzero j).trans (map_zero (Lw j)).symm)

end WidthJetTransport

/-- The intersection of the fixed-wide kernels for widths cofinal below the
target is the annihilator of the strictly interior wide jets on the chosen
norm-one character space. -/
theorem mem_iInf_spectralWidthFixedTypeKernel_iff_openStripRows
    {ι : Type*} [Nonempty ι] (a : ℝ) {α γ s : ℝ} (hγ : 0 ≤ γ)
    (hαγ : α < γ) (hs₀ : 0 ≤ s) (hs : 1 < s)
    (width : ι → ℝ) (hpos : ∀ i, 0 ≤ width i) (hlt : ∀ i, width i < α)
    (hcofinal : ∀ b < α, ∃ i, b < width i)
    (I : ∀ i, W[F; γ, s] →L[ℂ] W[F; width i, s])
    (J : ∀ i, Q[F; a, hγ, hs₀] →L[ℂ] Q[F; a, hpos i, hs₀])
    (hI : ∀ i x, (I i x : C[F] → ℂ) =ᵐ[ν[F; width i, s]] (x : C[F] → ℂ))
    (hJ : ∀ i x, J i (Θ[F; a, hγ, hs₀].mkQ x) = Θ[F; a, hpos i, hs₀].mkQ (I i x))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (Ln : ∀ i, SpectralStripJetIndex χ a (width i) s → StrongDual ℂ Q[F; a, hpos i, hs₀])
    (Lw : SpectralStripJetIndex χ a γ s → StrongDual ℂ Q[F; a, hγ, hs₀])
    (hn : ∀ i j, spectralSobolevDualEmbedding F a (neg_le_self (hpos i)) hs₀ (Ln i j) =
      (spectralStripJet_memLp χ (hpos i) hs₀ j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hγ) hs₀ (Lw j) =
      (spectralStripJet_memLp χ hγ hs₀ j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hDense : ∀ i, Dense (Submodule.span ℂ (Set.range (Ln i)) :
      Set (StrongDual ℂ Q[F; a, hpos i, hs₀])))
    (x : Q[F; a, hγ, hs₀]) :
    x ∈ (⨅ i, spectralWidthFixedTypeKernel a (hpos i) hγ hs₀ (J i) ω) ↔
      x ∈ actionIsotype ((ρ[F; a, hγ, hs₀]).comp (ideleClassNorm F).ker.subtype) ω ∧
        ∀ j : SpectralStripJetIndex χ a γ s, |j.val.2.1| < α → Lw j x = 0 := by
  let embed (i : ι) := spectralStripJetIndex_widthEmbedding χ (a := a) (s := s)
    (hpos i) ((hlt i).trans hαγ)
  have hpull (i : ι) (j : SpectralStripJetIndex χ a (width i) s) :
      (Ln i j).comp (J i) = Lw (embed i j) :=
    spectralStripJet_eval_widthTransport a (hpos i) ((hlt i).trans hαγ) hs
      (I i) (J i) (hI i) (hJ i) χ (Ln i) Lw (hn i) hw j
  rw [Submodule.mem_iInf]
  constructor
  · intro hx
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨(hx i₀).2, fun j hj ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcofinal _ hj
    let k : SpectralStripJetIndex χ a (width i) s := ⟨j.val, by
      simpa only [spectralStripMultiplicity_interior (abs_lt.mp hi),
        spectralStripMultiplicity_interior (abs_lt.mp (hj.trans hαγ))] using j.property⟩
    have hk : embed i k = j := Subtype.ext rfl
    have hzero : J i x = 0 := (hx i).1
    rw [← hk, ← hpull i k, ContinuousLinearMap.comp_apply, hzero, map_zero]
  · rintro ⟨hx, hzero⟩ i
    refine ⟨?_, hx⟩
    change J i x = 0
    apply eq_of_dense_dual_rows (Ln i) (hDense i)
    intro j
    have hinside : |j.val.2.1| < α :=
      (abs_le.mpr (j.mem_strip_order_pos (hpos i)).1).trans_lt (hlt i)
    have hembed : |(embed i j).val.2.1| < α := hinside
    change ((Ln i j).comp (J i)) x = Ln i j 0
    rw [hpull i j, hzero (embed i j) hembed, map_zero]

/-- Quotient translations have no larger operator norm than the original translations. -/
theorem norm_spectralWidthQuotientTranslation_le (a : ℝ) {b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 ≤ s) (g : C[F]) :
    ‖ρ[F; a, hb, hs] g‖ ≤ ‖T[F; hb, hs, g]‖ := by
  let : CompleteSpace Θ[F; a, hb, hs] :=
    (globalThetaSobolev_closed_complete_separable (F := F) a (neg_le_self hb) hs).2.1
  let e := Θ[F; a, hb, hs].quotientEquivOrthogonal
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let x : W[F; b, s] := e y
  have hy : Θ[F; a, hb, hs].mkQ x = y := e.symm_apply_apply y
  have hquot : ρ[F; a, hb, hs] g (Θ[F; a, hb, hs].mkQ x) =
      Θ[F; a, hb, hs].mkQ (T[F; hb, hs, g] x) :=
    (spectralSobolevIsotypeQuotient_isometry (F := F) a (neg_le_self hb) hs
      (1 : PontryaginDual (ideleClassNorm F).ker)).choose_spec.1 g x
  calc
    ‖ρ[F; a, hb, hs] g y‖ = ‖Θ[F; a, hb, hs].mkQ (T[F; hb, hs, g] x)‖ := by rw [← hy, hquot]
    _ ≤ ‖T[F; hb, hs, g] x‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ ‖T[F; hb, hs, g]‖ * ‖x‖ := (T[F; hb, hs, g]).le_opNorm x
    _ = ‖T[F; hb, hs, g]‖ * ‖y‖ := by rw [show ‖x‖ = ‖y‖ from e.norm_map y]

private theorem norm_spectralWidthRadialTranslation_orderThree_le (a : ℝ)
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ)) (τ : ℝ≥0ˣ →ₜ* C[F])
    (hτ : RightInverse τ (ideleClassNorm F)) (t : ℝ) (ht : 0 ≤ t) :
    ‖ρ[F; a, hb, hs] (widthRadialClass τ t)‖ ≤ Real.exp (2 * t) := by
  have hnorm := norm_hardySobolevTranslation_le μ[F] m[F] (-(1 / 2 : ℝ)) (1 / 2) 3
    (neg_le_self hb) hs (widthRadialClass τ t)
  change ‖T[F; hb, hs, widthRadialClass τ t]‖ ≤
    max (Real.exp (-(1 / 2 : ℝ) * Real.log (((m[F] (widthRadialClass τ t)).val : ℝ≥0) : ℝ)))
      (Real.exp ((1 / 2 : ℝ) * Real.log (((m[F] (widthRadialClass τ t)).val : ℝ≥0) : ℝ))) *
      (1 + |Real.log (((m[F] (widthRadialClass τ t)).val : ℝ≥0) : ℝ)|) ^ ((3 : ℝ) / 2) at hnorm
  have hneg : Real.exp (-(1 / 2 : ℝ) * t) ≤ Real.exp ((1 / 2 : ℝ) * t) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [log_module_widthRadialClass τ hτ, abs_of_nonneg ht, max_eq_right hneg] at hnorm
  have hpow : (1 + t) ^ ((3 : ℝ) / 2) ≤ Real.exp ((3 / 2 : ℝ) * t) := by
    calc
      _ ≤ (Real.exp t) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp t]) (by norm_num)
      _ = _ := by rw [← Real.exp_mul, mul_comm t]
  calc
    _ ≤ ‖T[F; hb, hs, widthRadialClass τ t]‖ :=
      norm_spectralWidthQuotientTranslation_le a hb hs _
    _ ≤ Real.exp ((1 / 2 : ℝ) * t) * (1 + t) ^ ((3 : ℝ) / 2) := hnorm
    _ ≤ Real.exp ((1 / 2 : ℝ) * t) * Real.exp ((3 / 2 : ℝ) * t) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

open Filter in
open scoped Topology in
/-- For a fixed narrower quotient, the translated nuclear trace is negligible
at the target exponential scale, even under a varying contractive aperture.
For a convolution seed the trace is that of the physically observed compact
translate, by translation covariance and cyclicity. -/
theorem tendsto_normalized_narrowTranslatedTrace_zero
    (a : ℝ) {β α s : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (A : nuclearEndomorphisms (Q[F; a, hβ, hs]))
    (M : ℝ → Q[F; a, hβ, hs] →L[ℂ] Q[F; a, hβ, hs])
    (hM : ∀ᶠ t in atTop, ‖M t‖ ≤ 1) :
    Tendsto (fun t : ℝ ↦ (Real.exp (-α * t) : ℂ) *
      traceRightMulNuclear A (M t * ρ[F; a, hβ, hs]
        (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t)))))
      atTop (𝓝 0) := by
  let δ : ℝ := α - β
  have hδ : 0 < δ := sub_pos.mpr hβα
  have hshift : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have hsqueeze : Tendsto (fun t : ℝ ↦ (Real.exp δ * traceNorm A) *
      ((1 + t) ^ (s / 2) * Real.exp (-δ * (1 + t)))) atTop (𝓝 0) := by
    have hdec := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / 2) δ hδ).comp hshift
    simpa only [Function.comp_apply, mul_zero] using hdec.const_mul (Real.exp δ * traceNorm A)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqueeze
  filter_upwards [eventually_ge_atTop (0 : ℝ), hM] with t ht hm
  let U := ρ[F; a, hβ, hs] (widthRadialClass τ t)
  have hnorm := norm_hardySobolevTranslation_le μ[F] m[F] (-β) β s
    (neg_le_self hβ) hs (widthRadialClass τ t)
  change ‖T[F; hβ, hs, widthRadialClass τ t]‖ ≤
    max (Real.exp (-β * Real.log (((m[F] (widthRadialClass τ t)).val : ℝ≥0) : ℝ)))
      (Real.exp (β * Real.log (((m[F] (widthRadialClass τ t)).val : ℝ≥0) : ℝ))) *
      (1 + |Real.log (((m[F] (widthRadialClass τ t)).val : ℝ≥0) : ℝ)|) ^ (s / 2) at hnorm
  have he : Real.exp (-β * t) ≤ Real.exp (β * t) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hβ ht])
  rw [log_module_widthRadialClass τ hτ, abs_of_nonneg ht, max_eq_right he] at hnorm
  have hU : ‖U‖ ≤ Real.exp (β * t) * (1 + t) ^ (s / 2) :=
    (norm_spectralWidthQuotientTranslation_le a hβ hs _).trans hnorm
  let : Norm (nuclearEndomorphisms (Q[F; a, hβ, hs])) := ⟨traceNorm⟩
  have hnA : 0 ≤ traceNorm A :=
    (traceNorm_normedSpaceCore (H := Q[F; a, hβ, hs])).toCore.norm_nonneg A
  have htrace : ‖traceRightMulNuclear A (M t * U)‖ ≤ ‖U‖ * traceNorm A := by
    rw [traceRightMulNuclear_apply]
    exact (norm_hilbertTrace_le _).trans ((traceNorm_mul_right_le (M t * U) A).trans
      (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg U) hm)) hnA))
  change ‖(Real.exp (-α * t) : ℂ) * traceRightMulNuclear A (M t * U)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-α * t) * (‖U‖ * traceNorm A) :=
      mul_le_mul_of_nonneg_left htrace (Real.exp_nonneg _)
    _ ≤ Real.exp (-α * t) * (Real.exp (β * t) * (1 + t) ^ (s / 2) * traceNorm A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU hnA)
        (Real.exp_nonneg _)
    _ = (Real.exp (-α * t) * Real.exp (β * t)) * ((1 + t) ^ (s / 2) * traceNorm A) := by
      ring
    _ = _ := by
      have hExp : Real.exp (-α * t) * Real.exp (β * t) = Real.exp δ * Real.exp (-δ * (1 + t)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [δ]
        ring
      rw [hExp]
      ring

/-- Radial translations of the wide spectral quotient restrict to the width transport kernel. -/
@[no_expose] def spectralWidthKernelTranslation (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (I : W[F; β, s] →L[ℂ] W[F; α, s]) (J : Q[F; a, hβ, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, s]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hβ, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (t : ℝ) : J.ker →L[ℂ] J.ker :=
  (ρ[F; a, hβ, hs] (widthRadialClass τ t)).restrict fun _ hx ↦
    spectralSobolevQuotient_widthTransport_ker_translation a hα hβ hs I J hI hJ _ hx

section Kernel

variable (a : ℝ) {α β s : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (I : W[F; β, s] →L[ℂ] W[F; α, s]) (J : Q[F; a, hβ, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, s]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hβ, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F])

theorem spectralWidthKernelTranslation_zero :
    spectralWidthKernelTranslation a hα hβ hs I J hI hJ τ 0 = ContinuousLinearMap.id ℂ J.ker := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change ρ[F; a, hβ, hs] (widthRadialClass τ 0) x = x.val
  have hzero : widthRadialClass τ 0 = 1 := by
    change τ (positiveRealLogEquiv.symm 1) = 1
    simp
  rw [hzero, map_one, one_apply_eq_self]

theorem spectralWidthKernelTranslation_add (u v : ℝ) :
    spectralWidthKernelTranslation a hα hβ hs I J hI hJ τ (u + v) =
      (spectralWidthKernelTranslation a hα hβ hs I J hI hJ τ u).comp
        (spectralWidthKernelTranslation a hα hβ hs I J hI hJ τ v) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change ρ[F; a, hβ, hs] (widthRadialClass τ (u + v)) x =
    ρ[F; a, hβ, hs] (widthRadialClass τ u) (ρ[F; a, hβ, hs] (widthRadialClass τ v) x)
  rw [widthRadialClass_add, map_mul, mul_apply_eq_comp]

theorem continuous_spectralWidthKernelTranslation (x : J.ker) :
    Continuous (fun t ↦ spectralWidthKernelTranslation a hα hβ hs I J hI hJ τ t x) := by
  have hρ : Continuous (fun p : C[F] × Q[F; a, hβ, hs] ↦ ρ[F; a, hβ, hs] p.1 p.2) :=
    (spectralSobolevIsotypeQuotient_isometry (F := F) a (neg_le_self hβ) hs
      (1 : PontryaginDual (ideleClassNorm F).ker)).choose_spec.2.1
  have hp : Continuous (fun t : ℝ ↦ (widthRadialClass τ t, (x : Q[F; a, hβ, hs]))) :=
    (continuous_widthRadialClass τ).prodMk continuous_const
  exact (hρ.comp hp).subtype_mk fun t ↦
    (spectralWidthKernelTranslation a hα hβ hs I J hI hJ τ t x).property

end Kernel

/-- At width one half and order three, radial translation on the narrowing kernel
has positive-time growth at most `exp (2 * t)` in the inherited norm. -/
theorem norm_spectralWidthKernelTranslation_apply_orderThree_le (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (t : ℝ) (ht : 0 ≤ t) (x : J.ker) :
    ‖(spectralWidthKernelTranslation a hα hb hs I J hI hJ τ t x : Q[F; a, hb, hs])‖ ≤
      Real.exp (2 * t) * ‖(x : Q[F; a, hb, hs])‖ := by
  change ‖ρ[F; a, hb, hs] (widthRadialClass τ t) x‖ ≤ Real.exp (2 * t) * ‖(x : Q[F; a, hb, hs])‖
  exact ((ρ[F; a, hb, hs] (widthRadialClass τ t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ t ht)
      (norm_nonneg _))

section KernelLaplace

variable (a : ℝ) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))

private theorem continuous_spectralWidthRadialTranslation (x : Q[F; a, hb, hs]) :
    Continuous (fun t ↦ ρ[F; a, hb, hs] (widthRadialClass τ t) x) :=
  ((spectralSobolevIsotypeQuotient_isometry (F := F) a (neg_le_self hb) hs
       (1 : PontryaginDual (ideleClassNorm F).ker)).choose_spec.2.1).comp
    ((continuous_widthRadialClass τ).prodMk continuous_const)

/-- The vector Laplace transform on the wide spectral quotient at order three. -/
private def spectralWidthRadialLaplace (c : ℂ) (hc : 2 < c.re) :
    Q[F; a, hb, hs] →L[ℂ] Q[F; a, hb, hs] :=
  strongLaplace (fun t ↦ ρ[F; a, hb, hs] (widthRadialClass τ t))
    (continuous_spectralWidthRadialTranslation a hb hs τ) 2
    (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ) c hc

end KernelLaplace

/-- The vector Laplace transform on the actual order-three narrowing kernel. -/
@[no_expose] def spectralWidthKernelLaplace (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F)) (c : ℂ) (hc : 2 < c.re) :
    J.ker →L[ℂ] J.ker :=
  (spectralWidthRadialLaplace a hb hs τ hτ c hc).restrict fun x hx ↦ by
    let U (t : ℝ) := ρ[F; a, hb, hs] (widthRadialClass τ t)
    have hF := integrableOn_orbitLaplaceIntegrand U
      (continuous_spectralWidthRadialTranslation a hb hs τ) 2
      (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ) hc x
    change J (spectralWidthRadialLaplace a hb hs τ hτ c hc x) = 0
    rw [spectralWidthRadialLaplace, strongLaplace_apply]
    change J (∫ t in Ioi (0 : ℝ), orbitLaplaceIntegrand U c x t) = 0
    rw [← J.integral_comp_comm hF]
    have hzero (t : ℝ) : J (orbitLaplaceIntegrand U c x t) = 0 := by
      have hmem := spectralSobolevQuotient_widthTransport_ker_translation a hα hb hs I J hI hJ
        (widthRadialClass τ t) hx
      change J (U t x) = 0 at hmem
      rw [orbitLaplaceIntegrand, map_smul, hmem, smul_zero]
    simp_rw [hzero, integral_zero]

open scoped InnerProductSpace in
/-- The Laplace operator on the narrowing kernel satisfies the resolvent inequality
in the inherited inner product. -/
theorem spectralWidthKernelLaplace_re_inner_ge (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (c : ℂ) (hc : 2 < c.re) (x : J.ker) :
    let y : Q[F; a, hb, hs] := spectralWidthKernelLaplace a hα hb hs I J hI hJ τ hτ c hc x
    (c.re - 2) * ‖y‖ ^ 2 ≤ (⟪(x : Q[F; a, hb, hs]), y⟫_ℂ).re := by
  let U (t : ℝ) := ρ[F; a, hb, hs] (widthRadialClass τ t)
  have h₀ : U 0 = ContinuousLinearMap.id ℂ Q[F; a, hb, hs] := by
    have hzero : widthRadialClass τ 0 = 1 := by
      change τ (positiveRealLogEquiv.symm 1) = 1
      simp
    change ρ[F; a, hb, hs] (widthRadialClass τ 0) = _
    rw [hzero, map_one]
    rfl
  have hadd (u v : ℝ) : U (u + v) = (U u).comp (U v) := by
    change ρ[F; a, hb, hs] (widthRadialClass τ (u + v)) = _
    rw [widthRadialClass_add, map_mul]
    rfl
  exact strongLaplace_re_inner_ge U h₀ (continuous_spectralWidthRadialTranslation a hb hs τ)
    2 (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ)
    (fun u _ v _ ↦ hadd u v) c hc x

/-- The Laplace operator on the narrowing kernel inherits the wide operator norm bound. -/
theorem norm_spectralWidthKernelLaplace_apply_le (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (c : ℂ) (hc : 2 < c.re) (x : J.ker) :
    ‖(spectralWidthKernelLaplace a hα hb hs I J hI hJ τ hτ c hc x : Q[F; a, hb, hs])‖ ≤
      (c.re - 2)⁻¹ * ‖(x : Q[F; a, hb, hs])‖ := by
  let R := spectralWidthRadialLaplace a hb hs τ hτ c hc
  change ‖R (x : Q[F; a, hb, hs])‖ ≤ _
  refine (R.le_opNorm (x : Q[F; a, hb, hs])).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact norm_strongLaplace_le _ (continuous_spectralWidthRadialTranslation a hb hs τ) 2
    (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ) c hc


section FixedTypeLaplace

variable (a : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (ω : PontryaginDual (ideleClassNorm F).ker)

include hI hJ in
/-- The vector Laplace operator restricted to the fixed type narrowing kernel. -/
@[no_expose] def spectralWidthFixedTypeKernelLaplace (c : ℂ) (hc : 2 < c.re) :
    spectralWidthFixedTypeKernel a hα hb hs J ω →L[ℂ]
      spectralWidthFixedTypeKernel a hα hb hs J ω :=
  (spectralWidthRadialLaplace a hb hs τ hτ c hc).restrict fun x hx ↦ by
    refine ⟨(spectralWidthKernelLaplace a hα hb hs I J hI hJ τ hτ c hc ⟨x, hx.1⟩).property, ?_⟩
    let U (t : ℝ) := ρ[F; a, hb, hs] (widthRadialClass τ t)
    let ρ₀ := (ρ[F; a, hb, hs]).comp (ideleClassNorm F).ker.subtype
    have hm (g : (ideleClassNorm F).ker) (t : ℝ) (_ : 0 ≤ t) :
        (U t).comp (ρ₀ g) = (ρ₀ g).comp (U t) := by
      change (ρ[F; a, hb, hs] (widthRadialClass τ t)) * (ρ[F; a, hb, hs] (g : C[F])) =
        (ρ[F; a, hb, hs] (g : C[F])) * (ρ[F; a, hb, hs] (widthRadialClass τ t))
      rw [← map_mul, ← map_mul, mul_comm]
    exact strongLaplace_mem_actionIsotype U (continuous_spectralWidthRadialTranslation a hb hs τ)
      2 (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ) c hc ρ₀ hm ω hx.2

/-- The fixed type Laplace operator retains the wide norm bound. -/
theorem norm_spectralWidthFixedTypeKernelLaplace_le (c : ℂ) (hc : 2 < c.re) :
    ‖spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc‖ ≤ (c.re - 2)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hc.le)) (fun x ↦ ?_)
  exact norm_spectralWidthKernelLaplace_apply_le a hα hb hs I J hI hJ τ hτ c hc
    ⟨x.val, x.property.1⟩

open scoped InnerProductSpace in
/-- The accretivity inequality on the fixed type narrowing kernel. -/
theorem spectralWidthFixedTypeKernelLaplace_re_inner_ge (c : ℂ) (hc : 2 < c.re)
    (x : spectralWidthFixedTypeKernel a hα hb hs J ω) :
    let y := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc x
    (c.re - 2) * ‖y‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re :=
  spectralWidthKernelLaplace_re_inner_ge a hα hb hs I J hI hJ τ hτ c hc
    ⟨x.val, x.property.1⟩

/-- The resolvent identity on the actual fixed-type narrowing kernel. -/
theorem spectralWidthFixedTypeKernelLaplace_resolvent_identity
    (c d : ℂ) (hc : 2 < c.re) (hd : 2 < d.re) :
    let R := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc
    let S := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω d hd
    (d - c) • (R.comp S) = R - S := by
  intro R S
  let U (t : ℝ) := ρ[F; a, hb, hs] (widthRadialClass τ t)
  have h₀ : U 0 = ContinuousLinearMap.id ℂ Q[F; a, hb, hs] := by
    have hzero : widthRadialClass τ 0 = 1 := by
      change τ (positiveRealLogEquiv.symm 1) = 1
      simp
    change ρ[F; a, hb, hs] (widthRadialClass τ 0) = _
    rw [hzero, map_one]
    rfl
  have hadd (u v : ℝ) : U (u + v) = (U u).comp (U v) := by
    change ρ[F; a, hb, hs] (widthRadialClass τ (u + v)) = _
    rw [widthRadialClass_add, map_mul]
    rfl
  have h := strongLaplace_resolvent_identity U h₀
    (continuous_spectralWidthRadialTranslation a hb hs τ) 2
    (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ)
    (fun u _ v _ ↦ hadd u v) c d hc hd
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun h x.val

open scoped FourierTransform _root_.SchwartzMap in
/-- On the initial line, the regularized fixed-type resolvent integral recovers
the tilted-profile radial orbit when the profile vanishes at zero. -/
theorem integral_fourierInv_smul_spectralWidthFixedTypeKernelLaplace_sub_eq
    (σ : ℝ) (hσ : 2 < σ) (c : ℂ) (hc : 2 < c.re) (g : 𝓢(ℝ, ℂ)) (hg₀ : g 0 = 0)
    (x : spectralWidthFixedTypeKernel a hα hb hs J ω) :
    (∫ y, (𝓕⁻ g) y •
      ((spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω
        (fourierLaplaceLine σ y) hσ x : Q[F; a, hb, hs]) -
       (spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc x : Q[F; a, hb, hs]))) =
      ∫ t in Ioi (0 : ℝ), g t • orbitLaplaceIntegrand
        (fun t ↦ ρ[F; a, hb, hs] (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t)))) (σ : ℂ)
        (x : Q[F; a, hb, hs]) t := by
  let q := 𝓕⁻ g
  let R (y : ℝ) : Q[F; a, hb, hs] :=
    spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (fourierLaplaceLine σ y) hσ x
  let v : Q[F; a, hb, hs] := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc x
  have h₁ := integrable_and_integral_fourierInv_smul_strongLaplace_eq
    (fun t ↦ ρ[F; a, hb, hs] (widthRadialClass τ t))
    (continuous_spectralWidthRadialTranslation a hb hs τ) 2
    (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ)
    σ hσ g (x : Q[F; a, hb, hs])
  have hi : Integrable (fun y ↦ q y • R y) := h₁.1
  have hv : Integrable (fun y ↦ q y • v) := q.integrable.smul_const v
  change (∫ y, q y • (R y - v)) = _
  simp_rw [smul_sub]
  rw [integral_sub hi hv]
  change (∫ y, q y • R y) - (∫ y, (𝓕⁻ g) y • v) = _
  have hzero : (∫ y, (𝓕⁻ g) y • v) = 0 :=
    (integral_fourierInv_smul_const_eq g v).trans (by rw [hg₀, zero_smul])
  calc
    _ = (∫ y, q y • R y) - 0 :=
      congrArg (fun w : Q[F; a, hb, hs] ↦ (∫ y, q y • R y) - w) hzero
    _ = _ := by
      rw [sub_zero]
      exact h₁.2


set_option maxHeartbeats 2500000 in
open scoped Ring FourierTransform _root_.SchwartzMap in
/-- Fourier inversion on the initial line gives a nuclear time-profile
operator on the fixed-type kernel. Its Hilbert trace is the integral of the
scalar regularized resolvent associated to the same real base. -/
theorem hilbertTrace_spectralWidthFixedTypeKernel_of_weighted_radial_orbit
    (σ : ℝ) (hσ : 2 < σ) (c : ℂ) (hc : 2 < c.re) (g : 𝓢(ℝ, ℂ)) (hg₀ : g 0 = 0) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let R := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc
    ∀ hR : IsNuclearOperator (R.comp R),
      let T : nuclearEndomorphisms K := ⟨R.comp R, hR⟩
      let reg (z : ℂ) := traceRightMulNuclear T ((c - z) • (1 + (z - c) • R)⁻¹ʳ)
      ∃ A : nuclearEndomorphisms K,
        (∀ x : K, (A.val x : Q[F; a, hb, hs]) =
          ∫ t in Ioi (0 : ℝ), g t • orbitLaplaceIntegrand
            (fun t ↦ ρ[F; a, hb, hs] (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t))))
            (σ : ℂ) (x : Q[F; a, hb, hs]) t) ∧
        Integrable (fun y ↦ (𝓕⁻ g) y * reg (fourierLaplaceLine σ y)) ∧
        hilbertTrace A = ∫ y, (𝓕⁻ g) y * reg (fourierLaplaceLine σ y) := by
  intro K R hR T reg
  let q := 𝓕⁻ g
  let z := fourierLaplaceLine σ
  let Z (y : ℝ) : K →L[ℂ] K :=
    spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (z y) hσ
  let V (y : ℝ) : K →L[ℂ] K := (1 + (z y - c) • R)⁻¹ʳ
  let B (y : ℝ) : K →L[ℂ] K := q y • ((c - z y) • V y)
  have hchange (y : ℝ) := inverse_resolvent_shift_eq_and_norm_le_of_inverse_at
    (A := K →L[ℂ] K) ContinuousLinearMap.norm_id_le R (Z y) 1 c (z y) (z y)
    (spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω c
      (z y) hc hσ)
    (spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω (z y)
      c hσ hc) (by simp) (by simp)
  have hV (y : ℝ) : V y = 1 + (c - z y) • Z y := by
    simpa only [one_mul] using (hchange y).2.1
  have hZ (y : ℝ) : R * V y = Z y := by
    simpa only [mul_one] using (hchange y).2.2.2
  have hfactor (y : ℝ) : T.val * B y = q y • (Z y - R) := by
    have heq := mul_resolvent_shift_inverse_sub_eq R c (z y) (hchange y).1
    change R * V y - R = (R * R) * ((c - z y) • V y) at heq
    change (R * R) * (q y • ((c - z y) • V y)) = _
    rw [mul_smul_comm, ← heq, hZ y]
  have hz : Continuous z := by
    have heq : z = fun y : ℝ ↦ (σ : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
      funext y
      apply Complex.ext <;> simp [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    rw [heq]
    fun_prop
  have hVc : Continuous V := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hbase : ContinuousAt (fun y : ℝ ↦ (1 : K →L[ℂ] K) + (z y - c) • R) y := by
      fun_prop
    obtain ⟨U, hU⟩ := (hchange y).1
    have hi : ContinuousAt (Ring.inverse : (K →L[ℂ] K) → (K →L[ℂ] K))
        (1 + (z y - c) • R) := by
      rw [← hU]
      exact (analyticAt_inverse (𝕜 := ℂ) U).continuousAt
    exact hi.comp (f := fun y : ℝ ↦ (1 : K →L[ℂ] K) + (z y - c) • R) hbase
  have hBc : Continuous B := q.continuous.smul ((continuous_const.sub hz).smul hVc)
  let D := (σ - 2)⁻¹
  let C := 1 + |c.re - σ| + |c.im| + 2 * Real.pi
  have hD : 0 ≤ D := inv_nonneg.mpr (sub_nonneg.mpr hσ.le)
  have hC : 0 < C := by dsimp [C]; positivity
  have hcz (y : ℝ) : ‖c - z y‖ ≤ C * (1 + ‖y‖) := by
    calc
      ‖c - z y‖ ≤ |c.re - σ| + |c.im - 2 * Real.pi * y| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ |c.re - σ| + (|c.im| + 2 * Real.pi * ‖y‖) := by
        gcongr
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg
          (mul_nonneg zero_le_two Real.pi_pos.le)] using norm_sub_le c.im (2 * Real.pi * y)
      _ ≤ C * (1 + ‖y‖) := by
        rw [mul_add, mul_one, ← add_assoc]
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
        · dsimp only [C]
          linarith [Real.pi_pos]
        · dsimp only [C]
          linarith [abs_nonneg (c.re - σ), abs_nonneg c.im]
  have hZn (y : ℝ) : ‖Z y‖ ≤ D :=
    norm_spectralWidthFixedTypeKernelLaplace_le a hα hb hs I J hI hJ τ hτ ω (z y) hσ
  have hVn (y : ℝ) : ‖V y‖ ≤ (1 + C * D) * (1 + ‖y‖) := by
    calc
      ‖V y‖ ≤ 1 + ‖c - z y‖ * ‖Z y‖ := by
        rw [hV y]
        exact (norm_add_le _ _).trans
          (by rw [norm_smul]; exact add_le_add ContinuousLinearMap.norm_id_le le_rfl)
      _ ≤ 1 + (C * (1 + ‖y‖)) * D :=
        add_le_add le_rfl (mul_le_mul (hcz y) (hZn y) (norm_nonneg _)
          (mul_nonneg hC.le (by positivity)))
      _ ≤ (1 + C * D) * (1 + ‖y‖) := by
        calc
          _ ≤ (1 + ‖y‖) + (C * (1 + ‖y‖)) * D := by
            exact add_le_add (le_add_of_nonneg_right (norm_nonneg y)) le_rfl
          _ = _ := by ring
  let E := C * (1 + C * D)
  have hiB : Integrable B := by
    have hmajor : Integrable (fun y : ℝ ↦ (2 * E) * (‖q y‖ + ‖y‖ ^ 2 * ‖q y‖)) :=
      (q.integrable.norm.add (q.integrable_pow_mul volume 2)).const_mul (2 * E)
    let : SecondCountableTopologyEither ℝ (K →L[ℂ] K) :=
      secondCountableTopologyEither_of_left _ _
    refine hmajor.mono' hBc.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    calc
      ‖B y‖ = ‖q y‖ * (‖c - z y‖ * ‖V y‖) := by simp only [B, norm_smul]
      _ ≤ ‖q y‖ * ((C * (1 + ‖y‖)) * ((1 + C * D) * (1 + ‖y‖))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hcz y) (hVn y) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = ‖q y‖ * E * (1 + ‖y‖) ^ 2 := by dsimp [E]; ring
      _ ≤ ‖q y‖ * E * (2 * (1 + ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖y‖ - 1)])
          (mul_nonneg (norm_nonneg _) (mul_nonneg hC.le (by positivity)))
      _ = _ := by ring
  let A : nuclearEndomorphisms K :=
    ⟨T.val * (∫ y, B y), mul_mem_nuclearEndomorphisms_right _ T⟩
  have htrace (y : ℝ) : traceRightMulNuclear T (B y) = q y * reg (z y) := by
    change traceRightMulNuclear T (q y • ((c - z y) • V y)) = _
    simp only [map_smul, smul_eq_mul, reg, V]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x
    let L : (K →L[ℂ] K) →L[ℂ] Q[F; a, hb, hs] :=
      K.subtypeL.comp ((ContinuousLinearMap.apply ℂ K x).comp
        (ContinuousLinearMap.mul ℂ (K →L[ℂ] K) T.val))
    change L (∫ y, B y) = _
    rw [← L.integral_comp_comm hiB]
    calc
      (∫ y, L (B y)) =
          ∫ y, q y • (((Z y) x : Q[F; a, hb, hs]) - (R x : Q[F; a, hb, hs])) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        change (((T.val * B y) x : K) : Q[F; a, hb, hs]) = _
        rw [hfactor y]
        rfl
      _ = _ := integral_fourierInv_smul_spectralWidthFixedTypeKernelLaplace_sub_eq
        a hα hb hs I J hI hJ τ hτ ω σ hσ c hc g hg₀ x
  · exact ((traceRightMulNuclear T).integrable_comp hiB).congr
      (Filter.Eventually.of_forall htrace)
  · calc
      hilbertTrace A = ∫ y, traceRightMulNuclear T (B y) := by
        change hilbertTrace ⟨T.val * (∫ y, B y), _⟩ = _
        rw [← traceRightMulNuclear_apply]
        exact ((traceRightMulNuclear T).integral_comp_comm hiB).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall htrace)

end FixedTypeLaplace

section LaplaceJetBlock

local notation "zshift[" b ", " t "]" => ((b : ℝ) : ℂ) + (t : ℂ) * Complex.I
local notation "zeroOrder[" χ "; " b ", " t "]" =>
  meromorphicOrderAt (continuedCompletedHeckeL χ) (zshift[b, t])
local notation "sites[" χ "; " a "]" => {z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ //
  z.2.1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ 0 < zeroOrder[χ z.1; a + z.2.1, z.2.2]}
local notation "len[" χ "; " a ", " z "]" =>
  spectralStripMultiplicity (1 / 2) 3 (z).val.2.1
    (zeroOrder[χ (z).val.1; a + (z).val.2.1, (z).val.2.2]).untop₀.toNat
local notation "jetAt[" z "; " k "]" => ⟨((z).val.1, (z).val.2.1, (z).val.2.2, (k).val), (k).isLt⟩

/-- Exact Laplace action on the order-three narrowing kernel in one zero block.
At the top index the binomial coefficient and factorial are one, giving diagonal
`(c - z)⁻¹`. The chosen unitary lift is trivial along the same norm section. -/
theorem spectralWidthKernelLaplace_jet (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (Λ : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hΛ : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Λ j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (z : sites[χ; a]) (hχ : ∀ u, χ z.val.1 (τ u) = 1) (m : Fin (len[χ; a, z]))
    (c : ℂ) (hc : 2 < c.re) (x : J.ker) :
    let w := zshift[z.val.2.1, z.val.2.2]
    Λ jetAt[z; m] (spectralWidthKernelLaplace a hα hb hs I J hI hJ τ hτ c hc x) =
      ∑ i : Fin (m.val + 1),
        ((m.val.choose i.val : ℂ) * ((m.val - i.val).factorial : ℂ) /
          (c - w) ^ (m.val - i.val + 1)) *
        Λ jetAt[z; (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ : Fin (len[χ; a, z]))] x := by
  let w := zshift[z.val.2.1, z.val.2.2]
  let U (t : ℝ) := ρ[F; a, hb, hs] (widthRadialClass τ t)
  let L (i : Fin (m.val + 1)) : Q[F; a, hb, hs] →L[ℂ] ℂ :=
    Λ jetAt[z; (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ : Fin (len[χ; a, z]))]
  have hz : w.re < c.re := by
    have hbound : z.val.2.1 ≤ (1 / 2 : ℝ) := z.property.1.2
    have hw : w.re = z.val.2.1 := by simp [w, Complex.add_re, Complex.mul_re]
    rw [hw]
    linarith
  have hjet (t : ℝ) (_ht : 0 < t) (y : Q[F; a, hb, hs]) :
      L (Fin.last m.val) (U t y) = ∑ i : Fin (m.val + 1),
        (Complex.exp (w * (t : ℂ)) * (t : ℂ) ^ (m.val - i.val) * (m.val.choose i.val : ℂ)) * L i y := by
    have h := spectralStripJet_eval_quotientTranslation a hb (by norm_num : (1 : ℝ) < 3) χ Λ hΛ
      (ρ[F; a, hb, hs]) (spectralWidthTranslation_mkQ (F := F) a hb hs) z m (widthRadialClass τ t) y
    have hlog : logIdeleClassNorm F (widthRadialClass τ t) = t :=
      log_module_widthRadialClass τ hτ t
    rw [ideleClassNormTwist_widthRadialClass_of_trivial τ hτ (χ z.val.1) hχ, hlog] at h
    exact h
  exact apply_strongLaplace_binomial_block U (continuous_spectralWidthRadialTranslation a hb hs τ)
    2 (norm_spectralWidthRadialTranslation_orderThree_le a hb hs τ hτ) c w hc hz m.val L hjet x

/-- On the norm-one subgroup a Mellin row evaluates a translated vector by
multiplication with the character indexing that row. -/
theorem spectralWidthQuotientTranslation_jet_normOne (a : ℝ)
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ)
    (Λ : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hΛ : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Λ j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a (1 / 2) 3)
    (g : (ideleClassNorm F).ker) (u : Q[F; a, hb, hs]) :
    Λ j (ρ[F; a, hb, hs] (g : C[F]) u) = (j.val.1 g : ℂ) * Λ j u := by
  let z : sites[χ; a] :=
    ⟨(j.val.1, j.val.2.1, j.val.2.2.1), j.mem_strip_order_pos hb⟩
  let m : Fin (len[χ; a, z]) := ⟨j.val.2.2.2, j.property⟩
  have hn : ideleClassNorm F (g : C[F]) = 1 := g.property
  have hlog : logIdeleClassNorm F (g : C[F]) = 0 := by
    change Real.log ((ideleClassNorm F (g : C[F])).val : ℝ) = 0
    rw [hn]
    simp
  have htwist : ideleClassNormTwist (χ z.val.1) zshift[z.val.2.1, z.val.2.2] (g : C[F]) =
      (j.val.1 g : ℂ) := by
    have hres : χ z.val.1 (g : C[F]) = j.val.1 g :=
      DFunLike.congr_fun (hχ j.val.1) g
    change (χ z.val.1 (g : C[F]) : ℂ) *
      ((((ideleClassNorm F (g : C[F])).val : ℝ) : ℂ) ^ zshift[z.val.2.1, z.val.2.2]) = _
    rw [hres, hn]
    simp
  have h := spectralStripJet_eval_quotientTranslation a hb (by norm_num : (1 : ℝ) < 3)
    χ Λ hΛ (ρ[F; a, hb, hs]) (spectralWidthTranslation_mkQ (F := F) a hb hs) z m g u
  rw [htwist, hlog, Complex.ofReal_zero, Finset.sum_eq_single (Fin.last m.val)] at h
  · simpa only [Fin.val_last, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      using h
  · intro i _ hi
    have him : i.val < m.val :=
      lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun heq ↦ hi (Fin.ext heq))
    simp only [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt him)), mul_zero, zero_mul]
  · simp

/-- The norm-one isotype of a quotient vector determines which Mellin rows can
evaluate it nontrivially. -/
theorem spectralWidthQuotientJet_eval_eq_zero_of_ne_isotype (a : ℝ)
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ)
    (Λ : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hΛ : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Λ j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (j : SpectralStripJetIndex χ a (1 / 2) 3) (hne : j.val.1 ≠ ω)
    (u : Q[F; a, hb, hs])
    (hu : u ∈ actionIsotype ((ρ[F; a, hb, hs]).comp (ideleClassNorm F).ker.subtype) ω) :
    Λ j u = 0 := by
  by_contra hΛu
  apply hne
  apply DFunLike.ext
  intro g
  apply Subtype.ext
  have hvec := (mem_actionIsotype _ _ _).mp hu g
  change ρ[F; a, hb, hs] (g : C[F]) u = (ω g : ℂ) • u at hvec
  have heval := spectralWidthQuotientTranslation_jet_normOne a hb hs χ hχ Λ hΛ j g u
  rw [hvec, map_smul, smul_eq_mul] at heval
  exact mul_right_cancel₀ hΛu heval.symm

/-- The omitted wide rows of one Hecke type span a dense subspace of the dual of
that type's narrowing kernel. Narrow admitted rows and rows of other types vanish
on this kernel. -/
theorem dense_span_omittedMellinRows_fixed_type (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ)) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hbasis : Dense (Submodule.span ℂ (Set.range Lw) : Set (StrongDual ℂ Q[F; a, hb, hs]))) :
    let K := J.ker ⊓ actionIsotype ((ρ[F; a, hb, hs]).comp (ideleClassNorm F).ker.subtype) ω
    let p := fun j : SpectralStripJetIndex χ a (1 / 2) 3 ↦
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)
    Dense (Submodule.span ℂ (Set.range fun i : {i // p i} ↦ (Lw i.val).comp K.subtypeL) :
      Set (StrongDual ℂ K)) := by
  intro K p
  apply dense_span_restrictedDual_of_zero_outside K Lw p hbasis
  intro j hj
  apply ContinuousLinearMap.ext
  intro x
  change Lw j (x : Q[F; a, hb, hs]) = 0
  by_cases htype : j.val.1 = ω
  · have hadmit : j ∈ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ) := by
      by_contra h
      exact hj ⟨htype, h⟩
    obtain ⟨k, rfl⟩ := hadmit
    rw [← spectralStripJet_eval_widthTransport a hα hαβ (by norm_num : (1 : ℝ) < 3)
      I J hI hJ χ Ln Lw hn hw k, ContinuousLinearMap.comp_apply]
    have hx : J (x : Q[F; a, hb, hs]) = 0 := x.property.1
    rw [hx, map_zero]
  · exact spectralWidthQuotientJet_eval_eq_zero_of_ne_isotype a hb hs χ hχ Lw hw ω
      j htype (x : Q[F; a, hb, hs]) x.property.2

set_option maxHeartbeats 500000 in
/-- The omitted wide interpolants of one Hecke type lie in its narrowing kernel
and remain biorthogonal to the restricted rows. -/
theorem exists_omittedMellinRows_fixed_type_biorthogonal (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ)) (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let p := fun j : SpectralStripJetIndex χ a (1 / 2) 3 ↦
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)
    let R := fun i : {i // p i} ↦ (Lw i.val).comp K.subtypeL
    ∃ v : {i // p i} → K,
      (∀ i, (v i : Q[F; a, hb, hs]) = xw i.val) ∧
      (∀ i, R i (v i) = 1) ∧
      (∀ i j, i ≠ j → R j (v i) = 0) ∧ LinearIndependent ℂ R := by
  intro K p R
  obtain ⟨_, L, hB, hD⟩ := (spectralStripMarkushevichBasis (a := a) χ hχ hα hs).2
  have hL : L = Ln := by
    funext j
    apply (spectralSobolevDualEmbedding_isometry_range (F := F) a (neg_le_self hα) hs).1.injective
    exact (hD j).trans (hn j).symm
  have hLn : Dense (Submodule.span ℂ (Set.range Ln) : Set (StrongDual ℂ Q[F; a, hα, hs])) := by
    rw [← hL]
    exact hB.2.2.2
  have hmem (i : {i // p i}) : xw i.val ∈ K := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · change J (xw i.val) = 0
      apply eq_of_dense_dual_rows Ln hLn
      intro j
      have hne : i.val ≠ spectralStripJetIndex_widthEmbedding χ hα hαβ j :=
        fun h ↦ i.property.2 ⟨j, h.symm⟩
      calc
        Ln j (J (xw i.val)) =
            Lw (spectralStripJetIndex_widthEmbedding χ hα hαβ j) (xw i.val) := by
          rw [← spectralStripJet_eval_widthTransport a hα hαβ (by norm_num : (1 : ℝ) < 3)
            I J hI hJ χ Ln Lw hn hw j, ContinuousLinearMap.comp_apply]
        _ = 0 := hBw.2.1 _ _ hne
        _ = Ln j 0 := (map_zero (Ln j)).symm
    · apply (mem_actionIsotype _ _ _).mpr
      intro g
      change ρ[F; a, hb, hs] (g : C[F]) (xw i.val) = (ω g : ℂ) • xw i.val
      apply eq_of_dense_dual_rows Lw hBw.2.2.2
      intro j
      rw [spectralWidthQuotientTranslation_jet_normOne a hb hs χ hχ Lw hw, map_smul, smul_eq_mul]
      by_cases h : i.val = j
      · rw [← h, i.property.1]
      · simp only [hBw.2.1 _ _ h, mul_zero]
  let v (i : {i // p i}) : K := ⟨xw i.val, hmem i⟩
  have hdiag (i : {i // p i}) : R i (v i) = 1 := hBw.1 i.val
  have hoff (i j : {i // p i}) (h : i ≠ j) : R j (v i) = 0 :=
    hBw.2.1 i.val j.val (fun hij ↦ h (Subtype.ext hij))
  refine ⟨v, fun _ ↦ rfl, hdiag, hoff, ?_⟩
  exact LinearIndependent.of_pairwise_dual_eq_zero_one R
    (fun i ↦ (NormedSpace.inclusionInDoubleDual ℂ _ (v i)).toLinearMap) hoff hdiag

/-- A countable reflexive and transitive relation with finite lower sets has an
increasing finite exhaustion closed under the relation. -/
private theorem exists_finset_exhaustion_of_finite_lower {ι : Type*} [Countable ι]
    (r : ι → ι → Prop) (hrefl : ∀ i, r i i)
    (htrans : ∀ {i j k}, r i j → r j k → r i k)
    (hfin : ∀ j, {i | r i j}.Finite) :
    ∃ S : ℕ → Finset ι, Monotone S ∧ (∀ i, ∃ n, i ∈ S n) ∧
      ∀ n j, j ∈ S n → ∀ i, r i j → i ∈ S n := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let P (n : ℕ) := (Finset.range (n + 1)).preimage e he.injOn
  let S (n : ℕ) := (P n).biUnion fun j ↦ (hfin j).toFinset
  have hP : Monotone P := by
    intro n m hnm i hi
    have hi' : e i < n + 1 := Finset.mem_range.mp (Finset.mem_preimage.mp hi)
    exact Finset.mem_preimage.mpr (Finset.mem_range.mpr (hi'.trans_le (Nat.succ_le_succ hnm)))
  refine ⟨S, ?_, ?_, ?_⟩
  · intro n m hnm i hi
    rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
    exact Finset.mem_biUnion.mpr ⟨j, hP hnm hj, hij⟩
  · intro i
    exact ⟨e i, Finset.mem_biUnion.mpr ⟨i,
      Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _)),
      (Set.Finite.mem_toFinset _).mpr (hrefl i)⟩⟩
  · intro n j hj i hij
    rcases Finset.mem_biUnion.mp hj with ⟨k, hk, hjk⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk,
      (Set.Finite.mem_toFinset _).mpr (htrans hij ((Set.Finite.mem_toFinset _).mp hjk))⟩

/-- The omitted rows of a single type admit a monotone finite exhaustion that
contains every lower omitted row at the same site. -/
theorem exists_omittedMellinRows_fixed_type_exhaustion (a : ℝ) {α : ℝ}
    (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker) :
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    ∃ S : ℕ → Finset O, Monotone S ∧ (∀ j, ∃ n, j ∈ S n) ∧
      ∀ n j, j ∈ S n → ∀ i : O, i.val.val.2.1 = j.val.val.2.1 →
        i.val.val.2.2.1 = j.val.val.2.2.1 → i.val.val.2.2.2 ≤ j.val.val.2.2.2 → i ∈ S n := by
  intro O
  let : Countable (SpectralStripJetIndex χ a (1 / 2) 3) := spectralStripJet_countable χ a (1 / 2) 3
  let : Countable O := inferInstanceAs (Countable {j : SpectralStripJetIndex χ a (1 / 2) 3 //
    j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)})
  let r (i j : O) := i.val.val.2.1 = j.val.val.2.1 ∧ i.val.val.2.2.1 = j.val.val.2.2.1 ∧
    i.val.val.2.2.2 ≤ j.val.val.2.2.2
  have hfin (j : O) : {i | r i j}.Finite := by
    let f (i : {i | r i j}) : Fin (j.val.val.2.2.2 + 1) :=
      ⟨i.val.val.val.2.2.2, Nat.lt_succ_of_le i.property.2.2⟩
    have hf : Function.Injective f := by
      intro i k h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact i.val.property.1.trans k.val.property.1.symm
      · exact i.property.1.trans k.property.1.symm
      · exact i.property.2.1.trans k.property.2.1.symm
      · exact congrArg Fin.val h
    let : Finite {i | r i j} := Finite.of_injective f hf
    exact Set.toFinite _
  obtain ⟨S, hmono, hcover, hclosed⟩ := exists_finset_exhaustion_of_finite_lower r
    (fun _ ↦ ⟨rfl, rfl, le_rfl⟩)
    (fun hij hjk ↦ ⟨hij.1.trans hjk.1, hij.2.1.trans hjk.2.1, hij.2.2.trans hjk.2.2⟩) hfin
  refine ⟨S, hmono, hcover, fun n j hj i hb ht hm ↦ ?_⟩
  exact hclosed n j hj i ⟨hb, ht, hm⟩

/-- After subtracting the diagonal coefficient, the Laplace action on an
omitted row lies in the span of the lower omitted rows at the same zero. -/
theorem spectralWidthFixedTypeKernelLaplace_omittedRow_sub_diagonal_mem_span
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker) (hχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (c : ℂ) (hc : 2 < c.re) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let R := fun i : O ↦ (Lw i.val).comp K.subtypeL
    let A := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc
    ∀ j : O,
      let w := zshift[j.val.val.2.1, j.val.val.2.2.1]
      (R j).comp A - (c - w)⁻¹ • R j ∈
        Submodule.span ℂ (R '' {i | i.val.val.2.1 = j.val.val.2.1 ∧
          i.val.val.2.2.1 = j.val.val.2.2.1 ∧ i.val.val.2.2.2 < j.val.val.2.2.2}) := by
  intro K O R A j w
  let z : sites[χ; a] :=
    ⟨(j.val.val.1, j.val.val.2.1, j.val.val.2.2.1), j.val.mem_strip_order_pos hb⟩
  let m : Fin (len[χ; a, z]) := ⟨j.val.val.2.2.2, j.val.property⟩
  let k (i : Fin (m.val + 1)) : SpectralStripJetIndex χ a (1 / 2) 3 :=
    jetAt[z; (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ : Fin (len[χ; a, z]))]
  let L (i : Fin (m.val + 1)) : StrongDual ℂ K := (Lw (k i)).comp K.subtypeL
  let coeff (i : Fin (m.val + 1)) : ℂ :=
    (m.val.choose i.val : ℂ) * ((m.val - i.val).factorial : ℂ) /
      (c - w) ^ (m.val - i.val + 1)
  have hnorm (t : ℝ≥0ˣ) : χ z.val.1 (τ t) = 1 := by
    change χ j.val.val.1 (τ t) = 1
    rw [j.property.1]
    exact hχ t
  have hsum : (R j).comp A = ∑ i : Fin (m.val + 1), coeff i • L i := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact spectralWidthKernelLaplace_jet a hα hb hs I J hI hJ τ hτ χ Lw hw
      z hnorm m c hc ⟨x.val, x.property.1⟩
  have hcoeff : coeff (Fin.last m.val) = (c - w)⁻¹ := by
    simp [coeff, one_div]
  have hlast : L (Fin.last m.val) = R j := rfl
  rw [hsum, Fin.sum_univ_castSucc, hcoeff, hlast, add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  let k' := k (Fin.castSucc i)
  by_cases hadmit : k' ∈ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)
  · obtain ⟨l, hl⟩ := hadmit
    have hzero : L (Fin.castSucc i) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change Lw k' (x : Q[F; a, hb, hs]) = 0
      rw [← hl, ← spectralStripJet_eval_widthTransport a hα hαβ
        (by norm_num : (1 : ℝ) < 3) I J hI hJ χ Ln Lw hn hw l,
        ContinuousLinearMap.comp_apply]
      have hx : J (x : Q[F; a, hb, hs]) = 0 := x.property.1
      rw [hx, map_zero]
    rw [hzero]
    exact Submodule.zero_mem _
  · let q : O := ⟨k', j.property.1, hadmit⟩
    exact Submodule.subset_span ⟨q, ⟨rfl, rfl, i.isLt⟩, rfl⟩

/-- For one Hecke type, all order-three jets in the strip of half-width `1 / 2` have
summable inverse-square height weight, including the admitted wide-edge jets. -/
theorem summable_wideMellinRows_fixed_type_inv_height_sq
    (a : ℝ) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker) :
    let W := {j : SpectralStripJetIndex χ a (1 / 2) 3 // j.val.1 = ω}
    let w (j : W) := zshift[j.val.val.2.1, j.val.val.2.2.1]
    Summable (fun j : W ↦ 1 / (1 + |(w j).im|) ^ 2) := by
  intro W w
  let D : ℂ → ℤ := MeromorphicOn.divisor (continuedCompletedHeckeL (χ ω)) univ
  let Z := {s : ℂ // 0 < D s}
  let p (j : W) : ℂ := zshift[a + j.val.val.2.1, j.val.val.2.2.1]
  have hmult (b : ℝ) (m : ℕ) : spectralStripMultiplicity (1 / 2) 3 b m ≤ m := by
    unfold spectralStripMultiplicity spectralBoundaryMultiplicity
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
    · exact Nat.zero_le _
  have hdeg (j : W) : j.val.val.2.2.2 < (D (p j)).toNat := by
    have hj := j.val.property
    change j.val.val.2.2.2 < spectralStripMultiplicity (1 / 2) 3 j.val.val.2.1
      (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.val.1)) (p j)).untop₀.toNat
      at hj
    rw [j.property] at hj
    change j.val.val.2.2.2 <
      (MeromorphicOn.divisor (continuedCompletedHeckeL (χ ω)) univ (p j)).toNat
    rw [MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec (χ ω)).1.meromorphicOn
      (Set.mem_univ (p j))]
    exact hj.trans_le (hmult _ _)
  have hpos (j : W) : 0 < D (p j) := by
    have hj := hdeg j
    omega
  let e (j : W) : Σ z : Z, Fin (D z.val).toNat :=
    ⟨⟨p j, hpos j⟩, ⟨j.val.val.2.2.2, hdeg j⟩⟩
  have he : Function.Injective e := by
    intro i j hij
    have hp : p i = p j :=
      congrArg (fun x : Σ z : Z, Fin (D z.val).toNat ↦ x.1.val) hij
    have horder : i.val.val.2.2.2 = j.val.val.2.2.2 :=
      congrArg (fun x : Σ z : Z, Fin (D z.val).toNat ↦ x.2.val) hij
    have hre : a + i.val.val.2.1 = a + j.val.val.2.1 := by
      simpa [p, Complex.add_re, Complex.mul_re] using congrArg Complex.re hp
    have him : i.val.val.2.2.1 = j.val.val.2.2.1 := by
      simpa [p, Complex.add_im, Complex.mul_im] using congrArg Complex.im hp
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (i.property.trans j.property.symm)
      (Prod.ext (add_left_cancel hre) (Prod.ext him horder))
  let f (x : Σ z : Z, Fin (D z.val).toNat) : ℝ := 1 / (1 + |x.1.val.im|) ^ 2
  have hD : Summable (fun z : Z ↦ (D z.val : ℝ) / (1 + |z.val.im|) ^ 2) :=
    explicitFormulaCompletedHeckeL_summable_divisor_div_sq (χ ω)
  have hf : Summable f := by
    refine (summable_sigma_of_nonneg (fun x ↦ by dsimp [f]; positivity)).2
      ⟨fun z ↦ Summable.of_finite, hD.congr fun z ↦ ?_⟩
    have hm : ((D z.val).toNat : ℝ) = (D z.val : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg z.property.le)
    simp only [f, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hm, div_eq_mul_inv, one_mul]
  simpa only [Function.comp_def, f, e, p, w, Complex.add_im, Complex.ofReal_im, zero_add]
    using hf.comp_injective he

/-- A compact Bruhat test has absolutely summable Mellin samples on the whole
fixed-type wide jet index. The bound is independent of the narrower apertures. -/
theorem summable_norm_wideMellinRows_fixed_type_samples
    (a : ℝ) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker) (φ : BruhatCompactSupport C[F]) :
    let W := {j : SpectralStripJetIndex χ a (1 / 2) 3 // j.val.1 = ω}
    let w (j : W) := zshift[j.val.val.2.1, j.val.val.2.2.1]
    Summable fun j : W ↦ ‖modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist (χ ω) (w j))‖ := by
  intro W w
  obtain ⟨K, hK⟩ := idelicExplicitFormula_mellin_decay φ (χ ω)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_wideMellinRows_fixed_type_inv_height_sq a χ ω).mul_left K)
  rw [mul_one_div]
  let z : ℂ := w j + ((1 / 2 : ℝ) : ℂ)
  have hzr : z.re = j.val.val.2.1 + 1 / 2 := by
    simp [z, w, Complex.add_re, Complex.mul_re]
  have hzim : z.im = (w j).im := by simp [z, Complex.add_im]
  have hz : z.re ∈ Icc (0 : ℝ) 1 := by
    have hj := (j.val.mem_strip_order_pos (by norm_num : 0 ≤ (1 / 2 : ℝ))).1
    rw [hzr]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hzw : z + (-1 / 2 : ℂ) = w j := by
    dsimp [z]
    push_cast
    ring
  have hc (g : C[F]) : ideleClassNormTwist (χ ω) z g *
      ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) =
      ideleClassNormTwist (χ ω) (w j) g := by
    let n : ℂ := (((ideleClassNorm F g).val : ℝ) : ℂ)
    have hn : n ≠ 0 := Complex.ofReal_ne_zero.mpr
      (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
    change ((χ ω g : ℂ) * n ^ z) * n ^ (-1 / 2 : ℂ) = (χ ω g : ℂ) * n ^ (w j)
    rw [mul_assoc, ← Complex.cpow_add _ _ hn, hzw]
  have hM : (∫ g, φ.val g * ideleClassNormTwist (χ ω) z g *
      ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) ∂μ[F]) =
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist (χ ω) (w j)) := by
    unfold modulatedFourierMellin
    rw [Set.indicator_of_mem]
    · refine integral_congr_ae (.of_forall fun g ↦ ?_)
      change φ.val g * ideleClassNormTwist (χ ω) z g *
        ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ (-1 / 2 : ℂ)) =
        φ.val g * ideleClassNormTwist (χ ω) (w j) g
      rw [mul_assoc, hc g]
    · exact Set.mem_univ _
  simpa only [hM, hzim] using hK z hz

/-- For one Hecke type, the inverse-square height weight is summable over the
omitted order-three jets. The zero divisor counts each zero with multiplicity,
and the strip's edge cutoff only removes jet orders. -/
theorem summable_omittedMellinRows_fixed_type_inv_height_sq
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker) :
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w (j : O) := zshift[j.val.val.2.1, j.val.val.2.2.1]
    Summable (fun j : O ↦ 1 / (1 + |(w j).im|) ^ 2) := by
  intro O w
  let f (j : O) : {j : SpectralStripJetIndex χ a (1 / 2) 3 // j.val.1 = ω} :=
    ⟨j.val, j.property.1⟩
  have hf : Function.Injective f := by
    intro i j hij
    have heq : (f i).val = (f j).val := congrArg Subtype.val hij
    exact Subtype.ext heq
  simpa only [Function.comp_def, f, w] using
    (summable_wideMellinRows_fixed_type_inv_height_sq a χ ω).comp_injective hf

set_option maxHeartbeats 2000000 in
open scoped InnerProductSpace in
/-- The actual order-three narrowing kernel has dense finite adjoint flags for the
real Laplace shift. Its restricted determinants count exactly the omitted jets,
and a common determinant lower bound gives the bounded inverse. -/
theorem exists_inverse_spectralWidthFixedTypeKernelLaplace_shift_of_products
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c : ℂ) (hc : 2 < c.re) (κ : ℝ) (hκ : 0 ≤ κ) (hκc : κ ≤ 2 * (c.re - 2)) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let A := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc
    let M := ContinuousLinearMap.id ℂ K - (κ : ℂ) • A
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    let d := fun j : O ↦ star ((c - (κ : ℂ) - w j) / (c - w j))
    ∃ S : ℕ → Finset O, Monotone S ∧ (∀ j, ∃ n, j ∈ S n) ∧
      ∀ C : ℝ≥0, (∀ n, 1 ≤ (C : ℝ) * ‖∏ j ∈ S n, d j‖) →
        ∃ V : K →L[ℂ] K, V.comp M = ContinuousLinearMap.id ℂ K ∧
          M.comp V = ContinuousLinearMap.id ℂ K ∧ ‖V‖ ≤ C := by
  classical
  intro K A M O w d
  obtain ⟨S, hmono, hcover, hlower⟩ := exists_omittedMellinRows_fixed_type_exhaustion a hα hαβ χ ω
  let f (j : O) : StrongDual ℂ K := (Lw j.val).comp K.subtypeL
  let rank (j : O) := j.val.val.2.2.2
  let diag (j : O) : ℂ := (c - (κ : ℂ) - w j) / (c - w j)
  have hf : LinearIndependent ℂ f := by
    obtain ⟨_, _, _, _, hind⟩ := exists_omittedMellinRows_fixed_type_biorthogonal a hα hαβ hb hs
      I J hI hJ χ hχ ω Ln Lw hn hw xw hBw
    exact hind
  have hd : Dense (Submodule.span ℂ (Set.range f) : Set (StrongDual ℂ K)) :=
    dense_span_omittedMellinRows_fixed_type a hα hαβ hb hs I J hI hJ χ hχ ω Ln Lw hn hw hBw.2.2.2
  have htri (n : ℕ) (j : S n) : (f j.val).comp M - diag j.val • f j.val ∈
      Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦ f i.val.val) := by
    let E := Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦ f i.val.val)
    have hrow : (f j.val).comp A - (c - w j.val)⁻¹ • f j.val ∈ E := by
      apply (Submodule.span_le.mpr ?_)
        (spectralWidthFixedTypeKernelLaplace_omittedRow_sub_diagonal_mem_span a hα hαβ hb hs
          I J hI hJ τ hτ χ ω hτχ Ln Lw hn hw c hc j.val)
      rintro _ ⟨i, ⟨hreal, hheight, hord⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨⟨i, hlower n j.val j.property i hreal hheight hord.le⟩,
        hord⟩, rfl⟩
    have hwre : (w j.val).re ≤ (1 / 2 : ℝ) := by
      simpa [w, Complex.add_re, Complex.mul_re] using (j.val.val.mem_strip_order_pos hb).1.2
    have hcz : c - w j.val ≠ 0 := by
      intro hzero
      have he : c.re = (w j.val).re := congrArg Complex.re (sub_eq_zero.mp hzero)
      linarith
    have heq : (f j.val).comp M - diag j.val • f j.val =
        (-(κ : ℂ)) • ((f j.val).comp A - (c - w j.val)⁻¹ • f j.val) := by
      apply ContinuousLinearMap.ext
      intro x
      change f j.val (x - (κ : ℂ) • A x) - diag j.val * f j.val x =
        (-(κ : ℂ)) * (f j.val (A x) - (c - w j.val)⁻¹ * f j.val x)
      rw [map_sub, map_smul, smul_eq_mul]
      dsimp only [diag]
      field_simp [hcz]
      ring
    rw [heq]
    exact E.smul_mem _ hrow
  obtain ⟨E, _, hfin, hDense, hE, hdet⟩ :=
    exists_dense_adjoint_flags_of_lower_rank_dual M f hf hd rank diag S hmono hcover htri
  refine ⟨S, hmono, hcover, ?_⟩
  intro C hC
  exact exists_inverse_id_sub_smul_of_dense_adjoint_flags A (c.re - 2) κ hκ hκc
    (spectralWidthFixedTypeKernelLaplace_re_inner_ge a hα hb hs I J hI hJ τ hτ ω c hc)
    E hfin hDense C hE (fun n ↦ by rw [hdet n]; exact hC n)

set_option maxHeartbeats 2000000 in
/-- In the horizontal contraction range, the fixed type narrowing kernel admits
the shifted Laplace inverse at every point off its omitted jet sites. Its norm
is bounded by the exponential of the total positive logarithmic loss. -/
theorem exists_inverse_spectralWidthFixedTypeKernelLaplace_shift_off_omitted
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c : ℂ) (hc : 2 < c.re) (κ : ℝ) (hκ : 0 ≤ κ) (hκc : κ ≤ 2 * (c.re - 2)) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let A := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc
    let M := ContinuousLinearMap.id ℂ K - (κ : ℂ) • A
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    let d (j : O) := star ((c - (κ : ℂ) - w j) / (c - w j))
    let C := Real.exp (∑' j, max 0 (-Real.log ‖d j‖))
    (∀ j : O, c - (κ : ℂ) ≠ w j) →
      ∃ V : K →L[ℂ] K, V.comp M = ContinuousLinearMap.id ℂ K ∧
        M.comp V = ContinuousLinearMap.id ℂ K ∧ ‖V‖ ≤ C ∧
        ‖A.comp V‖ ≤ (c.re - 2)⁻¹ * C := by
  intro K A M O w d C hsite
  let s := c - (κ : ℂ)
  have him : c.im = s.im := by simp [s, Complex.sub_im]
  have hwre (j : O) : |(w j).re| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]
    simpa [w, Complex.add_re, Complex.mul_re] using (j.val.mem_strip_order_pos hb).1
  have hne (j : O) : d j ≠ 0 := by
    have hden : c - w j ≠ 0 := by
      intro h
      have he := congrArg Complex.re (sub_eq_zero.mp h)
      have hj := (abs_le.mp (hwre j)).2
      linarith
    exact star_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr (hsite j)) hden)
  have hsum : Summable (fun j ↦ max 0 (-Real.log ‖d j‖)) := by
    refine summable_of_far_height_inverse_sq (fun j ↦ (w j).im) s.im
      ((|c.re| + 1 / 2) ^ 2 / 2) (by positivity) _ (fun _ ↦ le_max_left _ _)
      (summable_omittedMellinRows_fixed_type_inv_height_sq a hα hαβ χ ω) ?_
    intro j hj
    simpa only [d, norm_star] using
      max_neg_log_norm_sub_div_le_of_abs_re_le s c (w j) (1 / 2) him (hwre j) hj
  obtain ⟨S, _, _, hshift⟩ := exists_inverse_spectralWidthFixedTypeKernelLaplace_shift_of_products
    a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw c hc κ hκ hκc
  let C₀ : ℝ≥0 := ⟨C, Real.exp_nonneg _⟩
  obtain ⟨V, hleft, hright, hV⟩ := hshift C₀ (fun n ↦
    one_le_exp_tsum_max_neg_log_mul_norm_finset_prod d hne hsum (S n))
  refine ⟨V, hleft, hright, hV, (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_⟩
  exact mul_le_mul
    (norm_spectralWidthFixedTypeKernelLaplace_le a hα hb hs I J hI hJ τ hτ ω c hc)
    hV (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hc.le))

/-- The real part of a resolvent diagonal at a real center is nonnegative and
is dominated by an inverse-square height weight. -/
private theorem realLaplaceDiagonal_re_bounds (c₀ : ℝ) (hc₀ : 2 < c₀)
    (w : ℂ) (hw : |w.re| ≤ (1 / 2 : ℝ)) :
    0 ≤ (((c₀ : ℂ) - w)⁻¹).re ∧
      (((c₀ : ℂ) - w)⁻¹).re ≤ (2 * (c₀ + 1 / 2)) / (1 + |w.im|) ^ 2 := by
  let q := c₀ - w.re
  have hq : 1 ≤ q := by have h := (abs_le.mp hw).2; dsimp [q]; linarith
  have hq' : q ≤ c₀ + 1 / 2 := by have h := (abs_le.mp hw).1; dsimp [q]; linarith
  have hre : (((c₀ : ℂ) - w)⁻¹).re = q / (q ^ 2 + w.im ^ 2) := by
    simp only [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, Complex.sub_im,
      zero_sub, Complex.normSq_apply, neg_mul_neg, div_eq_mul_inv, pow_two, q]
  have hqpos : 0 < q := by linarith
  have hsq : (1 + |w.im|) ^ 2 ≤ 2 * (q ^ 2 + w.im ^ 2) := by
    have hq2 : 1 ≤ q ^ 2 := by nlinarith [sq_nonneg (q - 1)]
    nlinarith [sq_nonneg (|w.im| - 1), sq_abs w.im]
  rw [hre]
  refine ⟨div_nonneg hqpos.le (by positivity), ?_⟩
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    q * (1 + |w.im|) ^ 2 ≤ (c₀ + 1 / 2) * (1 + |w.im|) ^ 2 :=
      mul_le_mul_of_nonneg_right hq' (sq_nonneg _)
    _ ≤ (c₀ + 1 / 2) * (2 * (q ^ 2 + w.im ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq (by linarith)
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
open scoped InnerProductSpace in
/-- At a real base point, the fixed-type narrowing kernel Laplace operator is
Hilbert–Schmidt, and its square is nuclear. -/
theorem spectralWidthFixedTypeKernelLaplace_hilbertSchmidt_nuclear_sq
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c₀ : ℝ) (hc₀ : 2 < c₀) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let R := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (c₀ : ℂ)
      (by simpa only [Complex.ofReal_re] using hc₀)
    R ∈ hilbertSchmidtOperators K K ∧ IsNuclearOperator (R.comp R) := by
  classical
  intro K R
  obtain ⟨S, hmono, hcover, hlower⟩ := exists_omittedMellinRows_fixed_type_exhaustion a hα hαβ χ ω
  let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
    j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
  let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
  let f (j : O) : StrongDual ℂ K := (Lw j.val).comp K.subtypeL
  let rank (j : O) := j.val.val.2.2.2
  let diag (j : O) : ℂ := ((c₀ : ℂ) - w j)⁻¹
  have hf : LinearIndependent ℂ f := by
    obtain ⟨_, _, _, _, hind⟩ := exists_omittedMellinRows_fixed_type_biorthogonal a hα hαβ hb hs
      I J hI hJ χ hχ ω Ln Lw hn hw xw hBw
    exact hind
  have hd : Dense (Submodule.span ℂ (Set.range f) : Set (StrongDual ℂ K)) :=
    dense_span_omittedMellinRows_fixed_type a hα hαβ hb hs I J hI hJ χ hχ ω Ln Lw hn hw hBw.2.2.2
  have htri (n : ℕ) (j : S n) : (f j.val).comp R - diag j.val • f j.val ∈
      Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦ f i.val.val) := by
    apply (Submodule.span_le.mpr ?_)
      (spectralWidthFixedTypeKernelLaplace_omittedRow_sub_diagonal_mem_span a hα hαβ hb hs
        I J hI hJ τ hτ χ ω hτχ Ln Lw hn hw (c₀ : ℂ)
        (by simpa only [Complex.ofReal_re] using hc₀) j.val)
    rintro _ ⟨i, ⟨hreal, hheight, hord⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨⟨i, hlower n j.val j.property i hreal hheight hord.le⟩,
      hord⟩, rfl⟩
  obtain ⟨E, hEmono, hfin, hDense, hE, htrace⟩ :=
    exists_dense_adjoint_flags_det_trace_of_lower_rank_dual R f hf hd rank diag S hmono hcover htri
  have hdiag (j : O) :=
    realLaplaceDiagonal_re_bounds c₀ hc₀ (w j) (by
      rw [abs_le]
      simpa [w, Complex.add_re, Complex.mul_re] using (j.val.mem_strip_order_pos hb).1)
  have hsdiag : Summable (fun j ↦ (diag j).re) := by
    have hsheight : Summable (fun j : O ↦ 1 / (1 + |(w j).im|) ^ 2) :=
      summable_omittedMellinRows_fixed_type_inv_height_sq a hα hαβ χ ω
    exact (hsheight.mul_left (2 * (c₀ + 1 / 2))).of_nonneg_of_le
      (fun j ↦ (hdiag j).1) (fun j ↦ by simpa only [mul_one_div] using (hdiag j).2)
  have hbound (n : ℕ) :
      (LinearMap.trace ℂ (E n) (R.adjoint.restrict (hE n)).toLinearMap).re ≤
        ∑' j, (diag j).re := by
    rw [(htrace n).2]
    change Complex.reAddGroupHom (∑ j ∈ S n, star (diag j)) ≤ _
    rw [map_sum]
    simp only [Complex.coe_reAddGroupHom, Complex.star_def, Complex.conj_re]
    exact hsdiag.sum_le_tsum (S n) (fun j _ ↦ (hdiag j).1)
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℂ K
  have hR : ∀ x : K, (c₀ - 2) * ‖R x‖ ^ 2 ≤ (⟪x, R x⟫_ℂ).re := by
    intro x
    exact spectralWidthFixedTypeKernelLaplace_re_inner_ge a hα hb hs I J hI hJ τ hτ ω
      (c₀ : ℂ) (by simpa only [Complex.ofReal_re] using hc₀) x
  have hHS := (mem_hilbertSchmidtOperators_of_dense_adjoint_flags R (c₀ - 2)
    (∑' j, (diag j).re) (sub_pos.mpr hc₀) hR E hEmono hfin hDense hE hbound b).1
  exact ⟨hHS, nuclear_hilbertSchmidt_comp ⟨R, hHS⟩ ⟨R, hHS⟩⟩

set_option maxHeartbeats 3000000 in
open scoped Ring in
/-- A single base point defines a holomorphic continuation of the fixed-type narrow
kernel Laplace operator off the omitted jet sites. -/
theorem spectralWidthFixedTypeKernelLaplace_fixed_center_continuation
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c : ℂ) (hc : 2 < c.re) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let R := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω c hc
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    let E := {z : ℂ | ∀ j : O, z ≠ w j}
    let M (z : ℂ) : K →L[ℂ] K := 1 + (z - c) • R
    (∀ z ∈ E, IsUnit (M z)) ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ R * (M z)⁻¹ʳ) E ∧
      ∀ (z : ℂ) (hz : 2 < z.re), R * (M z)⁻¹ʳ =
        spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω z hz := by
  intro K R O w E M
  have hunit (z : ℂ) (hz : z ∈ E) : IsUnit (M z) := by
    let d : ℂ := ⟨5 + |z.re|, z.im⟩
    have hd : 2 < d.re := by
      change 2 < 5 + |z.re|
      linarith [abs_nonneg z.re]
    let κ : ℝ := d.re - z.re
    have hκ : 0 ≤ κ := by
      change 0 ≤ 5 + |z.re| - z.re
      linarith [le_abs_self z.re]
    have hκd : κ ≤ 2 * (d.re - 2) := by
      change 5 + |z.re| - z.re ≤ 2 * (5 + |z.re| - 2)
      linarith [neg_le_abs z.re]
    have he : d - (κ : ℂ) = z := by
      apply Complex.ext
      · simp [κ, Complex.sub_re]
      · simp [d, Complex.sub_im]
    let S := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω d hd
    obtain ⟨V, hleft, hright, _, _⟩ :=
      exists_inverse_spectralWidthFixedTypeKernelLaplace_shift_off_omitted a hα hαβ hb hs
        I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw d hd κ hκ hκd (fun j ↦ by rw [he]; exact hz j)
    have hshift : IsUnit (1 + (z - d) • S) := by
      have hdif : z - d = -(κ : ℂ) := by rw [← he]; abel
      rw [hdif, neg_smul, ← sub_eq_add_neg]
      exact ⟨⟨1 - (κ : ℂ) • S, V, hright, hleft⟩, rfl⟩
    exact isUnit_resolvent_shift_of_isUnit R S c d z
      (spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω c d hc hd)
      (spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω d c hd hc) hshift
  refine ⟨hunit, (analyticOnNhd_mul_resolvent_shift_inverse R c).mono hunit, ?_⟩
  intro z hz
  let Z := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω z hz
  have hRZ := spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω c z hc hz
  have hZR := spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω z c hz hc
  have hU : IsUnit (M z) :=
    isUnit_resolvent_shift_of_isUnit R Z c z z hRZ hZR (by simp)
  simpa only [mul_one] using mul_inverse_shift_eq_of_resolvent_identity R Z (M z)⁻¹ʳ 1 c z z
    hRZ (Ring.inverse_mul_cancel (M z) hU) (Ring.mul_inverse_cancel (M z) hU) (by simp)

set_option maxHeartbeats 2000000 in
open scoped Ring in
/-- Subtracting the real-base Laplace operator gives a nuclear family off the
omitted sites, with its trace norm controlled by the shifted inverse. -/
theorem spectralWidthFixedTypeKernelLaplace_regularizedTraceNorm_le
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c₀ : ℝ) (hc₀ : 2 < c₀) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let R : K →L[ℂ] K := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (c₀ : ℂ)
      (by simpa only [Complex.ofReal_re] using hc₀)
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    let E := {z : ℂ | ∀ j : O, z ≠ w j}
    ∃ hR : IsNuclearOperator (R.comp R), ∀ z ∈ E,
      let V := (1 + (z - (c₀ : ℂ)) • R)⁻¹ʳ
      ∃ h : IsNuclearOperator (R * V - R),
        traceNorm ⟨R * V - R, h⟩ ≤ ‖z - (c₀ : ℂ)‖ * ‖V‖ * traceNorm ⟨R.comp R, hR⟩ := by
  intro _K R O w E
  have hR := (spectralWidthFixedTypeKernelLaplace_hilbertSchmidt_nuclear_sq
    a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw c₀ hc₀).2
  have hunit := (spectralWidthFixedTypeKernelLaplace_fixed_center_continuation
    a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw (c₀ : ℂ)
    (by simpa only [Complex.ofReal_re] using hc₀)).1
  exact ⟨hR, fun z hz ↦ traceNorm_resolvent_sub_base_le R hR (c₀ : ℂ) z (hunit z hz)⟩

set_option maxHeartbeats 3500000 in
open scoped Ring in
/-- Off the omitted jet sites, the fixed-type nuclear resolvent difference has
Hilbert trace equal to the sum of the reciprocal differences of the jets. -/
theorem spectralWidthFixedTypeKernelLaplace_regularizedTrace_hasSum
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c₀ : ℝ) (hc₀ : 2 < c₀) (z : ℂ) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let R : K →L[ℂ] K := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (c₀ : ℂ)
      (by simpa only [Complex.ofReal_re] using hc₀)
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    let V := (1 + (z - (c₀ : ℂ)) • R)⁻¹ʳ
    (∀ j : O, z ≠ w j) →
      ∃ h : IsNuclearOperator (R * V - R),
        HasSum (fun j : O ↦ (z - w j)⁻¹ - ((c₀ : ℂ) - w j)⁻¹)
          (hilbertTrace ⟨R * V - R, h⟩) := by
  classical
  intro K R O w V hz
  obtain ⟨_, hnuc⟩ := spectralWidthFixedTypeKernelLaplace_regularizedTraceNorm_le
    a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw c₀ hc₀
  obtain ⟨hT, _⟩ := hnuc z hz
  let T : nuclearEndomorphisms K := ⟨R * V - R, hT⟩
  let u : ℂ := z - (c₀ : ℂ)
  let M : K →L[ℂ] K := 1 + u • R
  have hU : IsUnit M :=
    (spectralWidthFixedTypeKernelLaplace_fixed_center_continuation
      a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw (c₀ : ℂ)
      (by simpa only [Complex.ofReal_re] using hc₀)).1 z hz
  have hMV : M.comp V = ContinuousLinearMap.id ℂ K := Ring.mul_inverse_cancel M hU
  obtain ⟨S, hmono, hcover, hlower⟩ := exists_omittedMellinRows_fixed_type_exhaustion a hα hαβ χ ω
  let f (j : O) : StrongDual ℂ K := (Lw j.val).comp K.subtypeL
  let rank (j : O) := j.val.val.2.2.2
  let diag (j : O) : ℂ := ((c₀ : ℂ) - w j)⁻¹
  let μ (j : O) := (z - w j)⁻¹ - diag j
  have hcne (j : O) : (c₀ : ℂ) ≠ w j := by
    intro h
    have hparts : c₀ = (w j).re := congrArg Complex.re h
    have hstrip : (w j).re ≤ (1 / 2 : ℝ) := by
      simpa [w, Complex.add_re, Complex.mul_re] using (j.val.mem_strip_order_pos hb).1.2
    linarith
  have hrational (j : O) : 1 + u * diag j = (z - w j) / ((c₀ : ℂ) - w j) := by
    dsimp [u, diag]
    field_simp [sub_ne_zero.mpr (hcne j)]
    ring
  have hne (j : O) : 1 + u * diag j ≠ 0 := by
    rw [hrational j]
    exact div_ne_zero (sub_ne_zero.mpr (hz j)) (sub_ne_zero.mpr (hcne j))
  have hm (j : O) : diag j * (1 + u * diag j)⁻¹ - diag j = μ j := by
    rw [hrational j, div_eq_mul_inv, mul_inv_rev, inv_inv]
    dsimp only [diag, μ]
    rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hcne j)), one_mul]
  have hf : LinearIndependent ℂ f := by
    obtain ⟨_, _, _, _, hind⟩ := exists_omittedMellinRows_fixed_type_biorthogonal a hα hαβ hb hs
      I J hI hJ χ hχ ω Ln Lw hn hw xw hBw
    exact hind
  have hd : Dense (Submodule.span ℂ (Set.range f) : Set (StrongDual ℂ K)) :=
    dense_span_omittedMellinRows_fixed_type a hα hαβ hb hs I J hI hJ χ hχ ω Ln Lw hn hw hBw.2.2.2
  have htri (n : ℕ) (j : S n) : (f j.val).comp R - diag j.val • f j.val ∈
      Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦ f i.val.val) := by
    apply (Submodule.span_le.mpr ?_)
      (spectralWidthFixedTypeKernelLaplace_omittedRow_sub_diagonal_mem_span a hα hαβ hb hs
        I J hI hJ τ hτ χ ω hτχ Ln Lw hn hw (c₀ : ℂ)
        (by simpa only [Complex.ofReal_re] using hc₀) j.val)
    rintro _ ⟨i, ⟨hreal, hheight, hord⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨⟨i, hlower n j.val j.property i hreal hheight hord.le⟩,
      hord⟩, rfl⟩
  have htriT (n : ℕ) (j : S n) : (f j.val).comp T.val - μ j.val • f j.val ∈
      Submodule.span ℂ (Set.range fun i : {i : S n // rank i.val < rank j.val} ↦ f i.val.val) := by
    have hj := comp_shift_inverse_sub_diagonal_mem_lower_rank_span R V u (fun i : S n ↦ f i.val)
      (fun i ↦ rank i.val) (fun i ↦ diag i.val) (htri n) (fun i ↦ hne i.val) hMV j
    rw [hm] at hj
    exact hj
  have habs : Summable (fun j ↦ ‖μ j‖) :=
    summable_norm_sub_reciprocal_of_summable_height w (c₀ : ℂ) z hcne hz
      (summable_omittedMellinRows_fixed_type_inv_height_sq a hα hαβ χ ω)
  exact ⟨hT, hasSum_diagonal_hilbertTrace_of_triangular_dual T f hf hd rank μ S hmono hcover htriT habs⟩

/-- At a fixed normalized Hecke type, the number of omitted jets in a height
window of radius one is logarithmic in the height. Each site fiber injects
into its full zero multiplicity, including when the narrow cutoff is an edge. -/
theorem card_omittedMellinRows_fixed_type_le_log_height
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1) :
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w (j : O) := zshift[j.val.val.2.1, j.val.val.2.2.1]
    ∃ C X : ℝ, 0 ≤ C ∧ 1 ≤ X ∧ ∀ (t : ℝ) (S : Finset O),
      (∀ j ∈ S, |(w j).im - t| ≤ 1) →
      (S.card : ℝ) ≤ C * Real.log (X + |t| + 2) := by
  classical
  intro O w
  let ψ := χ ω
  let m (z : ℂ) : ℕ := (meromorphicOrderAt (continuedCompletedHeckeL ψ) z).untop₀.toNat
  let R : ℝ := |a - 2| + 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hcount : ∃ C X : ℝ, 0 ≤ C ∧ 1 ≤ X ∧ ∀ (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, z ∈ Metric.closedBall (⟨2, t⟩ : ℂ) R) →
      ∑ z ∈ S, (m z : ℝ) ≤ C * Real.log (X + |t| + 2) := by
    by_cases hψ : ψ.toMonoidHom.comp (ideleClassNorm F).ker.subtype = 1
    · have hψ1 : ψ = 1 := by
        apply DFunLike.ext _ _
        intro g
        have hg : (τ (ideleClassNorm F g))⁻¹ * g ∈ (ideleClassNorm F).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hτ, inv_mul_cancel]
        have he := DFunLike.congr_fun hψ ⟨_, hg⟩
        change χ ω ((τ (ideleClassNorm F g))⁻¹ * g) = 1 at he
        change χ ω g = 1
        simpa only [map_mul, map_inv, hτχ, inv_one, one_mul] using he
      obtain ⟨C, hC, hCcount⟩ := continuedCompletedHeckeL_one_closedBall_zeros_le_log F hR
      refine ⟨C, 1, hC, le_rfl, fun t S hS ↦ ?_⟩
      simpa only [m, hψ1] using hCcount t S hS
    · let u (v : InfinitePlace F) : ℝ :=
        if hv : v.IsReal then ‖(realHeckeCharacter_parameters ψ v hv).exists.choose.1‖
        else
          let p := (complexHeckeCharacter_parameters ψ v
            (InfinitePlace.not_isReal_iff_isComplex.mp hv)).exists.choose
          max ‖p.1‖ (p.2.natAbs : ℝ)
      have hu (v : InfinitePlace F) : 0 ≤ u v := by
        dsimp only [u]
        split_ifs
        · exact norm_nonneg _
        · exact (norm_nonneg _).trans (le_max_left _ _)
      let X : ℝ := 1 + ∑ v, u v
      have hX : 1 ≤ X := le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ hu v)
      have harch (v : InfinitePlace F) : if hv : v.IsReal then
          ‖(realHeckeCharacter_parameters ψ v hv).exists.choose.1‖ ≤ X
        else
          let p := (complexHeckeCharacter_parameters ψ v
            (InfinitePlace.not_isReal_iff_isComplex.mp hv)).exists.choose
          ‖p.1‖ ≤ X ∧ (p.2.natAbs : ℝ) ≤ X := by
        have hv' : u v ≤ X :=
          (Finset.single_le_sum (fun v _ ↦ hu v) (Finset.mem_univ v)).trans
            (le_add_of_nonneg_left zero_le_one)
        by_cases hv : v.IsReal
        · rw [dite_eq_left hv]
          simpa only [u, dite_eq_left hv] using hv'
        · rw [dite_eq_right hv]
          exact max_le_iff.mp (by simpa only [u, dite_eq_right hv] using hv')
      obtain ⟨C, hC, hCcount⟩ :=
        continuedCompletedHeckeL_closedBall_zeros_le_log_uniform F hR
          (heckeLogDiscriminantConductor ψ)
      exact ⟨C, X, hC, hX, hCcount ψ hψ le_rfl X hX harch⟩
  obtain ⟨C, X, hC, hX, hCcount⟩ := hcount
  refine ⟨C, X, hC, hX, fun t S hS ↦ ?_⟩
  let p (j : O) : ℂ := zshift[a + j.val.val.2.1, j.val.val.2.2.1]
  have hdeg (j : O) : j.val.val.2.2.2 < m (p j) := by
    have hj := j.val.property
    change j.val.val.2.2.2 < spectralStripMultiplicity (1 / 2) 3 j.val.val.2.1
      (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.val.1)) (p j)).untop₀.toNat
      at hj
    rw [j.property.1] at hj
    apply hj.trans_le
    dsimp only [m, ψ]
    unfold spectralStripMultiplicity spectralBoundaryMultiplicity
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
    · exact Nat.zero_le _
  have hsite (i j : O) (hp : p i = p j) (hk : i.val.val.2.2.2 = j.val.val.2.2.2) : i = j := by
    have hre : a + i.val.val.2.1 = a + j.val.val.2.1 := by
      simpa [p, Complex.add_re, Complex.mul_re] using congrArg Complex.re hp
    have him : i.val.val.2.2.1 = j.val.val.2.2.1 := by
      simpa [p, Complex.add_im, Complex.mul_im] using congrArg Complex.im hp
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (i.property.1.trans j.property.1.symm)
      (Prod.ext (add_left_cancel hre) (Prod.ext him hk))
  have hfiber (z : ℂ) : (S.filter fun j ↦ p j = z).card ≤ m z := by
    let P := S.filter fun j ↦ p j = z
    have hp (j : P) : p j.val = z := (Finset.mem_filter.mp j.property).2
    let f (j : P) : Fin (m z) :=
      ⟨j.val.val.val.2.2.2, by simpa only [hp j] using hdeg j.val⟩
    have hf : Injective f := by
      intro i j hij
      exact Subtype.ext (hsite _ _ ((hp i).trans (hp j).symm) (congrArg Fin.val hij))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hball (j : O) (hj : j ∈ S) : p j ∈ Metric.closedBall (⟨2, t⟩ : ℂ) R := by
    have hb : |j.val.val.2.1| ≤ (1 / 2 : ℝ) := by
      rw [abs_le]
      exact (j.val.mem_strip_order_pos (by norm_num : 0 ≤ (1 / 2 : ℝ))).1
    have hre : |(p j - (⟨2, t⟩ : ℂ)).re| ≤ |a - 2| + 1 / 2 := by
      have he : (p j - (⟨2, t⟩ : ℂ)).re = (a - 2) + j.val.val.2.1 := by
        simp [p, Complex.add_re, Complex.sub_re, Complex.mul_re]
        ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hb)
    have him : |(p j - (⟨2, t⟩ : ℂ)).im| ≤ 1 := by
      simpa [p, w, Complex.add_im, Complex.sub_im, Complex.mul_im] using hS j hj
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans ?_)
    dsimp [R]
    linarith
  calc
    (S.card : ℝ) = ∑ z ∈ S.image p, ((S.filter fun j ↦ p j = z).card : ℝ) := by
      rw [Finset.card_eq_sum_card_image p S, Nat.cast_sum]
    _ ≤ ∑ z ∈ S.image p, (m z : ℝ) :=
      Finset.sum_le_sum fun z _ ↦ Nat.cast_le.mpr (hfiber z)
    _ ≤ _ := hCcount t _ (fun z hz ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      exact hball j hj)

/-- The far inverse-square height loss of the actual fixed-type omitted rows
has a logarithmic bound, with constants fixed for the entire vertical range. -/
theorem summable_and_tsum_inv_sq_far_omittedMellinRows_fixed_type_le_log
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1) :
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w (j : O) := zshift[j.val.val.2.1, j.val.val.2.2.1]
    ∃ C X : ℝ, 0 ≤ C ∧ 1 ≤ X ∧ ∀ t : ℝ,
      let g (j : O) := if 1 ≤ |t - (w j).im| then 1 / (t - (w j).im) ^ 2 else 0
      let B := C * (1 + Real.log (X + |t| + 2))
      Summable g ∧ (∑' j, g j) ≤ B ∧ ∀ S : Finset O, ∑ j ∈ S, g j ≤ B := by
  intro O w
  obtain ⟨C, X, hC, hX, hcount⟩ := card_omittedMellinRows_fixed_type_le_log_height
    a hα hαβ τ hτ χ ω hτχ
  let P := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hP : 0 ≤ P := tsum_nonneg fun _ ↦ by positivity
  exact ⟨16 * C * P, X, by positivity, hX,
    fun t ↦ summable_and_tsum_inv_sq_far_height_le_log (fun j : O ↦ (w j).im) hC hX hcount t⟩

set_option maxHeartbeats 3500000 in
open scoped Ring in
/-- A clearance from the nearby omitted sites controls the regularized nuclear
trace norm on a whole horizontal range, with constants independent of height. -/
theorem spectralWidthFixedTypeKernelLaplace_regularizedTraceNorm_le_of_height_clearance
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c₀ : ℝ) (hc₀ : 2 < c₀) (b : ℝ) (hb₀ : 2 < b) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let R : K →L[ℂ] K := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (c₀ : ℂ)
      (by simpa only [Complex.ofReal_re] using hc₀)
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    let P := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
    ∃ hR : IsNuclearOperator (R.comp R), ∃ C X : ℝ, 0 ≤ C ∧ 1 ≤ X ∧
      ∀ z : ℂ, 4 - b ≤ z.re → z.re ≤ b → ∀ δ > 0,
        (∀ j : O, |z.im - (w j).im| < 1 → δ ≤ ‖z - w j‖) →
        let d : ℂ := ⟨b, z.im⟩
        let V := (1 + (z - (c₀ : ℂ)) • R)⁻¹ʳ
        let B := (16 * C * P * ((b + 1 / 2) ^ 2 / 2) +
          C * max 0 (-Real.log (δ / (b + 1 / 2 + 1)))) *
          (1 + Real.log (X + |z.im| + 2))
        ∃ h : IsNuclearOperator (R * V - R),
          traceNorm ⟨R * V - R, h⟩ ≤
            ‖z - (c₀ : ℂ)‖ * (Real.exp B * (1 + ‖(c₀ : ℂ) - d‖ * (b - 2)⁻¹)) *
              traceNorm ⟨R.comp R, hR⟩ := by
  intro K R O w P
  have hbase : 2 < (c₀ : ℂ).re := by simpa only [Complex.ofReal_re] using hc₀
  have hR := (spectralWidthFixedTypeKernelLaplace_hilbertSchmidt_nuclear_sq
    a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw c₀ hc₀).2
  obtain ⟨C, X, hC, hX, hcount⟩ :=
    card_omittedMellinRows_fixed_type_le_log_height a hα hαβ τ hτ χ ω hτχ
  refine ⟨hR, C, X, hC, hX, ?_⟩
  intro z hzlo hzhi δ hδ hsep d V B
  have hd : 2 < d.re := hb₀
  have him : d.im = z.im := rfl
  let κ := b - z.re
  have hκ : 0 ≤ κ := sub_nonneg.mpr hzhi
  have hκd : κ ≤ 2 * (d.re - 2) := by
    change b - z.re ≤ 2 * (b - 2)
    linarith
  have he : d - (κ : ℂ) = z := by
    apply Complex.ext
    · simp [d, κ, Complex.sub_re]
    · simp [d, Complex.sub_im]
  have hre (j : O) : |(w j).re| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]
    simpa [w, Complex.add_re, Complex.mul_re] using (j.val.mem_strip_order_pos hb).1
  have hsite (j : O) : z ≠ w j := by
    intro h
    have himj := congrArg Complex.im h
    have hδj := hsep j (by rw [himj, sub_self, abs_zero]; norm_num)
    rw [h, sub_self, norm_zero] at hδj
    exact hδ.not_ge hδj
  have hlog := (summable_and_tsum_max_neg_log_norm_sub_div_le_log_height
    w hC hX (by norm_num : 0 ≤ (1 / 2 : ℝ)) hcount z d him
    (by linarith : (1 / 2 : ℝ) < d.re) hre hδ hsep).2.1
  have hlog' :
      (∑' j : O, max 0 (-Real.log ‖(z - w j) / (d - w j)‖)) ≤ B := by
    simpa only [d, B, abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 2) hb₀)] using hlog
  let S := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω d hd
  obtain ⟨W, hWl, hWr, hW, _⟩ :=
    exists_inverse_spectralWidthFixedTypeKernelLaplace_shift_off_omitted a hα hαβ hb hs
      I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw d hd κ hκ hκd
      (fun j ↦ by rw [he]; exact hsite j)
  have hW' : ‖W‖ ≤ Real.exp B := by
    apply le_trans _ (Real.exp_le_exp.mpr hlog')
    simpa only [he, norm_star] using hW
  have hdif : z - d = -(κ : ℂ) := by rw [← he]; abel
  have hWL : W * (1 + (z - d) • S) = 1 := by
    rw [hdif, neg_smul, ← sub_eq_add_neg]
    exact hWl
  have hWR : (1 + (z - d) • S) * W = 1 := by
    rw [hdif, neg_smul, ← sub_eq_add_neg]
    exact hWr
  have hshift := inverse_resolvent_shift_eq_and_norm_le_of_inverse_at
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := K)) R S W (c₀ : ℂ) d z
    (spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω (c₀ : ℂ) d hbase hd)
    (spectralWidthFixedTypeKernelLaplace_resolvent_identity a hα hb hs I J hI hJ τ hτ ω d (c₀ : ℂ) hd hbase)
    hWL hWR
  have hSnorm : ‖S‖ ≤ (b - 2)⁻¹ :=
    norm_spectralWidthFixedTypeKernelLaplace_le a hα hb hs I J hI hJ τ hτ ω d hd
  have hV : ‖V‖ ≤ Real.exp B * (1 + ‖(c₀ : ℂ) - d‖ * (b - 2)⁻¹) :=
    hshift.2.2.1.trans (mul_le_mul hW' (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hSnorm (norm_nonneg _))) (by positivity) (by positivity))
  obtain ⟨h, ht⟩ := traceNorm_resolvent_sub_base_le R hR (c₀ : ℂ) z hshift.1
  have hpos : 0 ≤ traceNorm (⟨R.comp R, hR⟩ : nuclearEndomorphisms K) :=
    (norm_nonneg _).trans (norm_hilbertTrace_le ⟨R.comp R, hR⟩)
  exact ⟨h, ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hV (norm_nonneg _)) hpos)⟩

set_option maxHeartbeats 3500000 in
open scoped Ring in
/-- The regularized resolvent is nuclear with a uniform polynomial trace-norm
bound on a fixed closed strip strictly inside the narrow strip. -/
theorem spectralWidthFixedTypeKernelLaplace_regularizedTraceNorm_le_polynomial_of_abs_re_le
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (c₀ : ℝ) (hc₀ : 2 < c₀) {η : ℝ} (hη : 0 ≤ η) (hηα : η < α) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let R : K →L[ℂ] K := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (c₀ : ℂ)
      (by simpa only [Complex.ofReal_re] using hc₀)
    ∃ A p : ℝ, 0 ≤ A ∧ 0 ≤ p ∧ ∀ z : ℂ, |z.re| ≤ η →
      let V := (1 + (z - (c₀ : ℂ)) • R)⁻¹ʳ
      ∃ h : IsNuclearOperator (R * V - R),
        traceNorm ⟨R * V - R, h⟩ ≤ A * (2 + |z.im|) ^ p := by
  intro K R
  obtain ⟨hR, C, X, hC, hX, hbound⟩ :=
    spectralWidthFixedTypeKernelLaplace_regularizedTraceNorm_le_of_height_clearance
      a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw c₀ hc₀ 5 (by norm_num)
  let δ := α - η
  have hδ : 0 < δ := sub_pos.mpr hηα
  let P := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hP : 0 ≤ P := tsum_nonneg fun _ ↦ by positivity
  let D := 16 * C * P * (((5 : ℝ) + 1 / 2) ^ 2 / 2) +
    C * max 0 (-Real.log (δ / ((5 : ℝ) + 1 / 2 + 1)))
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact add_nonneg (by positivity) (mul_nonneg hC (le_max_left _ _))
  let T := traceNorm (⟨R.comp R, hR⟩ : nuclearEndomorphisms K)
  have hT : 0 ≤ T := (norm_nonneg _).trans (norm_hilbertTrace_le ⟨R.comp R, hR⟩)
  let A₁ := η + |c₀| + 1
  let A₂ := 2 + |c₀ - 5|
  let A := A₁ * A₂ * Real.exp D * T
  have hA : 0 ≤ A := by dsimp only [A, A₁, A₂]; positivity
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  refine ⟨A * (X + 1) ^ (D + 2), D + 2, by positivity, by positivity, ?_⟩
  intro z hz V
  have hzlo : 4 - (5 : ℝ) ≤ z.re := by linarith only [(abs_le.mp hz).1, hηα, hαβ]
  have hzhi : z.re ≤ (5 : ℝ) := by linarith only [(abs_le.mp hz).2, hηα, hαβ]
  have hzδ : |z.re| + δ ≤ α := by dsimp only [δ]; linarith only [hz]
  obtain ⟨h, ht⟩ := hbound z hzlo hzhi δ hδ (fun j _ ↦
    le_norm_sub_omittedMellinRow_of_abs_re_add_le χ hα hαβ j.val j.property.2 z hzδ)
  refine ⟨h, ?_⟩
  let d : ℂ := ⟨5, z.im⟩
  let U := X + |z.im| + 2
  have hU₁ : 1 ≤ U := by dsimp only [U]; linarith only [hX, abs_nonneg z.im]
  have hU : 0 < U := zero_lt_one.trans_le hU₁
  have hUi : |z.im| ≤ U := by dsimp only [U]; linarith only [hX]
  have hnorm₁ : ‖z - (c₀ : ℂ)‖ ≤ A₁ * U := by
    have h := (Complex.norm_le_abs_re_add_abs_im (z - (c₀ : ℂ))).trans
      (show |(z - (c₀ : ℂ)).re| + |(z - (c₀ : ℂ)).im| ≤ η + |c₀| + |z.im| from by
        rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        have hr : |z.re - c₀| ≤ η + |c₀| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by simpa only [abs_neg] using add_le_add hz le_rfl)
        exact add_le_add hr le_rfl)
    have hmul := mul_le_mul_of_nonneg_left hU₁ (show 0 ≤ η + |c₀| by positivity)
    dsimp only [A₁]
    nlinarith only [h, hmul, hUi]
  have hnorm₂ : 1 + ‖(c₀ : ℂ) - d‖ * ((5 : ℝ) - 2)⁻¹ ≤ A₂ * U := by
    have hn := Complex.norm_le_abs_re_add_abs_im ((c₀ : ℂ) - d)
    have hn' : ‖(c₀ : ℂ) - d‖ ≤ |c₀ - 5| + |z.im| := by
      simpa only [d, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_sub, abs_neg] using hn
    have hm := mul_le_of_le_one_right (norm_nonneg ((c₀ : ℂ) - d))
      (show ((5 : ℝ) - 2)⁻¹ ≤ 1 by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hU₁ (show 0 ≤ 1 + |c₀ - 5| by positivity)
    dsimp only [A₂]
    nlinarith only [hn', hm, hmul, hUi]
  have hexp : Real.exp (D * (1 + Real.log U)) = Real.exp D * U ^ D := by
    rw [mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hU, mul_comm D (Real.log U)]
  have hUprod : U ≤ (X + 1) * (2 + |z.im|) := by
    have hm := mul_nonneg hX₀ (abs_nonneg z.im)
    dsimp only [U]
    nlinarith only [hm, hX₀]
  have hpow := Real.rpow_le_rpow hU.le hUprod (show 0 ≤ D + 2 by positivity)
  rw [Real.mul_rpow (show 0 ≤ X + 1 by positivity) (show 0 ≤ 2 + |z.im| by positivity)] at hpow
  calc
    traceNorm ⟨R * V - R, h⟩ ≤
        ‖z - (c₀ : ℂ)‖ * (Real.exp (D * (1 + Real.log U)) *
          (1 + ‖(c₀ : ℂ) - d‖ * ((5 : ℝ) - 2)⁻¹)) * T := ht
    _ ≤ (A₁ * U) * (Real.exp (D * (1 + Real.log U)) * (A₂ * U)) * T := by
      apply mul_le_mul_of_nonneg_right _ hT
      exact mul_le_mul hnorm₁ (mul_le_mul_of_nonneg_left hnorm₂ (Real.exp_nonneg _))
        (by positivity) (by dsimp only [A₁]; positivity)
    _ = A * U ^ (D + 2) := by
      rw [hexp, Real.rpow_add hU D 2, Real.rpow_two U]
      dsimp only [A]
      ring
    _ ≤ A * (X + 1) ^ (D + 2) * (2 + |z.im|) ^ (D + 2) :=
      (mul_le_mul_of_nonneg_left hpow hA).trans_eq (by ring)

set_option maxHeartbeats 3500000 in
open scoped Ring FourierTransform _root_.SchwartzMap in
/-- The positive-time test action on the fixed-type narrowing kernel is nuclear,
and its trace sums the time profiles of the actual omitted Mellin jets. -/
theorem hasSum_omittedMellinRows_fixed_type_radialOrbit
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (σ : ℝ) (hσ : 2 < σ) (g : 𝓢(ℝ, ℂ)) (hg₀ : g 0 = 0) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    ∃ A : nuclearEndomorphisms K,
      (∀ x : K, (A.val x : Q[F; a, hb, hs]) =
        ∫ t in Ioi (0 : ℝ), g t • orbitLaplaceIntegrand
          (fun t ↦ ρ[F; a, hb, hs] (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd t))))
          (σ : ℂ) (x : Q[F; a, hb, hs]) t) ∧
      HasSum (fun j : O ↦ ∫ t in Ioi (0 : ℝ), g t * Complex.exp ((w j - (σ : ℂ)) * (t : ℂ)))
        (hilbertTrace A) := by
  intro K O w
  let c : ℝ := 3
  have hc : 2 < c := by norm_num [c]
  have hc' : 2 < (c : ℂ).re := by simpa using hc
  let R := spectralWidthFixedTypeKernelLaplace a hα hb hs I J hI hJ τ hτ ω (c : ℂ) hc'
  have hR : IsNuclearOperator (R.comp R) :=
    (spectralWidthFixedTypeKernelLaplace_hilbertSchmidt_nuclear_sq
      a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw c hc).2
  let T : nuclearEndomorphisms K := ⟨R.comp R, hR⟩
  let reg (z : ℂ) := traceRightMulNuclear T (((c : ℂ) - z) • (1 + (z - (c : ℂ)) • R)⁻¹ʳ)
  obtain ⟨A, hA, _, htrace⟩ :=
    hilbertTrace_spectralWidthFixedTypeKernel_of_weighted_radial_orbit
      a hα hb hs I J hI hJ τ hτ ω σ hσ (c : ℂ) hc' g hg₀ hR
  refine ⟨A, hA, ?_⟩
  have hstrip (j : O) : |(w j).re| ≤ (1 / 2 : ℝ) := by
    rw [abs_le]
    simpa [w, Complex.add_re, Complex.mul_re] using (j.val.mem_strip_order_pos hb).1
  have hheight : Summable (fun j : O ↦ 1 / (1 + |(w j).im|) ^ 2) :=
    summable_omittedMellinRows_fixed_type_inv_height_sq a hα hαβ χ ω
  let : Countable (SpectralStripJetIndex χ a (1 / 2) 3) :=
    spectralStripJet_countable χ a (1 / 2) 3
  let : Countable O := inferInstanceAs (Countable {j : SpectralStripJetIndex χ a (1 / 2) 3 //
    j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)})
  have hpoint (y : ℝ) :
      HasSum (fun j : O ↦ (fourierLaplaceLine σ y - w j)⁻¹ - ((c : ℂ) - w j)⁻¹)
        (reg (fourierLaplaceLine σ y)) := by
    let z := fourierLaplaceLine σ y
    let V : K →L[ℂ] K := (1 + (z - (c : ℂ)) • R)⁻¹ʳ
    have hsep (j : O) : z ≠ w j := by
      intro e
      have he : σ = (w j).re := congrArg Complex.re e
      linarith [(abs_le.mp (hstrip j)).2]
    obtain ⟨hD, hsum⟩ := spectralWidthFixedTypeKernelLaplace_regularizedTrace_hasSum
      a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw c hc z hsep
    have hunit : IsUnit (1 + (z - (c : ℂ)) • R) :=
      (spectralWidthFixedTypeKernelLaplace_fixed_center_continuation
        a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw (c : ℂ) hc').1 z hsep
    have hfac := mul_resolvent_shift_inverse_sub_eq R (c : ℂ) z hunit
    have heq : (⟨R * V - R, hD⟩ : nuclearEndomorphisms K) =
        ⟨T.val * (((c : ℂ) - z) • V), mul_mem_nuclearEndomorphisms_right _ T⟩ :=
      Subtype.ext hfac
    change HasSum (fun j : O ↦ (z - w j)⁻¹ - ((c : ℂ) - w j)⁻¹) (reg z)
    rw [show reg z = traceRightMulNuclear T (((c : ℂ) - z) • V) by rfl,
      traceRightMulNuclear_apply, ← heq]
    exact hsum
  have hsum := hasSum_integral_fourierInv_mul_regularizedJets w hstrip hheight c σ hc hσ g hg₀
  change hilbertTrace A = (∫ y, (𝓕⁻ g) y * reg (fourierLaplaceLine σ y)) at htrace
  have heq : (∫ y : ℝ, ∑' j : O, (𝓕⁻ g) y *
      ((fourierLaplaceLine σ y - w j)⁻¹ - ((c : ℂ) - w j)⁻¹)) =
        ∫ y : ℝ, (𝓕⁻ g) y * reg (fourierLaplaceLine σ y) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ((hpoint y).mul_left ((𝓕⁻ g) y)).tsum_eq)
  exact (heq.trans htrace.symm) ▸ hsum

set_option maxHeartbeats 3500000 in
open scoped _root_.SchwartzMap in
/-- For a test supported at norm greater than one, the actual quotient
convolution on the fixed-type narrowing kernel has trace given by the Mellin
samples of the omitted jets, each counted in its admitted wide order. -/
theorem hasSum_omittedMellinRows_fixed_type_spectralConvolution
    (a : ℝ) {α : ℝ} (hα : 0 ≤ α) (hαβ : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (I : W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; α, 3])
    (J : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hα, hs])
    (hI : ∀ x, (I x : C[F] → ℂ) =ᵐ[ν[F; α, 3]] (x : C[F] → ℂ))
    (hJ : ∀ x, J (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hα, hs].mkQ (I x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (Ln : SpectralStripJetIndex χ a α 3 → StrongDual ℂ Q[F; a, hα, hs])
    (Lw : SpectralStripJetIndex χ a (1 / 2) 3 → StrongDual ℂ Q[F; a, hb, hs])
    (hn : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hα) hs (Ln j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hw : ∀ j, spectralSobolevDualEmbedding F a (neg_le_self hb) hs (Lw j) =
      (spectralStripJet_memLp χ hb hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (xw : SpectralStripJetIndex χ a (1 / 2) 3 → Q[F; a, hb, hs])
    (hBw : IsSpectralMarkushevichBasis xw Lw)
    (φ : BruhatCompactSupport C[F])
    (hφ : ∀ x : C[F], Real.log (((ideleClassNorm F x).val : ℝ≥0) : ℝ) ≤ 0 → φ.val x = 0) :
    let K := spectralWidthFixedTypeKernel a hα hb hs J ω
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ hα hαβ)}
    let w := fun j : O ↦ zshift[j.val.val.2.1, j.val.val.2.2.1]
    ∃ A : nuclearEndomorphisms K,
      (∀ x : K, (A.val x : Q[F; a, hb, hs]) =
        spectralConvolution (F := F) a (neg_le_self hb) hs φ x.val) ∧
      HasSum (fun j : O ↦ modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist (χ ω) (w j))) (hilbertTrace A) ∧
      ∃ hC : IsNuclearOperator
          (spectralConvolution (F := F) a (neg_le_self hb) hs φ * K.starProjection),
        hilbertTrace ⟨spectralConvolution (F := F) a (neg_le_self hb) hs φ * K.starProjection,
          hC⟩ = hilbertTrace A := by
  intro K O w
  obtain ⟨Φ, hdecay, hΦ, haction, hmellin⟩ :=
    exists_spectralConvolution_radialProfile a hb hs τ hτ χ hχ ω hτχ φ
  have hzero (t : ℝ) (ht : t ≤ 0) : Φ t = 0 := by
    rw [hΦ t]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    change φ.val (widthRadialClass τ t * (u : C[F])) * (χ ω (u : C[F]) : ℂ) = 0
    rw [hφ _ (by rw [log_norm_widthRadialClass_mul_normOne τ hτ t u]; exact ht), zero_mul]
  let σ : ℝ := 3
  have hσ : 2 < σ := by norm_num [σ]
  obtain ⟨g, hg⟩ := (forwardSemiExponentialDecay_iff_weighted_schwartz Φ).mp hdecay.1
    σ (by linarith)
  change ∀ t : ℝ, g t = (Real.exp (σ * t) : ℂ) * Φ t at hg
  have hg₀ : g 0 = 0 := by rw [hg 0, hzero 0 le_rfl, mul_zero]
  obtain ⟨A, hA, hsum⟩ := hasSum_omittedMellinRows_fixed_type_radialOrbit
    a hα hαβ hb hs I J hI hJ τ hτ χ hχ ω hτχ Ln Lw hn hw xw hBw σ hσ g hg₀
  have htilt (t : ℝ) (z : ℂ) :
      g t * Complex.exp ((z - (σ : ℂ)) * (t : ℂ)) =
        Φ t * Complex.exp (z * (t : ℂ)) := by
    rw [hg t, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm (_ : ℂ) (Φ t),
      mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hAeq (x : K) : (A.val x : Q[F; a, hb, hs]) =
      spectralConvolution (F := F) a (neg_le_self hb) hs φ x.val := by
    have hrestrict : (∫ t in Ioi (0 : ℝ), Φ t • ρ[F; a, hb, hs] (widthRadialClass τ t) x.val) =
        ∫ t : ℝ, Φ t • ρ[F; a, hb, hs] (widthRadialClass τ t) x.val :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [hzero t (not_lt.mp ht), zero_smul]
    calc
      _ = ∫ t in Ioi (0 : ℝ), Φ t • ρ[F; a, hb, hs] (widthRadialClass τ t) x.val := by
        rw [hA x]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        have harg : -((σ : ℂ) * (t : ℂ)) = (0 - (σ : ℂ)) * (t : ℂ) := by
          rw [zero_sub, neg_mul]
        change g t • (Complex.exp (-((σ : ℂ) * (t : ℂ))) •
          ρ[F; a, hb, hs] (widthRadialClass τ t) x.val) =
            Φ t • ρ[F; a, hb, hs] (widthRadialClass τ t) x.val
        rw [smul_smul, harg, htilt t 0, zero_mul, Complex.exp_zero, mul_one]
      _ = _ := hrestrict.trans (haction x.val x.property.2).symm
  refine ⟨A, hAeq, ?_, hilbertTrace_mul_starProjection_eq_nuclearRestriction K _ A hAeq⟩
  have heq (j : O) : (∫ t in Ioi (0 : ℝ), g t *
      Complex.exp ((w j - (σ : ℂ)) * (t : ℂ))) =
    modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist (χ ω) (w j)) := by
    rw [hmellin (w j)]
    calc
      _ = ∫ t in Ioi (0 : ℝ), Φ t * Complex.exp (w j * (t : ℂ)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t ↦ htilt t (w j))
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [hzero t (not_lt.mp ht), zero_mul]
  exact (funext heq) ▸ hsum

set_option maxHeartbeats 2500000 in
open Filter in
open scoped Topology in
/-- For the actual fixed-type quotient traces, the error of width approximation
after radial translation and exponential normalization tends to zero uniformly
for all nonnegative translation times. The exterior Mellin sum counts the
orders admitted at the fixed wide width, including both target edges. -/
theorem tendsto_normalized_fixedWideKernel_translated_trace_error
    {ι : Type*} [Preorder ι] (a : ℝ) {α : ℝ} (hα : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (width : ι → ℝ) (hpos : ∀ i, 0 ≤ width i) (hlt : ∀ i, width i < α)
    (hmono : Monotone width) (hcofinal : ∀ b < α, ∃ i, b < width i)
    (I : ∀ i, W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; width i, 3])
    (J : ∀ i, Q[F; a, hb, hs] →L[ℂ] Q[F; a, hpos i, hs])
    (hI : ∀ i x, (I i x : C[F] → ℂ) =ᵐ[ν[F; width i, 3]] (x : C[F] → ℂ))
    (hJ : ∀ i x, J i (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hpos i, hs].mkQ (I i x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (φ : BruhatCompactSupport C[F])
    (hφ : ∀ x : C[F], Real.log (((ideleClassNorm F x).val : ℝ≥0) : ℝ) ≤ 0 → φ.val x = 0) :
    let W := {j : SpectralStripJetIndex χ a (1 / 2) 3 // j.val.1 = ω}
    let w (j : W) := zshift[j.val.val.2.1, j.val.val.2.2.1]
    let q (j : W) := modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist (χ ω) (w j))
    let omitted (i : ι) : Set W := {j | j.val ∉ Set.range
      (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlt i).trans hα))}
    let exterior : Set W := {j | α ≤ |j.val.val.2.1|}
    let shell (i : ι) := omitted i \ exterior
    let mass (i : ι) := ∑' j : shell i, ‖q j.val‖
    let K (i : ι) := spectralWidthFixedTypeKernel a (hpos i) hb hs (J i) ω
    let C : nuclearEndomorphisms (Q[F; a, hb, hs]) :=
      ⟨spectralConvolution (F := F) a (neg_le_self hb) hs φ,
        spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) a hb hs φ⟩
    let U (L : ℝ) := spectralWidthQuotientTranslation (F := F) a hb hs
      (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd L)))
    let trace (i : ι) (L : ℝ) :=
      traceRightMulNuclear
        ⟨C.val * (K i).starProjection, mul_mem_nuclearEndomorphisms_right _ C⟩ (U L)
    let sample (L : ℝ) (j : W) := Complex.exp ((w j - (α : ℂ)) * (L : ℂ)) * q j
    Tendsto mass atTop (𝓝 0) ∧ ∀ i (L : ℝ), 0 ≤ L →
      ‖(Real.exp (-α * L) : ℂ) * trace i L - (∑' j : exterior, sample L j.val)‖ ≤ mass i := by
  classical
  intro W w q omitted exterior shell mass K C U trace sample
  have hq : Summable (fun j : W ↦ ‖q j‖) :=
    summable_norm_wideMellinRows_fixed_type_samples a χ ω φ
  obtain ⟨hmass, hbound⟩ :=
    tendsto_normalized_fixedWideOmittedRows_width_error hα χ ω width hpos hlt hmono hcofinal q hq
  refine ⟨hmass, fun i L hL ↦ ?_⟩
  let r := widthRadialClass τ L
  obtain ⟨ψ, hψ⟩ := kernelLocalization_exists_translate r φ
  have hψ₀ (x : C[F]) (hx : Real.log (((ideleClassNorm F x).val : ℝ≥0) : ℝ) ≤ 0) :
      ψ.val x = 0 := by
    rw [hψ]
    apply hφ
    have hh := kernelLocalization_log_mul r (r⁻¹ * x)
    change Real.log (((ideleClassNorm F (r * (r⁻¹ * x))).val : ℝ≥0) : ℝ) =
      Real.log (((ideleClassNorm F r).val : ℝ≥0) : ℝ) +
      Real.log (((ideleClassNorm F (r⁻¹ * x)).val : ℝ≥0) : ℝ) at hh
    rw [mul_inv_cancel_left, show Real.log (((ideleClassNorm F r).val : ℝ≥0) : ℝ) = L from
      log_module_widthRadialClass τ hτ L] at hh
    linarith only [hh, hx, hL]
  obtain ⟨xw, Lw, hBw, hw⟩ := (spectralStripMarkushevichBasis (a := a) χ hχ hb hs).2
  obtain ⟨_, Ln, _, hn⟩ := (spectralStripMarkushevichBasis (a := a) χ hχ (hpos i) hs).2
  obtain ⟨D, _, hD, hCψ, htraceψ⟩ := hasSum_omittedMellinRows_fixed_type_spectralConvolution
    a (hpos i) ((hlt i).trans hα) hb hs (I i) (J i) (hI i) (hJ i) τ hτ χ hχ ω hτχ
    Ln Lw hn hw xw hBw ψ hψ₀
  let N : nuclearEndomorphisms (Q[F; a, hb, hs]) :=
    ⟨C.val * (K i).starProjection, mul_mem_nuclearEndomorphisms_right _ C⟩
  have haction : spectralConvolution (F := F) a (neg_le_self hb) hs ψ = U L * C.val :=
    spectralSobolevQuotient_convolution_translate a hb hs r φ ψ hψ
  have htrace : trace i L = hilbertTrace D := by
    rw [← htraceψ]
    change traceRightMulNuclear N (U L) = _
    calc
      _ = hilbertTrace ⟨U L * N.val, mul_mem_nuclearEndomorphisms_left (U L) N⟩ :=
        (traceRightMulNuclear_apply N (U L)).trans (spectralRestriction_cyclic (U L) N).symm
      _ = _ := congrArg hilbertTrace (Subtype.ext (by
        change U L * (C.val * (K i).starProjection) =
          spectralConvolution (F := F) a (neg_le_self hb) hs ψ * (K i).starProjection
        rw [haction, mul_assoc]))
  let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
    j.val.1 = ω ∧ j ∉ Set.range (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlt i).trans hα))}
  let e : omitted i ≃ O :=
    ⟨fun j ↦ ⟨j.val.val, j.val.property, j.property⟩,
      fun j ↦ ⟨⟨j.val, j.property.1⟩, j.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hscale (z : ℂ) : (Real.exp (-α * L) : ℂ) * Complex.exp (z * (L : ℂ)) =
      Complex.exp ((z - (α : ℂ)) * (L : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hrowsO : HasSum (fun j : O ↦ sample L ⟨j.val, j.property.1⟩)
      ((Real.exp (-α * L) : ℂ) * hilbertTrace D) := by
    refine (hD.mul_left (Real.exp (-α * L) : ℂ)).congr_fun fun j ↦ ?_
    let k : W := ⟨j.val, j.property.1⟩
    change sample L k = (Real.exp (-α * L) : ℂ) * modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) ψ.val
      (ideleClassNormTwist (χ ω) (w k))
    rw [modulatedFourierMellin_radial_translate τ hτ (χ ω) hτχ φ ψ L hψ (w k),
      ← mul_assoc, hscale]
  have hrows : HasSum (fun j : omitted i ↦ sample L j.val)
      ((Real.exp (-α * L) : ℂ) * trace i L) := by
    rw [htrace]
    exact e.hasSum_iff.mpr hrowsO
  have herr : ‖(∑' j : omitted i, sample L j.val) -
      (∑' j : exterior, sample L j.val)‖ ≤ mass i := hbound i L hL
  rwa [hrows.tsum_eq] at herr

set_option maxHeartbeats 7500000 in
open Filter in
open scoped Topology in
/-- For a positive-time test, the actual wide ambient aperture traces have a
joint cofinal limit given by the fixed-type Mellin jets on the complement of
the open target strip. Both target edges are included. -/
theorem exists_modulatedAperture_exteriorMellinRows_trace_tendsto
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (a : ℝ) {α : ℝ} (hα : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (width : ι → ℝ) (hwidth : Monotone width) (hpos : ∀ i, 0 ≤ width i)
    (hlt : ∀ i, width i < α) (hcofinal : ∀ b < α, ∃ i, b < width i)
    (I : ∀ i, W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; width i, 3])
    (J : ∀ i, Q[F; a, hb, hs] →L[ℂ] Q[F; a, hpos i, hs])
    (hI : ∀ i x, (I i x : C[F] → ℂ) =ᵐ[ν[F; width i, 3]] (x : C[F] → ℂ))
    (hJ : ∀ i x, J i (Θ[F; a, hb, hs].mkQ x) = Θ[F; a, hpos i, hs].mkQ (I i x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1)
    (φ : BruhatCompactSupport C[F])
    (hφ : ∀ x : C[F], Real.log (((ideleClassNorm F x).val : ℝ≥0) : ℝ) ≤ 0 → φ.val x = 0)
    (ε : ℝ → ℝ) (ρ : ℝ → C[F] → ℝ)
    (hε : Tendsto (fun R ↦ ε R * R) atTop (𝓝 0))
    (hρ : ∀ᶠ R in atTop, IsModulatedCutoff m[F] R (ε R) (ρ R) ∧
      0 < R⁻¹ + ε R ∧ R⁻¹ + ε R < R - ε R) :
    let W := {j : SpectralStripJetIndex χ a (1 / 2) 3 // j.val.1 = ω}
    let q (j : W) := modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist (χ ω) (zshift[j.val.val.2.1, j.val.val.2.2.1]))
    let lift := spectralWidthQuotientOrthogonalLift (F := F) a hb hs
    let K (i : ι) := spectralWidthFixedTypeKernel a (hpos i) hb hs (J i) ω
    let C := spectralConvolution (F := F) a (neg_le_self hb) hs φ
    ∃ (S : ℂ) (tr : ι × ℝ → ℂ),
      HasSum (fun j : {j : W // α ≤ |j.val.val.2.1|} ↦ q j.val) S ∧
      (∀ i R (hcut : IsModulatedCutoff m[F] R (ε R) (ρ R)),
        ∃ B : nuclearEndomorphisms W[F; (1 / 2 : ℝ), 3],
          B.val = modulatedCutoffOperator m[F] ν[F; (1 / 2 : ℝ), 3] hcut *
            lift.comp ((C * (K i).starProjection).comp lift.adjoint) ∧
          tr (i, R) = hilbertTrace B) ∧
      Tendsto tr (atTop ×ˢ atTop) (𝓝 S) := by
  classical
  intro W q lift K C
  have hq : Summable (fun j ↦ ‖q j‖) :=
    summable_norm_wideMellinRows_fixed_type_samples a χ ω φ
  obtain ⟨xw, Lw, hBw, hw⟩ := (spectralStripMarkushevichBasis (a := a) χ hχ hb hs).2
  obtain ⟨I₀, J₀, _, hI₀, hJ₀, _, _, _⟩ :=
    exists_spectralSobolevQuotient_widthTransport (F := F) a (le_refl (0 : ℝ)) hb hs
  obtain ⟨_, L₀, _, hL₀⟩ :=
    (spectralStripMarkushevichBasis (a := a) χ hχ (le_refl (0 : ℝ)) hs).2
  obtain ⟨_, _, _, hC₀, _⟩ := hasSum_omittedMellinRows_fixed_type_spectralConvolution
    a (le_refl (0 : ℝ)) (by norm_num) hb hs I₀ J₀ hI₀ hJ₀ τ hτ χ hχ ω hτχ
    L₀ Lw hL₀ hw xw hBw φ hφ
  let K₀ := spectralWidthFixedTypeKernel a (le_refl (0 : ℝ)) hb hs J₀ ω
  let A : nuclearEndomorphisms (Q[F; a, hb, hs]) := ⟨C * K₀.starProjection, hC₀⟩
  let Kc (i : ι) : ClosedSubmodule ℂ (Q[F; a, hb, hs]) :=
    ⟨K i, isClosed_spectralWidthFixedTypeKernel a (hpos i) hb hs (J i) ω⟩
  let P (i : ι) := (Kc i).toSubmodule.starProjection
  let Plim := (⨅ i, Kc i).toSubmodule.starProjection
  let right (B : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hb, hs]) :
      nuclearEndomorphisms (Q[F; a, hb, hs]) :=
    ⟨A.val * B, mul_mem_nuclearEndomorphisms_right B A⟩
  let missing (i : ι) : Set W := {j | j.val ∉ Set.range
    (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlt i).trans hα))}
  obtain ⟨S, hS, hsum⟩ := hasSum_fixedWideOmittedRows_of_cofinalBelow hα χ ω width hpos hlt
    hwidth hcofinal q hq
  have hP (i : ι) : A.val * P i = C * (K i).starProjection := by
    have hK : K i ≤ K₀ := spectralWidthFixedTypeKernel_le_of_width_le a
      (le_refl (0 : ℝ)) (hpos i) hb (hpos i) hs I₀ (I i) J₀ (J i) hI₀ (hI i) hJ₀ (hJ i) ω
    change (C * K₀.starProjection) * (K i).starProjection = _
    rw [mul_assoc]
    congr 1
    ext x
    exact K₀.starProjection_eq_self_iff.mpr (hK ((K i).starProjection_apply_mem x))
  have htrace (i : ι) : (∑' j : missing i, q j.val) = hilbertTrace (right (P i)) := by
    obtain ⟨_, Ln, _, hn⟩ := (spectralStripMarkushevichBasis (a := a) χ hχ (hpos i) hs).2
    obtain ⟨D, _, hD, hC, hDC⟩ := hasSum_omittedMellinRows_fixed_type_spectralConvolution
      a (hpos i) ((hlt i).trans hα) hb hs (I i) (J i) (hI i) (hJ i) τ hτ χ hχ ω hτχ
      Ln Lw hn hw xw hBw φ hφ
    let O := {j : SpectralStripJetIndex χ a (1 / 2) 3 //
      j.val.1 = ω ∧ j ∉ Set.range
        (spectralStripJetIndex_widthEmbedding χ (hpos i) ((hlt i).trans hα))}
    let e : missing i ≃ O :=
      ⟨fun j ↦ ⟨j.val.val, j.val.property, j.property⟩,
        fun j ↦ ⟨⟨j.val, j.property.1⟩, j.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hD' : HasSum (fun j : missing i ↦ q j.val) (hilbertTrace D) :=
      e.hasSum_iff.mpr hD
    have hr : right (P i) = ⟨C * (K i).starProjection, hC⟩ := Subtype.ext (hP i)
    exact hD'.tsum_eq.trans (by rw [hr, hDC])
  have hstrong : Tendsto (fun i ↦ hilbertTrace (right (P i))) atTop
      (𝓝 (hilbertTrace (right Plim))) := by
    let M (_ : ι) : Q[F; a, hb, hs] →L[ℂ] Q[F; a, hb, hs] := 1
    have hM (x : Q[F; a, hb, hs]) : Tendsto (fun i ↦ M i x) atTop (𝓝 x) := by
      simpa only [M, one_apply_eq_self] using tendsto_const_nhds (x := x)
    have hnorm := tendsto_traceNorm_aperture_mul_spectralWidthKernel a hb hs width hwidth hpos
      I J hI hJ ω M 1 (fun _ ↦ ContinuousLinearMap.norm_id_le) hM A
    have hdiag : Tendsto (fun i : ι ↦ (i, i)) atTop
        ((atTop : Filter ι) ×ˢ (atTop : Filter ι)) := tendsto_id.prodMk tendsto_id
    have hright : Tendsto (fun i ↦ traceNorm (right (P i) - right Plim)) atTop (𝓝 0) := by
      refine (hnorm.comp hdiag).congr fun i ↦ ?_
      have hone : (⟨M i * (right (P i)).val,
          mul_mem_nuclearEndomorphisms_left (M i) (right (P i))⟩ :
          nuclearEndomorphisms (Q[F; a, hb, hs])) = right (P i) := Subtype.ext (one_mul _)
      change traceNorm (_ - right Plim) = _
      rw [hone]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hright
    obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := Q[F; a, hb, hs])
    rw [← htr (right (P i)), ← htr (right Plim), ← map_sub, htr]
    exact norm_hilbertTrace_le _
  have hlim : hilbertTrace (right Plim) = S :=
    tendsto_nhds_unique hstrong (hsum.congr htrace)
  obtain ⟨aperture, hagree, _, hN, _, haperture⟩ :=
    exists_modulatedAperture_spectralWidthKernel_trace_tendsto a hb hs width hwidth hpos
      I J hI hJ ω A ε ρ hε hρ
  let ambient (i : ι) := lift.comp ((right (P i)).val.comp lift.adjoint)
  let observed (p : ι × ℝ) : nuclearEndomorphisms W[F; (1 / 2 : ℝ), 3] :=
    ⟨aperture p.2 * ambient p.1, mul_mem_nuclearEndomorphisms_left (aperture p.2) ⟨_, hN p.1⟩⟩
  refine ⟨S, fun p ↦ hilbertTrace (observed p), hS, ?_, ?_⟩
  · intro i R hcut
    refine ⟨observed (i, R), ?_, rfl⟩
    change aperture R * lift.comp ((A.val * P i).comp lift.adjoint) = _
    rw [hagree R hcut, hP i]
  · rw [← hlim]
    exact haperture

set_option maxHeartbeats 3500000 in
/-- At center and wide half-width one half, the exterior jet samples of a
norm-section-normalized Hecke type group by zero into its exterior divisor sum.
There are no zeros on the two wide edges, so the order-three cutoff never
truncates a zero's multiplicity. The target edges are both included. -/
theorem hasSum_exteriorDivisor_fixed_type_of_wideMellinRows
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (ω : PontryaginDual (ideleClassNorm F).ker) (hτχ : ∀ t, χ ω (τ t) = 1)
    (φ : BruhatCompactSupport C[F]) (α : ℝ) {S : ℂ} :
    let W := {j : SpectralStripJetIndex χ (1 / 2) (1 / 2) 3 // j.val.1 = ω}
    let J := {j : W // α ≤ |j.val.val.2.1|}
    let q (j : W) := modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist (χ ω) (zshift[j.val.val.2.1, j.val.val.2.2.1]))
    let D : ℂ → ℤ := MeromorphicOn.divisor (continuedCompletedHeckeL (χ ω)) univ
    let Z := {z : ℂ // 0 < D z ∧ α ≤ |z.re - 1 / 2|}
    HasSum (fun j : J ↦ q j.val) S →
      HasSum (fun z : Z ↦ (D z.val : ℂ) *
        modulatedFourierMellin (m[F]) univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
          (ideleClassNormTwist (χ ω) (z.val - 1 / 2))) S := by
  intro W J q D Z hsum
  classical
  let Z₀ := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
    0 < MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.1.val) univ z.2 ∧
      (1 / 2 : ℝ) ≤ |z.2.re - 1 / 2|}
  have hWideEmpty : IsEmpty Z₀ :=
    (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
      (fun ψ _ ↦ traceFormula_exteriorZeros_of_half_le τ ψ (le_refl (1 / 2 : ℝ)))
  have hhalf (z : ℂ) (hz : 0 < D z) : |z.re - 1 / 2| < (1 / 2 : ℝ) :=
    lt_of_not_ge fun h ↦ @IsEmpty.false _ hWideEmpty ⟨(⟨χ ω, hτχ⟩, z), hz, h⟩
  have hD (z : ℂ) :
      D z = (meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) z).untop₀ :=
    MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec (χ ω)).1.meromorphicOn
      (Set.mem_univ z)
  let p (j : J) : ℂ := zshift[(1 / 2 : ℝ) + j.val.val.val.2.1, j.val.val.val.2.2.1]
  have hpRe (j : J) : (p j).re - 1 / 2 = j.val.val.val.2.1 := by
    simp [p, Complex.add_re, Complex.mul_re]
  have hmult (b : ℝ) (m : ℕ) : spectralStripMultiplicity (1 / 2) 3 b m ≤ m := by
    unfold spectralStripMultiplicity spectralBoundaryMultiplicity
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
    · exact Nat.zero_le _
  have hdeg (j : J) : j.val.val.val.2.2.2 < (D (p j)).toNat := by
    have hj := j.val.val.property
    change j.val.val.val.2.2.2 < spectralStripMultiplicity (1 / 2) 3 j.val.val.val.2.1
      (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.val.val.1)) (p j)).untop₀.toNat
      at hj
    rw [j.val.property, ← hD] at hj
    exact hj.trans_le (hmult _ _)
  have hpos (j : J) : 0 < D (p j) := by
    have hj := hdeg j
    omega
  let pack (j : J) : Σ z : Z, Fin (D z.val).toNat :=
    ⟨⟨p j, hpos j, by rw [hpRe]; exact j.property⟩,
      ⟨j.val.val.val.2.2.2, hdeg j⟩⟩
  have hpack : Bijective pack := by
    constructor
    · intro i j hij
      have hp : p i = p j :=
        congrArg (fun x : Σ z : Z, Fin (D z.val).toNat ↦ x.1.val) hij
      have hk : i.val.val.val.2.2.2 = j.val.val.val.2.2.2 :=
        congrArg (fun x : Σ z : Z, Fin (D z.val).toNat ↦ x.2.val) hij
      have hre : (1 / 2 : ℝ) + i.val.val.val.2.1 = (1 / 2 : ℝ) + j.val.val.val.2.1 := by
        simpa [p, Complex.add_re, Complex.mul_re] using congrArg Complex.re hp
      have him : i.val.val.val.2.2.1 = j.val.val.val.2.2.1 := by
        simpa [p, Complex.add_im, Complex.mul_im] using congrArg Complex.im hp
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (i.val.property.trans j.val.property.symm)
        (Prod.ext (add_left_cancel hre) (Prod.ext him hk))
    · rintro ⟨z, k⟩
      have hz : z.val.re - 1 / 2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
        abs_lt.mp (hhalf z.val z.property.1)
      have hzcoord : zshift[(1 / 2 : ℝ) + (z.val.re - 1 / 2), z.val.im] = z.val := by
        apply Complex.ext <;> simp
      let j₀ : SpectralStripJetIndex χ (1 / 2) (1 / 2) 3 :=
        ⟨(ω, z.val.re - 1 / 2, z.val.im, k.val), by
          change k.val < spectralStripMultiplicity (1 / 2) 3 (z.val.re - 1 / 2)
            (meromorphicOrderAt (continuedCompletedHeckeL (χ ω))
              (zshift[(1 / 2 : ℝ) + (z.val.re - 1 / 2), z.val.im])).untop₀.toNat
          rw [spectralStripMultiplicity_interior hz, hzcoord, ← hD]
          exact k.isLt⟩
      let j : J := ⟨⟨j₀, rfl⟩, z.property.2⟩
      refine ⟨j, ?_⟩
      have hpoint : (pack j).1 = z := Subtype.ext (show p j = z.val from hzcoord)
      exact Sigma.ext hpoint
        ((Fin.heq_ext_iff (congrArg (fun u : Z ↦ (D u.val).toNat) hpoint)).2 rfl)
  let e := Equiv.ofBijective pack hpack
  let sample (z : Z) := modulatedFourierMellin (m[F]) univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
    (ideleClassNormTwist (χ ω) (z.val - 1 / 2))
  have hsample (j : J) : sample (pack j).1 = q j.val := by
    have hshift : p j - (1 / 2 : ℂ) = zshift[j.val.val.val.2.1, j.val.val.val.2.2.1] := by
      dsimp [p]
      push_cast
      ring
    change modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist (χ ω) (p j - 1 / 2)) = q j.val
    rw [hshift]
  have hflat : HasSum (fun u : Σ z : Z, Fin (D z.val).toNat ↦ sample u.1) S := by
    apply (e.hasSum_iff).mp
    exact hsum.congr_fun hsample
  change HasSum (fun z : Z ↦ (D z.val : ℂ) * sample z) S
  refine hflat.sigma fun z ↦ ?_
  have hcast : ((D z.val).toNat : ℂ) = (D z.val : ℂ) := by
    rw [show ((D z.val).toNat : ℂ) = (((D z.val).toNat : ℤ) : ℂ) from rfl,
      Int.toNat_of_nonneg z.property.1.le]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
    using hasSum_fintype (fun _ : Fin (D z.val).toNat ↦ sample z)

local notation "fixedCharacterDivisor(" χ ", " z ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ z
local notation "fixedCharacterSites(" χ ", " P ")" =>
  {z : ℂ // 0 < fixedCharacterDivisor(χ, z) ∧ P z}

set_option maxHeartbeats 2000000 in
open Filter in
open scoped Topology ContDiff in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. For a fixed character, radial tests
supported above norm one detect every selected zero via translations on a half-line. -/
theorem isEmpty_fixedCharacterSelectedZeros_of_aboveOne_weighted_radial_hasSum
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C[F]) (hχ : ∀ t, χ (τ t) = 1) (P : ℂ → Prop)
    (weight : fixedCharacterSites(χ, P) → ℂ) (hweight : ∀ z, weight z ≠ 0)
    (hT : ∀ H : ℝ → ℂ, ContDiff ℝ (∞) H → HasCompactSupport H →
      (∀ x : ℝ, x ≤ 1 / 4 → H x = 0) →
      HasSum (fun z : fixedCharacterSites(χ, P) ↦ weight z *
        ∫ x : ℝ, H x * Complex.exp ((z.val - 1 / 2) * (x : ℂ))) 0) :
    IsEmpty fixedCharacterSites(χ, P) := by
  classical
  by_contra hne
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hne
  let w (z : fixedCharacterSites(χ, P)) : ℂ := z.val - 1 / 2
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let H₀ : ℝ → ℂ := fun x ↦ (β x : ℂ) * Complex.exp (-(w z₀ * x))
  have hH₀ : ContDiff ℝ (∞) H₀ :=
    (Complex.ofRealCLM.contDiff.comp β.contDiff).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff).neg)
  have hH₀c : HasCompactSupport H₀ :=
    (β.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hH₀left (x : ℝ) (hx : x ≤ 1 / 4) : H₀ x = 0 := by
    have hβ : β x = 0 := β.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      change (1 / 4 : ℝ) ≤ _
      linarith)
    simp [H₀, hβ]
  let K (z : ℂ) : ℂ := ∫ x : ℝ, H₀ x * Complex.exp (z * (x : ℂ))
  let b (z : fixedCharacterSites(χ, P)) : ℂ := weight z * K (w z)
  have hshift (y : ℝ) (z : ℂ) :
      (∫ x : ℝ, H₀ (x - y) * Complex.exp (z * (x : ℂ))) =
        K z * Complex.exp (z * (y : ℂ)) := by
    calc
      _ = ∫ x : ℝ, H₀ (x - y) * Complex.exp (z * (((x - y : ℝ) : ℂ) + y)) := by
        congr 1
        funext x
        push_cast
        ring_nf
      _ = ∫ x : ℝ, H₀ x * Complex.exp (z * (x + y)) :=
        integral_sub_right_eq_self (μ := volume)
          (fun x : ℝ ↦ H₀ x * Complex.exp (z * (x + y))) y
      _ = _ := by
        change _ = (∫ x : ℝ, H₀ x * Complex.exp (z * (x : ℂ))) *
          Complex.exp (z * (y : ℂ))
        rw [← integral_mul_const]
        congr 1
        funext x
        rw [mul_add, Complex.exp_add]
        exact (mul_assoc (H₀ x) _ _).symm
  have hsum (y : ℝ) (hy : 0 ≤ y) :
      HasSum (fun z : fixedCharacterSites(χ, P) ↦ b z * Complex.exp (w z * (y : ℂ))) 0 := by
    have h := hT (fun x ↦ H₀ (x - y)) (hH₀.comp (contDiff_id.sub contDiff_const))
      (hH₀c.comp_homeomorph (Homeomorph.subRight y))
      (fun x hx ↦ hH₀left _ (by linarith))
    have ht : (fun z : fixedCharacterSites(χ, P) ↦ weight z *
        ∫ x : ℝ, H₀ (x - y) * Complex.exp ((z.val - 1 / 2) * (x : ℂ))) =
        fun z ↦ b z * Complex.exp (w z * (y : ℂ)) := by
      funext z
      change weight z * (∫ x : ℝ, H₀ (x - y) * Complex.exp (w z * (x : ℂ))) =
        (weight z * K (w z)) * Complex.exp (w z * (y : ℂ))
      rw [hshift, mul_assoc]
    exact ht ▸ h
  have hw : Injective w := fun j k h ↦ Subtype.ext (sub_left_inj.mp h)
  have hdisc (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, u ∉ Set.range w := by
    have hdiv := (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ)
      univ).eq_zero_codiscreteWithin
    have hz := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hdiv)
      (z + 1 / 2) (mem_univ _)
    rw [compl_univ, union_empty] at hz
    have ht : Tendsto (fun u : ℂ ↦ u + 1 / 2) (𝓝[≠] z) (𝓝[≠] (z + 1 / 2)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact fun h' ↦ hu (add_right_cancel h')
    filter_upwards [ht.eventually hz] with u hu
    rintro ⟨j, rfl⟩
    change fixedCharacterDivisor(χ, w j + 1 / 2) = 0 at hu
    have hj := j.property.1
    change fixedCharacterDivisor(χ, j.val) > 0 at hj
    rw [show w j + 1 / 2 = j.val by exact sub_add_cancel _ _] at hu
    exact hj.ne' hu
  have hempty : IsEmpty
      {z : {χ' : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, χ' (τ t) = 1} × ℂ //
        0 < fixedCharacterDivisor(z.1.val, z.2) ∧ (1 / 2 : ℝ) ≤ |z.2.re - 1 / 2|} :=
    (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
      (fun φ _ ↦ traceFormula_exteriorZeros_of_half_le τ φ le_rfl)
  have hre (z : fixedCharacterSites(χ, P)) : (w z).re ≤ 1 / 2 := by
    change (z.val - 1 / 2).re ≤ 1 / 2
    rw [Complex.sub_re]
    norm_num
    have hz : |z.val.re - 1 / 2| < (1 / 2 : ℝ) :=
      lt_of_not_ge (fun h ↦ @IsEmpty.false _ hempty
        ⟨(⟨χ, hχ⟩, z.val), z.property.1, h⟩)
    linarith only [(abs_lt.mp hz).2]
  have hb : Summable b := by
    simpa using (hsum 0 le_rfl).summable
  have hzero := eq_zero_of_hasSum_exp_eq_zero w b hw hdisc hre hb hsum z₀
  have hK : K (w z₀) = ((∫ x, β x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change (β x : ℂ) * Complex.exp (-(w z₀ * x)) * Complex.exp (w z₀ * x) = (β x : ℂ)
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  exact mul_ne_zero (hweight z₀)
    (by rw [hK]; exact Complex.ofReal_ne_zero.mpr β.integral_pos.ne') hzero

private def polarFreeRadialProfile (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Complex.exp (1 / 2) + Complex.exp (-(1 / 2))) * H (x - 1) - H (x - 2) - H x

private def polarFreeRadialMultiplier (z : ℂ) : ℂ :=
  -((Complex.exp z - Complex.exp (1 / 2)) * (Complex.exp z - Complex.exp (-(1 / 2))))

open scoped ContDiff in
private theorem integral_polarFreeRadialProfile (H : ℝ → ℂ) (hH : ContDiff ℝ (∞) H)
    (hHc : HasCompactSupport H) (z : ℂ) :
    (∫ x : ℝ, polarFreeRadialProfile H x * Complex.exp (z * (x : ℂ))) =
      polarFreeRadialMultiplier z * ∫ x : ℝ, H x * Complex.exp (z * (x : ℂ)) := by
  let E (x : ℝ) : ℂ := Complex.exp (z * (x : ℂ))
  let V (y : ℝ) : ℝ → ℂ := fun x ↦ H (x - y) * E x
  let c : ℂ := Complex.exp (1 / 2) + Complex.exp (-(1 / 2))
  have hE : Continuous E := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hV (y : ℝ) : Integrable (V y) :=
    ((hH.continuous.comp (continuous_id.sub continuous_const)).mul hE).integrable_of_hasCompactSupport
      ((hHc.comp_homeomorph (Homeomorph.subRight y)).mul_right)
  have hshift (y : ℝ) : ∫ x, V y x = (∫ x : ℝ, H x * E x) * Complex.exp (z * y) := by
    calc
      _ = ∫ x : ℝ, H (x - y) * Complex.exp (z * (((x - y : ℝ) : ℂ) + y)) := by
        congr 1
        funext x
        simp [V, E]
      _ = ∫ x : ℝ, H x * Complex.exp (z * (x + y)) :=
        integral_sub_right_eq_self (μ := volume)
          (fun x : ℝ ↦ H x * Complex.exp (z * (x + y))) y
      _ = _ := by
        rw [← integral_mul_const]
        congr 1
        funext x
        simp only [E, mul_add, Complex.exp_add, mul_assoc]
  have hsplit : (fun x : ℝ ↦ polarFreeRadialProfile H x * E x) =
      fun x ↦ c * V 1 x - V 2 x - V 0 x := by
    funext x
    simp only [polarFreeRadialProfile, c, V, sub_zero, sub_mul, mul_assoc]
  have hsub₁ : (∫ x, c * V 1 x - V 2 x) = (∫ x, c * V 1 x) - ∫ x, V 2 x :=
    integral_sub ((hV 1).const_mul c) (hV 2)
  have hsub₂ : (∫ x, c * V 1 x - V 2 x - V 0 x) =
      (∫ x, c * V 1 x - V 2 x) - ∫ x, V 0 x :=
    integral_sub (((hV 1).const_mul c).sub (hV 2)) (hV 0)
  have hzero : (∫ x, V 0 x) = ∫ x, H x * E x := by simp only [V, sub_zero]
  change (∫ x : ℝ, polarFreeRadialProfile H x * E x) = _
  rw [hsplit, hsub₂, hsub₁, integral_const_mul, hshift 1, hshift 2, hzero]
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, mul_one, polarFreeRadialMultiplier, c, E]
  rw [mul_two z, Complex.exp_add]
  have hprod : Complex.exp (1 / 2 : ℂ) * Complex.exp (-(1 / 2 : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (∫ x : ℝ, H x * Complex.exp (z * (x : ℂ))) * hprod

open Filter in
open scoped Topology ContDiff in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. Above-one radial profiles with both
polar Mellin samples zero still detect every selected zero for a fixed Hecke
type. A linear combination of translates by nonnegative times removes the two
polar samples and multiplies every sample in the open critical strip by a
nonzero scalar. -/
theorem isEmpty_fixedCharacterSelectedZeros_of_aboveOne_polarFree_radial_hasSum
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C[F]) (hχ : ∀ t, χ (τ t) = 1) (P : ℂ → Prop)
    (weight : fixedCharacterSites(χ, P) → ℂ) (hweight : ∀ z, weight z ≠ 0)
    (hT : ∀ H : ℝ → ℂ, ContDiff ℝ (∞) H → HasCompactSupport H →
      (∀ x : ℝ, x ≤ 1 / 4 → H x = 0) →
      (∫ x : ℝ, H x * Complex.exp ((1 / 2 : ℂ) * (x : ℂ))) = 0 →
      (∫ x : ℝ, H x * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ))) = 0 →
      HasSum (fun z : fixedCharacterSites(χ, P) ↦ weight z *
        ∫ x : ℝ, H x * Complex.exp ((z.val - 1 / 2) * (x : ℂ))) 0) :
    IsEmpty fixedCharacterSites(χ, P) := by
  let hempty := (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
    (fun φ _ ↦ traceFormula_exteriorZeros_of_half_le τ φ le_rfl)
  have hstrip (z : fixedCharacterSites(χ, P)) : |z.val.re - 1 / 2| < (1 / 2 : ℝ) :=
    lt_of_not_ge (fun hz ↦ @IsEmpty.false _ hempty
      ⟨(⟨χ, hχ⟩, z.val), z.property.1, hz⟩)
  have hmult (z : fixedCharacterSites(χ, P)) : polarFreeRadialMultiplier (z.val - 1 / 2) ≠ 0 := by
    rw [polarFreeRadialMultiplier, neg_ne_zero, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]
    have hre (w : ℂ) (hw : Complex.exp (z.val - 1 / 2) = Complex.exp w) :
        (z.val - (1 / 2 : ℂ)).re = w.re :=
      Real.exp_injective (by simpa only [Complex.norm_exp] using congrArg (fun u : ℂ ↦ ‖u‖) hw)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hstrip z)
    constructor <;> intro h <;> have hn := hre _ h <;> norm_num [Complex.sub_re] at hn <;> linarith
  refine isEmpty_fixedCharacterSelectedZeros_of_aboveOne_weighted_radial_hasSum τ hτ χ hχ P
    (fun z ↦ weight z * polarFreeRadialMultiplier (z.val - 1 / 2))
    (fun z ↦ mul_ne_zero (hweight z) (hmult z)) ?_
  intro H hH hHc hleft
  have hshiftCont (d : ℝ) : ContDiff ℝ (∞) (fun x ↦ H (x - d)) :=
    hH.comp (contDiff_id.sub contDiff_const)
  have hshiftCompact (d : ℝ) : HasCompactSupport (fun x ↦ H (x - d)) :=
    hHc.comp_homeomorph (Homeomorph.subRight d)
  have hG : ContDiff ℝ (∞) (polarFreeRadialProfile H) :=
    ((contDiff_const.mul (hshiftCont 1)).sub (hshiftCont 2)).sub hH
  have hGc : HasCompactSupport (polarFreeRadialProfile H) :=
    (((hshiftCompact 1).mul_left).sub (hshiftCompact 2)).sub hHc
  have hGleft (x : ℝ) (hx : x ≤ 1 / 4) : polarFreeRadialProfile H x = 0 := by
    simp [polarFreeRadialProfile, hleft x hx, hleft (x - 1) (by linarith),
      hleft (x - 2) (by linarith)]
  have hplus : (∫ x : ℝ, polarFreeRadialProfile H x * Complex.exp ((1 / 2 : ℂ) * (x : ℂ))) = 0 := by
    rw [integral_polarFreeRadialProfile H hH hHc]
    simp [polarFreeRadialMultiplier]
  have hminus : (∫ x : ℝ, polarFreeRadialProfile H x * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ))) = 0 := by
    rw [integral_polarFreeRadialProfile H hH hHc]
    simp [polarFreeRadialMultiplier]
  refine (hT _ hG hGc hGleft hplus hminus).congr_fun ?_
  intro z
  rw [integral_polarFreeRadialProfile H hH hHc, mul_assoc]

/-- The Mellin normalization used for the existing above-one probes holds for
any Bruhat test with the indicated pointwise character and radial profile. -/
private theorem characterNormTest_mellin_of_representation
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (η : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ η (τ t) = 1)
    (H : ℝ → ℂ) (φ : BruhatCompactSupport C[F])
    (hφ : ∀ g : C[F], φ.val g =
      (((χ η)⁻¹) g : ℂ) * H (Real.log (((ideleClassNorm F g).val : ℝ≥0) : ℝ))) :
    ∀ z : ℂ, modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist (χ η) z) =
        (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ) *
          ∫ t : ℝ, H t * Complex.exp (z * (t : ℂ)) := by
  obtain ⟨Φ, _, hΦ, _, hmellin⟩ := exists_spectralConvolution_radialProfile
    (1 / 2) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (3 : ℝ))
    τ hτ χ hχ η hτχ φ
  let V : ℂ := ((normOneIdeleClassTamagawaMeasure F) univ).toReal
  have hprofile (t : ℝ) : Φ t = V * H t := by
    rw [hΦ t]
    change (∫ u : (ideleClassNorm F).ker,
      φ.val (widthRadialClass τ t * (u : C[F])) * (χ η (u : C[F]) : ℂ)
        ∂normOneIdeleClassTamagawaMeasure F) = _
    calc
      _ = ∫ _ : (ideleClassNorm F).ker, H t ∂normOneIdeleClassTamagawaMeasure F := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        have hχrad : χ η (widthRadialClass τ t) = 1 := hτχ _
        have hχu : χ η (widthRadialClass τ t * (u : C[F])) = χ η (u : C[F]) := by
          rw [map_mul, hχrad, one_mul]
        change φ.val (widthRadialClass τ t * (u : C[F])) *
          (χ η (u : C[F]) : ℂ) = H t
        rw [hφ, log_norm_widthRadialClass_mul_normOne τ hτ t u]
        change (((χ η (widthRadialClass τ t * (u : C[F])))⁻¹ : Circle) : ℂ) *
          H t * (χ η (u : C[F]) : ℂ) = H t
        rw [hχu, Circle.coe_inv, mul_right_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
      _ = _ := by simp only [integral_const, measureReal_def, Complex.real_smul, V]
  intro z
  rw [hmellin z]
  simp_rw [hprofile, mul_assoc]
  exact integral_const_mul _ _

open scoped ContDiff in
/-- An inverse-character logarithmic probe is a positive-time Bruhat test,
and its fixed-character Mellin transform is the radial transform times the
Tamagawa volume of the norm-one classes. -/
private theorem exists_aboveOne_characterNormTest_mellin
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (η : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ η (τ t) = 1)
    (H : ℝ → ℂ) (hH : ContDiff ℝ (∞) H) (hHc : HasCompactSupport H)
    (hH₀ : ∀ x : ℝ, x ≤ 1 / 4 → H x = 0) :
    ∃ φ : BruhatCompactSupport C[F],
      (∀ g : C[F], Real.log (((ideleClassNorm F g).val : ℝ≥0) : ℝ) ≤ 1 / 4 → φ.val g = 0) ∧
      ∀ z : ℂ, modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist (χ η) z) =
          (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ) *
            ∫ t : ℝ, H t * Complex.exp (z * (t : ℂ)) := by
  obtain ⟨φ, hφ⟩ := exists_characterNormTest (F := F) (χ η)⁻¹ H hH hHc
  exact ⟨φ, fun g hg ↦ by rw [hφ g, hH₀ _ hg, mul_zero],
    characterNormTest_mellin_of_representation τ hτ χ hχ η hτχ H φ hφ⟩

private theorem normOneClassVolume_complex_ne_zero :
    (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ) ≠ 0 := by
  have hvol := normOneIdeleClassTamagawaMeasure_volume (F := F)
  have hzero : normOneIdeleClassTamagawaMeasure F univ ≠ 0 := by
    rw [hvol, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := NumberField.Units.regulator_pos F
    have := NumberField.classNumber_pos F
    have := NumberField.Units.torsionOrder_pos F
    have : (0 : ℝ) < Real.sqrt (Int.natAbs (NumberField.discr F) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
    positivity
  have hfinite : normOneIdeleClassTamagawaMeasure F univ ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hzero, hfinite⟩)

section CausalMellinTests

open scoped ContDiff

local notation "V𝔽" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "causalMellin(" φ ", " χ ", " z ")" =>
  modulatedFourierMellin (m[F]) univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F])
    (φ : BruhatCompactSupport C[F]).val (ideleClassNormTwist (F := F) χ z)

private theorem exists_causal_characterNormTest_mellin_with_volume (χ : PontryaginDual C[F])
    (H : ℝ → ℂ) (hH : ContDiff ℝ (∞) H) (hHc : HasCompactSupport H)
    (hH0 : ∀ t ≤ 0, H t = 0) :
    ∃ φ : BruhatCompactSupport C[F],
      (∀ g : (ideleClassNorm F).ker, φ.val g = 0) ∧
      ∀ z : ℂ, causalMellin(φ, χ, z) = V𝔽 * ∫ t : ℝ, H t * Complex.exp (z * (t : ℂ)) := by
  obtain ⟨φ, hφ⟩ := exists_characterNormTest (F := F) χ⁻¹ H hH hHc
  obtain ⟨φ₀, hφ₀⟩ := exists_normTest (F := F) H hH hHc
  refine ⟨φ, ?_, ?_⟩
  · intro g
    have hg : ideleClassNorm F (g : C[F]) = 1 := MonoidHom.mem_ker.mp g.property
    rw [hφ, hg]
    simp [hH0]
  · intro z
    have hm : causalMellin(φ, χ, z) = causalMellin(φ₀, 1, z) := by
      simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      change φ.val g *
          ((χ g : ℂ) * (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ z) =
        φ₀.val g * (((1 : PontryaginDual C[F]) g : ℂ) *
          (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ) ^ z)
      rw [hφ, hφ₀, show ((χ⁻¹) g : Circle) = (χ g)⁻¹ by rfl,
        Circle.coe_inv, PontryaginDual.one_apply, Circle.coe_one, one_mul,
        ← mul_assoc, mul_right_comm (χ g : ℂ)⁻¹ _ (χ g : ℂ),
        inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
    rw [hm, normTest_mellin H hH.continuous φ₀ hφ₀ (1 : PontryaginDual C[F]) z]
    have horient := grh_shift_integral H hH.continuous
      (fun _ : ℝ≥0ˣ ↦ (1 : ℂ)) (fun _ ↦ rfl) (0 : ℝ) z
    rw [ite_eq_left (show ∀ u : (ideleClassNorm F).ker, (1 : PontryaginDual C[F]) u.val = 1 from fun _ ↦ rfl)]
    simpa only [PontryaginDual.one_apply, Circle.coe_one, sub_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_mul] using congrArg (V𝔽 * ·) horient

/-- A smooth compact causal lag profile gives a Bruhat test vanishing on the
norm-one classes. Its Mellin transform at the chosen character is exactly the
Laplace transform of the profile, after dividing out the norm-one volume. -/
theorem exists_causal_characterNormTest_mellin (χ : PontryaginDual C[F])
    (H : ℝ → ℂ) (hH : ContDiff ℝ (∞) H) (hHc : HasCompactSupport H)
    (hH0 : ∀ t ≤ 0, H t = 0) :
    ∃ φ : BruhatCompactSupport C[F],
      (∀ g : (ideleClassNorm F).ker, φ.val g = 0) ∧
      ∀ z : ℂ, causalMellin(φ, χ, z) = ∫ t : ℝ, H t * Complex.exp (z * (t : ℂ)) := by
  have hV : V𝔽 ≠ 0 := normOneClassVolume_complex_ne_zero (F := F)
  obtain ⟨φ, hφ0, hφ⟩ := exists_causal_characterNormTest_mellin_with_volume χ
    (fun t ↦ V𝔽⁻¹ * H t) (contDiff_const.mul hH) hHc.mul_left
    (fun t ht ↦ by rw [hH0 t ht, mul_zero])
  refine ⟨φ, hφ0, fun z ↦ ?_⟩
  rw [hφ z]
  simp_rw [mul_assoc, integral_const_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hV, one_mul]

end CausalMellinTests

open Filter in
open scoped Topology in
/-- If the actual aperture limits of the one-sided probes vanish, the normalized
Hecke type has no zero on or outside the target strip. The predicate on the
trace net can be instantiated with the aperture operator identity. -/
theorem isEmpty_fixedCharacterExterior_of_aboveOne_aperture_limits
    {ι : Type*} (l : Filter ι) [NeBot l]
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hτχ : ∀ t, χ ω (τ t) = 1) (α : ℝ)
    (Actual : BruhatCompactSupport C[F] → (ι → ℂ) → Prop) :
    let D : ℂ → ℤ := MeromorphicOn.divisor (continuedCompletedHeckeL (χ ω)) univ
    let Z := {z : ℂ // 0 < D z ∧ α ≤ |z.re - 1 / 2|}
    let aboveOne (φ : BruhatCompactSupport C[F]) :=
      ∀ g : C[F], Real.log (((ideleClassNorm F g).val : ℝ≥0) : ℝ) ≤ 1 / 4 → φ.val g = 0
    (∀ φ : BruhatCompactSupport C[F], aboveOne φ →
      ∃ (S : ℂ) (tr : ι → ℂ),
        Actual φ tr ∧
        HasSum (fun z : Z ↦ (D z.val : ℂ) *
          modulatedFourierMellin (m[F]) univ
            ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
            (ideleClassNormTwist (χ ω) (z.val - 1 / 2))) S ∧ Tendsto tr l (𝓝 S)) →
    (∀ φ : BruhatCompactSupport C[F], aboveOne φ →
      ∀ tr : ι → ℂ, Actual φ tr → Tendsto tr l (𝓝 0)) →
    IsEmpty Z := by
  intro D Z aboveOne htrace hzero
  let V : ℂ := ((normOneIdeleClassTamagawaMeasure F) univ).toReal
  have hV : V ≠ 0 := normOneClassVolume_complex_ne_zero (F := F)
  refine isEmpty_fixedCharacterSelectedZeros_of_aboveOne_weighted_radial_hasSum τ hτ
    (χ ω) hτχ (fun z ↦ α ≤ |z.re - 1 / 2|)
    (fun z ↦ (D z.val : ℂ) * V)
    (fun z ↦ mul_ne_zero (Int.cast_ne_zero.mpr z.property.1.ne') hV) ?_
  intro H hH hHc hH₀
  obtain ⟨φ, hφ, hmellin⟩ := exists_aboveOne_characterNormTest_mellin τ hτ χ hχ ω hτχ
    H hH hHc hH₀
  obtain ⟨S, tr, hactual, hsum, hlim⟩ := htrace φ hφ
  have hS : S = 0 := tendsto_nhds_unique hlim (hzero φ hφ tr hactual)
  rw [hS] at hsum
  refine hsum.congr_fun fun z ↦ ?_
  rw [hmellin (z.val - 1 / 2), mul_assoc]

/-- A character trivial on the norm section is the normalized lift of its
restriction to the norm-one classes. -/
private theorem normalizedHecke_eq_basepointLift
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (ψ : PontryaginDual C[F]) (hψτ : ∀ t, ψ (τ t) = 1) :
    χ (ψ.comp ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩) = ψ := by
  let restriction : (ideleClassNorm F).ker →ₜ* C[F] :=
    ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  let ω := ψ.comp restriction
  change χ ω = ψ
  ext g : 1
  let u : (ideleClassNorm F).ker :=
    ⟨g / τ (ideleClassNorm F g), by
      change ideleClassNorm F (g / τ (ideleClassNorm F g)) = 1
      rw [map_div, hτ, div_self']⟩
  have hnorm (η : PontryaginDual C[F]) (hη : ∀ t, η (τ t) = 1) :
      η (u : C[F]) = η g := by
    change η (g / τ (ideleClassNorm F g)) = η g
    rw [map_div, hη, div_one]
  have hres : χ ω (u : C[F]) = ψ (u : C[F]) := DFunLike.congr_fun (hχ ω) u
  exact (hnorm (χ ω) (hχτ ω)).symm.trans (hres.trans (hnorm ψ hψτ))

/-- The fixed-type exterior emptiness conclusions imply the exterior-zero
identity of Theorem 12.5.1.1, pp. 519–520. Widths at least one half are covered
by the established localization of the completed Hecke zeros. -/
theorem traceFormula_exteriorZeros_of_fixed_type_isEmpty
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (φ : BruhatCompactSupport C[F]) {α : ℝ} (hα : 0 < α)
    (hNarrow : 0 < α → α < (1 / 2 : ℝ) →
      ∀ ω : PontryaginDual (ideleClassNorm F).ker, IsEmpty
        {z : ℂ // 0 < MeromorphicOn.divisor (continuedCompletedHeckeL (χ ω)) univ z ∧
          α ≤ |z.re - 1 / 2|}) :
    let Z := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.1.val) univ z.2 ∧
        α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦
      (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.val.1.val) univ z.val.2 : ℂ) *
        modulatedFourierMellin (m[F]) univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
          (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  intro Z
  by_cases hwide : (1 / 2 : ℝ) ≤ α
  · exact traceFormula_exteriorZeros_of_half_le τ φ hwide
  let restriction : (ideleClassNorm F).ker →ₜ* C[F] :=
    ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  let : IsEmpty Z := ⟨fun z ↦ by
    let ψ := z.val.1.val
    let ω := ψ.comp restriction
    have hψ : χ ω = ψ :=
      normalizedHecke_eq_basepointLift τ hτ χ hχ hχτ ψ z.val.1.property
    have hz : 0 < MeromorphicOn.divisor (continuedCompletedHeckeL (χ ω)) univ z.val.2 ∧
        α ≤ |z.val.2.re - 1 / 2| := by
      rw [hψ]
      exact z.property
    exact @IsEmpty.false _ (hNarrow hα (lt_of_not_ge hwide) ω) ⟨z.val.2, hz⟩⟩
  exact hasSum_empty

set_option maxHeartbeats 3000000 in
open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. As the two widths approach
their targets from below, the difference of the actual strip quotient
traces converges to the normalized exterior divisor sum. The target
lower edges contribute and the two half-width-one-half edges are empty. -/
theorem hasSum_exteriorDivisor_of_strictWidthQuotientHilbertTrace_tendsto
    {ι : Type*} [Preorder ι] {α s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (φ : BruhatCompactSupport C[F])
    (lower upper : ι → ℝ) (hlp : ∀ i, 0 ≤ lower i) (hup : ∀ i, 0 ≤ upper i)
    (hlt : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i)
    (hut : ∀ i, upper i < 1 / 2) (hlm : Monotone lower) (hum : Monotone upper)
    (hlc : ∀ b < α, ∃ i, b < lower i) (huc : ∀ b < (1 / 2 : ℝ), ∃ i, b < upper i) :
    let Z := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
      0 < fixedCharacterDivisor(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
    ∃ L : ℂ, HasSum (fun z : Z ↦ (fixedCharacterDivisor(z.val.1.val, z.val.2) : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) L ∧
      Tendsto (fun i ↦ spectralWidthQuotientHilbertTrace (1 / 2) (hup i) hs φ -
        spectralWidthQuotientHilbertTrace (1 / 2) (hlp i) hs φ) atTop (𝓝 L) := by
  classical
  intro Z
  let order (z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ) :=
    meromorphicOrderAt (continuedCompletedHeckeL (χ z.1))
      (zshift[(1 / 2 : ℝ) + z.2.1, z.2.2])
  let X := {z : PontryaginDual (ideleClassNorm F).ker × ℝ × ℝ //
    α ≤ |z.2.1| ∧ |z.2.1| < (1 / 2 : ℝ) ∧ 0 < order z}
  let p (z : X) : ℂ := zshift[(1 / 2 : ℝ) + z.val.2.1, z.val.2.2]
  have hpRe (z : X) : (p z).re - 1 / 2 = z.val.2.1 := by simp [p]
  have hpIm (z : X) : (p z).im = z.val.2.2 := by simp [p]
  have hD (ψ : PontryaginDual C[F]) (z : ℂ) : fixedCharacterDivisor(ψ, z) =
      (meromorphicOrderAt (continuedCompletedHeckeL ψ) z).untop₀ :=
    MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec ψ).1.meromorphicOn (mem_univ z)
  have hfinite (ψ : PontryaginDual C[F]) (z : ℂ) :
      meromorphicOrderAt (continuedCompletedHeckeL ψ) z ≠ ⊤ := by
    obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec ψ
    have h₂ : meromorphicOrderAt (continuedCompletedHeckeL ψ) (2 : ℂ) ≠ ⊤ := by
      intro h
      have hp : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) (2 : ℂ) := by
        rw [h]
        exact WithTop.coe_lt_top (0 : ℤ)
      have hzero := completedHeckeL_continuation_zeros ψ _ hL heq (by norm_num : 0 < (2 : ℂ).re) hp
      norm_num at hzero
    exact hL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ _) (mem_univ z) h₂
  have hpos (ψ : PontryaginDual C[F]) (z : ℂ) :
      0 < fixedCharacterDivisor(ψ, z) ↔ 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) z := by
    rw [hD]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hfinite ψ z)
    rw [← hk, WithTop.untop₀_coe]
    exact_mod_cast Iff.rfl
  let Wide := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
    0 < fixedCharacterDivisor(z.1.val, z.2) ∧ (1 / 2 : ℝ) ≤ |z.2.re - 1 / 2|}
  have hWide : IsEmpty Wide :=
    (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2 : ℝ)).mp
      (fun ψ _ ↦ traceFormula_exteriorZeros_of_half_le τ ψ le_rfl)
  let restriction : (ideleClassNorm F).ker →ₜ* C[F] :=
    ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  let e (z : X) : Z :=
    ⟨(⟨χ z.val.1, hχτ z.val.1⟩, p z), (hpos _ _).mpr z.property.2.2,
      by rw [hpRe]; exact z.property.1⟩
  have he : Bijective e := by
    constructor
    · intro z w h
      have hχeq := congrArg (fun q : Z ↦ q.val.1.val) h
      have hw : p z = p w := congrArg (fun q : Z ↦ q.val.2) h
      have hω : z.val.1 = w.val.1 := by
        rw [← hχ z.val.1, ← hχ w.val.1]
        exact congrArg (fun ψ : PontryaginDual C[F] ↦ ψ.comp restriction) hχeq
      have hre : z.val.2.1 = w.val.2.1 := by
        simpa only [hpRe] using congrArg (fun z : ℂ ↦ z.re - 1 / 2) hw
      have him : z.val.2.2 = w.val.2.2 := by
        simpa only [hpIm] using congrArg Complex.im hw
      exact Subtype.ext (Prod.ext hω (Prod.ext hre him))
    · rintro ⟨⟨ψ, ρ⟩, hρpos, hρα⟩
      let ω := ψ.val.comp restriction
      have hψ : χ ω = ψ.val :=
        normalizedHecke_eq_basepointLift τ hτ χ hχ hχτ ψ.val ψ.property
      have hρ : zshift[(1 / 2 : ℝ) + (ρ.re - 1 / 2), ρ.im] = ρ := by
        apply Complex.ext <;> simp
      have hρwide : |ρ.re - 1 / 2| < (1 / 2 : ℝ) :=
        lt_of_not_ge fun h ↦ @IsEmpty.false _ hWide ⟨(ψ, ρ), hρpos, h⟩
      let z : X := ⟨(ω, ρ.re - 1 / 2, ρ.im), hρα, hρwide, by
        change 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ ω))
          (zshift[(1 / 2 : ℝ) + (ρ.re - 1 / 2), ρ.im])
        rw [hψ, hρ]
        exact (hpos ψ.val ρ).mp hρpos⟩
      refine ⟨z, Subtype.ext ?_⟩
      exact Prod.ext (Subtype.ext hψ) hρ
  obtain ⟨L, hsum, hlim⟩ := hasSum_strictWidthQuotientHilbertTrace_tendsto (F := F)
    (1 / 2) (by norm_num : 0 ≤ (1 / 2 : ℝ)) hs χ hχ φ
    lower upper hlp hup hlt hsep hut hlm hum hlc huc
  refine ⟨L, (Equiv.ofBijective e he).hasSum_iff.mp ?_, hlim⟩
  refine hsum.congr_fun fun (z : X) ↦ ?_
  have hshift : p z - (1 / 2 : ℂ) = zshift[z.val.2.1, z.val.2.2] := by
    dsimp only [p]
    push_cast
    ring
  have horder : fixedCharacterDivisor(χ z.val.1, p z) = (order z.val).untop₀ :=
    hD _ _
  have hnonneg : 0 ≤ (order z.val).untop₀ :=
    horder ▸ ((hpos (χ z.val.1) (p z)).mpr z.property.2.2).le
  have hcast : (fixedCharacterDivisor(χ z.val.1, p z) : ℂ) =
      ((order z.val).untop₀.toNat : ℂ) := by
    rw [horder, show ((order z.val).untop₀.toNat : ℂ) =
      (((order z.val).untop₀.toNat : ℤ) : ℂ) from rfl,
      Int.toNat_of_nonneg hnonneg]
  change (fixedCharacterDivisor(χ z.val.1, p z) : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist (χ z.val.1) (p z - 1 / 2)) =
    ((order z.val).untop₀.toNat : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist (χ z.val.1) (zshift[z.val.2.1, z.val.2.2]))
  rw [hcast, hshift]

open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. If the actual strip quotient trace
differences tend to zero on all tests vanishing on the norm-one classes,
the normalized exterior divisor sum vanishes. -/
theorem traceFormula_exteriorZeros_of_strictWidthQuotientHilbertTrace_zero
    {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)] {α s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (lower upper : ι → ℝ) (hlp : ∀ i, 0 ≤ lower i) (hup : ∀ i, 0 ≤ upper i)
    (hlt : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i)
    (hut : ∀ i, upper i < 1 / 2) (hlm : Monotone lower) (hum : Monotone upper)
    (hlc : ∀ b < α, ∃ i, b < lower i) (huc : ∀ b < (1 / 2 : ℝ), ∃ i, b < upper i)
    (hzero : ∀ φ : BruhatCompactSupport C[F], (∀ g : (ideleClassNorm F).ker, φ.val g = 0) →
      Tendsto (fun i ↦ spectralWidthQuotientHilbertTrace (1 / 2) (hup i) hs φ -
        spectralWidthQuotientHilbertTrace (1 / 2) (hlp i) hs φ) atTop (𝓝 0))
    (φ : BruhatCompactSupport C[F]) :
    let Z := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
      0 < fixedCharacterDivisor(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦ (fixedCharacterDivisor(z.val.1.val, z.val.2) : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  intro Z
  have hEmpty : IsEmpty Z := (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mp (by
    intro ψ hψ
    obtain ⟨L, hsum, hlim⟩ := hasSum_exteriorDivisor_of_strictWidthQuotientHilbertTrace_tendsto
      hs τ hτ χ hχ hχτ ψ lower upper hlp hup hlt hsep hut hlm hum hlc huc
    have hL : L = 0 := tendsto_nhds_unique hlim (hzero ψ hψ)
    exact hL ▸ hsum)
  let : IsEmpty Z := hEmpty
  exact hasSum_empty

open scoped ContDiff in
/-- A pure inverse-character norm test has zero Mellin coefficient at every
different character normalized on the same norm section. -/
private theorem characterNormTest_mellin_eq_zero_of_ne_normalized
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ η t, χ η (τ t) = 1)
    (η : PontryaginDual (ideleClassNorm F).ker)
    (H : ℝ → ℂ) (hH : ContDiff ℝ (∞) H) (hHc : HasCompactSupport H)
    (φ : BruhatCompactSupport C[F])
    (hφ : ∀ g : C[F], φ.val g =
      (((χ η)⁻¹) g : ℂ) * H (Real.log (((ideleClassNorm F g).val : ℝ≥0) : ℝ)))
    (ψ : PontryaginDual C[F]) (hψ : ∀ t, ψ (τ t) = 1) (hne : ψ ≠ χ η) (z : ℂ) :
    modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
      (ideleClassNormTwist ψ z) = 0 := by
  classical
  let ξ : PontryaginDual C[F] := ψ * (χ η)⁻¹
  let restriction : (ideleClassNorm F).ker →ₜ* C[F] :=
    ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  have hnontrivial : ¬ (∀ u : (ideleClassNorm F).ker, ξ u.val = 1) := by
    intro h
    apply hne
    have hres : ψ.comp restriction = η := by
      ext u : 1
      have hu := h u
      change ψ u.val * (χ η u.val)⁻¹ = 1 at hu
      change ψ u.val = η u
      exact (mul_inv_eq_one.mp hu).trans (DFunLike.congr_fun (hχ η) u)
    have hlift := normalizedHecke_eq_basepointLift τ hτ χ hχ hχτ ψ hψ
    change χ (ψ.comp restriction) = ψ at hlift
    rw [hres] at hlift
    exact hlift.symm
  obtain ⟨φr, hφr⟩ := exists_normTest (F := F) H hH hHc
  have hcompare :
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist ψ z) =
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φr.val
        (ideleClassNormTwist ξ z) := by
    simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change φ.val g * ((ψ g : ℂ) * ((((ideleClassNorm F g).val : ℝ≥0) : ℝ) : ℂ) ^ z) =
      φr.val g * ((ξ g : ℂ) * ((((ideleClassNorm F g).val : ℝ≥0) : ℝ) : ℂ) ^ z)
    have hξ (g : C[F]) :
        (ξ g : ℂ) = (ψ g : ℂ) * (((χ η)⁻¹) g : ℂ) := Circle.coe_mul _ _
    rw [hφ, hφr, hξ]
    ring
  rw [hcompare, normTest_mellin (F := F) H hH.continuous φr hφr ξ z,
    ite_eq_right hnontrivial, zero_mul]

set_option maxHeartbeats 3500000 in
open Filter in
open scoped Topology ContDiff in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. For the actual strict-width
quotient traces it suffices to test vanishing on positive-time inverse-character
norm probes whose two polar Mellin samples vanish. A single lower-width cofinal
family counts zeros on both edges of the target strip. -/
theorem traceFormula_exteriorZeros_of_strictWidthQuotientHilbertTrace_purePolarFreeNormTest_zero
    {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)] {α s : ℝ}
    (hα : 0 < α) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ η t, χ η (τ t) = 1)
    (lower upper : ι → ℝ) (hlp : ∀ i, 0 ≤ lower i) (hup : ∀ i, 0 ≤ upper i)
    (hlt : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i)
    (hut : ∀ i, upper i < 1 / 2) (hlm : Monotone lower) (hum : Monotone upper)
    (hlc : ∀ b < α, ∃ i, b < lower i) (huc : ∀ b < (1 / 2 : ℝ), ∃ i, b < upper i)
    (hzero : ∀ (η : PontryaginDual (ideleClassNorm F).ker) (H : ℝ → ℂ),
      ContDiff ℝ (∞) H → HasCompactSupport H → (∀ x : ℝ, x ≤ 1 / 4 → H x = 0) →
      (∫ x : ℝ, H x * Complex.exp ((1 / 2 : ℂ) * (x : ℂ))) = 0 →
      (∫ x : ℝ, H x * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ))) = 0 →
      ∀ φ : BruhatCompactSupport C[F],
      (∀ g : C[F], φ.val g =
        (((χ η)⁻¹) g : ℂ) * H (Real.log (((ideleClassNorm F g).val : ℝ≥0) : ℝ))) →
      Tendsto (fun i ↦ spectralWidthQuotientHilbertTrace (1 / 2) (hup i) hs φ -
        spectralWidthQuotientHilbertTrace (1 / 2) (hlp i) hs φ) atTop (𝓝 0))
    (φ : BruhatCompactSupport C[F]) :
    let Z := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
      0 < fixedCharacterDivisor(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦ (fixedCharacterDivisor(z.val.1.val, z.val.2) : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  apply traceFormula_exteriorZeros_of_fixed_type_isEmpty τ hτ χ hχ hχτ φ hα
  intro _ _ η
  let V : ℂ := ((normOneIdeleClassTamagawaMeasure F) univ).toReal
  have hV : V ≠ 0 := normOneClassVolume_complex_ne_zero (F := F)
  let D (z : ℂ) : ℤ := fixedCharacterDivisor(χ η, z)
  let Zη := {z : ℂ // 0 < D z ∧ α ≤ |z.re - 1 / 2|}
  refine isEmpty_fixedCharacterSelectedZeros_of_aboveOne_polarFree_radial_hasSum τ hτ
    (χ η) (hχτ η) (fun z ↦ α ≤ |z.re - 1 / 2|)
    (fun z ↦ (D z.val : ℂ) * V)
    (fun z ↦ mul_ne_zero (Int.cast_ne_zero.mpr z.property.1.ne') hV) ?_
  intro H hH hHc hH₀ hplus hminus
  obtain ⟨probe, hprobe⟩ := exists_characterNormTest (F := F) (χ η)⁻¹ H hH hHc
  have hmellin :=
    characterNormTest_mellin_of_representation τ hτ χ hχ η (hχτ η) H probe hprobe
  obtain ⟨L, hsum, hlim⟩ := hasSum_exteriorDivisor_of_strictWidthQuotientHilbertTrace_tendsto
    hs τ hτ χ hχ hχτ probe lower upper hlp hup hlt hsep hut hlm hum hlc huc
  have hL : L = 0 := tendsto_nhds_unique hlim (hzero η H hH hHc hH₀ hplus hminus probe hprobe)
  let Z := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
    0 < fixedCharacterDivisor(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
  let term (z : Z) : ℂ :=
    (fixedCharacterDivisor(z.val.1.val, z.val.2) : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) probe.val
        (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))
  have hsum0 : HasSum term 0 := hL ▸ hsum
  let embed (z : Zη) : Z := ⟨(⟨χ η, hχτ η⟩, z.val), z.property⟩
  have hincl : Function.Injective embed := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : Z ↦ z.val.2) h)
  have hout (z : Z) (hz : z ∉ Set.range embed) : term z = 0 := by
    have hne : z.val.1.val ≠ χ η := by
      intro heq
      apply hz
      let point : Zη := ⟨z.val.2, by
        change 0 < fixedCharacterDivisor(χ η, z.val.2) ∧ α ≤ |z.val.2.re - 1 / 2|
        rw [← heq]
        exact z.property⟩
      exact ⟨point, Subtype.ext (Prod.ext (Subtype.ext heq.symm) rfl)⟩
    dsimp only [term]
    rw [characterNormTest_mellin_eq_zero_of_ne_normalized τ hτ χ hχ hχτ η H hH hHc
      probe hprobe z.val.1.val z.val.1.property hne (z.val.2 - 1 / 2), mul_zero]
  have hfixed : HasSum (fun z : Zη ↦ term (embed z)) 0 :=
    (hincl.hasSum_iff hout).mpr hsum0
  refine hfixed.congr_fun fun z ↦ ?_
  change (D z.val : ℂ) * V * (∫ x : ℝ, H x * Complex.exp ((z.val - 1 / 2) * (x : ℂ))) =
    (D z.val : ℂ) * modulatedFourierMellin (m[F]) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) probe.val
      (ideleClassNormTwist (χ η) (z.val - 1 / 2))
  rw [hmellin (z.val - 1 / 2), mul_assoc]

set_option maxHeartbeats 3500000 in
open Filter in
open scoped Topology ContDiff in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. For the actual strict-width
quotient traces it suffices to test vanishing on positive-time inverse-character
norm probes, one family for each norm-one character. -/
theorem traceFormula_exteriorZeros_of_strictWidthQuotientHilbertTrace_pureNormTest_zero
    {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)] {α s : ℝ}
    (hα : 0 < α) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ η t, χ η (τ t) = 1)
    (lower upper : ι → ℝ) (hlp : ∀ i, 0 ≤ lower i) (hup : ∀ i, 0 ≤ upper i)
    (hlt : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i)
    (hut : ∀ i, upper i < 1 / 2) (hlm : Monotone lower) (hum : Monotone upper)
    (hlc : ∀ b < α, ∃ i, b < lower i) (huc : ∀ b < (1 / 2 : ℝ), ∃ i, b < upper i)
    (hzero : ∀ (η : PontryaginDual (ideleClassNorm F).ker) (H : ℝ → ℂ),
      ContDiff ℝ (∞) H → HasCompactSupport H → (∀ x : ℝ, x ≤ 1 / 4 → H x = 0) →
      ∀ φ : BruhatCompactSupport C[F],
      (∀ g : C[F], φ.val g =
        (((χ η)⁻¹) g : ℂ) * H (Real.log (((ideleClassNorm F g).val : ℝ≥0) : ℝ))) →
      Tendsto (fun i ↦ spectralWidthQuotientHilbertTrace (1 / 2) (hup i) hs φ -
        spectralWidthQuotientHilbertTrace (1 / 2) (hlp i) hs φ) atTop (𝓝 0))
    (φ : BruhatCompactSupport C[F]) :
    let Z := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
      0 < fixedCharacterDivisor(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦ (fixedCharacterDivisor(z.val.1.val, z.val.2) : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  exact traceFormula_exteriorZeros_of_strictWidthQuotientHilbertTrace_purePolarFreeNormTest_zero
    hα hs τ hτ χ hχ hχτ lower upper hlp hup hlt hsep hut hlm hum hlc huc
    (fun η H hH hHc hH₀ _ _ probe hprobe ↦ hzero η H hH hHc hH₀ probe hprobe) φ

set_option maxHeartbeats 6500000 in
open Filter in
open scoped Topology in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. At a positive width below one half,
vanishing of the actual cofinal aperture traces for the tests separated from
norm one on the positive side implies the full exterior-zero identity.
Reconstruction: This isolates the required vanishing for the actual cofinal
cutoffs from the local-to-global comparison on p. 520. -/
theorem traceFormula_exteriorZeros_of_modulatedAperture_zero_limit
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {α : ℝ} (hα : 0 < α) (hαwide : α < (1 / 2 : ℝ))
    (hb : 0 ≤ (1 / 2 : ℝ)) (hs : 0 ≤ (3 : ℝ))
    (width : ι → ℝ) (hwidth : Monotone width) (hpos : ∀ i, 0 ≤ width i)
    (hlt : ∀ i, width i < α) (hcofinal : ∀ b < α, ∃ i, b < width i)
    (I : ∀ i, W[F; (1 / 2 : ℝ), 3] →L[ℂ] W[F; width i, 3])
    (J : ∀ i, Q[F; (1 / 2 : ℝ), hb, hs] →L[ℂ] Q[F; (1 / 2 : ℝ), hpos i, hs])
    (hI : ∀ i x, (I i x : C[F] → ℂ) =ᵐ[ν[F; width i, 3]] (x : C[F] → ℂ))
    (hJ : ∀ i x, J i (Θ[F; (1 / 2 : ℝ), hb, hs].mkQ x) =
      Θ[F; (1 / 2 : ℝ), hpos i, hs].mkQ (I i x))
    (τ : ℝ≥0ˣ →ₜ* C[F]) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C[F])
    (hχ : IsSpectralBasepointChoice χ) (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (ε : ℝ → ℝ) (ρ : ℝ → C[F] → ℝ)
    (hε : Tendsto (fun R ↦ ε R * R) atTop (𝓝 0))
    (hρ : ∀ᶠ R in atTop, IsModulatedCutoff m[F] R (ε R) (ρ R) ∧
      0 < R⁻¹ + ε R ∧ R⁻¹ + ε R < R - ε R)
    (φ : BruhatCompactSupport C[F]) :
    let lift := spectralWidthQuotientOrthogonalLift (F := F) (1 / 2) hb hs
    let Actual (ω : PontryaginDual (ideleClassNorm F).ker)
        (ψ : BruhatCompactSupport C[F]) (tr : ι × ℝ → ℂ) :=
      ∀ i R (hcut : IsModulatedCutoff m[F] R (ε R) (ρ R)),
        ∃ B : nuclearEndomorphisms W[F; (1 / 2 : ℝ), 3],
          let K := spectralWidthFixedTypeKernel (1 / 2) (hpos i) hb hs (J i) ω
          let C := spectralConvolution (F := F) (1 / 2) (neg_le_self hb) hs ψ
          B.val = modulatedCutoffOperator m[F] ν[F; (1 / 2 : ℝ), 3] hcut *
            lift.comp ((C * K.starProjection).comp lift.adjoint) ∧
          tr (i, R) = hilbertTrace B
    (∀ ω (ψ : BruhatCompactSupport C[F]),
      (∀ g : C[F], Real.log (((ideleClassNorm F g).val : ℝ≥0) : ℝ) ≤ 1 / 4 → ψ.val g = 0) →
      ∀ tr : ι × ℝ → ℂ, Actual ω ψ tr → Tendsto tr (atTop ×ˢ atTop) (𝓝 0)) →
    let Z := {z : {ψ : PontryaginDual C[F] // ∀ t : ℝ≥0ˣ, ψ (τ t) = 1} × ℂ //
      0 < fixedCharacterDivisor(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦ (fixedCharacterDivisor(z.val.1.val, z.val.2) : ℂ) *
      modulatedFourierMellin (m[F]) univ
        ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ (μ[F]) φ.val
        (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  intro lift Actual hzero
  apply traceFormula_exteriorZeros_of_fixed_type_isEmpty τ hτ χ hχ hχτ φ hα
  intro _ _ ω
  apply isEmpty_fixedCharacterExterior_of_aboveOne_aperture_limits
    (atTop ×ˢ atTop) τ hτ χ hχ ω (hχτ ω) α (Actual ω) ?_ (hzero ω)
  intro ψ hψ
  obtain ⟨S, tr, hjets, hactual, hlim⟩ :=
    exists_modulatedAperture_exteriorMellinRows_trace_tendsto (1 / 2) hαwide hb hs
      width hwidth hpos hlt hcofinal I J hI hJ τ hτ χ hχ ω (hχτ ω) ψ
      (fun g hg ↦ hψ g (hg.trans (by norm_num))) ε ρ hε hρ
  exact ⟨S, tr, hactual, hasSum_exteriorDivisor_fixed_type_of_wideMellinRows τ hτ χ ω
    (hχτ ω) ψ α hjets, hlim⟩

end LaplaceJetBlock

end WidthKernelLaplace

section PrescribedStageIndentation

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped CompactlySupported NNReal Pointwise

variable {F : Type*} [Field F] [NumberField F]

local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b

local instance instIdeleMeasurableSpacePrescribedIndentation : MeasurableSpace I𝔽 := borel _

/-- The canonical archimedean section has unit finite components at every place. -/
private theorem canonicalNormSection_mem_sLocalDivisorialStratum
    (S : Finset V) (t : ℝ≥0ˣ) :
    canonicalIdeleNormSection F t ∈ sLocalDivisorialStratum F S := by
  intro v _
  rw [canonicalIdeleNormSection_finite]
  exact map_one _

set_option maxHeartbeats 2000000 in
/-- Paper: (11.3.2.2), p. 495, and Definition 12.2.1.3, p. 506.
Reconstruction: If the S-integer class group is trivial, a continuous normalized
indentation invariant under canonical norm dilation can have its support inside
the prescribed S-stage. Its norm-one support is compact. -/
theorem exists_normSection_invariant_indentation_support_sLocal (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) :
    ∃ b : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b ∧
      tsupport b ⊆ sLocalDivisorialStratum F S ∧
      IsCompact (tsupport b ∩ ((ideleNorm F).ker : Set I𝔽)) ∧
      ∀ (t : ℝ≥0ˣ) (x : I𝔽), b (x * canonicalIdeleNormSection F t) = b x := by
  classical
  let := (ideleGroup_topology F).1
  let := (ideleGroup_topology F).2.1
  let := idele_secondCountable F
  let : BorelSpace I𝔽 := ⟨rfl⟩
  let : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  let : (Measure.count : Measure H𝔽).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h ↦ Measure.count_apply_lt_top.mpr h.finite_of_discrete
      open_pos := fun _ _ h ↦ Measure.count_ne_zero h }
  let U : Subgroup I𝔽 := (integralIdeleInsertion F S).range
  have hUeq : (U : Set I𝔽) = sLocalDivisorialStratum F S :=
    (sLocalDivisorialStratum_eq_range_integralIdeleInsertion (F := F) S).symm
  have hU : IsOpen (U : Set I𝔽) := (integralIdeleInsertion_isOpenEmbedding F S).isOpen_range
  let : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology U := hU.isOpenEmbedding_subtypeVal.isInducing.secondCountableTopology
  let q : U → C𝔽 := π𝔽 ∘ Subtype.val
  have hq : IsOpenMap q := QuotientGroup.isOpenMap_coe.comp hU.isOpenEmbedding_subtypeVal.isOpenMap
  have hqsurj : Surjective q := by
    let := hPic
    obtain ⟨e, he, _⟩ := sIdeleClassGroup_equiv_of_classNumberOne F S
    intro c
    obtain ⟨x, hx⟩ := e.surjective c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨⟨integralIdeleInsertion F S g, ⟨g, rfl⟩⟩, (he g).symm.trans hx⟩
  let K : Set C𝔽 := (ideleClassNorm F).ker
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr (ideleClassGroup_finiteness F).2.1
  let E := CompactExhaustion.choice U
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n ↦ q '' interior (E n))
    (fun _ ↦ hq _ isOpen_interior) (by
      intro z _
      obtain ⟨x, rfl⟩ := hqsurj z
      obtain ⟨n, hx⟩ := E.exists_mem x
      exact mem_iUnion.mpr ⟨n + 1, x, E.subset_interior_succ _ hx, rfl⟩)
    (Monotone.directed_le fun _ _ h ↦ image_mono (interior_mono (E.subset h)))
  let D : Set I𝔽 := Subtype.val '' E n
  have hD : IsCompact D := (E.isCompact n).image continuous_subtype_val
  have hDU : D ⊆ U := by
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  obtain ⟨f, hfD, hfcomp, hfU, hfpos⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hD hU hDU
  let f₀ : C_c(I𝔽, ℝ) := ⟨f, hfcomp⟩
  let e := TopologicalGroup.IsSES.ofClosedSubgroup H𝔽 hH
  let P := e.pushforward Measure.count f₀
  have hfib (x : I𝔽) : Integrable (fun h : H𝔽 ↦ f₀ ((h : I𝔽)⁻¹ * x)) Measure.count ∧
      (∫ h : H𝔽, f₀ ((h : I𝔽)⁻¹ * x) ∂Measure.count) = P (π𝔽 x) := by
    let : LocallyCompactSpace H𝔽 := hH.locallyCompactSpace
    let : TopologicalSpace.PseudoMetrizableSpace H𝔽 :=
      hH.isClosedEmbedding_subtypeVal.isInducing.pseudoMetrizableSpace
    have hinv (h : H𝔽) : e.pullback f₀ x h⁻¹ = f₀ ((h : I𝔽)⁻¹ * x) := by
      rw [e.pullback_def]
      simp [mul_comm]
    constructor
    · simpa only [hinv] using ((e.pullback f₀ x).integrable (μ := Measure.count)).comp_inv
    · change _ = e.pushforward Measure.count f₀ (π𝔽 x)
      rw [e.pushforward_apply_apply]
      simpa only [hinv] using (integral_inv_eq_self (e.pullback f₀ x) Measure.count)
  have hP (x : I𝔽) (hx : π𝔽 x ∈ K) : 0 < P (π𝔽 x) := by
    obtain ⟨u, hu, heq⟩ := hn hx
    have hξ : x / (u : I𝔽) ∈ H𝔽 := QuotientGroup.eq_iff_div_mem.mp heq.symm
    let ξ : H𝔽 := ⟨x / (u : I𝔽), hξ⟩
    have huD : (u : I𝔽) ∈ D := ⟨u, interior_subset hu, rfl⟩
    have hξu : (ξ : I𝔽)⁻¹ * x = (u : I𝔽) := by
      change (x / (u : I𝔽))⁻¹ * x = _
      rw [inv_div, div_mul_cancel]
    rw [← (hfib x).2]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := ξ)
      (f₀.continuous.comp (continuous_subtype_val.inv.mul continuous_const)) (hfib x).1
      (fun h ↦ (hfpos _).1) ?_
    rw [hξu]
    exact (show f₀ (u : I𝔽) = 1 from hfD huD).trans_ne one_ne_zero
  let τ := canonicalIdeleNormSection F
  have hτ := canonicalIdeleNormSection_rightInverse F
  have hτn := (canonicalIdeleNormSection_continuous F).comp (ideleGroup_topology F).2.2.2.2.1
  let r (x : I𝔽) := x / τ (ideleNorm F x)
  have hr : Continuous r := continuous_id.div' hτn
  have hrK (x : I𝔽) : π𝔽 (r x) ∈ K := by
    change ideleNorm F (x / τ (ideleNorm F x)) = 1
    rw [map_div, hτ, div_self']
  let b (x : I𝔽) : ℝ := f₀ (r x) / P (π𝔽 (r x))
  have hbpos (x : I𝔽) : 0 < P (π𝔽 (r x)) := hP _ (hrK x)
  have hbcont : Continuous b :=
    (f₀.continuous.comp hr).div
      (P.continuous.comp (QuotientGroup.continuous_mk.comp hr)) (fun x ↦ (hbpos x).ne')
  have hsupport : tsupport b ⊆ r ⁻¹' tsupport f := by
    refine closure_minimal (fun x hx ↦ subset_tsupport f ?_) ((isClosed_tsupport f).preimage hr)
    exact fun hf ↦ hx (by simp [b, show f₀ (r x) = 0 from hf])
  have hinv (t : ℝ≥0ˣ) (x : I𝔽) : b (x * τ t) = b x := by
    have hrx : r (x * τ t) = r x := by
      change (x * τ t) / τ (ideleNorm F (x * τ t)) = _
      rw [map_mul (ideleNorm F), hτ, map_mul τ, mul_div_mul_right_eq_div]
    simp only [b, hrx]
  have hb : IsIndentation H𝔽 Measure.count b := by
    refine ⟨hbcont, fun x ↦ div_nonneg (hfpos (r x)).1 (hbpos x).le, ?_, ?_⟩
    · intro A hA
      have hπ := (ideleGroup_quotient.{_, 0} F).2.2.2.2.1.continuous
      refine (hfcomp.mul (hA.image hτn)).of_isClosed_subset
        ((isClosed_tsupport _).inter ((hA.image hπ).isClosed.preimage hπ)) ?_
      rintro z ⟨hz, a, ha, he⟩
      have hn : ideleNorm F a = ideleNorm F z := congrArg (ideleClassNorm F) he
      exact ⟨r z, hsupport hz, τ (ideleNorm F a), ⟨a, ha, rfl⟩, by
        rw [hn]; exact div_mul_cancel _ _⟩
    · intro x
      have hrep (k : H𝔽) : b ((k : I𝔽)⁻¹ * x) = f₀ ((k : I𝔽)⁻¹ * r x) / P (π𝔽 (r x)) := by
        have hn : ideleNorm F (k : I𝔽) = 1 := (ideleNorm_spec F).2 k.property
        have hk : π𝔽 (k : I𝔽) = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
        have hrk : r ((k : I𝔽)⁻¹ * x) = (k : I𝔽)⁻¹ * r x := by
          simp [r, map_mul, map_inv, hn, div_eq_mul_inv, mul_assoc]
        simp only [b, hrk, map_mul, map_inv, hk, inv_one, one_mul]
      simp only [hrep]
      refine ⟨(hfib (r x)).1.div_const _, ?_⟩
      rw [integral_div, (hfib (r x)).2, div_self (hbpos x).ne']
  refine ⟨b, hb, ?_, ?_, hinv⟩
  · intro x hx
    have hru : r x ∈ U := hfU (hsupport hx)
    have hτu : τ (ideleNorm F x) ∈ U := by
      rw [← SetLike.mem_coe, hUeq]
      exact canonicalNormSection_mem_sLocalDivisorialStratum S _
    rw [← hUeq]
    exact div_mul_cancel x (τ (ideleNorm F x)) ▸ U.mul_mem hru hτu
  · have hc := IsIndentation.isCompact_tsupport_inter_preimage H𝔽 hH Measure.count hb hK
    exact hc

/-- A lift supported in the prescribed S-stage equals its retained part on all
pairs with an S-stage first coordinate. Every off-S shell vanishes there. -/
theorem diagonalIndentationLift_sLocal_eq_and_shell_zero_of_tsupport_subset
    (S : Finset V) (hSat : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S)
    {b : I𝔽 → ℝ} (hb : tsupport b ⊆ sLocalDivisorialStratum F S)
    (K : C𝔽 × C𝔽 → ℂ) (x y : I𝔽) (hx : x ∈ sLocalDivisorialStratum F S) :
    (sLocalDivisorialStratum F S).indicator
        (fun y' ↦ diagonalIndentationLift H𝔽 Measure.count b K (x, y')) y =
      diagonalIndentationLift H𝔽 Measure.count b K (x, y) ∧
    ∀ k, divisorialKernelDifference S k
      (diagonalIndentationLift H𝔽 Measure.count b K) (x, y) = 0 := by
  by_cases hw : W(b) (x, y) = 0
  · have hz : diagonalIndentationLift H𝔽 Measure.count b K (x, y) = 0 := by
      simp [diagonalIndentationLift, hw]
    refine ⟨?_, fun k ↦ by rw [divisorialKernelDifference, hz, mul_zero]⟩
    rw [hz]
    by_cases hy : y ∈ sLocalDivisorialStratum F S <;> simp [hy, hz]
  · have hy : y ∈ sLocalDivisorialStratum F S := by
      unfold diagonalIndentationWeight at hw
      obtain ⟨h, hh⟩ := exists_ne_zero_of_integral_ne_zero hw
      obtain ⟨hhx, hhy⟩ := mul_ne_zero_iff.mp hh
      have hx' := hb (subset_tsupport b hhx)
      have hy' := hb (subset_tsupport b hhy)
      rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion] at hx hx' hy' ⊢
      let U := (integralIdeleInsertion F S).range
      have hhU : (h : I𝔽) ∈ U := by
        have ht := U.div_mem hx hx'
        exact (show x / ((h : I𝔽)⁻¹ * x) = (h : I𝔽) by
          rw [div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]) ▸ ht
      exact (mul_inv_cancel_left (h : I𝔽) y) ▸ U.mul_mem hhU hy'
    refine ⟨indicator_of_mem hy _, fun k ↦ ?_⟩
    rw [← iInter_primaryDivisorialStratum S hSat] at hy
    have hall := mem_iInter.mp hy
    simp only [divisorialKernelDifference, divisorialIndicator_eq_indicator,
      indicator_of_mem (hall _), sub_self, zero_mul]

/-- For the prescribed Pic-trivial base, a single normalized lift gives zero
for every off-S shell at all canonical-section samples. -/
theorem exists_normSection_invariant_indentation_sampled_shell_zero
    (S : Finset V) (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hSat : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) :
    ∃ b : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b ∧
      tsupport b ⊆ sLocalDivisorialStratum F S ∧
      IsCompact (tsupport b ∩ ((ideleNorm F).ker : Set I𝔽)) ∧
      (∀ (t : ℝ≥0ˣ) (x : I𝔽), b (x * canonicalIdeleNormSection F t) = b x) ∧
      ∀ (K : C𝔽 × C𝔽 → ℂ) (k : ℕ) (t : ℝ≥0ˣ) (y : I𝔽),
        divisorialKernelDifference S k
          (diagonalIndentationLift H𝔽 Measure.count b K) (canonicalIdeleNormSection F t, y) = 0 := by
  obtain ⟨b, hb, hsupport, hcore, hinv⟩ :=
    exists_normSection_invariant_indentation_support_sLocal S hPic
  exact ⟨b, hb, hsupport, hcore, hinv, fun K k t y ↦
    (diagonalIndentationLift_sLocal_eq_and_shell_zero_of_tsupport_subset S hSat hsupport
      K (canonicalIdeleNormSection F t) y (canonicalNormSection_mem_sLocalDivisorialStratum S t)).2 k⟩

end PrescribedStageIndentation


/-- An exponentially decaying error in a normalized real trace preserves both
integrability and the small negative Abel mean used at the strip edge. -/
theorem integrable_negativeAbel_and_bound_of_exp_error
    (f g : ℝ → ℝ) (hfm : Measurable f) (hgm : Measurable g)
    {ε δ C : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hclose : ∀ t ∈ Ioi (0 : ℝ), |f t - g t| ≤ C * Real.exp (-δ * t))
    (hg : IntegrableOn (fun t ↦ Real.exp (-ε * t) * max (-g t) 0) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-ε * t) * max (-f t) 0) (Ioi 0) ∧
      |ε * (∫ t in Ioi (0 : ℝ), Real.exp (-ε * t) * max (-f t) 0) -
        ε * (∫ t in Ioi (0 : ℝ), Real.exp (-ε * t) * max (-g t) 0)| ≤
        ε * C / (ε + δ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let u (t : ℝ) := Real.exp (-ε * t) * max (-f t) 0
  let v (t : ℝ) := Real.exp (-ε * t) * max (-g t) 0
  let B (t : ℝ) := C * Real.exp (-(ε + δ) * t)
  have hv : Integrable v μ := hg
  have hB : Integrable B μ :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (add_pos hε hδ)) 0).const_mul C
  have hdiff (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : |u t - v t| ≤ B t := by
    dsimp [u, v, B]
    have hmax : |max (-f t) 0 - max (-g t) 0| ≤ |f t - g t| := by
      simpa only [show -f t - -g t = -(f t - g t) by ring, abs_neg]
        using abs_max_sub_max_le_abs (-f t) (-g t) (0 : ℝ)
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-ε * t) * |f t - g t| :=
        mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
      _ ≤ Real.exp (-ε * t) * (C * Real.exp (-δ * t)) :=
        mul_le_mul_of_nonneg_left (hclose t ht) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hΔ : Integrable (u - v) μ := by
    refine hB.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      change Measurable (fun t ↦ u t - v t)
      dsimp [u, v]
      fun_prop
    · refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
      intro t ht
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hdiff t ht
  have hu : Integrable u μ := by
    simpa only [sub_add_cancel] using hΔ.add hv
  refine ⟨hu, ?_⟩
  change |ε * (∫ t, u t ∂μ) - ε * (∫ t, v t ∂μ)| ≤ ε * C / (ε + δ)
  rw [← mul_sub, ← integral_sub hu hv, abs_mul, abs_of_pos hε]
  have habs : (∫ t, |(u - v) t| ∂μ) ≤ ∫ t, B t ∂μ := by
    exact integral_mono_ae hΔ.abs hB
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hdiff t ht)
  calc
    _ ≤ ε * ∫ t, |(u - v) t| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hε.le
    _ ≤ ε * ∫ t, B t ∂μ := mul_le_mul_of_nonneg_left habs hε.le
    _ = _ := by
      change ε * (∫ t in Ioi (0 : ℝ), C * Real.exp (-(ε + δ) * t)) = _
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (add_pos hε hδ))]
      simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
      ring

namespace UpperGaussianAbel

open Complex Filter
open scoped Topology

variable {ι : Type*} [Countable ι]

/-- The absolutely summable exponential series after shifting the target edge to zero. -/
def series (w a : ι → ℂ) (t : ℝ) : ℂ :=
  ∑' i, a i * Complex.exp (w i * (t : ℂ))

private def transform (w a : ι → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), series w a t * Complex.exp (-z * (t : ℂ))

/-- The normalized Abel integral of the negative part of the real trace. -/
def negativeAbel (w a : ι → ℂ) (e : ℝ) : ℝ :=
  e * ∫ t in Ioi (0 : ℝ), (max 0 (-(series w a t).re)) * Real.exp (-e * t)

omit [Countable ι] in
private theorem norm_series_le (w a : ι → ℂ) (ha : Summable (fun i ↦ ‖a i‖))
    (hw : ∀ i, (w i).re ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖series w a t‖ ≤ ∑' i, ‖a i‖ := by
  classical
  have hterm (i : ι) : ‖a i * Complex.exp (w i * (t : ℂ))‖ ≤ ‖a i‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (hw i) ht))
  have hs : Summable (fun i ↦ ‖a i * Complex.exp (w i * (t : ℂ))‖) :=
    ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm ha)

private theorem series_measurable (w a : ι → ℂ) : Measurable (series w a) := by
  exact Measurable.tsum (fun i ↦ (by fun_prop : Measurable (fun t : ℝ ↦
    a i * Complex.exp (w i * (t : ℂ)))))

private theorem integrable_transform (w a : ι → ℂ) (ha : Summable (fun i ↦ ‖a i‖))
    (hw : ∀ i, (w i).re ≤ 0) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ series w a t * Complex.exp (-z * (t : ℂ))) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).const_mul
    (∑' i, ‖a i‖)).mono'
    ((series_measurable w a).mul (by fun_prop)).aestronglyMeasurable
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  change ‖series w a t * Complex.exp (-z * (t : ℂ))‖ ≤ _
  rw [norm_mul, Complex.norm_exp]
  rw [show (-z * (t : ℂ)).re = -z.re * t by simp [Complex.mul_re]]
  exact mul_le_mul_of_nonneg_right (norm_series_le w a ha hw ht.le) (Real.exp_nonneg _)

private theorem transform_eq_tsum (w a : ι → ℂ) (ha : Summable (fun i ↦ ‖a i‖))
    (hw : ∀ i, (w i).re ≤ 0) {z : ℂ} (hz : 0 < z.re) :
    transform w a z = ∑' i, a i / (z - w i) := by
  let F (i : ι) (t : ℝ) := a i * Complex.exp ((w i - z) * (t : ℂ))
  have hn (i : ι) : (w i - z).re < 0 := by rw [Complex.sub_re]; linarith [hw i]
  have hi (i : ι) : IntegrableOn (F i) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (hn i) 0).const_mul _
  have he (i : ι) : (∫ t in Ioi (0 : ℝ), F i t) = a i / (z - w i) := by
    rw [show (∫ t in Ioi (0 : ℝ), F i t) = a i * ∫ t in Ioi (0 : ℝ),
      Complex.exp ((w i - z) * t) from integral_const_mul _ _, integral_exp_mul_complex_Ioi (hn i)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show w i - z = -(z - w i) by ring, neg_div_neg_eq, one_div, div_eq_mul_inv]
  have hsum : Summable (fun i ↦ ∫ t in Ioi (0 : ℝ), ‖F i t‖) := by
    apply (ha.mul_right (∫ t in Ioi (0 : ℝ), Real.exp (-z.re * t))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    intro i
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hi i).norm
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hz) 0).const_mul _) measurableSet_Ioi
    intro t ht
    rw [show ‖F i t‖ = ‖a i‖ * Real.exp (((w i).re - z.re) * t) by
      simp [F, Complex.norm_exp]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith [hw i]) ht.le)) (norm_nonneg _)
  have hs := integral_tsum_of_summable_integral_norm hi hsum
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∑' i, F i t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [series, ← tsum_mul_right]
      apply tsum_congr
      intro i
      rw [mul_assoc, ← Complex.exp_add, show w i * (t : ℂ) + -z * t = (w i - z) * t by ring]
    _ = _ := hs.symm.trans (tsum_congr he)

private theorem edge_transform_limit (w a : ι → ℂ)
    (ha : Summable (fun i ↦ ‖a i‖)) (hw : ∀ i, (w i).re ≤ 0)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (b : ℂ) (hb : b.re = 0) :
    Tendsto (fun n ↦ (e n : ℂ) * transform w a ((e n : ℂ) + b)) atTop
      (𝓝 (∑' i, if w i = b then a i else 0)) := by
  classical
  have heC : Tendsto (fun n ↦ (e n : ℂ)) atTop (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ e) atTop (𝓝 (0 : ℂ))
    have ho : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
      simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
    exact ho.comp he0
  have hz (n : ℕ) : 0 < ((e n : ℂ) + b).re := by
    simpa only [Complex.add_re, Complex.ofReal_re, hb, add_zero] using he n
  have hn (n : ℕ) (i : ι) : e n ≤ ‖(e n : ℂ) + b - w i‖ := by
    apply le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, hb, add_zero]
    linarith [hw i]
  have hdom (n : ℕ) (i : ι) :
      ‖(e n : ℂ) * (a i / ((e n : ℂ) + b - w i))‖ ≤ ‖a i‖ := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (he n).le,
      ← mul_div_assoc, div_le_iff₀ ((he n).trans_le (hn n i)), mul_comm (e n)]
    exact mul_le_mul_of_nonneg_left (hn n i) (norm_nonneg _)
  simp_rw [transform_eq_tsum w a ha hw (hz _), ← tsum_mul_left]
  apply tendsto_tsum_of_dominated_convergence ha _ (Eventually.of_forall hdom)
  intro i
  by_cases h : w i = b
  · have hh (n : ℕ) :
        (e n : ℂ) * (a i / ((e n : ℂ) + b - w i)) = a i := by
      rw [h, add_sub_cancel_right, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (he n).ne')]
    rw [ite_eq_left h, show (fun n : ℕ ↦ (e n : ℂ) * (a i / ((e n : ℂ) + b - w i))) =
        (fun _ : ℕ ↦ a i) from funext hh]
    exact tendsto_const_nhds
  · have hne : b - w i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hd : Tendsto (fun n ↦ (e n : ℂ) + b - w i) atTop (𝓝 (b - w i)) := by
      simpa using (heC.add_const b).sub_const (w i)
    have hc : Tendsto (fun _ : ℕ ↦ a i) atTop (𝓝 (a i)) := tendsto_const_nhds
    have hq := hc.div hd hne
    rw [ite_eq_right h]
    simpa only [Pi.div_apply, zero_mul] using heC.mul hq

private theorem norm_shifted_transform_le (w a : ι → ℂ) (ha : Summable (fun i ↦ ‖a i‖))
    (hw : ∀ i, (w i).re ≤ 0) (hreal : ∀ t : ℝ, 0 < t → (series w a t).im = 0)
    {e : ℝ} (he : 0 < e) (b : ℂ) (hb : b.re = 0) :
    ‖(e : ℂ) * transform w a ((e : ℂ) + b)‖ ≤
      ((e : ℂ) * transform w a (e : ℂ)).re + 2 * negativeAbel w a e := by
  let Z (t : ℝ) : ℂ := series w a t * Complex.exp (-((e : ℂ) + b) * (t : ℂ))
  let F₀ (t : ℝ) : ℂ := series w a t * Complex.exp (-(e : ℂ) * (t : ℂ))
  let V (t : ℝ) : ℝ := (max 0 (-(series w a t).re)) * Real.exp (-e * t)
  have hi : IntegrableOn Z (Ioi (0 : ℝ)) :=
    integrable_transform w a ha hw (by simp [hb, he])
  have hi₀ : IntegrableOn F₀ (Ioi (0 : ℝ)) :=
    integrable_transform w a ha hw (by simpa using he)
  have hm : Measurable V := by
    exact (measurable_const.max ((Complex.continuous_re.measurable.comp
      (series_measurable w a)).neg)).mul (by fun_prop)
  have hn (t : ℝ) (ht : 0 < t) :
      max 0 (-(series w a t).re) ≤ ‖series w a t‖ := by
    apply max_le (norm_nonneg _)
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hivi : IntegrableOn V (Ioi (0 : ℝ)) := by
    apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).const_mul
      (∑' i, ‖a i‖)).mono' hm.aestronglyMeasurable
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    change ‖(max 0 (-(series w a t).re)) * Real.exp (-e * t)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((hn t ht).trans (norm_series_le w a ha hw ht.le))
      (Real.exp_nonneg _)
  have hre (t : ℝ) : (F₀ t).re = (series w a t).re * Real.exp (-e * t) := by
    have hex : Complex.exp (-(e : ℂ) * (t : ℂ)) = (Real.exp (-e * t) : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using
        (Complex.ofReal_exp (-e * t)).symm
    change (series w a t * Complex.exp (-(e : ℂ) * (t : ℂ))).re = _
    rw [hex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hnz (t : ℝ) (ht : 0 < t) : ‖Z t‖ = (F₀ t).re + 2 * V t := by
    have hcast : series w a t = ((series w a t).re : ℂ) :=
      Complex.ext (by simp) (by simp [hreal t ht])
    have hnorm : ‖series w a t‖ = |(series w a t).re| :=
      (congrArg norm hcast).trans (Complex.norm_real _)
    have hex : (-((e : ℂ) + b) * (t : ℂ)).re = -e * t := by
      simp [Complex.mul_re, hb]
    have hdr : ‖Z t‖ = |(series w a t).re| * Real.exp (-e * t) := by
      dsimp [Z]
      rw [norm_mul, Complex.norm_exp, hnorm, hex]
    rw [hdr, hre]
    dsimp [V]
    rw [← mul_assoc (2 : ℝ), ← add_mul]
    congr 1
    by_cases hp : 0 ≤ (series w a t).re
    · rw [abs_of_nonneg hp, max_eq_left (neg_nonpos.mpr hp)]
      ring
    · have hp' : (series w a t).re ≤ 0 := le_of_not_ge hp
      rw [abs_of_nonpos hp', max_eq_right (neg_nonneg.mpr hp')]
      ring
  calc
    _ = e * ‖∫ t in Ioi (0 : ℝ), Z t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le]
      rfl
    _ ≤ e * ∫ t in Ioi (0 : ℝ), ‖Z t‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) he.le
    _ = e * ∫ t in Ioi (0 : ℝ), ((F₀ t).re + 2 * V t) := by
      congr 1
      exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hnz)
    _ = _ := by
      have hi₀r : IntegrableOn (fun t ↦ (F₀ t).re) (Ioi (0 : ℝ)) := hi₀.re
      have hIreal : (∫ t in Ioi (0 : ℝ), (F₀ t).re) =
          (∫ t in Ioi (0 : ℝ), F₀ t).re := integral_re hi₀
      rw [integral_add hi₀r (hivi.const_mul 2), integral_const_mul, hIreal]
      change e * ((transform w a (e : ℂ)).re + 2 * (∫ t in Ioi (0 : ℝ), V t)) = _
      rw [Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      unfold negativeAbel
      ring

/-- Paper: Theorem 12.5.1.1, pp. 519–520.
Deviation: isolate the implication at the exact edge after strict exterior exclusion.
If all frequencies have nonpositive real part, a zero lower negative Abel limit
and a nonpositive real residue at zero force every aggregate edge coefficient to vanish.
The frequencies are centered by subtracting the real threshold. -/
theorem edgeCoefficient_eq_zero_of_negativeAbel (w a : ι → ℂ)
    (ha : Summable (fun i ↦ ‖a i‖)) (hw : ∀ i, (w i).re ≤ 0)
    (hreal : ∀ t : ℝ, 0 < t → (series w a t).im = 0)
    (hzero : ((∑' i, if w i = 0 then a i else 0) : ℂ).re ≤ 0)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hneg : Tendsto (fun n ↦ negativeAbel w a (e n)) atTop (𝓝 0))
    (b : ℂ) (hb : b.re = 0) :
    (∑' i, if w i = b then a i else 0) = 0 := by
  have hL := tendsto_norm.comp (edge_transform_limit w a ha hw e he he0 b hb)
  have hR₀ := Complex.continuous_re.continuousAt.tendsto.comp
    (edge_transform_limit w a ha hw e he he0 0 (by simp))
  simp only [add_zero] at hR₀
  have hR := hR₀.add (hneg.const_mul 2)
  simp only [mul_zero, add_zero] at hR
  apply norm_eq_zero.mp
  exact le_antisymm
    ((le_of_tendsto_of_tendsto hL hR
      (Eventually.of_forall fun n ↦ norm_shifted_transform_le w a ha hw hreal (he n) b hb)).trans hzero)
    (norm_nonneg _)

/-- In the distinct-site representation, each visible frequency on the exact edge
has zero coefficient under the negative Abel hypothesis. -/
theorem coefficient_eq_zero_at_edge_of_negativeAbel (w a : ι → ℂ)
    (ha : Summable (fun i ↦ ‖a i‖)) (hw : ∀ i, (w i).re ≤ 0)
    (hinj : Function.Injective w)
    (hreal : ∀ t : ℝ, 0 < t → (series w a t).im = 0)
    (hzero : ∀ i, w i = 0 → (a i).re ≤ 0)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hneg : Tendsto (fun n ↦ negativeAbel w a (e n)) atTop (𝓝 0))
    (i : ι) (hi : (w i).re = 0) :
    a i = 0 := by
  classical
  have hsum (j : ι) :
      (∑' k, if w k = w j then a k else 0) = a j := by
    rw [tsum_eq_single j]
    · simp
    · intro k hk
      simp [show w k ≠ w j from fun heq ↦ hk (hinj heq)]
  have hz : ((∑' j, if w j = 0 then a j else 0) : ℂ).re ≤ 0 := by
    by_cases h : ∃ j, w j = 0
    · obtain ⟨j, hj⟩ := h
      have hsj := hsum j
      rw [hj] at hsj
      rw [hsj]
      exact hzero j hj
    · simp [not_exists.mp h]
  rw [← hsum i]
  exact edgeCoefficient_eq_zero_of_negativeAbel w a ha hw hreal hz e he he0 hneg (w i) hi

omit [Countable ι] in
private theorem series_center (w a : ι → ℂ) (α t : ℝ) :
    series (fun i ↦ w i - (α : ℂ)) a t = series w a t * (Real.exp (-α * t) : ℂ) := by
  unfold series
  rw [← tsum_mul_right]
  apply tsum_congr
  intro i
  have harg : (w i - (α : ℂ)) * (t : ℂ) =
      w i * (t : ℂ) + ((-α * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc]

/-- The normalized negative Abel integral at the unshifted real threshold. -/
def negativeAbelAt (w a : ι → ℂ) (α e : ℝ) : ℝ :=
  e * ∫ t in Ioi (0 : ℝ), (max 0 (-(series w a t).re)) * Real.exp (-(α + e) * t)

omit [Countable ι] in
private theorem negativeAbel_center (w a : ι → ℂ) (α e : ℝ) :
    negativeAbel (fun i ↦ w i - (α : ℂ)) a e = negativeAbelAt w a α e := by
  unfold negativeAbel negativeAbelAt
  apply congrArg (fun x : ℝ ↦ e * x)
  apply integral_congr_ae
  filter_upwards with t
  rw [series_center, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hneg : max 0 (-((series w a t).re * Real.exp (-α * t))) =
      max 0 (-(series w a t).re) * Real.exp (-α * t) := by
    rw [max_mul_of_nonneg _ _ (Real.exp_nonneg _), zero_mul]
    exact congrArg (fun x : ℝ ↦ max 0 x) (neg_mul _ _).symm
  rw [hneg, show -(α + e) * t = -α * t + -e * t by ring, Real.exp_add, mul_assoc]

/-- The one-sided negative Abel criterion at an arbitrary exact real threshold.
All sites must lie on or below the threshold. The real coefficient at the
threshold is assumed nonpositive, and a sequence of positive Abel parameters
witnesses the vanishing lower negative Abel limit. -/
theorem coefficient_eq_zero_at_threshold_of_negativeAbel (w a : ι → ℂ) (α : ℝ)
    (ha : Summable (fun i ↦ ‖a i‖)) (hw : ∀ i, (w i).re ≤ α)
    (hinj : Function.Injective w)
    (hreal : ∀ t : ℝ, 0 < t → (series w a t).im = 0)
    (hzero : ∀ i, w i = (α : ℂ) → (a i).re ≤ 0)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hneg : Tendsto (fun n ↦ negativeAbelAt w a α (e n)) atTop (𝓝 0))
    (i : ι) (hi : (w i).re = α) :
    a i = 0 := by
  let wc (j : ι) := w j - (α : ℂ)
  have hwc (j : ι) : (wc j).re ≤ 0 := by
    simpa only [wc, Complex.sub_re, Complex.ofReal_re] using sub_nonpos.mpr (hw j)
  have hinjc : Function.Injective wc := by
    intro j k hjk
    apply hinj
    simpa only [wc, sub_add_cancel] using congrArg (fun z : ℂ ↦ z + (α : ℂ)) hjk
  have hrealc (t : ℝ) (ht : 0 < t) : (series wc a t).im = 0 := by
    change (series (fun j ↦ w j - (α : ℂ)) a t).im = 0
    rw [series_center, Complex.mul_im, hreal t ht, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  have hzeroc (j : ι) (hj : wc j = 0) : (a j).re ≤ 0 := hzero j (sub_eq_zero.mp hj)
  have hnegc : Tendsto (fun n ↦ negativeAbel wc a (e n)) atTop (𝓝 0) := by
    simpa only [wc, negativeAbel_center] using hneg
  have hic : (wc i).re = 0 := by simp [wc, hi]
  exact coefficient_eq_zero_at_edge_of_negativeAbel wc a ha hwc hinjc hrealc hzeroc
    e he he0 hnegc i hic

/-- An error below the target exponent does not affect the one-sided Abel
criterion for an individual frequency on the exact edge. The frequencies here
are translated so the edge has real part zero. -/
theorem coefficient_eq_zero_at_edge_of_observedNegativeAbel
    (w a : ι → ℂ) (ha : Summable (fun i ↦ ‖a i‖))
    (hw : ∀ i, (w i).re ≤ 0) (hinj : Function.Injective w)
    (hreal : ∀ t : ℝ, 0 < t → (series w a t).im = 0)
    (hzero : ∀ i, w i = 0 → (a i).re ≤ 0)
    (g : ℝ → ℝ) (hgm : Measurable g) {δ C : ℝ} (hδ : 0 < δ)
    (hclose : ∀ t ∈ Ioi (0 : ℝ), |(series w a t).re - g t| ≤ C * Real.exp (-δ * t))
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hig : ∀ n, IntegrableOn
      (fun t ↦ Real.exp (-e n * t) * max (-g t) 0) (Ioi 0))
    (hneg : Tendsto
      (fun n ↦ e n * ∫ t in Ioi (0 : ℝ), Real.exp (-e n * t) * max (-g t) 0)
      atTop (𝓝 0))
    (i : ι) (hi : (w i).re = 0) :
    a i = 0 := by
  let observed (n : ℕ) := e n * ∫ t in Ioi (0 : ℝ), Real.exp (-e n * t) * max (-g t) 0
  have hbound (n : ℕ) :
      |negativeAbel w a (e n) - observed n| ≤ e n * C / (e n + δ) := by
    have h := (RiemannMasullo.Isolated.integrable_negativeAbel_and_bound_of_exp_error
      (fun t ↦ (series w a t).re) g (Complex.continuous_re.measurable.comp
        (series_measurable w a)) hgm (he n) hδ hclose (hig n)).2
    simpa only [negativeAbel, observed, max_comm, mul_comm] using h
  have hright : Tendsto (fun n ↦ e n * C / (e n + δ)) atTop (𝓝 0) := by
    have hd : Tendsto ((fun n ↦ e n * C) / (fun n ↦ e n + δ))
        atTop (𝓝 (0 * C / (0 + δ))) :=
      (he0.mul (tendsto_const_nhds (x := C))).div
        (he0.add (tendsto_const_nhds (x := δ))) (by simpa using hδ.ne')
    change Tendsto (fun n ↦ e n * C / (e n + δ)) atTop (𝓝 (0 * C / (0 + δ))) at hd
    simpa only [zero_mul, zero_div] using hd
  have habs : Tendsto (fun n ↦ |negativeAbel w a (e n) - observed n|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hbound hright
  have hsub : Tendsto (fun n ↦ negativeAbel w a (e n) - observed n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  change Tendsto observed atTop (𝓝 0) at hneg
  have hs : Tendsto (fun n ↦ negativeAbel w a (e n)) atTop (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using hsub.add hneg
  exact coefficient_eq_zero_at_edge_of_negativeAbel w a ha hw hinj hreal hzero e he he0 hs i hi

end UpperGaussianAbel


namespace UpperGaussianAbel

open Complex ENNReal Filter
open scoped ENNReal Topology

private def laplace (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * (f t : ℂ)

private def moment (w : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  ((t : ℂ) ^ n / n.factorial) * w t

private theorem norm_moment (w : ℝ → ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖moment w n t‖ = (t ^ n / n.factorial) * ‖w t‖ := by
  simp [moment, norm_pow, Complex.norm_real, abs_of_nonneg ht]

private theorem integrable_weighted_moment (w : ℝ → ℂ) (hw : Measurable w)
    (r : ℝ) (hr : 0 < r)
    (hi : IntegrableOn (fun t : ℝ ↦ Real.exp (r * t) * ‖w t‖) (Ioi 0)) (n : ℕ) :
    IntegrableOn (moment w n) (Ioi 0) := by
  refine (hi.const_mul (r⁻¹ ^ n)).mono' (by
    unfold moment
    fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [norm_moment w n (le_of_lt ht)]
  calc
    (t ^ n / n.factorial) * ‖w t‖ =
        (r⁻¹ ^ n) * (((r * t) ^ n / n.factorial) * ‖w t‖) := by
      rw [mul_pow, inv_pow]
      field_simp [hr.ne', pow_ne_zero n hr.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    _ ≤ (r⁻¹ ^ n) * (Real.exp (r * t) * ‖w t‖) := by
      gcongr
      exact Real.pow_div_factorial_le_exp (r * t) (mul_nonneg hr.le (le_of_lt ht)) n

private theorem hasSum_weighted_moment (w : ℝ → ℂ) (hw : Measurable w)
    (r : ℝ) (hr : 0 < r)
    (hi : IntegrableOn (fun t : ℝ ↦ Real.exp (r * t) * ‖w t‖) (Ioi 0))
    {u : ℂ} (hu : ‖u‖ ≤ r) :
    HasSum (fun n : ℕ ↦ (∫ t in Ioi (0 : ℝ), moment w n t) * u ^ n)
      (∫ t in Ioi (0 : ℝ), Complex.exp (u * t) * w t) ∧
      Summable (fun n : ℕ ↦ ‖∫ t in Ioi (0 : ℝ), moment w n t‖ * r ^ n) := by
  let B (n : ℕ) (t : ℝ) := ((r * t) ^ n / n.factorial) * ‖w t‖
  have hBsum (t : ℝ) : HasSum (fun n ↦ B n t) (Real.exp (r * t) * ‖w t‖) := by
    simpa [B, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (r * t)).mul_right ‖w t‖
  have hBI : Integrable (fun t ↦ ∑' n, B n t) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [show (fun t ↦ ∑' n, B n t) = _ from funext fun t ↦ (hBsum t).tsum_eq]
    exact hi
  have hs := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n t ↦ moment w n t * u ^ n)
    (f := fun t ↦ Complex.exp (u * t) * w t)
    B (fun n ↦ by unfold moment; fun_prop)
    (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [norm_mul, norm_moment w n (le_of_lt ht), norm_pow]
      calc
        _ ≤ (t ^ n / n.factorial) * ‖w t‖ * r ^ n := by
          have htt : 0 ≤ t := le_of_lt ht
          gcongr
        _ = B n t := by simp [B, mul_pow]; ring)
    (Eventually.of_forall fun t ↦ (hBsum t).summable)
    hBI
    (Eventually.of_forall fun t ↦ by
      convert ((NormedSpace.expSeries_div_hasSum_exp (u * (t : ℂ))).mul_right (w t)) using 1
      · ext n
        simp [moment, mul_pow, div_eq_mul_inv]
        ring
      · rw [Complex.exp_eq_exp_ℂ])
  refine ⟨by simpa only [integral_mul_const] using hs, ?_⟩
  have hsum : Summable (fun n ↦ ∫ t in Ioi (0 : ℝ), B n t) :=
    (hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Ioi (0 : ℝ))) (F := B)
      B (fun n ↦ by unfold B; fun_prop)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        unfold B
        have htt : 0 ≤ t := le_of_lt ht
        positivity)
      (Eventually.of_forall fun t ↦ (hBsum t).summable) hBI
      (Eventually.of_forall hBsum)).summable
  refine hsum.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.le n))
    fun n ↦ ?_
  have heq : (∫ t in Ioi (0 : ℝ), B n t) =
      (∫ t in Ioi (0 : ℝ), ‖moment w n t‖) * r ^ n := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    change B n t = ‖moment w n t‖ * r ^ n
    rw [norm_moment w n (le_of_lt ht)]
    simp [B, mul_pow]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg hr.le n)

private def weight (f : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * t) * f t

private def coeff (f : ℝ → ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * ∫ t in Ioi (0 : ℝ), moment (weight f z) n t

private theorem integrable_weight (f : ℝ → ℝ) (z : ℂ) {a : ℝ} {r : ℝ}
    (hr : r = z.re - a)
    (hi : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (r * t) * ‖weight f z t‖) (Ioi 0) := by
  convert hi using 1
  ext t
  simp only [weight, Complex.norm_exp, norm_mul, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs]
  rw [← mul_assoc, ← Real.exp_add, hr]
  congr 2
  ring

private theorem hasFPowerSeriesAt_laplace (f : ℝ → ℝ) (hf : Measurable f)
    {a : ℝ} {z : ℂ} (ha : a < z.re)
    (hi : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * ‖f t‖) (Ioi 0)) :
    HasFPowerSeriesAt (laplace f) (FormalMultilinearSeries.ofScalars ℂ (coeff f z)) z := by
  let r : ℝ≥0 := ⟨z.re - a, (sub_pos.mpr ha).le⟩
  have hr : 0 < (r : ℝ) := sub_pos.mpr ha
  have hw : Measurable (weight f z) := by unfold weight; fun_prop
  have hri := integrable_weight f z (r := r) rfl hi
  refine ⟨r, ⟨?_, by exact_mod_cast hr, ?_⟩⟩
  · apply FormalMultilinearSeries.le_radius_of_summable
    have h := (hasSum_weighted_moment (weight f z) hw r hr hri
      (u := 0) (by simpa only [norm_zero] using hr.le)).2
    simpa [FormalMultilinearSeries.ofScalars_norm, coeff, norm_mul] using h
  · intro u hu
    have hu' : ‖u‖ ≤ (r : ℝ) := by
      rw [Metric.mem_eball, edist_zero_right] at hu
      exact_mod_cast hu.le
    have h := (hasSum_weighted_moment (weight f z) hw r hr hri
      (u := -u) (by simpa using hu')).1
    convert h using 1
    · ext n
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, coeff]
      rw [show -u = (-1 : ℂ) * u by simp, mul_pow]
      ring
    · unfold laplace
      apply integral_congr_ae
      filter_upwards with t
      unfold weight
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring

private theorem coeff_ofReal (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    coeff f x n = (-1 : ℂ) ^ n *
      ((∫ t in Ioi (0 : ℝ), (t ^ n / n.factorial) * (Real.exp (-x * t) * f t) : ℝ) : ℂ) := by
  unfold coeff
  congr 1
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  simp [moment, weight, Complex.ofReal_exp]

private theorem integrable_moment_laplace_ofReal (f : ℝ → ℝ) (hf : Measurable f)
    {a x : ℝ} (ha : a < x)
    (hi : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * ‖f t‖) (Ioi 0)) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t ^ n / n.factorial) * (Real.exp (-x * t) * f t)) (Ioi 0) := by
  have hri := integrable_weight f (x : ℂ) (r := x - a) (by simp) hi
  have hw : Measurable (weight f x) := by unfold weight; fun_prop
  have h := integrable_weighted_moment (weight f x) hw _ (sub_pos.mpr ha) hri n
  have h' := Complex.reCLM.integrable_comp h
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  simpa [Function.comp_def, moment, weight, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    using h'

/-- A holomorphic extension across a real point makes a Taylor series centered
strictly to its right converge at a real point strictly to its left. -/
private theorem exists_hasSum_left_of_analytic_extension
    {f g : ℂ → ℂ} {coeff : ℝ → ℕ → ℂ} {a : ℝ}
    (hg : AnalyticAt ℂ g (a : ℂ))
    (heq : ∀ᶠ z in 𝓝 (a : ℂ), a < z.re → g z = f z)
    (hmom : ∀ b : ℝ, a < b →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (coeff b)) (b : ℂ)) :
    ∃ b x : ℝ, a < b ∧ x < a ∧
      HasSum (fun n : ℕ => coeff b n * ((x : ℂ) - (b : ℂ)) ^ n) (g x) := by
  obtain ⟨p, r, hgr⟩ := hg
  obtain ⟨R, _, hRpos, hRlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hgr.r_pos
  have hR : 0 < R := ENNReal.ofReal_pos.mp hRpos
  have hgR := hgr.mono hRpos hRlt.le
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp heq
  let d : ℝ := min R t / 4
  have hd : 0 < d := div_pos (lt_min hR ht) (by norm_num)
  have hdR : 3 * d < R := by
    dsimp [d]
    linarith [min_le_left R t]
  have hdt : d < t := by
    dsimp [d]
    linarith [min_le_right R t]
  let b : ℝ := a + d
  let x : ℝ := a - d
  have hb : a < b := lt_add_of_pos_right a hd
  have hx : x < a := sub_lt_self a hd
  have hdnorm : ‖(d : ℂ)‖ₑ = ENNReal.ofReal d := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hd.le]
  have hgshift := hgR.changeOrigin (y := (d : ℂ))
    (show ‖(d : ℂ)‖ₑ < ENNReal.ofReal R by
      rw [hdnorm]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.le |>.mpr (by linarith))
  have hgshift' : HasFPowerSeriesOnBall g (p.changeOrigin (d : ℂ))
      (b : ℂ) (ENNReal.ofReal (R - d)) := by
    have hdnorm' : (‖(d : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal d := hdnorm
    simpa only [b, Complex.ofReal_add, ENNReal.ofReal_sub R hd.le, hdnorm']
      using hgshift
  have hbel : (b : ℂ) ∈ Metric.ball (a : ℂ) t := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    simpa [b, abs_of_pos hd] using hdt
  have hright : ∀ᶠ z : ℂ in 𝓝 (b : ℂ), a < z.re := by
    exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hb)
  have heqRight : g =ᶠ[𝓝 (b : ℂ)] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hbel, hright] with z hz hz'
    exact hsub hz hz'
  have hcoeff := hgshift'.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hmom b hb) heqRight
  have hxel : (x : ℂ) ∈ Metric.eball (b : ℂ) (ENNReal.ofReal (R - d)) := by
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by change a - d - (a + d) < 0; linarith)]
    dsimp [x, b]
    linarith
  refine ⟨b, x, hb, hx, ?_⟩
  simpa only [hcoeff, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    using hgshift'.hasSum_sub hxel

/-- Summing the nonnegative moments of a Laplace integral gives integrability at
the leftward evaluation point. -/
private theorem integrable_exp_neg_mul_of_summable_moments
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    {a b : ℝ} (hba : b ≤ a)
    (hmom : ∀ n : ℕ, IntegrableOn
      (fun t ↦ (t ^ n / n.factorial) * (Real.exp (-a * t) * f t)) (Ioi 0))
    (hsum : Summable (fun n : ℕ ↦ (a - b) ^ n *
      ∫ t in Ioi (0 : ℝ), (t ^ n / n.factorial) * (Real.exp (-a * t) * f t))) :
    IntegrableOn (fun t ↦ Real.exp (-b * t) * f t) (Ioi 0) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let q (t : ℝ) := Real.exp (-a * t) * f t
  let g (t : ℝ) := Real.exp (-b * t) * f t
  let terms (n : ℕ) (t : ℝ) := (a - b) ^ n * ((t ^ n / n.factorial) * q t)
  have hδ : 0 ≤ a - b := sub_nonneg.mpr hba
  have hq0 (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ q t :=
    mul_nonneg (Real.exp_nonneg _) (hf0 t ht)
  have hg0 : 0 ≤ᵐ[μ] g :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht ↦ mul_nonneg (Real.exp_nonneg _) (hf0 t ht))
  have hterms0 (n : ℕ) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ terms n t := by
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hqt := hq0 t ht
    dsimp [terms]
    positivity
  have hterms_ae (n : ℕ) : 0 ≤ᵐ[μ] terms n :=
    ae_restrict_of_forall_mem measurableSet_Ioi (hterms0 n)
  have hterms_int (n : ℕ) : Integrable (terms n) μ :=
    (hmom n).const_mul ((a - b) ^ n)
  have hsum' : Summable (fun n ↦ ∫ t, terms n t ∂μ) := by
    simpa only [terms, integral_const_mul] using hsum
  have hpoint (t : ℝ) : HasSum (fun n ↦ terms n t) (g t) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp ((a - b) * t)).mul_right (q t)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    convert hexp using 1
    · ext n
      rw [mul_pow]
      simp only [terms, div_eq_mul_inv]
      ring
    · dsimp [q, g]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have hlin :
      (∫⁻ t, ENNReal.ofReal (g t) ∂μ) =
        ∫⁻ t, ∑' n, ENNReal.ofReal (terms n t) ∂μ := by
    apply lintegral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro t ht
    change ENNReal.ofReal (g t) = ∑' n, ENNReal.ofReal (terms n t)
    rw [← (hpoint t).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterms0 n t ht) (hpoint t).summable
  have hmeas (n : ℕ) : AEMeasurable (fun t ↦ ENNReal.ofReal (terms n t)) μ :=
    (hterms_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg : Measurable g := by
    dsimp [g]
    fun_prop
  refine ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hg0).2 ?_⟩
  rw [hlin, lintegral_tsum hmeas]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hterms_int _) (hterms_ae _)]
  exact hsum'.tsum_ofReal_lt_top

private theorem summable_recentered_moments_of_complex
    (c : ℕ → ℝ) (a b : ℝ)
    (hsum : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (c n : ℂ) *
      ((b : ℂ) - (a : ℂ)) ^ n)) :
    Summable (fun n : ℕ ↦ (a - b) ^ n * c n) := by
  apply (RCLike.summable_ofReal (𝕜 := ℂ)).mp
  refine hsum.congr (fun n ↦ ?_)
  change (-1 : ℂ) ^ n * (c n : ℂ) * ((b : ℂ) - (a : ℂ)) ^ n =
    Complex.ofReal ((a - b) ^ n * c n)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    mul_comm ((-1 : ℂ) ^ n), mul_assoc, ← mul_pow, neg_one_mul, neg_sub]
  exact mul_comm _ _

private theorem integrable_abs_of_nonneg (f : ℝ → ℝ)
    (hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) (a : ℝ)
    (ha : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * ‖f t‖) (Ioi 0) := by
  exact ha.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
    simp [Real.norm_of_nonneg (hf0 t ht)])

/-- A Laplace transform of a nonnegative function has a real singularity at a
finite abscissa of convergence. -/
private theorem not_analytic_extension_of_laplace_abscissa (f : ℝ → ℝ)
    (hf : Measurable f) (hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    (a : ℝ)
    (hright : ∀ x : ℝ, a < x → IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) * f t) (Ioi 0))
    (hleft : ∀ x : ℝ, x < a → ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) * f t) (Ioi 0))
    (g : ℂ → ℂ) (heq : ∀ᶠ z in 𝓝 (a : ℂ), a < z.re → g z = laplace f z) :
    ¬ AnalyticAt ℂ g (a : ℂ) := by
  intro hg
  have hnear (x : ℝ) (hx : a < x) :
      ∃ y : ℝ, y < x ∧ IntegrableOn (fun t : ℝ ↦ Real.exp (-y * t) * ‖f t‖) (Ioi 0) := by
    obtain ⟨y, hy, hy'⟩ := exists_between hx
    exact ⟨y, hy', integrable_abs_of_nonneg f hf0 y (hright y hy)⟩
  obtain ⟨b, x, hb, hx, hs⟩ := exists_hasSum_left_of_analytic_extension hg heq
    (coeff := fun b ↦ coeff f b) fun b hb ↦ by
      obtain ⟨y, hy, hi⟩ := hnear b hb
      exact hasFPowerSeriesAt_laplace f hf (by simpa using hy) hi
  obtain ⟨y, hy, hi⟩ := hnear b hb
  have hsum := hs.summable
  simp only [coeff_ofReal] at hsum
  exact hleft x hx (integrable_exp_neg_mul_of_summable_moments f hf hf0
    (hx.trans hb).le (integrable_moment_laplace_ofReal f hf hy hi)
    (summable_recentered_moments_of_complex _ b x hsum))

/-- Increasing the real Laplace parameter preserves integrability on the positive ray. -/
private theorem integrableOn_exp_neg_mul_of_le (f : ℝ → ℝ) (hf : Measurable f)
    {a b : ℝ} (hab : a ≤ b)
    (ha : IntegrableOn (fun t ↦ Real.exp (-a * t) * f t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-b * t) * f t) (Ioi 0) := by
  apply Integrable.mono ha
    (show Measurable (fun t ↦ Real.exp (-b * t) * f t) by fun_prop).aestronglyMeasurable
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (mem_Ioi.mp ht).le))
    (abs_nonneg (f t))

/-- A nonempty Laplace convergence set that excludes a point above the threshold
has a finite abscissa strictly above the threshold. -/
private theorem exists_laplace_abscissa_of_not_integrable (f : ℝ → ℝ) (hf : Measurable f)
    {α x : ℝ} (hαx : α < x)
    (hx : ¬ IntegrableOn (fun t ↦ Real.exp (-x * t) * f t) (Ioi 0))
    (hex : ∃ y : ℝ, IntegrableOn (fun t ↦ Real.exp (-y * t) * f t) (Ioi 0)) :
    ∃ p : ℝ, α < p ∧
      (∀ y > p, IntegrableOn (fun t ↦ Real.exp (-y * t) * f t) (Ioi 0)) ∧
      (∀ y < p, ¬ IntegrableOn (fun t ↦ Real.exp (-y * t) * f t) (Ioi 0)) := by
  let S := {y : ℝ | IntegrableOn (fun t ↦ Real.exp (-y * t) * f t) (Ioi 0)}
  have hS : S.Nonempty := hex
  have hlower (y : ℝ) (hy : y ∈ S) : x ≤ y :=
    le_of_not_ge fun hyx ↦ hx (integrableOn_exp_neg_mul_of_le f hf hyx hy)
  have hB : BddBelow S := ⟨x, fun _ hy ↦ hlower _ hy⟩
  refine ⟨sInf S, hαx.trans_le (le_csInf hS hlower), ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hS hy
    exact integrableOn_exp_neg_mul_of_le f hf hzy.le hz
  · intro y hy hInt
    exact (not_le_of_gt hy) (csInf_le hB hInt)

private theorem lower_norm_sub_of_separated {v z w : ℂ} {r : ℝ}
    (hv : dist v z < r / 2) (hw : r ≤ dist w z) : r / 2 ≤ ‖v - w‖ := by
  have ht := dist_triangle w v z
  rw [dist_comm w v, dist_eq_norm v w] at ht
  linarith

private theorem cauchy_analyticAt_of_separated {ι : Type*} (w b : ι → ℂ)
    (hb : Summable (fun i ↦ ‖b i‖)) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i, r ≤ dist (w i) z) :
    AnalyticAt ℂ (fun v ↦ ∑' i, b i / (v - w i)) z := by
  let U := Metric.ball z (r / 2)
  have hU : IsOpen U := Metric.isOpen_ball
  have hlow (i : ι) (v : ℂ) (hv : v ∈ U) : r / 2 ≤ ‖v - w i‖ :=
    lower_norm_sub_of_separated hv (hsep i)
  have hD := Complex.differentiableOn_tsum_of_summable_norm (hb.div_const (r / 2))
    (F := fun i v ↦ b i / (v - w i)) (U := U)
    (fun i ↦ (differentiableOn_const (b i)).div (differentiableOn_id.sub_const _) (fun v hv ↦
      norm_ne_zero_iff.mp (lt_of_lt_of_le (half_pos hr) (hlow i v hv)).ne')) hU
    (fun i v hv ↦ by
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) (hlow i v hv))
  exact hD.analyticAt (hU.mem_nhds (Metric.mem_ball_self (half_pos hr)))

/-- An absolutely summable Cauchy series is holomorphic off its closed set of sites. -/
private theorem cauchy_analyticOnNhd_off_range {ι : Type*} (w b : ι → ℂ)
    (hb : Summable (fun i ↦ ‖b i‖)) (hclosed : IsClosed (range w)) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' i, b i / (z - w i)) (range w)ᶜ := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hz)
  exact cauchy_analyticAt_of_separated w b hb hr fun i ↦
    le_of_not_gt fun hi ↦ hball hi ⟨i, rfl⟩

/-- The term at an isolated site is its simple-pole part, with an analytic remainder. -/
private theorem cauchy_analytic_remainder_at_site {ι : Type*} (w b : ι → ℂ)
    (hw : Function.Injective w) (hb : Summable (fun i ↦ ‖b i‖)) (j : ι)
    (hdisc : ∀ᶠ z in 𝓝[≠] (w j), z ∉ range w) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (w j) ∧
      ∀ᶠ z in 𝓝[≠] (w j), (∑' i, b i / (z - w i)) = b j / (z - w j) + g z := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hdisc)
  have hsep (i : ι) (hi : i ≠ j) : r ≤ dist (w i) (w j) :=
    le_of_not_gt fun hd ↦ hball hd (fun h ↦ hi (hw h)) ⟨i, rfl⟩
  let A : Set ι := {i | i ≠ j}
  let g (z : ℂ) : ℂ := ∑' i : A, b i / (z - w i)
  have hg : AnalyticAt ℂ g (w j) :=
    cauchy_analyticAt_of_separated (fun i : A ↦ w i) (fun i : A ↦ b i)
      (hb.subtype (fun i ↦ i ≠ j)) hr fun i ↦ hsep i i.property
  refine ⟨g, hg, ?_⟩
  have hnear : Metric.ball (w j) (r / 2) ∈ 𝓝[≠] (w j) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))
  have hneq : ∀ᶠ z : ℂ in 𝓝[≠] (w j), z ≠ w j := self_mem_nhdsWithin
  filter_upwards [hnear, hneq] with z hz hzj
  let d := min (r / 2) ‖z - w j‖
  have hd : 0 < d := lt_min (half_pos hr) (norm_pos_iff.mpr (sub_ne_zero.mpr hzj))
  have hsum : Summable (fun i ↦ b i / (z - w i)) := by
    apply Summable.of_norm_bounded (hb.div_const d)
    intro i
    rw [norm_div]
    apply div_le_div_of_nonneg_left (norm_nonneg _) hd
    by_cases hi : i = j
    · simpa only [hi] using min_le_right (r / 2) ‖z - w j‖
    · exact (min_le_left _ _).trans (lower_norm_sub_of_separated hz (hsep i hi))
  rw [show g z = ∑' i : A, b i / (z - w i) from rfl, tsum_subtype A (fun i ↦ b i / (z - w i))]
  simpa only [A, Set.indicator, Set.mem_ofPred_eq, ite_not] using hsum.tsum_eq_add_tsum_ite j

/-- Multiplying by the local coordinate recovers the isolated residue. -/
private theorem tendsto_sub_mul_cauchy_at_site {ι : Type*} (w b : ι → ℂ)
    (hw : Function.Injective w) (hb : Summable (fun i ↦ ‖b i‖)) (j : ι)
    (hdisc : ∀ᶠ z in 𝓝[≠] (w j), z ∉ range w) :
    Tendsto (fun z ↦ (z - w j) * ∑' i, b i / (z - w i))
      (𝓝[≠] (w j)) (𝓝 (b j)) := by
  obtain ⟨g, hg, heq⟩ := cauchy_analytic_remainder_at_site w b hw hb j hdisc
  have hzero : Tendsto (fun z ↦ (z - w j) * g z) (𝓝[≠] (w j)) (𝓝 0) := by
    have hc : ContinuousAt (fun z ↦ (z - w j) * g z) (w j) :=
      (continuousAt_id.sub continuousAt_const).mul hg.continuousAt
    have hc' : Tendsto (fun z ↦ (z - w j) * g z) (𝓝[≠] (w j))
        (𝓝 ((w j - w j) * g (w j))) := hc.continuousWithinAt
    simpa only [sub_self, zero_mul] using hc'
  have hlim : Tendsto (fun z ↦ b j + (z - w j) * g z)
      (𝓝[≠] (w j)) (𝓝 (b j)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hzero
  apply hlim.congr'
  have hneq : ∀ᶠ z : ℂ in 𝓝[≠] (w j), z ≠ w j := self_mem_nhdsWithin
  filter_upwards [hneq, heq] with z hz hz'
  rw [hz', mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

/-- To the right of every site, termwise Laplace transformation gives the
Cauchy series. -/
private theorem laplace_series_eq_cauchy {ι : Type*} [Countable ι] (w b : ι → ℂ)
    (hb : Summable (fun i ↦ ‖b i‖)) {σ : ℝ} (hw : ∀ i, (w i).re ≤ σ)
    {z : ℂ} (hz : σ < z.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * ∑' i, b i * Complex.exp (w i * t)) =
      ∑' i, b i / (z - w i) := by
  let F (i : ι) (t : ℝ) := b i * Complex.exp ((w i - z) * t)
  have hn (i : ι) : (w i - z).re < 0 := by
    rw [Complex.sub_re]
    linarith [hw i]
  have hi (i : ι) : IntegrableOn (F i) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (hn i) 0).const_mul _
  have he (i : ι) : (∫ t in Ioi (0 : ℝ), F i t) = b i / (z - w i) := by
    rw [show (∫ t in Ioi (0 : ℝ), F i t) = b i * ∫ t in Ioi (0 : ℝ),
      Complex.exp ((w i - z) * t) from integral_const_mul _ _, integral_exp_mul_complex_Ioi (hn i)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show w i - z = -(z - w i) by ring, neg_div_neg_eq, one_div, div_eq_mul_inv]
  have hsum : Summable (fun i ↦ ∫ t in Ioi (0 : ℝ), ‖F i t‖) := by
    apply (hb.mul_right (∫ t in Ioi (0 : ℝ), Real.exp ((σ - z.re) * t))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    intro i
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hi i).norm
      ((integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0).const_mul _) measurableSet_Ioi
    intro t ht
    rw [show ‖F i t‖ = ‖b i‖ * Real.exp (((w i).re - z.re) * t) by simp [F, Complex.norm_exp]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (hw i) _) ht.le)) (norm_nonneg _)
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∑' i, F i t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      calc
        _ = b i * (Complex.exp (w i * t) * Complex.exp (-z * t)) := by ring
        _ = _ := by
          rw [← Complex.exp_add, show w i * (t : ℂ) + -z * t = (w i - z) * t by ring]
    _ = _ := (integral_tsum_of_summable_integral_norm hi hsum).symm.trans (tsum_congr he)

/-- A right half-plane with a countable set removed is preconnected. -/
private theorem cauchy_halfplane_compl_isPreconnected (E : Set ℂ) (hc : E.Countable) (a : ℝ) :
    IsPreconnected ({z : ℂ | a < z.re} \ E) := by
  let φ (z : ℂ) : ℂ := ⟨a + Real.exp z.re, z.im⟩
  have hφ : Continuous φ := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.add (Real.continuous_exp.comp Complex.continuous_re)).prodMk
      Complex.continuous_im)
  have hinj : Function.Injective φ := by
    intro x y h
    have hr : a + Real.exp x.re = a + Real.exp y.re := congrArg Complex.re h
    have hi := congrArg Complex.im h
    exact Complex.ext (Real.exp_injective (add_left_cancel hr)) hi
  have himage : φ '' (φ ⁻¹' E)ᶜ = {z : ℂ | a < z.re} \ E := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨lt_add_of_pos_right _ (Real.exp_pos _), hx⟩
    · rintro ⟨hz, hn⟩
      let x : ℂ := ⟨Real.log (z.re - a), z.im⟩
      have hx : φ x = z := by
        refine Complex.ext ?_ ?_
        · change a + Real.exp (Real.log (z.re - a)) = z.re
          rw [Real.exp_log (sub_pos.mpr hz)]
          ring
        · rfl
      exact ⟨x, fun h ↦ hn (hx ▸ h), hx⟩
  rw [← himage]
  exact ((hc.preimage hinj).isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; norm_num)).isPreconnected.image φ hφ.continuousOn

/-- Approaching a complex point along positive real increments gives its
punctured-neighborhood filter. -/
private theorem tendsto_add_ofReal_nhdsNE (p : ℂ) :
    Tendsto (fun d : ℝ ↦ p + (d : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] p) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun d : ℝ ↦ p + (d : ℂ)) (0 : ℝ) :=
      continuousAt_const.add Complex.continuous_ofReal.continuousAt
    simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d hd
    intro h
    have hd0 : (d : ℂ) = 0 := add_left_cancel (h.trans (add_zero p).symm)
    exact (mem_Ioi.mp hd).ne' (Complex.ofReal_eq_zero.mp hd0)

private theorem laplace_integrable_complex (f : ℝ → ℝ) (hf : Measurable f)
    {z : ℂ} (hi : IntegrableOn (fun t : ℝ ↦ Real.exp (-z.re * t) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (weight f z) (Ioi 0) := by
  refine hi.mono' (by unfold weight; fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [weight, Complex.norm_exp]

private theorem laplace_re_nonneg (f : ℝ → ℝ) (hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    {x : ℝ} :
    0 ≤ (laplace f x).re := by
  have he : laplace f x =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * f t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with t
    simp [Complex.ofReal_exp]
  rw [he, Complex.ofReal_re]
  apply integral_nonneg_of_ae
  exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht ↦
    mul_nonneg (Real.exp_nonneg _) (hf0 t ht))

private theorem laplace_analytic_halfplane (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    (a : ℝ) (hi : ∀ x : ℝ, a < x →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) * f t) (Ioi 0)) :
    AnalyticOnNhd ℂ (laplace f) {z | a < z.re} := by
  intro z hz
  obtain ⟨x, hx, hx'⟩ := exists_between (show a < z.re from hz)
  exact (hasFPowerSeriesAt_laplace f hf hx'
    (integrable_abs_of_nonneg f hf0 x (hi x hx))).analyticAt

private theorem tendsto_mul_analytic_on_positive_ray {f : ℂ → ℂ} {p : ℂ}
    (h : AnalyticAt ℂ f p) :
    Tendsto (fun d : ℝ ↦ (d : ℂ) * f (p + (d : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ha := tendsto_add_ofReal_nhdsNE p
  have hf := h.continuousAt.tendsto.comp (ha.mono_right nhdsWithin_le_nhds)
  have hc : Tendsto (fun d : ℝ ↦ (d : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  simpa only [zero_mul, Function.comp_def] using hc.mul hf

private theorem tendsto_residue_on_positive_ray {ι : Type*} (w a : ι → ℂ)
    (hinj : Function.Injective w) (ha : Summable fun i ↦ ‖a i‖) (i : ι)
    (hdisc : ∀ᶠ z in 𝓝[≠] w i, z ∉ range w) :
    Tendsto (fun d : ℝ ↦ (d : ℂ) * ∑' j, a j / (w i + (d : ℂ) - w j))
      (𝓝[>] (0 : ℝ)) (𝓝 (a i)) := by
  have ht := (tendsto_sub_mul_cauchy_at_site w a hinj ha i hdisc).comp
    (tendsto_add_ofReal_nhdsNE (w i))
  simpa only [Function.comp_def, add_sub_cancel_left] using ht

private theorem exists_real_above (a b : ℝ) :
    ∃ z : ℂ, a < z.re ∧ b < z.re := by
  refine ⟨((max a b + 1 : ℝ) : ℂ), ?_, ?_⟩
  · simpa only [Complex.ofReal_re] using (le_max_left a b).trans_lt (lt_add_one _)
  · simpa only [Complex.ofReal_re] using (le_max_right a b).trans_lt (lt_add_one _)

/-- An integrable negative weighted half-line part excludes every nonzero
coefficient strictly to the right of the convergence threshold, provided the
real sites have negative residues. -/
theorem coefficient_eq_zero_strict_of_negative_part_integrable
    {ι : Type*} [Countable ι] (w a : ι → ℂ) (α σ : ℝ)
    (hinj : Function.Injective w)
    (hdisc : ∀ z : ℂ, ∀ᶠ v in 𝓝[≠] z, v ∉ range w)
    (ha : Summable fun i ↦ ‖a i‖) (hw : ∀ i, (w i).re ≤ σ)
    (hreal : ∀ t ∈ Ioi (0 : ℝ), (∑' i, a i * Complex.exp (w i * t)).im = 0)
    (hrealpos : ∀ i, (w i).im = 0 → (a i).re < 0)
    (hneg : ∀ x > α, IntegrableOn (fun t ↦ Real.exp (-x * t) *
      max (-(∑' i, a i * Complex.exp (w i * t)).re) 0) (Ioi 0))
    (i : ι) (hi : α < (w i).re) : a i = 0 := by
  classical
  let S (t : ℝ) : ℂ := ∑' j, a j * Complex.exp (w j * t)
  let fp (t : ℝ) : ℝ := max (S t).re 0
  let fm (t : ℝ) : ℝ := max (-(S t).re) 0
  let C (z : ℂ) : ℂ := ∑' j, a j / (z - w j)
  let E := range w
  have hS : Measurable S := Measurable.tsum fun j ↦ by fun_prop
  have hmp : Measurable fp := (Complex.continuous_re.measurable.comp hS).max measurable_const
  have hmm : Measurable fm := (Complex.continuous_re.measurable.comp hS).neg.max measurable_const
  have hp0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fp t := fun _ _ ↦ le_max_right _ _
  have hm0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ fm t := fun _ _ ↦ le_max_right _ _
  have hclosed : IsClosed E :=
    (isClosed_and_discrete_iff.2 fun z ↦ Filter.disjoint_principal_right.2 (hdisc z)).1
  have hcan : AnalyticOnNhd ℂ C Eᶜ := cauchy_analyticOnNhd_off_range w a ha hclosed
  have hman : AnalyticOnNhd ℂ (laplace fm) {z | α < z.re} :=
    laplace_analytic_halfplane fm hmm hm0 α hneg
  have hpint (x : ℝ) (hx : σ < x) :
      IntegrableOn (fun t ↦ Real.exp (-x * t) * fp t) (Ioi 0) := by
    have hB := (integrableOn_exp_mul_Ioi (sub_neg.mpr hx) 0).const_mul (∑' j, ‖a j‖)
    apply hB.mono' (show Measurable (fun t ↦ Real.exp (-x * t) * fp t)
      from (by fun_prop)).aestronglyMeasurable
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hp0 t ht))]
    have hSbound : ‖S t‖ ≤ (∑' j, ‖a j‖) * Real.exp (σ * t) := by
      rw [← tsum_mul_right]
      refine tsum_of_norm_bounded (ha.mul_right (Real.exp (σ * t))).hasSum fun j ↦ ?_
      rw [norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      simpa using mul_le_mul_of_nonneg_right (hw j) (le_of_lt ht)
    have hfp : fp t ≤ ‖S t‖ :=
      max_le (Complex.re_le_norm _) (norm_nonneg _)
    calc
      _ ≤ Real.exp (-x * t) * ((∑' j, ‖a j‖) * Real.exp (σ * t)) :=
        mul_le_mul_of_nonneg_left (hfp.trans hSbound) (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hEq (p : ℝ) (hp : α ≤ p)
      (hpInt : ∀ x > p, IntegrableOn (fun t ↦ Real.exp (-x * t) * fp t) (Ioi 0)) :
      EqOn (laplace fp) (fun z ↦ C z + laplace fm z) ({z : ℂ | p < z.re} \ E) := by
    have hop : IsOpen {z : ℂ | p < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hos : IsOpen {z : ℂ | σ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    obtain ⟨z, hz, hzs⟩ := exists_real_above p σ
    have hzE : z ∉ E := by
      rintro ⟨j, rfl⟩
      exact not_lt_of_ge (hw j) hzs
    let U : Set ℂ := {z : ℂ | p < z.re} \ E
    have hfp : AnalyticOnNhd ℂ (laplace fp) U :=
      (laplace_analytic_halfplane fp hmp hp0 p hpInt).mono sdiff_subset
    have hcfm : AnalyticOnNhd ℂ (fun z ↦ C z + laplace fm z) U :=
      (hcan.mono (show U ⊆ Eᶜ from fun _ hz ↦ hz.2)).add
        (hman.mono (show U ⊆ {z : ℂ | α < z.re} from fun _ hz ↦ hp.trans_lt hz.1))
    apply hfp.eqOn_of_preconnected_of_eventuallyEq hcfm
      (cauchy_halfplane_compl_isPreconnected E (Set.countable_range w) p) (z₀ := z) ⟨hz, hzE⟩
    filter_upwards [hop.mem_nhds hz, hos.mem_nhds hzs] with z hzp hzs
    have hza : α < z.re := hp.trans_lt hzp
    have hpW := laplace_integrable_complex fp hmp (integrable_abs_of_nonneg fp hp0 _ (hpInt _ hzp))
    have hmW := laplace_integrable_complex fm hmm (integrable_abs_of_nonneg fm hm0 _ (hneg _ hza))
    have hs : laplace fp z - laplace fm z =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * S t := by
      change (∫ t in Ioi (0 : ℝ), weight fp z t) -
        (∫ t in Ioi (0 : ℝ), weight fm z t) = _
      rw [← integral_sub hpW hmW]
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      change weight fp z t - weight fm z t = _
      unfold weight
      rw [← mul_sub, ← Complex.ofReal_sub]
      congr 1
      rw [show fp t - fm t = (S t).re by
        dsimp [fp, fm]
        rcases le_total ((S t).re) 0 with r | r
        · rw [max_eq_right r, max_eq_left (neg_nonneg.mpr r), zero_sub, neg_neg]
        · rw [max_eq_left r, max_eq_right (neg_nonpos.mpr r), sub_zero]]
      exact Complex.ext (by simp) (by simp [show (S t).im = 0 from hreal t ht])
    rw [laplace_series_eq_cauchy w a ha hw hzs] at hs
    exact sub_eq_iff_eq_add.mp hs
  have hpabove (x : ℝ) (hx : α < x) :
      IntegrableOn (fun t ↦ Real.exp (-x * t) * fp t) (Ioi 0) := by
    by_contra hn
    obtain ⟨p, hp, hpInt, hpNo⟩ := exists_laplace_abscissa_of_not_integrable fp hmp hx hn
      ⟨σ + 1, hpint _ (lt_add_one _)⟩
    have hEqp := hEq p hp.le hpInt
    have hmAt : AnalyticAt ℂ (laplace fm) (p : ℂ) := hman _ (by simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hp)
    have haway := hdisc (p : ℂ)
    by_cases hpe : (p : ℂ) ∈ E
    · obtain ⟨j, hj⟩ := hpe
      have hre : (a j).re < 0 := hrealpos j (by rw [hj]; simp)
      have hlim := tendsto_residue_on_positive_ray w a hinj ha j (hdisc (w j))
      rw [hj] at hlim
      have hmLim := tendsto_mul_analytic_on_positive_ray hmAt
      have hcomb := hlim.add hmLim
      have hnear := (tendsto_add_ofReal_nhdsNE (p : ℂ)).eventually haway
      have hpos : Tendsto (fun d : ℝ ↦ (d : ℂ) * laplace fp ((p : ℂ) + (d : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (a j)) := by
        rw [← add_zero (a j)]
        apply hcomb.congr'
        filter_upwards [hnear, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d hd hdpos
        have hdr : p < ((p : ℂ) + (d : ℂ)).re := by
          simpa only [Complex.add_re, Complex.ofReal_re] using lt_add_of_pos_right p (mem_Ioi.mp hdpos)
        have he := hEqp ⟨hdr, hd⟩
        change laplace fp ((p : ℂ) + (d : ℂ)) =
          C ((p : ℂ) + (d : ℂ)) + laplace fm ((p : ℂ) + (d : ℂ)) at he
        change (d : ℂ) * C ((p : ℂ) + (d : ℂ)) +
          (d : ℂ) * laplace fm ((p : ℂ) + (d : ℂ)) = _
        rw [← mul_add, ← he]
      have hren := Complex.continuous_re.continuousAt.tendsto.comp hpos
      have hnon : 0 ≤ (a j).re := by
        apply ge_of_tendsto hren
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d hd
        have hh := laplace_re_nonneg fp hp0 (x := p + d)
        simpa [Function.comp_def, Complex.mul_re, ← Complex.ofReal_add] using
          mul_nonneg (le_of_lt (mem_Ioi.mp hd)) hh
      exact (not_le_of_gt hre) hnon
    · have he := (hclosed.isOpen_compl.mem_nhds hpe)
      exact not_analytic_extension_of_laplace_abscissa fp hmp hp0 p hpInt hpNo
        (fun z ↦ C z + laplace fm z)
        (by
          filter_upwards [he] with z hz hzp
          exact (hEqp ⟨hzp, hz⟩).symm)
        ((hcan _ hpe).add hmAt)
  have hEqα := hEq α le_rfl hpabove
  have hpAt : AnalyticAt ℂ (laplace fp) (w i) :=
    (laplace_analytic_halfplane fp hmp hp0 α hpabove) _ hi
  have hmAt : AnalyticAt ℂ (laplace fm) (w i) := hman _ hi
  have hlim := tendsto_residue_on_positive_ray w a hinj ha i (hdisc (w i))
  have hzero := tendsto_mul_analytic_on_positive_ray (hpAt.sub hmAt)
  have hnear := (tendsto_add_ofReal_nhdsNE (w i)).eventually (hdisc (w i))
  apply tendsto_nhds_unique hlim
  apply hzero.congr'
  filter_upwards [hnear, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d hd hdpos
  have hdr : α < (w i + (d : ℂ)).re := by
    rw [Complex.add_re, Complex.ofReal_re]
    exact hi.trans (lt_add_of_pos_right _ (mem_Ioi.mp hdpos))
  change (d : ℂ) * (laplace fp (w i + (d : ℂ)) - laplace fm (w i + (d : ℂ))) = _
  have he : laplace fp (w i + (d : ℂ)) =
      C (w i + (d : ℂ)) + laplace fm (w i + (d : ℂ)) := hEqα ⟨hdr, hd⟩
  rw [he, add_sub_cancel_right]


/-- A sequence of finite, vanishing negative Abel means excludes every
frequency on or beyond the threshold. The real-frequency coefficients have
negative real part and the frequency set has no finite accumulation. -/
theorem re_lt_of_negativeAbelAt {ι : Type*} [Countable ι] (w a : ι → ℂ) (α σ : ℝ)
    (hinj : Function.Injective w)
    (hdisc : ∀ z : ℂ, ∀ᶠ v in 𝓝[≠] z, v ∉ range w)
    (ha : Summable (fun i ↦ ‖a i‖)) (hne : ∀ i, a i ≠ 0) (hw : ∀ i, (w i).re ≤ σ)
    (hreal : ∀ t : ℝ, 0 < t → (series w a t).im = 0)
    (hrealpos : ∀ i, (w i).im = 0 → (a i).re < 0)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hint : ∀ n, IntegrableOn (fun t ↦ Real.exp (-(α + e n) * t) *
      max (-(series w a t).re) 0) (Ioi 0))
    (hneg : Tendsto (fun n ↦ negativeAbelAt w a α (e n)) atTop (𝓝 0))
    (i : ι) :
    (w i).re < α := by
  have hm : Measurable (fun t ↦ max (-(series w a t).re) 0) := by
    have hS : Measurable (series w a) := Measurable.tsum fun j ↦ by fun_prop
    exact (Complex.continuous_re.measurable.comp hS).neg.max measurable_const
  have hi (x : ℝ) (hx : α < x) :
      IntegrableOn (fun t ↦ Real.exp (-x * t) * max (-(series w a t).re) 0) (Ioi 0) := by
    have hsmall : ∀ᶠ n in atTop, e n < x - α :=
      he0.eventually (gt_mem_nhds (sub_pos.mpr hx))
    obtain ⟨n, hn⟩ := hsmall.exists
    exact integrableOn_exp_neg_mul_of_le _ hm (by linarith) (hint n)
  have hle (j : ι) : (w j).re ≤ α := by
    by_contra! hj
    exact hne j (coefficient_eq_zero_strict_of_negative_part_integrable w a α σ
      hinj hdisc ha hw (fun t ht ↦ hreal t ht) hrealpos hi j hj)
  apply lt_of_le_of_ne (hle i)
  intro hEq
  exact hne i (coefficient_eq_zero_at_threshold_of_negativeAbel w a α ha hle hinj hreal
    (fun j h ↦ (hrealpos j (by rw [h]; simp)).le) e he he0 hneg i hEq)

/-- An exponentially accurate observation transfers the complete strict and
exact-edge negative Abel test to the underlying exponential series. -/
theorem re_lt_of_observedNegativeAbelAt {ι : Type*} [Countable ι] (w a : ι → ℂ)
    (α σ : ℝ) (hinj : Function.Injective w)
    (hdisc : ∀ z : ℂ, ∀ᶠ v in 𝓝[≠] z, v ∉ range w)
    (ha : Summable (fun i ↦ ‖a i‖)) (hne : ∀ i, a i ≠ 0) (hw : ∀ i, (w i).re ≤ σ)
    (hreal : ∀ t : ℝ, 0 < t → (series w a t).im = 0)
    (hrealpos : ∀ i, (w i).im = 0 → (a i).re < 0)
    (g : ℝ → ℝ) (hg : Measurable g) {β C : ℝ} (hβ : β < α)
    (hclose : ∀ t ∈ Ioi (0 : ℝ), |(series w a t).re - g t| ≤ C * Real.exp (β * t))
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hint : ∀ n, IntegrableOn (fun t ↦ Real.exp (-(α + e n) * t) * max (-g t) 0) (Ioi 0))
    (hneg : Tendsto (fun n ↦ e n * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(α + e n) * t) * max (-g t) 0) atTop (𝓝 0))
    (i : ι) : (w i).re < α := by
  let f (t : ℝ) : ℝ := (series w a t).re
  let f₀ (t : ℝ) : ℝ := Real.exp (-α * t) * f t
  let g₀ (t : ℝ) : ℝ := Real.exp (-α * t) * g t
  have hf : Measurable f :=
    Complex.continuous_re.measurable.comp (series_measurable w a)
  have hfm : Measurable f₀ := by unfold f₀; fun_prop
  have hgm : Measurable g₀ := by unfold g₀; fun_prop
  have hdiff (t : ℝ) (ht : t ∈ Ioi 0) :
      |f₀ t - g₀ t| ≤ C * Real.exp (-(α - β) * t) := by
    change |Real.exp (-α * t) * f t - Real.exp (-α * t) * g t| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-α * t) * (C * Real.exp (β * t)) :=
        mul_le_mul_of_nonneg_left (hclose t ht) (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hweight (u : ℝ → ℝ) (d t : ℝ) :
      Real.exp (-d * t) * max (-(Real.exp (-α * t) * u t)) 0 =
        Real.exp (-(α + d) * t) * max (-u t) 0 := by
    have he : max (-(Real.exp (-α * t) * u t)) 0 =
        Real.exp (-α * t) * max (-u t) 0 := by
      rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_zero, mul_neg]
    rw [he, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  let observed (n : ℕ) : ℝ := e n * ∫ t in Ioi (0 : ℝ),
    Real.exp (-(α + e n) * t) * max (-g t) 0
  have hfweight (n : ℕ) :
      (fun t ↦ Real.exp (-e n * t) * max (-f₀ t) 0) =
        (fun t ↦ Real.exp (-(α + e n) * t) * max (-f t) 0) :=
    funext (hweight f (e n))
  have hgweight (n : ℕ) :
      (fun t ↦ Real.exp (-e n * t) * max (-g₀ t) 0) =
        (fun t ↦ Real.exp (-(α + e n) * t) * max (-g t) 0) :=
    funext (hweight g (e n))
  have hstep (n : ℕ) :=
    integrable_negativeAbel_and_bound_of_exp_error f₀ g₀ hfm hgm (he n) (sub_pos.mpr hβ)
      hdiff (by rw [hgweight]; exact hint n)
  have hInt (n : ℕ) : IntegrableOn (fun t ↦ Real.exp (-(α + e n) * t) *
      max (-(series w a t).re) 0) (Ioi 0) := by
    have h := (hstep n).1
    rw [hfweight] at h
    exact h
  have hsmall (n : ℕ) :
      |negativeAbelAt w a α (e n) - observed n| ≤ e n * C / (e n + (α - β)) := by
    have h := (hstep n).2
    rw [hfweight, hgweight] at h
    simpa only [negativeAbelAt, observed, f, max_comm, mul_comm] using h
  have hbound : Tendsto (fun n ↦ e n * C / (e n + (α - β))) atTop (𝓝 0) := by
    have hd : Tendsto ((fun n ↦ e n * C) / (fun n ↦ e n + (α - β)))
        atTop (𝓝 (0 * C / (0 + (α - β)))) :=
      (he0.mul (tendsto_const_nhds (x := C))).div
        (he0.add (tendsto_const_nhds (x := α - β))) (by
          rw [zero_add]
          exact (sub_pos.mpr hβ).ne')
    change Tendsto (fun n ↦ e n * C / (e n + (α - β))) atTop
      (𝓝 (0 * C / (0 + (α - β)))) at hd
    simpa only [zero_mul, zero_div] using hd
  have habs : Tendsto (fun n ↦ |negativeAbelAt w a α (e n) - observed n|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hsmall hbound
  have hsub : Tendsto (fun n ↦ negativeAbelAt w a α (e n) - observed n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  have hs : Tendsto (fun n ↦ negativeAbelAt w a α (e n)) atTop (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using hsub.add (show Tendsto observed atTop (𝓝 0) from hneg)
  exact re_lt_of_negativeAbelAt w a α σ hinj hdisc ha hne hw hreal hrealpos e he he0 hInt hs i

end UpperGaussianAbel

section StripClearance

private theorem exists_interval_point_of_summable_radii {ι : Type*} [Countable ι]
    (center radius : ι → ℝ) {a b δ : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ i, 0 ≤ radius i) (hsum : Summable radius)
    (hsize : (2 * δ) * (∑' i, radius i) < b - a) :
    ∃ x ∈ Ioo a b, ∀ i, δ * radius i ≤ |x - center i| := by
  let bad (i : ι) := Ioo (center i - δ * radius i) (center i + δ * radius i)
  have hbad : volume (⋃ i, bad i) < volume (Ioo a b) := by
    calc
      volume (⋃ i, bad i) ≤ ∑' i, volume (bad i) := measure_iUnion_le _
      _ = ∑' i, ENNReal.ofReal ((2 * δ) * radius i) := by
        apply tsum_congr
        intro i
        change volume (Ioo (center i - δ * radius i) (center i + δ * radius i)) = _
        rw [Real.volume_Ioo]
        congr 1
        ring
      _ = ENNReal.ofReal ((2 * δ) * ∑' i, radius i) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ mul_nonneg (mul_nonneg (by norm_num) hδ.le) (hnonneg i))
          (hsum.mul_left (2 * δ)), tsum_mul_left]
      _ < volume (Ioo a b) := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (tsum_nonneg hnonneg))).mpr hsize
  have hpoint : ¬ Ioo a b ⊆ ⋃ i, bad i := fun h ↦ hbad.not_ge (measure_mono h)
  obtain ⟨x, hx, hxout⟩ := Set.not_subset.mp hpoint
  refine ⟨x, hx, fun i ↦ le_of_not_gt ?_⟩
  intro hi
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hi
  exact hxout (mem_iUnion.mpr ⟨i, by
    change center i - δ * radius i < x ∧ x < center i + δ * radius i
    constructor <;> linarith⟩)

/-- Choose two nearby strip widths surrounding a prescribed positive real offset.
A summable inverse-square height weight gives simultaneous polynomial clearance from
both signs of the two widths, independent of the actual heights of the sites. -/
theorem exists_close_clear_strip_widths {ι : Type*} [Countable ι]
    (w : ι → ℂ) (hsum : Summable (fun i ↦ 1 / (1 + |(w i).im|) ^ 2))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ β γ δ : ℝ, 0 < β ∧ β < r ∧ r < γ ∧ γ < 1 / 2 ∧ γ < 2 * β ∧ 0 < δ ∧
      ∀ i, δ / (1 + |(w i).im|) ^ 2 ≤ |β - (|(w i).re|)| ∧
        δ / (1 + |(w i).im|) ^ 2 ≤ |γ - (|(w i).re|)| := by
  let radius (i : ι) : ℝ := 1 / (1 + |(w i).im|) ^ 2
  let center (i : ι) : ℝ := |(w i).re|
  let a : ℝ := 3 * r / 4
  let b : ℝ := min (1 / 2) (3 * r / 2)
  have ha : a < r := by dsimp [a]; linarith
  have hb : r < b := lt_min hr' (by linarith)
  have hnonneg (i : ι) : 0 ≤ radius i := by dsimp [radius]; positivity
  have hsum' : 0 ≤ ∑' i, radius i := tsum_nonneg hnonneg
  let d : ℝ := min (r - a) (b - r)
  have hd : 0 < d := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  let δ : ℝ := d / (4 * (1 + ∑' i, radius i))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsize : (2 * δ) * (∑' i, radius i) < d := by
    have hden : 0 < 4 * (1 + ∑' i, radius i) := by positivity
    calc
      (2 * δ) * (∑' i, radius i) =
          (2 * d * (∑' i, radius i)) / (4 * (1 + ∑' i, radius i)) := by
        dsimp [δ]
        ring
      _ < d := (div_lt_iff₀ hden).mpr (by nlinarith)
  obtain ⟨β, hβ, hclearβ⟩ := exists_interval_point_of_summable_radii center radius hδ
    hnonneg hsum (hsize.trans_le (min_le_left _ _))
  obtain ⟨γ, hγ, hclearγ⟩ := exists_interval_point_of_summable_radii center radius hδ
    hnonneg hsum (hsize.trans_le (min_le_right _ _))
  refine ⟨β, γ, δ, ?_, hβ.2, hγ.1, hγ.2.trans_le (min_le_left _ _), ?_, hδ,
    fun i ↦ ⟨?_, ?_⟩⟩
  · have hβ₀ := hβ.1
    dsimp [a] at hβ₀
    linarith
  · have hβ₀ := hβ.1
    dsimp [a] at hβ₀
    have hγ₀ := hγ.2.trans_le (min_le_right (1 / 2 : ℝ) (3 * r / 2))
    linarith
  · simpa [center, radius, div_eq_mul_inv] using hclearβ i
  · simpa [center, radius, div_eq_mul_inv] using hclearγ i

/-- The adjacent-width choice applies simultaneously to every positive divisor site of
a completed Hecke function, with no hypothesis on the real parts of the sites. -/
theorem exists_close_clear_completedHecke_widths {F : Type*} [Field F] [NumberField F]
    (χ : PontryaginDual (IdeleClassGroup (𝓞 F) F))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    ∃ β γ δ : ℝ, 0 < β ∧ β < r ∧ r < γ ∧ γ < 1 / 2 ∧ γ < 2 * β ∧ 0 < δ ∧
      ∀ s : ℂ, 0 < MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ s →
        δ / (1 + |s.im|) ^ 2 ≤ |β - (|s.re - 1 / 2|)| ∧
        δ / (1 + |s.im|) ^ 2 ≤ |γ - (|s.re - 1 / 2|)| := by
  let D := MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ
  let Z := {s : ℂ // 0 < D s}
  let w (z : Z) := z.val - ((1 / 2 : ℝ) : ℂ)
  have hweighted : Summable (fun z : Z ↦ (D z.val : ℝ) / (1 + |z.val.im|) ^ 2) :=
    explicitFormulaCompletedHeckeL_summable_divisor_div_sq χ
  have hsum : Summable (fun z : Z ↦ (1 : ℝ) / (1 + |z.val.im|) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) hweighted
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hpos : (1 : ℤ) ≤ D z.val := z.property
    exact_mod_cast hpos
  let : Countable Z := Set.countable_univ_iff.mp (hsum.countable_support.mono fun z _ ↦
    show (1 : ℝ) / (1 + |z.val.im|) ^ 2 ≠ 0 from by positivity)
  have hsum' : Summable (fun z : Z ↦ 1 / (1 + |(w z).im|) ^ 2) := by
    simpa only [w, Complex.sub_im, Complex.ofReal_im, sub_zero] using hsum
  obtain ⟨β, γ, δ, hβ, hβr, hrγ, hγ, hγβ, hδ, hclear⟩ :=
    exists_close_clear_strip_widths w hsum' hr hr'
  refine ⟨β, γ, δ, hβ, hβr, hrγ, hγ, hγβ, hδ, fun s hs ↦ ?_⟩
  simpa only [w, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] using hclear ⟨s, hs⟩

end StripClearance

namespace UpperGaussianAbel

open Filter Function
open scoped Topology

private def reflectedCoefficient (a : ℂ → ℂ) (z : ℂ) : ℂ :=
  (a z + star (a (star z))) / 2

private theorem summable_reflectedCoefficient {a : ℂ → ℂ}
    (ha : Summable (fun z ↦ ‖a z‖)) :
    Summable (fun z ↦ ‖reflectedCoefficient a z‖) := by
  have hbar := ha.comp_injective (star_injective : Function.Injective (star : ℂ → ℂ))
  refine ((ha.add hbar).div_const (2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro z
  rw [reflectedCoefficient, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have h := norm_add_le (a z) (star (a (star z)))
  simpa only [norm_star, Function.comp_def] using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)

private theorem summable_norm_exp_of_support_re_le {a : ℂ → ℂ} {σ t : ℝ}
    (ha : Summable (fun z ↦ ‖a z‖)) (hσ : ∀ z, a z ≠ 0 → z.re ≤ σ)
    (ht : 0 ≤ t) :
    Summable (fun z : ℂ ↦ ‖a z * Complex.exp (z * (t : ℂ))‖) := by
  refine (ha.mul_right (Real.exp (σ * t))).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro z
  by_cases hz : a z = 0
  · simp [hz]
  · rw [norm_mul, Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hσ z hz) ht)) (norm_nonneg _)

private theorem star_exp_mul_real (z : ℂ) (t : ℝ) :
    star (Complex.exp (z * (t : ℂ))) = Complex.exp (star z * (t : ℂ)) := by
  simp only [Complex.exp_eq_exp_ℂ, NormedSpace.star_exp, star_mul]
  rw [show star (t : ℂ) = (t : ℂ) by simp, mul_comm]

private theorem reflectedCoefficient_tsum (a : ℂ → ℂ) {σ t : ℝ}
    (ha : Summable (fun z ↦ ‖a z‖)) (hσ : ∀ z, a z ≠ 0 → z.re ≤ σ)
    (ht : 0 ≤ t) :
    ∑' z : ℂ, reflectedCoefficient a z * Complex.exp (z * (t : ℂ)) =
      Complex.ofReal (∑' z : ℂ, a z * Complex.exp (z * (t : ℂ))).re := by
  let f : ℂ → ℂ := fun z ↦ a z * Complex.exp (z * (t : ℂ))
  let e : ℂ ≃ ℂ := ⟨star, star, star_star, star_star⟩
  have hf : Summable f := (summable_norm_exp_of_support_re_le ha hσ ht).of_norm
  have hbar : Summable (fun z ↦ star (f (e z))) := (hf.comp_injective e.injective).star
  have hfun (z : ℂ) : reflectedCoefficient a z * Complex.exp (z * (t : ℂ)) =
      (f z + star (f (e z))) / 2 := by
    change (a z + star (a (star z))) / 2 * Complex.exp (z * (t : ℂ)) =
      (a z * Complex.exp (z * (t : ℂ)) +
        star (a (star z) * Complex.exp (star z * (t : ℂ)))) / 2
    rw [star_mul, star_exp_mul_real, star_star]
    ring
  simp_rw [hfun]
  rw [tsum_div_const, hf.tsum_add hbar, ← tsum_star, e.tsum_eq f]
  change ((∑' z, f z) + star (∑' z, f z)) / 2 = Complex.ofReal (∑' z, f z).re
  apply Complex.ext <;> simp

private theorem reflectedCoefficient_no_accumulation {a : ℂ → ℂ}
    (hd : ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, a u = 0) :
    ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, reflectedCoefficient a u = 0 := by
  intro z
  have ht : Tendsto (star : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] (star z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_star.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun he ↦ hu (star_injective he)
  filter_upwards [hd z, ht.eventually (hd (star z))] with u hu huv
  rw [reflectedCoefficient, hu, huv]
  simp

/-- Restrict the conjugate-averaged coefficients to their support before applying
the one-sided exterior criterion to the real part of the original series. -/
private theorem re_lt_of_observed_reflected_series (a : ℂ → ℂ)
    (α σ : ℝ)
    (ha : Summable (fun z ↦ ‖a z‖)) (hσ : ∀ z, a z ≠ 0 → z.re ≤ σ)
    (hd : ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, a u = 0)
    (hrealneg : ∀ z, z.im = 0 → reflectedCoefficient a z ≠ 0 →
      (reflectedCoefficient a z).re < 0)
    (g : ℝ → ℝ) (hg : Measurable g) {β C : ℝ} (hβ : β < α)
    (hclose : ∀ t ∈ Ioi (0 : ℝ), |(∑' z : ℂ, a z * Complex.exp (z * (t : ℂ))).re - g t| ≤
      C * Real.exp (β * t))
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hint : ∀ n, IntegrableOn (fun t ↦ Real.exp (-(α + e n) * t) * max (-g t) 0) (Ioi 0))
    (hneg : Tendsto (fun n ↦ e n * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(α + e n) * t) * max (-g t) 0) atTop (𝓝 0))
    (z : ℂ) (hz : reflectedCoefficient a z ≠ 0) : z.re < α := by
  let q := reflectedCoefficient a
  let S := Function.support q
  have hq := summable_reflectedCoefficient ha
  have hsc : S.Countable :=
    hq.countable_support.mono fun z hz ↦ norm_ne_zero_iff.mpr hz
  let : Countable S := hsc.to_subtype
  let w : S → ℂ := Subtype.val
  let b : S → ℂ := fun s ↦ q s.val
  have hb : Summable (fun s : S ↦ ‖b s‖) := hq.comp_injective Subtype.val_injective
  have hw (s : S) : (w s).re ≤ σ := by
    by_contra! h
    have h₁ : a (w s) = 0 := by
      by_contra h'
      exact (not_le_of_gt h) (hσ _ h')
    have h₂ : a (star (w s)) = 0 := by
      by_contra h'
      exact (not_le_of_gt h) (by simpa using hσ _ h')
    have hne : reflectedCoefficient a (w s) ≠ 0 := s.property
    exact hne (by rw [reflectedCoefficient, h₁, h₂]; simp)
  have hbd (v : ℂ) : ∀ᶠ u in 𝓝[≠] v, u ∉ range w := by
    filter_upwards [reflectedCoefficient_no_accumulation hd v] with u hu
    rintro ⟨s, rfl⟩
    exact s.property hu
  have hsum (t : ℝ) (ht : 0 < t) : series w b t =
      Complex.ofReal (∑' z : ℂ, a z * Complex.exp (z * (t : ℂ))).re := by
    calc
      series w b t = ∑' z : ℂ, q z * Complex.exp (z * (t : ℂ)) := by
        change (∑' s : S, q s.val * Complex.exp (s.val * (t : ℂ))) = _
        rw [tsum_subtype S (fun z : ℂ ↦ q z * Complex.exp (z * (t : ℂ)))]
        apply tsum_congr
        intro u
        by_cases hu : u ∈ S
        · exact indicator_of_mem hu _
        · have h₀ : q u = 0 := notMem_support.mp hu
          rw [indicator_of_notMem hu, h₀, zero_mul]
      _ = _ := reflectedCoefficient_tsum a ha hσ ht.le
  have him (t : ℝ) (ht : 0 < t) : (series w b t).im = 0 := by
    rw [hsum t ht, Complex.ofReal_im]
  have hclose' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      |(series w b t).re - g t| ≤ C * Real.exp (β * t) := by
    rw [hsum t ht, Complex.ofReal_re]
    exact hclose t ht
  exact re_lt_of_observedNegativeAbelAt w b α σ Subtype.val_injective hbd hb
    (fun s ↦ s.property) hw him (fun s hs ↦ hrealneg s.val hs s.property)
    g hg hβ hclose' e he he0 hint hneg ⟨z, hz⟩


variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F


private def rightAnnularMultiplicity
    (χ : PontryaginDual C𝔽) (β γ : ℝ) (z : ℂ) : ℝ :=
  if β < z.re ∧ z.re < γ then
    max (MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ (z + (1 / 2 : ℂ)) : ℝ) 0
  else 0

private theorem rightAnnularMultiplicity_nonneg
    (χ : PontryaginDual C𝔽) (β γ : ℝ) (z : ℂ) :
    0 ≤ rightAnnularMultiplicity χ β γ z := by
  unfold rightAnnularMultiplicity
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

private theorem rightAnnularMultiplicity_pos_iff
    (χ : PontryaginDual C𝔽) (β γ : ℝ) (z : ℂ) :
    0 < rightAnnularMultiplicity χ β γ z ↔
      (β < z.re ∧ z.re < γ) ∧
        0 < MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ (z + (1 / 2 : ℂ)) := by
  unfold rightAnnularMultiplicity
  split_ifs with h
  · simp only [lt_max_iff, lt_irrefl, or_false, h, true_and, Int.cast_pos]
  · simp [h]

private theorem rightAnnularMultiplicity_discrete
    (χ : PontryaginDual C𝔽) (β γ : ℝ) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, rightAnnularMultiplicity χ β γ u = 0 := by
  let D := MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ
  have h := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp D.eq_zero_codiscreteWithin)
    (z + (1 / 2 : ℂ)) (mem_univ _)
  rw [compl_univ, union_empty] at h
  have ht : Tendsto (fun u : ℂ ↦ u + (1 / 2 : ℂ)) (𝓝[≠] z) (𝓝[≠] (z + (1 / 2 : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun h' ↦ hu (add_right_cancel h')
  filter_upwards [ht.eventually h] with u hu
  change D (u + (1 / 2 : ℂ)) = 0 at hu
  have hno : ¬ 0 < rightAnnularMultiplicity χ β γ u := by
    rw [rightAnnularMultiplicity_pos_iff]
    change ¬ ((β < u.re ∧ u.re < γ) ∧ 0 < D (u + (1 / 2 : ℂ)))
    rw [hu]
    simp
  exact le_antisymm (not_lt.mp hno) (rightAnnularMultiplicity_nonneg χ β γ u)

private theorem summable_rightAnnularMultiplicity_div_sq
    (χ : PontryaginDual C𝔽) (β γ : ℝ) :
    Summable (fun z : ℂ ↦ rightAnnularMultiplicity χ β γ z / (1 + |z.im|) ^ 2) := by
  let m := rightAnnularMultiplicity χ β γ
  let D := MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ
  let S := {z : ℂ | 0 < m z}
  let e (z : S) : {s : ℂ // 0 < D s} :=
    ⟨z.val + (1 / 2 : ℂ), (rightAnnularMultiplicity_pos_iff χ β γ z.val).mp z.property |>.2⟩
  have he : Function.Injective e := fun i j hij ↦
    Subtype.ext (add_right_cancel (congrArg Subtype.val hij))
  have hD : Summable (fun s : {s : ℂ // 0 < D s} ↦
      (D s.val : ℝ) / (1 + |s.val.im|) ^ 2) :=
    explicitFormulaCompletedHeckeL_summable_divisor_div_sq χ
  have hS : Summable (fun z : S ↦ m z.val / (1 + |z.val.im|) ^ 2) := by
    refine (hD.comp_injective he).congr fun z ↦ ?_
    have hc := (rightAnnularMultiplicity_pos_iff χ β γ z.val).mp z.property
    have hM : m z.val = (D (z.val + (1 / 2 : ℂ)) : ℝ) := by
      change (if β < z.val.re ∧ z.val.re < γ then max _ 0 else 0) = _
      rw [ite_eq_left hc.1, max_eq_left (by exact_mod_cast hc.2.le)]
    simp only [Function.comp_def, e, hM, Complex.add_im]
    norm_num
  have hI := (summable_subtype_iff_indicator (s := S)
    (f := fun z : ℂ ↦ m z / (1 + |z.im|) ^ 2)).mp hS
  refine hI.congr fun z ↦ ?_
  by_cases hz : z ∈ S
  · exact indicator_of_mem hz _
  · have hm : m z = 0 :=
      le_antisymm (le_of_not_gt hz) (rightAnnularMultiplicity_nonneg χ β γ z)
    change S.indicator (fun u : ℂ ↦ m u / (1 + |u.im|) ^ 2) z =
      m z / (1 + |z.im|) ^ 2
    rw [indicator_of_notMem hz, hm, zero_div]

private def rightAnnularHeckeCoefficient
    (χ : PontryaginDual C𝔽) (β γ : ℝ) (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(rightAnnularMultiplicity χ β γ z : ℂ) * H z

/-- The signed upper annular sum for a completed Hecke type, with log-norm
Mellin samples and frequencies centered at one half. -/
def rightAnnularHeckeSeries
    (χ : PontryaginDual C𝔽) (β γ : ℝ) (H : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∑' z : ℂ, -((if β < z.re ∧ z.re < γ then
    max (MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ (z + (1 / 2 : ℂ)) : ℝ) 0
    else 0 : ℝ) : ℂ) * H z * Complex.exp (z * (t : ℂ))

/-- For a real probe with positive Mellin values on the real annulus and
inverse-square height decay, the observed Abel bound excludes every visible
Hecke zero in that annulus at or to the right of the threshold. -/
theorem re_lt_of_observedNegativeAbelAt_rightAnnularHecke
    (χ : PontryaginDual C𝔽) (β α γ : ℝ)
    (H : ℂ → ℂ) (hHc : ∀ z, H (star z) = star (H z))
    (hHp : ∀ x : ℝ, β < x → x < γ → 0 < (H x).re)
    (K : ℝ) (hHd : ∀ z : ℂ, β < z.re → z.re < γ → ‖H z‖ ≤ K / (1 + |z.im|) ^ 2)
    (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ) (hβ : β < α)
    (hclose : ∀ t ∈ Ioi (0 : ℝ), |(rightAnnularHeckeSeries χ β γ H t).re - g t| ≤
      C * Real.exp (β * t))
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hint : ∀ n, IntegrableOn (fun t ↦ Real.exp (-(α + e n) * t) * max (-g t) 0) (Ioi 0))
    (hneg : Tendsto (fun n ↦ e n * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(α + e n) * t) * max (-g t) 0) atTop (𝓝 0))
    (z : ℂ) (hzβ : β < z.re) (hzγ : z.re < γ)
    (hzero : 0 < MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ (z + (1 / 2 : ℂ)))
    (hvis : H z ≠ 0) : z.re < α := by
  let m := rightAnnularMultiplicity χ β γ
  let a := rightAnnularHeckeCoefficient χ β γ H
  have hm := rightAnnularMultiplicity_nonneg χ β γ
  have hn (w : ℂ) : ‖a w‖ = m w * ‖H w‖ := by
    change ‖-(m w : ℂ) * H w‖ = _
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hm w)]
  have ha : Summable (fun w : ℂ ↦ ‖a w‖) := by
    refine ((summable_rightAnnularMultiplicity_div_sq χ β γ).mul_left K).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun w ↦ ?_
    rw [hn]
    rcases eq_or_lt_of_le (hm w) with hw | hw
    · change 0 = m w at hw
      change m w * ‖H w‖ ≤ K * (m w / (1 + |w.im|) ^ 2)
      simp only [← hw, zero_mul, zero_div, mul_zero, le_refl]
    · have hmem := (rightAnnularMultiplicity_pos_iff χ β γ w).mp hw
      calc
        m w * ‖H w‖ ≤ m w * (K / (1 + |w.im|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hHd w hmem.1.1 hmem.1.2) hw.le
        _ = K * (m w / (1 + |w.im|) ^ 2) := by ring
  have hσ (w : ℂ) (hw : a w ≠ 0) : w.re ≤ γ := by
    have hm' : m w ≠ 0 := by
      intro h
      exact hw (by change -(m w : ℂ) * H w = _; simp [h])
    exact le_of_lt ((rightAnnularMultiplicity_pos_iff χ β γ w).mp
      (lt_of_le_of_ne (hm w) hm'.symm)).1.2
  have hd (w : ℂ) : ∀ᶠ u in 𝓝[≠] w, a u = 0 := by
    filter_upwards [rightAnnularMultiplicity_discrete χ β γ w] with u hu
    change -(m u : ℂ) * H u = 0
    change m u = 0 at hu
    simp [hu]
  have hsym (w : ℂ) :
      reflectedCoefficient a w = -((m w + m (star w) : ℝ) : ℂ) * H w / 2 := by
    change (-(m w : ℂ) * H w + star (-(m (star w) : ℂ) * H (star w))) / 2 = _
    rw [star_mul, star_neg, show star (m (star w) : ℂ) = (m (star w) : ℂ) by simp,
      hHc, star_star]
    push_cast
    ring
  have hreal (w : ℂ) (hwi : w.im = 0) (hwn : reflectedCoefficient a w ≠ 0) :
      (reflectedCoefficient a w).re < 0 := by
    have hstar : star w = w := Complex.ext (by simp) (by simp [hwi])
    have hmw : 0 < m w := by
      refine lt_of_le_of_ne (hm w) (fun h ↦ ?_)
      exact hwn (by rw [hsym, hstar, ← h]; simp)
    have hmem := (rightAnnularMultiplicity_pos_iff χ β γ w).mp hmw
    have hwr : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [hwi])
    have hpos : 0 < (H w).re := by
      rw [← hwr]
      exact hHp w.re hmem.1.1 hmem.1.2
    rw [hsym, hstar]
    have hh : -((m w + m w : ℝ) : ℂ) * H w / 2 = -(m w : ℂ) * H w := by
      push_cast
      ring
    rw [hh, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hmw) hpos
  have hmz := (rightAnnularMultiplicity_pos_iff χ β γ z).mpr ⟨⟨hzβ, hzγ⟩, hzero⟩
  have hsymz : reflectedCoefficient a z ≠ 0 := by
    rw [hsym]
    exact div_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hmz (hm _)).ne'))
      hvis) (by norm_num)
  have hclose' (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      |(∑' w : ℂ, a w * Complex.exp (w * (t : ℂ))).re - g t| ≤ C * Real.exp (β * t) := by
    have hs : rightAnnularHeckeSeries χ β γ H t =
        ∑' w : ℂ, a w * Complex.exp (w * (t : ℂ)) := rfl
    rw [← hs]
    exact hclose t ht
  exact re_lt_of_observed_reflected_series a α γ ha hσ hd hreal g hg hβ hclose' e he he0
    hint hneg z hsymz

end UpperGaussianAbel

section NormalizedRightExterior

open Function

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "μ𝔽" => ideleClassTamagawaMeasure F

/-- A strict bound on the right offsets of the zeros of each normalized character gives
the exterior cancellation in Theorem 12.5.1.1, pp. 519–520. The functional equation
reflects a left offset to a right offset for the inverse normalized character. -/
theorem traceFormula_exteriorZeros_of_normalized_right_bound
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : (ideleClassNorm F).ker, φ.val g = 0)
    {α : ℝ}
    (hr : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) → ∀ z : ℂ,
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ z →
        z.re - 1 / 2 < α) :
    let Z := {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.1.val) univ z.2 ∧
        α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦
      (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.val.1.val) univ z.val.2 : ℂ) *
        modulatedFourierMellin m𝔽 univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 φ.val
          (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  apply (hasSum_exteriorZeros_iff_isEmpty τ hτ α).mpr _ φ hφ
  constructor
  rintro ⟨⟨⟨χ, hχ⟩, z⟩, hz, hbound⟩
  obtain ⟨hL, hLh⟩ := continuedCompletedHeckeL_spec χ
  obtain ⟨hD, hDh⟩ := continuedCompletedHeckeL_spec χ⁻¹
  obtain ⟨ε, hε, hne, hfe⟩ :=
    completedHeckeL_continuation_functionalEquation χ _ _ hL hLh hD hDh
  have horder : meromorphicOrderAt (continuedCompletedHeckeL χ) z =
      meromorphicOrderAt (continuedCompletedHeckeL χ⁻¹) (1 - z) := by
    have hcomp : meromorphicOrderAt (fun s ↦ continuedCompletedHeckeL χ⁻¹ (1 - s)) z =
        meromorphicOrderAt (continuedCompletedHeckeL χ⁻¹) (1 - z) := by
      simpa [Function.comp_def] using
        meromorphicOrderAt_comp_of_deriv_ne_zero (f := continuedCompletedHeckeL χ⁻¹)
          (show AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) z by fun_prop)
          (show deriv (fun s : ℂ ↦ 1 - s) z ≠ 0 by simp)
    rw [show (fun s ↦ continuedCompletedHeckeL χ⁻¹ (1 - s)) =
        ε * continuedCompletedHeckeL χ from funext hfe,
      meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt z) (hne z)] at hcomp
    exact hcomp
  have hz' : 0 < MeromorphicOn.divisor (continuedCompletedHeckeL χ⁻¹) univ (1 - z) := by
    rw [MeromorphicOn.divisor_apply hD.meromorphicOn (mem_univ _), ← horder,
      ← MeromorphicOn.divisor_apply hL.meromorphicOn (mem_univ _)]
    exact hz
  have hχ' (t : ℝ≥0ˣ) : χ⁻¹ (τ t) = 1 := by
    change (χ (τ t))⁻¹ = 1
    rw [hχ t, inv_one]
  have hl := hr χ⁻¹ hχ' (1 - z) hz'
  rw [Complex.sub_re, Complex.one_re] at hl
  exact (not_lt_of_ge hbound) (abs_lt.mpr ⟨by linarith, hr χ hχ z hz⟩)

end NormalizedRightExterior

section ForwardBandAbel

open Filter Function
open scoped ENNReal Topology

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "μ𝔽" => ideleClassTamagawaMeasure F

/-- A signed Abel estimate on a sharp band suffices for the closed exterior
cancellation of Theorem 12.5.1.1, pp. 519–520, once positive forward smoothing
fits the annular explicit formula. The observation can be fixed for a Hecke
type while the seeing Mellin probe depends on the candidate zero. -/
theorem traceFormula_exteriorZeros_of_forwardBandAbel
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : (ideleClassNorm F).ker, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) (D : PontryaginDual C𝔽 → ℝ → ℝ)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hband : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
      Measurable (D χ) ∧
      (∀ n, IntegrableOn
        (fun t ↦ Real.exp (-(α + e n) * t) * max (-(D χ t)) 0) (Ioi 0)) ∧
      Tendsto (fun n ↦ e n * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(α + e n) * t) * max (-(D χ t)) 0) atTop (𝓝 0))
    (hfit : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) → ∀ w : ℂ,
      α ≤ w.re → w.re < 1 →
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ (w + (1 / 2 : ℂ)) →
      ∃ (H : ℂ → ℂ) (g : ℝ → ℝ) (ν : Measure ℝ) (A C K : ℝ),
        (∀ z, H (star z) = star (H z)) ∧
        (∀ x : ℝ, 0 < x → x < 1 → 0 < (H x).re) ∧
        (∀ z : ℂ, 0 < z.re → z.re < 1 → ‖H z‖ ≤ A / (1 + |z.im|) ^ 2) ∧
        H w ≠ 0 ∧ Measurable g ∧
        (∀ t ∈ Ioi (0 : ℝ), |(UpperGaussianAbel.rightAnnularHeckeSeries χ 0 1 H t).re - g t| ≤ C) ∧
        IsFiniteMeasure ν ∧ (∀ᵐ d ∂ν, 0 ≤ d) ∧
        (∀ t > 0, Integrable (fun d ↦ D χ (t + d)) ν) ∧
        (∀ t > 0, g t = ∫ d, D χ (t + d) ∂ν) ∧
        0 ≤ K ∧
        (∀ n, (∫⁻ d, ENNReal.ofReal (Real.exp ((α + e n) * d)) ∂ν) ≤ ENNReal.ofReal K)) :
    let Z := {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.1.val) univ z.2 ∧
        α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦
      (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.val.1.val) univ z.val.2 : ℂ) *
        modulatedFourierMellin m𝔽 univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 φ.val
          (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  apply traceFormula_exteriorZeros_of_normalized_right_bound τ hτ φ hφ
  intro χ hχ z hz
  by_contra! hright
  let w := z - (1 / 2 : ℂ)
  have hwz : w + (1 / 2 : ℂ) = z := sub_add_cancel _ _
  have hwre : w.re = z.re - 1 / 2 := by simp [w, Complex.sub_re]
  have hwα : α ≤ w.re := hwre.symm ▸ hright
  have hz1 : z.re ≤ 1 := (explicitFormulaCompletedHeckeL_zero_re_mem χ hz).2
  have hw1 : w.re < 1 := by rw [hwre]; linarith
  have hwzero : 0 < MeromorphicOn.divisor (continuedCompletedHeckeL χ) univ (w + (1 / 2 : ℂ)) :=
    hwz.symm ▸ hz
  obtain ⟨hD, hDi, hDlim⟩ := hband χ hχ
  obtain ⟨H, g, ν, A, C, K, hHc, hHp, hHd, hH, hg, hclose, hfin, hν, hgi, havg, hK, hweight⟩ :=
    hfit χ hχ w hwα hw1 hwzero
  let _ : IsFiniteMeasure ν := hfin
  have hdom (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (max (-g t) 0) ≤
        ∫⁻ d, ENNReal.ofReal (max (-(D χ (t + d))) 0) ∂ν := by
    rw [havg t ht]
    exact ofReal_negativePart_integral_le_lintegral ν _ (hgi t ht)
  have htrans (n : ℕ) :=
    integrableOn_and_integral_negativeAbel_le_of_forward_majorant ν hν (D χ) g
      hD hg (α + e n) K hK (hweight n) hdom (hDi n)
  have hlim : Tendsto (fun n ↦ e n * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(α + e n) * t) * max (-g t) 0) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hDlim.const_mul K) (fun n ↦ ?_) (fun n ↦ ?_)
    · exact mul_nonneg (he n).le (integral_nonneg (fun _ ↦ by positivity))
    · calc
        _ ≤ e n * (K * ∫ t in Ioi (0 : ℝ),
            Real.exp (-(α + e n) * t) * max (-(D χ t)) 0) :=
          mul_le_mul_of_nonneg_left (htrans n).2 (he n).le
        _ = _ := mul_left_comm _ _ _
  exact (not_lt_of_ge hwα) (UpperGaussianAbel.re_lt_of_observedNegativeAbelAt_rightAnnularHecke
    χ 0 α 1 H hHc hHp A hHd g hg C hα (by simpa using hclose) e he he0
    (fun n ↦ (htrans n).1) hlim w (hα.trans_le hwα) hw1 hwzero hH)

end ForwardBandAbel

section AsymmetricStripRecentering

open Filter Function InnerProductSpace MeasureTheory NumberField Set
open scoped ENNReal NNReal InnerProductSpace NumberField.AdeleRing

/-- Multiplication by the positive square root of a density sends its weighted L² space
unitarily onto unweighted L², with the pointwise formula for Haar representatives. -/
private theorem recenter_unweight_L2 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ≥0) (hw : Measurable w) (hp : ∀ x, 0 < w x) :
    ∃ U : Lp ℂ 2 (μ.withDensity (fun x ↦ (w x : ℝ≥0∞))) ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ v, (U v : X → ℂ) =ᵐ[μ] fun x ↦ (Real.sqrt (w x) : ℂ) * v x := by
  let ν := μ.withDensity (fun x ↦ (w x : ℝ≥0∞))
  let c (x : X) : ℂ := Real.sqrt (w x)
  have hμ : μ ≪ ν := withDensity_absolutelyContinuous' hw.coe_nnreal_ennreal.aemeasurable
    (.of_forall fun x ↦ by simpa using (hp x).ne')
  have hc : StronglyMeasurable c := (Complex.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (measurable_coe_nnreal_real.comp hw))).stronglyMeasurable
  have hc0 (x : X) : c x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp x)).ne'
  have hc2 (x : X) : ‖c x‖ ^ 2 = (w x : ℝ) := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (NNReal.coe_nonneg _)]
  have hmem (g : X → ℂ) (hg : StronglyMeasurable g) :
      MemLp g 2 ν ↔ MemLp (fun x ↦ c x * g x) 2 μ := by
    have hcg : StronglyMeasurable (fun x ↦ c x * g x) := hc.mul hg
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable,
      memLp_two_iff_integrable_sq_norm hcg.aestronglyMeasurable]
    change Integrable _ (μ.withDensity _) ↔ _
    rw [integrable_withDensity_iff_integrable_smul hw]
    exact integrable_congr (.of_forall fun x ↦ by
      simp only [NNReal.smul_def, smul_eq_mul, norm_mul, mul_pow, hc2])
  let L (v : Lp ℂ 2 ν) := ((hmem v (Lp.stronglyMeasurable v)).mp (Lp.memLp v)).toLp _
  have hL (v : Lp ℂ 2 ν) : (L v : X → ℂ) =ᵐ[μ] fun x ↦ c x * v x := MemLp.coeFn_toLp _
  let J : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := L
      map_add' := fun v u ↦ by
        apply Lp.ext
        filter_upwards [hL (v + u), hL v, hL u, hμ.ae_le (Lp.coeFn_add v u), Lp.coeFn_add (L v) (L u)]
          with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h4, Pi.add_apply, h2, h3, mul_add]
      map_smul' := fun k v ↦ by
        apply Lp.ext
        filter_upwards [hL (k • v), hL v, hμ.ae_le (Lp.coeFn_smul k v), Lp.coeFn_smul k (L v)]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h3, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]
        ring }
  have hnorm (v : Lp ℂ 2 ν) : ‖J v‖ = ‖v‖ := by
    have hi : inner ℂ (J v) (J v) = inner ℂ v v := by
      rw [L2.inner_def, L2.inner_def]
      change _ = ∫ x, inner ℂ (v x) (v x) ∂μ.withDensity _
      rw [integral_withDensity_eq_integral_smul hw]
      refine integral_congr_ae ?_
      filter_upwards [hL v] with x hx
      change inner ℂ (L v x) (L v x) = (w x) • inner ℂ (v x) (v x)
      rw [hx, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simp only [norm_mul, NNReal.smul_def, Complex.real_smul]
      have h := congrArg Complex.ofReal
        (show (‖c x‖ * ‖v x‖) ^ 2 = (w x : ℝ) * ‖v x‖ ^ 2 by rw [mul_pow, hc2])
      change (Complex.ofReal (‖c x‖ * ‖v x‖)) ^ 2 =
        Complex.ofReal (w x : ℝ) * Complex.ofReal ‖v x‖ ^ 2
      rw [Complex.ofReal_mul]
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using h
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
    have hsq : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hi
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let S : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := ⟨J, hnorm⟩
  have hsurj : Function.Surjective S := by
    intro v
    let g (x : X) := v x / c x
    have heq (x : X) : c x * g x = v x := by dsimp only [g]; field_simp [hc0 x]
    have hg : MemLp g 2 ν := (hmem g ((Lp.stronglyMeasurable v).div hc)).mpr
      (funext heq ▸ Lp.memLp v)
    refine ⟨hg.toLp g, Lp.ext ?_⟩
    filter_upwards [hL (hg.toLp g), hμ.ae_le hg.coeFn_toLp] with x hx hy
    change L (hg.toLp g) x = v x
    rw [hx, hy, heq]
  exact ⟨LinearIsometryEquiv.ofSurjective S hsurj, hL⟩


/-- Translating the two strip endpoints factors the actual Sobolev density by
one exponential, including the polynomial Sobolev weight. -/
private theorem intervalSobolevDensity_translate_endpoints (m a b s t : ℝ) :
    intervalSobolevDensity (m + a) (m + b) s t =
      Real.exp (2 * m * t) * intervalSobolevDensity a b s t := by
  unfold intervalSobolevDensity
  rw [show 2 * (m + a) * t = 2 * m * t + 2 * a * t by ring,
    show 2 * (m + b) * t = 2 * m * t + 2 * b * t by ring,
    Real.exp_add, Real.exp_add, ← mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_assoc]

/-- The actual weighted L² strip with both endpoints translated by `m` is
unitarily identified with the old strip by multiplication by `exp (m * l x)`. -/
private theorem exists_intervalSobolev_translate_endpoints_isometry {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (l : X → ℝ) (hl : Measurable l) (m a b s : ℝ) :
    ∃ U : CompactIntervalSobolev μ l (m + a) (m + b) s ≃ₗᵢ[ℂ]
        CompactIntervalSobolev μ l a b s,
      ∀ v, (U v : X → ℂ) =ᵐ[μ] fun x ↦ (Real.exp (m * l x) : ℂ) * v x := by
  let w (a b : ℝ) (x : X) := (intervalSobolevDensity a b s (l x)).toNNReal
  have hw₀ (a b : ℝ) (x : X) : 0 < intervalSobolevDensity a b s (l x) := by
    unfold intervalSobolevDensity
    exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hw (a b : ℝ) : Measurable (w a b) := by
    dsimp [w]
    apply Measurable.real_toNNReal
    unfold intervalSobolevDensity
    refine ((Real.continuous_exp.measurable.comp (hl.const_mul _)).max
      (Real.continuous_exp.measurable.comp (hl.const_mul _))).mul ?_
    exact (measurable_const.add (hl.pow_const _)).pow_const _
  have hp (a b : ℝ) (x : X) : 0 < w a b x := Real.toNNReal_pos.mpr (hw₀ a b x)
  obtain ⟨Ul, hUl⟩ := recenter_unweight_L2 μ (w (m + a) (m + b)) (hw _ _) (hp _ _)
  obtain ⟨Ur, hUr⟩ := recenter_unweight_L2 μ (w a b) (hw _ _) (hp _ _)
  let U := Ul.trans Ur.symm
  refine ⟨U, fun v ↦ ?_⟩
  have hU : Ur (U v) = Ul v := Ur.apply_symm_apply (Ul v)
  filter_upwards [hUl v, hUr (U v)] with x hx hy
  have hn (a b : ℝ) : (w a b x : ℝ) = intervalSobolevDensity a b s (l x) :=
    Real.coe_toNNReal _ (hw₀ a b x).le
  have hsv : Real.sqrt (w (m + a) (m + b) x : ℝ) =
      Real.exp (m * l x) * Real.sqrt (w a b x : ℝ) := by
    rw [hn, hn, intervalSobolevDensity_translate_endpoints, Real.sqrt_mul (Real.exp_nonneg _),
      show 2 * m * l x = m * l x + m * l x by ring, Real.exp_add,
      ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hc : (Real.sqrt (w a b x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp a b x)).ne'
  apply mul_left_cancel₀ hc
  calc
    _ = Ur (U v) x := hy.symm
    _ = Ul v x := congrArg (fun z : Lp ℂ 2 μ ↦ z x) hU
    _ = _ := by
      rw [hx, hsv, Complex.ofReal_mul]
      exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "l" => logIdeleClassNorm F
local notation "W(" a "," b "," s ")" => CompactIntervalSobolev μ𝔽 l a b s

/-- Translating the two strip endpoints by `m` is equivalent to translating the
weighted theta twist by `m`. The unitary acts by multiplication in physical variables. -/
theorem exists_globalThetaSobolev_translate_endpoints (m a b s twist : ℝ)
    (hab : a ≤ b) (hs : 0 ≤ s) :
    ∃ U : W(m+a,m+b,s) ≃ₗᵢ[ℂ] W(a,b,s),
      (∀ v, (U v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun x ↦ (Real.exp (m * l x) : ℂ) * v x) ∧
      (globalThetaSobolev F twist (show m + a ≤ m + b by linarith) hs).map U.toLinearEquiv.toLinearMap =
        globalThetaSobolev F (twist + m) hab hs := by
  have hl : Continuous l :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun g ↦ NNReal.coe_ne_zero.2 (ideleClassNorm F g).ne_zero)
  obtain ⟨U, hU⟩ := exists_intervalSobolev_translate_endpoints_isometry μ𝔽 l hl.measurable m a b s
  refine ⟨U, hU, ?_⟩
  let h₁ := (existsUnique_globalThetaSobolevEmbedding (F := F) twist (m+a) (m+b) s
    (show m + a ≤ m + b by linarith) hs).exists
  let h₂ := (existsUnique_globalThetaSobolevEmbedding (F := F) (twist+m) a b s hab hs).exists
  let E := h₁.choose
  let E' := h₂.choose
  have hE (u : GlobalPolarFreeThetaSpace F) : U (E u) = E' u := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    apply Lp.ext
    apply (withDensity_absolutelyContinuous _ _).ae_eq
    filter_upwards [hU (E (Submodule.Quotient.mk f)), h₁.choose_spec.2 f, h₂.choose_spec.2 f]
      with x hx h1 h2
    rw [hx, h1, h2]
    let r : ℝ := ((ideleClassNorm F x).val : ℝ)
    have hr : 0 < r := NNReal.coe_pos.mpr (Units.zero_lt _)
    have he : Real.exp (m * Real.log r) = r ^ m := by rw [Real.rpow_def_of_pos hr, mul_comm]
    -- Expand the weighting on the two theta representatives.
    simp only [modulationWeight, LinearMap.mulLeft_apply, Pi.mul_apply]
    change (Real.exp (m * Real.log r) : ℂ) * (((r ^ twist : ℝ) : ℂ) * _) =
      ((r ^ (twist + m) : ℝ) : ℂ) * _
    rw [he, Real.rpow_add hr, Complex.ofReal_mul]
    ring
  have hIm : U '' (E.toLinearMap.range : Set W(m+a,m+b,s)) = (E'.toLinearMap.range : Set W(a,b,s)) := by
    ext v
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (hE u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨E u, ⟨u, rfl⟩, hE u⟩
  apply SetLike.ext'
  change U '' closure (E.toLinearMap.range : Set W(m+a,m+b,s)) =
    closure (E'.toLinearMap.range : Set W(a,b,s))
  exact (U.toContinuousLinearEquiv.toHomeomorph.image_closure _).trans (congrArg closure hIm)

/-- Recenter the actual spectral complement along with the theta closure. -/
theorem exists_globalSpectralProjection_translate_endpoints (m a b s twist : ℝ)
    (hab : a ≤ b) (hs : 0 ≤ s) :
    let hShift : m + a ≤ m + b := by linarith
    ∃ U : W(m+a,m+b,s) ≃ₗᵢ[ℂ] W(a,b,s),
      (∀ v, (U v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun x ↦ (Real.exp (m * l x) : ℂ) * v x) ∧
      ∀ v, U ((globalThetaSobolev F twist hShift hs)ᗮ.starProjection v) =
        (globalThetaSobolev F (twist + m) hab hs)ᗮ.starProjection (U v) := by
  intro hShift
  obtain ⟨U, hU, hMap⟩ :=
    exists_globalThetaSobolev_translate_endpoints (F := F) m a b s twist hab hs
  refine ⟨U, hU, fun v ↦ ?_⟩
  let P := globalThetaSobolev F twist hShift hs
  let Q := globalThetaSobolev F (twist + m) hab hs
  have hOrth : Pᗮ.map U.toLinearEquiv.toLinearMap = Qᗮ := by
    rw [Submodule.map_orthogonal_equiv, hMap]
  simpa only [hOrth, U.symm_apply_apply] using (Submodule.starProjection_map_apply U Pᗮ (U v)).symm

/-- Under the same change of strip weight, convolution by the physical test is
carried to convolution by the test multiplied by the corresponding norm power. -/
theorem globalStrip_recenter_testAction (m a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (U : W(m+a,m+b,s) ≃ₗᵢ[ℂ] W(a,b,s))
    (hU : ∀ v, (U v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun x ↦ (Real.exp (m * l x) : ℂ) * v x)
    (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ x, ψ.val x = (Real.exp (m * l x) : ℂ) * φ.val x) (v : W(m+a,m+b,s)) :
    U (hardySobolevTestAction μ𝔽 m𝔽 (m+a) (m+b) s (by linarith) hs φ v) =
      hardySobolevTestAction μ𝔽 m𝔽 a b s hab hs ψ (U v) := by
  let : (μ𝔽).Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  have hw : m + a ≤ m + b := by linarith
  let Cφ := hardySobolevTestAction μ𝔽 m𝔽 (m+a) (m+b) s hw hs φ
  let Cψ := hardySobolevTestAction μ𝔽 m𝔽 a b s hab hs ψ
  change U (Cφ v) = Cψ (U v)
  have hlog (x y : C𝔽) : l (y⁻¹ * x) = l x - l y := by
    change Real.log (((ideleClassNorm F (y⁻¹ * x)).val : ℝ≥0) : ℝ) = _
    rw [map_mul, map_inv, Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]
    rw [Real.log_mul (inv_ne_zero (NNReal.coe_pos.mpr (Units.zero_lt _)).ne')
      (NNReal.coe_pos.mpr (Units.zero_lt _)).ne', Real.log_inv]
    exact neg_add_eq_sub _ _
  apply Lp.ext
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [hU (Cφ v), hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ hw hs φ v,
    hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ hab hs ψ (U v)] with x hx hφx hψx
  change U (Cφ v) x = Cψ (U v) x
  rw [hx, hφx, hψx]
  unfold lcaConvolution
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hy := (Measure.measurePreserving_div_left μ𝔽 x).quasiMeasurePreserving.ae_eq_comp (hU v)
  filter_upwards [hy] with y hy
  change U v (x / y) = (Real.exp (m * l (x / y)) : ℂ) * v (x / y) at hy
  rw [div_eq_mul_inv, mul_comm x y⁻¹] at hy
  rw [hψ, hy]
  have hexp : (Real.exp (m * l y) : ℂ) * (Real.exp (m * l (y⁻¹ * x)) : ℂ) =
      (Real.exp (m * l x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, hlog]
    congr 2
    ring
  calc
    _ = ((Real.exp (m * l y) : ℂ) * (Real.exp (m * l (y⁻¹ * x)) : ℂ)) *
        (φ.val y * v (y⁻¹ * x)) := by rw [hexp]
    _ = _ := by ring

end AsymmetricStripRecentering


section AsymmetricStripInclusion

open Filter MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (l : X → ℝ)

local notation "W(" a "," b "," s ")" => CompactIntervalSobolev μ l a b s
local notation "ν(" a "," b "," s ")" => intervalSobolevMeasure μ l a b s

/-- The actual inclusion of nested compact Sobolev intervals is contractive and
preserves physical representatives. In the recentered charts it multiplies by
the norm power determined by the difference of the center shifts. -/
theorem exists_intervalSobolevInclusion_recenter (hl : Measurable l)
    (mW mN aW bW aN bN s : ℝ)
    (ha : mW + aW ≤ mN + aN) (hn : mN + aN ≤ mN + bN) (hb : mN + bN ≤ mW + bW)
    (UW : W(mW+aW,mW+bW,s) ≃ₗᵢ[ℂ] W(aW,bW,s))
    (UN : W(mN+aN,mN+bN,s) ≃ₗᵢ[ℂ] W(aN,bN,s))
    (hUW : ∀ v, (UW v : X → ℂ) =ᵐ[μ] fun x ↦ (Real.exp (mW * l x) : ℂ) * v x)
    (hUN : ∀ v, (UN v : X → ℂ) =ᵐ[μ] fun x ↦ (Real.exp (mN * l x) : ℂ) * v x) :
    ∃ J : W(mW+aW,mW+bW,s) →L[ℂ] W(mN+aN,mN+bN,s),
      ‖J‖ ≤ 1 ∧
      (∀ v, (J v : X → ℂ) =ᵐ[μ] (v : X → ℂ)) ∧
      ∀ v, (UN (J (UW.symm v)) : X → ℂ) =ᵐ[μ]
        fun x ↦ (Real.exp ((mN - mW) * l x) : ℂ) * v x := by
  let νW := ν(mW+aW,mW+bW,s)
  let νN := ν(mN+aN,mN+bN,s)
  have hle : νN ≤ νW := by
    apply withDensity_mono
    refine .of_forall fun x ↦ ENNReal.ofReal_le_ofReal ?_
    simp only [Bool.false_eq_true, ite_false, intervalSobolevDensity]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have he (c : ℝ) (hca : mW + aW ≤ c) (hcb : c ≤ mW + bW) :
        Real.exp (2 * c * l x) ≤
          max (Real.exp (2 * (mW + aW) * l x)) (Real.exp (2 * (mW + bW) * l x)) := by
      rcases le_total 0 (l x) with hx | hx
      · exact le_max_of_le_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb (by norm_num)) hx))
      · exact le_max_of_le_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hca (by norm_num)) hx))
    exact max_le (he _ ha (hn.trans hb)) (he _ (ha.trans hn) hb)
  have hle' : νN ≤ (1 : ℝ≥0∞) • νW := by simpa only [one_smul] using hle
  let R : Lp ℂ 2 νW →L[ℝ] Lp ℂ 2 νN := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle'
  have hR (v : Lp ℂ 2 νW) : (R v : X → ℂ) =ᵐ[νN] (v : X → ℂ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle' v
  let J : Lp ℂ 2 νW →L[ℂ] Lp ℂ 2 νN :=
    { toFun := R
      map_add' := R.map_add
      map_smul' := fun c v ↦ Lp.ext <|
        (hR (c • v)).trans <| Filter.EventuallyEq.trans (ae_mono hle (Lp.coeFn_smul c v)) <|
          ((hR v).symm.fun_comp (c • ·)).trans (Lp.coeFn_smul c (R v)).symm
      cont := R.continuous }
  have hnorm : ‖J‖ ≤ 1 := by
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ)]
    change ‖R‖ ≤ 1
    simpa only [ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℂ) (p := 2) ENNReal.one_ne_top hle'
  have hm : Measurable fun x ↦ intervalSobolevDensity (mN + aN) (mN + bN) s (l x) := by
    unfold intervalSobolevDensity
    refine ((Real.continuous_exp.measurable.comp (hl.const_mul _)).max
      (Real.continuous_exp.measurable.comp (hl.const_mul _))).mul ?_
    exact (measurable_const.add (hl.pow_const _)).pow_const _
  have hp (x : X) : 0 < intervalSobolevDensity (mN + aN) (mN + bN) s (l x) := by
    unfold intervalSobolevDensity
    exact mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hac : μ ≪ νN := withDensity_absolutelyContinuous' hm.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ ENNReal.ofReal_ne_zero_iff.mpr (hp x))
  have hJ (v : Lp ℂ 2 νW) : (J v : X → ℂ) =ᵐ[μ] (v : X → ℂ) := hac.ae_eq (hR v)
  refine ⟨J, hnorm, hJ, fun v ↦ ?_⟩
  have hW := hUW (UW.symm v)
  rw [UW.apply_symm_apply] at hW
  filter_upwards [hUN (J (UW.symm v)), hJ (UW.symm v), hW] with x hx hi hw
  rw [hx, hi, hw, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have hexp : (mN - mW) * l x + mW * l x = mN * l x := by ring
  rw [hexp]

end AsymmetricStripInclusion


section AsymmetricStripCutoffRecentering

open Filter MeasureTheory NumberField
open scoped ENNReal NNReal NumberField.AdeleRing

/-- The actual weighted strip measure has the same null sets as its base measure. -/
private theorem intervalSobolev_recenter_ac {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (l : X → ℝ) (hl : Measurable l) (a b s : ℝ) : μ ≪ intervalSobolevMeasure μ l a b s := by
  have hm : Measurable fun x ↦ intervalSobolevDensity a b s (l x) := by
    unfold intervalSobolevDensity
    refine ((Real.continuous_exp.measurable.comp (hl.const_mul _)).max
      (Real.continuous_exp.measurable.comp (hl.const_mul _))).mul ?_
    exact (measurable_const.add (hl.pow_const _)).pow_const _
  refine withDensity_absolutelyContinuous' hm.ennreal_ofReal.aemeasurable (.of_forall fun x ↦ ?_)
  apply ENNReal.ofReal_ne_zero_iff.mpr
  unfold intervalSobolevDensity
  exact mul_pos (lt_max_of_lt_left (Real.exp_pos _))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- The recentering unitary commutes with the actual physical cutoff multiplier. -/
theorem intervalSobolev_recenter_lpCutoffMultiplier {X : Type*} [CommGroup X]
    [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) (l : X → ℝ) (hl : Measurable l) (m a b s : ℝ)
    (U : CompactIntervalSobolev μ l (m+a) (m+b) s ≃ₗᵢ[ℂ] CompactIntervalSobolev μ l a b s)
    (hU : ∀ v, (U v : X → ℂ) =ᵐ[μ] fun x ↦ (Real.exp (m * l x) : ℂ) * v x)
    (ρ : X → ℝ) (hρ : Measurable ρ) (hbound : ∀ x, |ρ x| ≤ 1)
    (v : CompactIntervalSobolev μ l (m+a) (m+b) s) :
    U (lpCutoffMultiplier (intervalSobolevMeasure μ l (m+a) (m+b) s) ρ hρ hbound v) =
      lpCutoffMultiplier (intervalSobolevMeasure μ l a b s) ρ hρ hbound (U v) := by
  let ν₁ := intervalSobolevMeasure μ l (m+a) (m+b) s
  let ν₂ := intervalSobolevMeasure μ l a b s
  let M₁ := lpCutoffMultiplier ν₁ ρ hρ hbound
  let M₂ := lpCutoffMultiplier ν₂ ρ hρ hbound
  have h₁ := (intervalSobolev_recenter_ac μ l hl (m+a) (m+b) s).ae_eq
    (lpCutoffMultiplier_apply ν₁ ρ hρ hbound v)
  have h₂ := (intervalSobolev_recenter_ac μ l hl a b s).ae_eq
    (lpCutoffMultiplier_apply ν₂ ρ hρ hbound (U v))
  apply Lp.ext
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [hU (M₁ v), h₁, h₂, hU v] with x hx h1 h2 hv
  change U (M₁ v) x = M₂ (U v) x
  rw [hx, h1, h2, hv, mul_left_comm]

/-- The measured physical return of a masked mixed-width trace acquires the
reverse center-shift factor when both strips are recentered. -/
theorem intervalSobolev_recenter_maskedWidthLift_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (l : X → ℝ) (hl : Measurable l) (mW mN aW bW aN bN s : ℝ)
    (UW : CompactIntervalSobolev μ l (mW+aW) (mW+bW) s ≃ₗᵢ[ℂ]
      CompactIntervalSobolev μ l aW bW s)
    (UN : CompactIntervalSobolev μ l (mN+aN) (mN+bN) s ≃ₗᵢ[ℂ]
      CompactIntervalSobolev μ l aN bN s)
    (hUW : ∀ v, (UW v : X → ℂ) =ᵐ[μ] fun x ↦ (Real.exp (mW * l x) : ℂ) * v x)
    (hUN : ∀ v, (UN v : X → ℂ) =ᵐ[μ] fun x ↦ (Real.exp (mN * l x) : ℂ) * v x)
    (L : CompactIntervalSobolev μ l (mN+aN) (mN+bN) s →L[ℂ]
      CompactIntervalSobolev μ l (mW+aW) (mW+bW) s)
    (ρ : X → ℝ)
    (hL : ∀ v, (L v : X → ℂ) =ᵐ[intervalSobolevMeasure μ l (mW+aW) (mW+bW) s]
      fun x ↦ (ρ x : ℂ) * v x) (v : CompactIntervalSobolev μ l aN bN s) :
    (UW (L (UN.symm v)) : X → ℂ) =ᵐ[μ] fun x ↦
      (Real.exp ((mW - mN) * l x) : ℂ) * ((ρ x : ℂ) * v x) := by
  have hL' := (intervalSobolev_recenter_ac μ l hl (mW+aW) (mW+bW) s).ae_eq (hL (UN.symm v))
  have hN := hUN (UN.symm v)
  rw [UN.apply_symm_apply] at hN
  filter_upwards [hUW (L (UN.symm v)), hL', hN] with x hx hLx hNx
  have he : (Real.exp (mW * l x) : ℂ) =
      (Real.exp ((mW - mN) * l x) : ℂ) * (Real.exp (mN * l x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show (mW - mN) * l x + mN * l x = mW * l x by ring]
  rw [hx, hLx, hNx, he]
  ac_rfl

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "l" => logIdeleClassNorm F
local notation "W(" a "," b "," s ")" => CompactIntervalSobolev μ𝔽 l a b s
local notation "ν(" a "," b "," s ")" => intervalSobolevMeasure μ𝔽 l a b s

/-- Recenter the spatial observation, actual test action, and source floor on a
single strip. The physical cutoff symbols stay the same on both sides. -/
theorem globalStrip_recenter_spatialSourceSandwich (m a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (U : W(m+a,m+b,s) ≃ₗᵢ[ℂ] W(a,b,s))
    (hU : ∀ v, (U v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun x ↦ (Real.exp (m * l x) : ℂ) * v x)
    (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ x, ψ.val x = (Real.exp (m * l x) : ℂ) * φ.val x)
    (u r : C𝔽 → ℝ) (hu : Measurable u) (hub : ∀ x, |u x| ≤ 1)
    (hr : Measurable r) (hrb : ∀ x, |r x| ≤ 1) :
    let hShift : m + a ≤ m + b := by linarith
    let A₁ := lpCutoffMultiplier ν(m+a,m+b,s) u hu hub
    let A₂ := lpCutoffMultiplier ν(a,b,s) u hu hub
    let B₁ := lpCutoffMultiplier ν(m+a,m+b,s) r hr hrb
    let B₂ := lpCutoffMultiplier ν(a,b,s) r hr hrb
    let C₁ := hardySobolevTestAction μ𝔽 m𝔽 (m+a) (m+b) s hShift hs φ
    let C₂ := hardySobolevTestAction μ𝔽 m𝔽 a b s hab hs ψ
    let J := U.toContinuousLinearEquiv.toContinuousLinearMap
    J.comp (A₁.comp (C₁.comp B₁)) = (A₂.comp (C₂.comp B₂)).comp J := by
  intro hShift A₁ A₂ B₁ B₂ C₁ C₂ J
  have hl : Continuous l :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun x ↦ NNReal.coe_ne_zero.2 (ideleClassNorm F x).ne_zero)
  apply ContinuousLinearMap.ext
  intro v
  change U (A₁ (C₁ (B₁ v))) = A₂ (C₂ (B₂ (U v)))
  calc
    _ = A₂ (U (C₁ (B₁ v))) :=
      intervalSobolev_recenter_lpCutoffMultiplier μ𝔽 l hl.measurable m a b s U hU u hu hub _
    _ = A₂ (C₂ (U (B₁ v))) := congrArg A₂
      (globalStrip_recenter_testAction m a b s hab hs U hU φ ψ hψ (B₁ v))
    _ = _ := congrArg (fun w ↦ A₂ (C₂ w))
      (intervalSobolev_recenter_lpCutoffMultiplier μ𝔽 l hl.measurable m a b s U hU r hr hrb v)

/-- The native spectral projection followed by a source cutoff, convolution and
physical observation is carried to the corresponding operator on the recentered strip. -/
theorem exists_globalStrip_recenter_masked_source_spectralProjection (m a b s twist : ℝ)
    (hab : a ≤ b) (hs : 0 ≤ s) (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ x, ψ.val x = (Real.exp (m * l x) : ℂ) * φ.val x)
    (u r : C𝔽 → ℝ) (hu : Measurable u) (hub : ∀ x, |u x| ≤ 1)
    (hr : Measurable r) (hrb : ∀ x, |r x| ≤ 1) :
    let hShift : m + a ≤ m + b := by linarith
    let A₁ := lpCutoffMultiplier ν(m+a,m+b,s) u hu hub
    let A₂ := lpCutoffMultiplier ν(a,b,s) u hu hub
    let B₁ := lpCutoffMultiplier ν(m+a,m+b,s) r hr hrb
    let B₂ := lpCutoffMultiplier ν(a,b,s) r hr hrb
    let C₁ := hardySobolevTestAction μ𝔽 m𝔽 (m+a) (m+b) s hShift hs φ
    let C₂ := hardySobolevTestAction μ𝔽 m𝔽 a b s hab hs ψ
    let P₁ := (globalThetaSobolev F twist hShift hs)ᗮ.starProjection
    let P₂ := (globalThetaSobolev F (twist + m) hab hs)ᗮ.starProjection
    ∃ U : W(m+a,m+b,s) ≃ₗᵢ[ℂ] W(a,b,s),
      (∀ v, (U v : C𝔽 → ℂ) =ᵐ[μ𝔽] fun x ↦ (Real.exp (m * l x) : ℂ) * v x) ∧
      let J := U.toContinuousLinearEquiv.toContinuousLinearMap
      J.comp (A₁.comp (C₁.comp (B₁.comp P₁))) = (A₂.comp (C₂.comp (B₂.comp P₂))).comp J := by
  intro hShift A₁ A₂ B₁ B₂ C₁ C₂ P₁ P₂
  obtain ⟨U, hU, hP⟩ := exists_globalSpectralProjection_translate_endpoints (F := F) m a b s twist hab hs
  refine ⟨U, hU, ?_⟩
  have h := globalStrip_recenter_spatialSourceSandwich m a b s hab hs U hU φ ψ hψ u r hu hub hr hrb
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun h (P₁ v)
  change U (A₁ (C₁ (B₁ (P₁ v)))) = A₂ (C₂ (B₂ (U (P₁ v)))) at hv
  change U (A₁ (C₁ (B₁ (P₁ v)))) = A₂ (C₂ (B₂ (P₂ (U v))))
  exact hv.trans (congrArg (fun w ↦ A₂ (C₂ (B₂ w))) (hP v))

end AsymmetricStripCutoffRecentering

section AsymmetricStripTrace

set_option quotPrecheck false

open Filter Function InnerProductSpace MeasureTheory NumberField Set
open scoped ENNReal NNReal InnerProductSpace NumberField.AdeleRing ContDiff

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3

variable {F : Type*} [Field F] [NumberField F]

local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ" => ideleClassTamagawaMeasure F
local notation "ν" => continuousIdeleClassNorm F
local notation "ℓ" => logIdeleClassNorm F
local notation "W(" l "," r "," s ")" => CompactIntervalSobolev μ ℓ l r s
local notation "Θ(" a "," hI "," hs ")" => globalThetaSobolev F a hI hs
local notation "Q(" a "," hI "," hs ")" => spectralSobolevQuotient F a hI hs
local notation "shift(" x "," y ")" => ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I
local notation "order(" χ "," z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "M(" φ "," χ "," z ")" =>
  modulatedFourierMellin ν univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    μ φ (ideleClassNormTwist (F := F) χ z)

/-- Multiplication of the source test by the real norm power shifts its Mellin parameter. -/
private theorem recenterMellinSample (m : ℝ) (φ : C → ℂ)
    (χ : PontryaginDual C) (z : ℂ) :
    M((fun x ↦ (Real.exp (m * ℓ x) : ℂ) * φ x),χ,z) = M(φ,χ,(m : ℂ) + z) := by
  simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, Set.indicator_univ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  let n : ℝ := ((ideleClassNorm F x).val : ℝ)
  have hn : 0 < n := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hpow : (Real.exp (m * ℓ x) : ℂ) = (n : ℂ) ^ (m : ℂ) := by
    change (Real.exp (m * Real.log n) : ℂ) = _
    rw [← Complex.ofReal_cpow hn.le, Real.rpow_def_of_pos hn, mul_comm m]
  change ((Real.exp (m * ℓ x) : ℂ) * φ x) * ((χ x : ℂ) * (n : ℂ) ^ z) =
    φ x * ((χ x : ℂ) * (n : ℂ) ^ ((m : ℂ) + z))
  rw [hpow, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn.ne')]
  ring

set_option maxHeartbeats 1500000 in
/-- The actual asymmetric strip has the spectral convolution trace of the recentered
strip. A centered site with abscissa `u` has original abscissa `a + m + u` at twist `a`,
and its Mellin sample uses `m + u`. The full zero order contributes in the interior.
At either edge, only jets of degree `j` with `2j + 1 < s` contribute. -/
theorem hasSum_asymmetricStripConvolution_trace
    (a m : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C) :
    let hI : m + (-r) ≤ m + r := by linarith
    let Z := {z : PontryaginDual C₁ × ℝ × ℝ //
      z.2.1 ∈ Icc (-r) r ∧ 0 < order(χ z.1, shift(a + m + z.2.1,z.2.2))}
    let term (z : Z) :=
      (spectralStripMultiplicity r s z.val.2.1
        (order(χ z.val.1, shift(a + m + z.val.2.1,z.val.2.2))).untop₀.toNat : ℂ) *
        M(φ.val,χ z.val.1,(m : ℂ) + shift(z.val.2.1,z.val.2.2))
    ∃ hN : IsNuclearOperator (spectralConvolution (F := F) a hI hs φ),
      Summable (fun z ↦ ‖term z‖) ∧
      HasSum term (hilbertTrace (H := Q(a,hI,hs)) ⟨_, hN⟩) := by
  classical
  intro hI Z term
  let hJ : -r ≤ r := neg_le_self hr
  have hprofile : ContDiff ℝ (∞ : ℕ∞ω) (fun t : ℝ ↦ Real.exp (m * t)) := by fun_prop
  let ψ := kernelLocalization_profile φ (fun t : ℝ ↦ Real.exp (m * t)) hprofile
  have hψ (x : C) : ψ.val x = (Real.exp (m * ℓ x) : ℂ) * φ.val x := rfl
  obtain ⟨U, hU, hMap⟩ := exists_globalThetaSobolev_translate_endpoints (F := F) m (-r) r s a hJ hs
  let K := Θ(a,hI,hs)
  let L := Θ(a + m,hJ,hs)
  let X := Q(a,hI,hs)
  let Y := Q(a + m,hJ,hs)
  have hKL : K.map U.toLinearEquiv.toLinearMap = L := hMap
  let Ut := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Us := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hforward : K ≤ (L.mkQL.comp Ut).ker := by
    intro x hx
    change L.mkQL (U x) = 0
    rw [Submodule.mkQL_apply]
    apply (Submodule.Quotient.mk_eq_zero L).mpr
    rw [← hKL]
    exact ⟨x, hx, rfl⟩
  have hback : L ≤ (K.mkQL.comp Us).ker := by
    intro y hy
    change K.mkQL (U.symm y) = 0
    rw [Submodule.mkQL_apply]
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    rw [← hKL] at hy
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    change U x = y at hxy
    rw [← hxy, U.symm_apply_apply]
    exact hx
  let V : X →L[ℂ] Y := K.liftQL (L.mkQL.comp Ut) hforward
  let V' : Y →L[ℂ] X := L.liftQL (K.mkQL.comp Us) hback
  have hV (x : W(m + (-r),m + r,s)) : V (K.mkQ x) = L.mkQ (U x) := by
    change K.liftQL _ _ (K.mkQ x) = _
    rw [Submodule.liftQL_apply]
    rfl
  have hV' (y : W(-r,r,s)) : V' (L.mkQ y) = K.mkQ (U.symm y) := by
    change L.liftQL _ _ (L.mkQ y) = _
    rw [Submodule.liftQL_apply]
    rfl
  have hV'V : LeftInverse V' V := by
    intro y
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    rw [hV, hV', U.symm_apply_apply]
  have hVV' : RightInverse V' V := by
    intro y
    obtain ⟨x, rfl⟩ := L.mkQ_surjective y
    rw [hV', hV, U.apply_symm_apply]
  let A := spectralConvolution (F := F) (a + m) hJ hs ψ
  let A' := spectralConvolution (F := F) a hI hs φ
  have hVA (x : X) : V (A' x) = A (V x) := by
    obtain ⟨v, rfl⟩ := K.mkQ_surjective x
    rw [show A' (K.mkQ v) = K.mkQ
      (hardySobolevTestAction μ ν _ _ s hI hs φ v) from spectralConvolution_mkQ a hI hs φ v,
      hV, hV]
    rw [show A (L.mkQ (U v)) = L.mkQ
      (hardySobolevTestAction μ ν _ _ s hJ hs ψ (U v)) from
       spectralConvolution_mkQ (a+m) hJ hs ψ (U v)]
    exact congrArg L.mkQ (globalStrip_recenter_testAction m (-r) r s hJ hs U hU φ ψ
      hψ v)
  have hAn : IsNuclearOperator A :=
    spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) (a+m) hr hs ψ
  let B := V'.comp A
  have hB := mixedWidth_nuclear_postcomp hAn V'
  have hBV : B.comp V = A' := by
    ext x
    change V' (A (V x)) = A' x
    rw [← hVA]
    exact hV'V _
  have hVB : V.comp B = A := by
    ext x
    exact hVV' (A x)
  obtain ⟨hleft, hright⟩ := isNuclearOperator_factor_comps V hV'V.injective B hB
  let hN : IsNuclearOperator A' := hBV ▸ hleft
  have htr : hilbertTrace (H := X) ⟨A', hN⟩ = hilbertTrace (H := Y) ⟨A, hAn⟩ := by
    have ht := nuclearTrace_factor_comps (hilbert_approximationProperty (H := X))
      (hilbert_approximationProperty (H := Y)) V hV'V.injective B hB
    rw [hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
    simpa only [hBV, hVB] using ht
  refine ⟨hN, ?_⟩
  rw [htr]
  have h := spectralStripConvolution_trace_nonnegativeOrder (F := F) (a+m) hr hs χ hχ ψ
    ⟨A, hAn⟩ rfl
  let shiftedTerm (z : Z) :=
    (spectralStripMultiplicity r s z.val.2.1
      (order(χ z.val.1, shift(a + m + z.val.2.1,z.val.2.2))).untop₀.toNat : ℂ) *
      M(ψ.val,χ z.val.1,shift(z.val.2.1,z.val.2.2))
  change Summable (fun z ↦ ‖shiftedTerm z‖) ∧
    HasSum shiftedTerm (hilbertTrace (H := Y) ⟨A, hAn⟩) at h
  have heq : shiftedTerm = term := by
    funext z
    simp only [shiftedTerm, term, funext hψ, recenterMellinSample]
  simpa only [heq] using h

end AsymmetricStripTrace

section RightEdgeTrace

set_option quotPrecheck false

open Filter Function InnerProductSpace MeasureTheory NumberField Set
open scoped ENNReal NNReal InnerProductSpace NumberField.AdeleRing

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3

variable {F : Type*} [Field F] [NumberField F]

local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "Q(" a "," hI "," hs ")" => spectralSobolevQuotient F a hI hs
local notation "shift(" x "," y ")" => ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I
local notation "order(" χ "," a "," z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (F := F) (χ (z).1))
    shift(a + (z).2.1,(z).2.2)
local notation "M(" φ "," χ "," z ")" =>
  modulatedFourierMellin (continuousIdeleClassNorm F) univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    (ideleClassTamagawaMeasure F) (φ : BruhatCompactSupport C).val
    (ideleClassNormTwist (F := F) (χ (z).1) shift((z).2.1,(z).2.2))

set_option maxHeartbeats 3200000 in
private theorem hasSum_asymmetricStripConvolution_trace_physical (a l r : ℝ)
    (hI : l ≤ r) {s : ℝ} (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C) :
    ∃ hN : IsNuclearOperator (spectralConvolution (F := F) a hI hs φ),
      HasSum (fun z : PontryaginDual C₁ × ℝ × ℝ ↦
        if 0 < order(χ,a,z) then
          let n := (order(χ,a,z)).untop₀.toNat
          (if z.2.1 ∈ Ioo l r then (n : ℂ)
            else if z.2.1 = l ∨ z.2.1 = r then spectralBoundaryMultiplicity s n else 0) * M(φ,χ,z)
        else 0) (hilbertTrace (H := Q(a,hI,hs)) ⟨_, hN⟩) := by
  classical
  let c := (l + r) / 2
  let d := (r - l) / 2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hl : c + (-d) = l := by dsimp [c, d]; ring
  have hr : c + d = r := by dsimp [c, d]; ring
  let P := PontryaginDual C₁ × ℝ × ℝ
  let e : P ≃ P :=
    { toFun := fun z ↦ (z.1, c + z.2.1, z.2.2)
      invFun := fun z ↦ (z.1, z.2.1 - c, z.2.2)
      left_inv := by rintro ⟨ω, u, v⟩; simp [add_sub_cancel_left]
      right_inv := by rintro ⟨ω, u, v⟩; simp [add_comm c, sub_add_cancel] }
  let A : Set P := {z | z.2.1 ∈ Icc (-d) d ∧ 0 < order(χ,a+c,z)}
  let t (z : P) : ℂ := (spectralStripMultiplicity d s z.2.1
    (order(χ,a+c,z)).untop₀.toNat : ℂ) *
    modulatedFourierMellin (continuousIdeleClassNorm F) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
      (ideleClassTamagawaMeasure F) φ.val
      (ideleClassNormTwist (F := F) (χ z.1) ((c : ℂ) + shift(z.2.1,z.2.2)))
  let hd' : c + (-d) ≤ c + d := by linarith
  obtain ⟨hN, _, ht⟩ := hasSum_asymmetricStripConvolution_trace (F := F) a c hd hs χ hχ φ
  change HasSum (fun z : A ↦ t z.val) (hilbertTrace (H := Q(a,hd',hs)) ⟨_, hN⟩) at ht
  have hv := (hasSum_subtype_iff_indicator (s := A) (f := t)).mp ht
  let f (z : P) : ℂ :=
    if 0 < order(χ,a,z) then
      let n := (order(χ,a,z)).untop₀.toNat
      (if z.2.1 ∈ Ioo l r then (n : ℂ)
        else if z.2.1 = l ∨ z.2.1 = r then spectralBoundaryMultiplicity s n else 0) * M(φ,χ,z)
    else 0
  have he (z : P) : A.indicator t z = f (e z) := by
    have ho : order(χ,a,e z) = order(χ,a+c,z) := by
      change meromorphicOrderAt _ shift(a + (c + z.2.1),z.2.2) =
        meromorphicOrderAt _ shift(a + c + z.2.1,z.2.2)
      rw [add_assoc]
    have hM : M(φ,χ,e z) =
        modulatedFourierMellin (continuousIdeleClassNorm F) univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
          (ideleClassTamagawaMeasure F) φ.val
          (ideleClassNormTwist (F := F) (χ z.1) ((c : ℂ) + shift(z.2.1,z.2.2))) := by
      dsimp [e]
      rw [Complex.ofReal_add]
      congr 2
      ring
    have hIn : (e z).2.1 ∈ Ioo l r ↔ z.2.1 ∈ Ioo (-d) d := by
      change l < c + z.2.1 ∧ c + z.2.1 < r ↔ -d < z.2.1 ∧ z.2.1 < d
      rw [← hl, ← hr, add_lt_add_iff_left, add_lt_add_iff_left]
    have hBd : ((e z).2.1 = l ∨ (e z).2.1 = r) ↔ z.2.1 = -d ∨ z.2.1 = d := by
      change c + z.2.1 = l ∨ c + z.2.1 = r ↔ z.2.1 = -d ∨ z.2.1 = d
      rw [← hl, ← hr, add_right_inj, add_right_inj]
    by_cases hz : 0 < order(χ,a+c,z)
    · by_cases hi : z.2.1 ∈ Icc (-d) d
      · have hm : z ∈ A := ⟨hi, hz⟩
        rw [Set.indicator_of_mem hm]
        unfold f t
        simp only [ho, ite_eq_left hz, hIn, hBd, hM, spectralStripMultiplicity, Set.mem_Ioo]
        split_ifs <;> simp
      · rw [Set.indicator_of_notMem (show z ∉ A from fun h ↦ hi h.1)]
        unfold f
        have hni : ¬z.2.1 ∈ Ioo (-d) d := fun hh ↦ hi (Ioo_subset_Icc_self hh)
        have hnb : ¬(z.2.1 = -d ∨ z.2.1 = d) := by
          intro hh
          apply hi
          rcases hh with hh | hh
          · exact ⟨hh.ge, hh.le.trans (neg_le_self hd)⟩
          · exact ⟨(neg_le_self hd).trans hh.ge, hh.le⟩
        simp only [ho, ite_eq_left hz, hIn, hBd, ite_eq_right hni, ite_eq_right hnb, zero_mul]
    · rw [Set.indicator_of_notMem (show z ∉ A from fun h ↦ hz h.2)]
      simp only [f, ho, ite_eq_right hz]
  have huv : HasSum f (hilbertTrace (H := Q(a,hd',hs)) ⟨_, hN⟩) := by
    have heq : A.indicator t = f ∘ e := funext he
    rw [heq] at hv
    exact e.hasSum_iff.mp hv
  have hfull (l' r' : ℝ) (h' : l' ≤ r') (hl' : l' = c + (-d)) (hr' : r' = c + d) :
      ∃ hN : IsNuclearOperator (spectralConvolution (F := F) a h' hs φ),
        HasSum f (hilbertTrace (H := Q(a,h',hs)) ⟨_, hN⟩) := by
    subst l'
    subst r'
    exact ⟨hN, huv⟩
  exact hfull l r hI hl.symm hr.symm


private theorem rightEdgeShellCoefficient (l b c x s : ℝ) (N : ℕ) (hl : l < b) (hb : b < c) :
    (if x ∈ Ioo l c then (N : ℂ)
      else if x = l ∨ x = c then (spectralBoundaryMultiplicity s N : ℂ) else 0) -
    (if x ∈ Ioo l b then (N : ℂ)
      else if x = l ∨ x = b then (spectralBoundaryMultiplicity s N : ℂ) else 0) =
    if x = b then (N : ℂ) - (spectralBoundaryMultiplicity s N : ℂ)
    else if x ∈ Ioo b c then (N : ℂ)
    else if x = c then (spectralBoundaryMultiplicity s N : ℂ) else 0 := by
  rcases lt_trichotomy x l with hxl | rfl | hlx
  · have hxb := hxl.trans hl
    have hxc := hxb.trans hb
    simp [Set.mem_Ioo, not_lt_of_ge hxl.le, not_lt_of_ge hxb.le, hxl.ne, hxb.ne, hxc.ne]
  · simp [Set.mem_Ioo, hl.ne, (hl.trans hb).ne, not_lt_of_ge hl.le]
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · have hxc := hxb.trans hb
    simp [Set.mem_Ioo, hlx, hxb, hxc, hxb.ne, hxc.ne, not_lt_of_ge hxb.le]
  · simp [Set.mem_Ioo, hl, hb, hl.ne']
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · simp [Set.mem_Ioo, hlx, hbx, hxc, not_lt_of_ge hbx.le, hlx.ne', hbx.ne']
  · simp [Set.mem_Ioo, (hl.trans hb).ne', hb.ne', not_lt_of_ge hb.le]
  · simp [Set.mem_Ioo, not_lt_of_ge hbx.le, not_lt_of_ge hcx.le, hlx.ne', hbx.ne', hcx.ne']

set_option maxHeartbeats 1500000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. With the left endpoint fixed, widening the
right endpoint gives the trace of the intervening right shell. At the narrow
endpoint it contributes the newly admitted jets; at the wide endpoint it
contributes the boundary jets allowed by the Sobolev order. -/
theorem hasSum_asymmetricStripConvolution_rightEdgeTraceDifference (a l b c : ℝ)
    (hl : l < b) (hb : b < c) {s : ℝ} (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C) :
    let hN : l ≤ b := hl.le
    let hW : l ≤ c := (hl.trans hb).le
    ∃ (hNW : IsNuclearOperator (spectralConvolution (F := F) a hW hs φ))
      (hNN : IsNuclearOperator (spectralConvolution (F := F) a hN hs φ)),
      HasSum (fun z : PontryaginDual C₁ × ℝ × ℝ ↦
        if 0 < order(χ,a,z) then
          let n := (order(χ,a,z)).untop₀.toNat
          (if z.2.1 = b then (n : ℂ) - (spectralBoundaryMultiplicity s n : ℂ)
            else if z.2.1 ∈ Ioo b c then (n : ℂ)
            else if z.2.1 = c then (spectralBoundaryMultiplicity s n : ℂ) else 0) * M(φ,χ,z)
        else 0)
        (hilbertTrace (H := Q(a,hW,hs)) ⟨_, hNW⟩ - hilbertTrace (H := Q(a,hN,hs)) ⟨_, hNN⟩) := by
  classical
  intro hN hW
  obtain ⟨hNW, hw⟩ := hasSum_asymmetricStripConvolution_trace_physical a l c hW hs χ hχ φ
  obtain ⟨hNN, hn⟩ := hasSum_asymmetricStripConvolution_trace_physical a l b hN hs χ hχ φ
  refine ⟨hNW, hNN, ?_⟩
  convert hw.sub hn using 1
  funext z
  by_cases hz : 0 < order(χ,a,z)
  · simp only [ite_eq_left hz, ← sub_mul, rightEdgeShellCoefficient l b c _ s _ hl hb]
  · simp only [ite_eq_right hz, sub_self]

open scoped Topology

private def intervalSiteWeight (l r x : ℝ) (m d : ℕ) : ℕ :=
  if x ∈ Ioo l r then m else if x = l ∨ x = r then d else 0

private def oneSidedSiteWeight (l b x : ℝ) (m d : ℕ) (fromAbove : Bool) : ℕ :=
  if x ∈ Ioo l b ∨ (x = b ∧ fromAbove = true) then m else if x = l then d else 0

private theorem eventually_intervalSiteWeight_eq_oneSided (l b x : ℝ) (m d : ℕ)
    (hl : l < b) (u : ℕ → ℝ) (hlim : Tendsto u atTop (𝓝 b))
    (above : Bool) (hside : ∀ i, if above then b < u i else u i < b) :
    ∀ᶠ i in atTop, intervalSiteWeight l (u i) x m d = oneSidedSiteWeight l b x m d above := by
  rcases lt_trichotomy x b with h | rfl | h
  · filter_upwards [hlim.eventually (Ioi_mem_nhds h)] with i hi
    have hu : x < u i := hi
    simp [intervalSiteWeight, oneSidedSiteWeight, Set.mem_Ioo, h, h.ne, hu, hu.ne]
  · cases above
    · have hside' (i : ℕ) : u i < x := hside i
      exact Eventually.of_forall fun i ↦ by
        simp [intervalSiteWeight, oneSidedSiteWeight, Set.mem_Ioo,
          hl.ne', not_lt_of_ge (hside' i).le, (hside' i).ne']
    · have hside' (i : ℕ) : x < u i := hside i
      exact Eventually.of_forall fun i ↦ by
        simp [intervalSiteWeight, oneSidedSiteWeight, Set.mem_Ioo, hl, hside' i]
  · filter_upwards [hlim.eventually (Iio_mem_nhds h)] with i hi
    have hu : u i < x := hi
    have hxl : l < x := hl.trans h
    simp [intervalSiteWeight, oneSidedSiteWeight, Set.mem_Ioo, not_lt_of_ge h.le, h.ne',
      not_lt_of_ge hu.le, hu.ne', hxl.ne']


private theorem intervalSiteWeight_le_of_right_lt (l r k x : ℝ) (m d : ℕ)
    (hl : l ≤ r) (hk : r < k) (hd : d ≤ m) :
    intervalSiteWeight l r x m d ≤ intervalSiteWeight l k x m d := by
  by_cases hx : x ∈ Ioo l r
  · have hx' : x ∈ Ioo l k := ⟨hx.1, hx.2.trans hk⟩
    simp only [intervalSiteWeight, ite_eq_left hx, ite_eq_left hx', le_rfl]
  · by_cases hb : x = l ∨ x = r
    · rcases hb with rfl | rfl
      · simp [intervalSiteWeight, Set.mem_Ioo]
      · rcases eq_or_lt_of_le hl with h | h
        · subst l
          simp [intervalSiteWeight, Set.mem_Ioo]
        · simpa [intervalSiteWeight, Set.mem_Ioo, h, hk] using hd
    · simp [intervalSiteWeight, hx, hb]
set_option maxHeartbeats 2500000 in
private theorem hasSum_asymmetricStripConvolution_oneSidedSiteWeight
    (a l b : ℝ) (hl : l < b) {s : ℝ} (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C) (u : ℕ → ℝ) (hu : ∀ i, l ≤ u i)
    (hlim : Tendsto u atTop (𝓝 b)) (above : Bool)
    (hside : ∀ i, if above then b < u i else u i < b) :
    ∃ (hN : ∀ i, IsNuclearOperator (spectralConvolution (F := F) a (hu i) hs φ)),
      Tendsto (fun i ↦ hilbertTrace (H := Q(a,hu i,hs)) ⟨_, hN i⟩) atTop
        (𝓝 (∑' z : PontryaginDual C₁ × ℝ × ℝ,
          if 0 < order(χ,a,z) then
            let m := (order(χ,a,z)).untop₀.toNat
            (oneSidedSiteWeight l b z.2.1 m (spectralBoundaryMultiplicity s m) above : ℂ) * M(φ,χ,z)
          else 0)) := by
  classical
  let P := PontryaginDual C₁ × ℝ × ℝ
  let m (z : P) := (order(χ,a,z)).untop₀.toNat
  let d (z : P) := spectralBoundaryMultiplicity s (m z)
  have hd (z : P) : d z ≤ m z := min_le_left _ _
  let f (z : P) : ℂ := if 0 < order(χ,a,z) then M(φ,χ,z) else 0
  let siteTerm (r : ℝ) (z : P) := (intervalSiteWeight l r z.2.1 (m z) (d z) : ℂ) * f z
  let L (z : P) := (oneSidedSiteWeight l b z.2.1 (m z) (d z) above : ℂ) * f z
  have hsum (r : ℝ) (hr : l ≤ r) :
      ∃ (hN : IsNuclearOperator (spectralConvolution (F := F) a hr hs φ)),
        HasSum (siteTerm r) (hilbertTrace (H := Q(a,hr,hs)) ⟨_, hN⟩) := by
    obtain ⟨hN,hS⟩ := hasSum_asymmetricStripConvolution_trace_physical a l r hr hs χ hχ φ
    refine ⟨hN, ?_⟩
    convert hS using 1
    funext z
    by_cases hz : 0 < order(χ,a,z)
    · simp only [siteTerm, f, m, d, intervalSiteWeight, ite_eq_left hz, Nat.cast_ite, Nat.cast_zero]
    · simp only [siteTerm, f, ite_eq_right hz, mul_zero]
  let k := b + 1
  have hbk : b < k := by dsimp [k]; linarith
  obtain ⟨_, hg⟩ := hsum k (hl.trans hbk).le
  choose hN hTrace using fun i ↦ hsum (u i) (hu i)
  have hterm (z : P) : Tendsto (fun i ↦ siteTerm (u i) z) atTop (𝓝 (L z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_intervalSiteWeight_eq_oneSided l b z.2.1 (m z) (d z)
      hl u hlim above hside] with i hi
    simp only [siteTerm, L, hi]
  have hdom : ∀ᶠ i in atTop, ∀ z, ‖siteTerm (u i) z‖ ≤ ‖siteTerm k z‖ := by
    filter_upwards [hlim.eventually (Iio_mem_nhds hbk)] with i hi z
    have huk : u i < k := hi
    have hw := intervalSiteWeight_le_of_right_lt l (u i) k z.2.1 (m z) (d z)
      (hu i) huk (hd z)
    dsimp only [siteTerm]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (norm_nonneg _)
  have hlimT := tendsto_tsum_of_dominated_convergence hg.summable.norm hterm hdom
  have heq : L = (fun z : P ↦
      if 0 < order(χ,a,z) then
        let n := (order(χ,a,z)).untop₀.toNat
        (oneSidedSiteWeight l b z.2.1 n (spectralBoundaryMultiplicity s n) above : ℂ) * M(φ,χ,z)
      else 0) := by
    funext z
    by_cases hz : 0 < order(χ,a,z)
    · simp only [L, f, m, d, ite_eq_left hz]
    · simp only [L, f, ite_eq_right hz, mul_zero]
  refine ⟨hN, ?_⟩
  have hc := hlimT.congr fun i ↦ (hTrace i).tsum_eq
  simpa only [heq] using hc


set_option maxHeartbeats 2500000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. With the left endpoint fixed, the
two limits of the actual strip quotient trace at a right endpoint have the
same left endpoint contribution. A zero on the right endpoint is omitted
in the limit from below and counted with its full order in the limit from above. -/
theorem tendsto_asymmetricStripConvolution_trace_atRightEdge
    (a l b : ℝ) (hl : l < b) {s : ℝ} (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C) (lower upper : ℕ → ℝ)
    (hLower : ∀ i, l ≤ lower i) (hBelow : ∀ i, lower i < b)
    (hAbove : ∀ i, b < upper i)
    (hLimLower : Tendsto lower atTop (𝓝 b)) (hLimUpper : Tendsto upper atTop (𝓝 b)) :
    let hUpper (i : ℕ) : l ≤ upper i := (hl.trans (hAbove i)).le
    ∃ (hNL : ∀ i, IsNuclearOperator (spectralConvolution (F := F) a (hLower i) hs φ))
      (hNU : ∀ i, IsNuclearOperator (spectralConvolution (F := F) a (hUpper i) hs φ)),
      Tendsto (fun i ↦ hilbertTrace (H := Q(a,hLower i,hs)) ⟨_, hNL i⟩) atTop
        (𝓝 (∑' z : PontryaginDual C₁ × ℝ × ℝ,
          if 0 < order(χ,a,z) then
            let m := (order(χ,a,z)).untop₀.toNat
            (if z.2.1 ∈ Ioo l b then (m : ℂ)
              else if z.2.1 = l then (spectralBoundaryMultiplicity s m : ℂ) else 0) * M(φ,χ,z)
          else 0)) ∧
      Tendsto (fun i ↦ hilbertTrace (H := Q(a,hUpper i,hs)) ⟨_, hNU i⟩) atTop
        (𝓝 (∑' z : PontryaginDual C₁ × ℝ × ℝ,
          if 0 < order(χ,a,z) then
            let m := (order(χ,a,z)).untop₀.toNat
            (if z.2.1 ∈ Ioc l b then (m : ℂ)
              else if z.2.1 = l then (spectralBoundaryMultiplicity s m : ℂ) else 0) * M(φ,χ,z)
          else 0)) := by
  classical
  intro hUpper
  obtain ⟨hNL, hLo⟩ := hasSum_asymmetricStripConvolution_oneSidedSiteWeight
    a l b hl hs χ hχ φ lower hLower hLimLower false hBelow
  obtain ⟨hNU, hHi⟩ := hasSum_asymmetricStripConvolution_oneSidedSiteWeight
    a l b hl hs χ hχ φ upper hUpper hLimUpper true hAbove
  have hIoc (x : ℝ) : x ∈ Ioo l b ∨ x = b ↔ x ∈ Ioc l b := by
    constructor
    · rintro (hx | rfl)
      · exact ⟨hx.1, hx.2.le⟩
      · exact ⟨hl, le_rfl⟩
    · intro hx
      rcases eq_or_lt_of_le hx.2 with he | hlt
      · exact Or.inr he
      · exact Or.inl ⟨hx.1, hlt⟩
  refine ⟨hNL, hNU, ?_, ?_⟩
  · simpa only [oneSidedSiteWeight, Bool.false_eq_true, and_false, or_false,
      Nat.cast_ite, Nat.cast_zero] using hLo
  · simpa only [oneSidedSiteWeight, and_true, hIoc, Nat.cast_ite, Nat.cast_zero] using hHi

end RightEdgeTrace

section NestedStripTheta

open Filter Function InnerProductSpace MeasureTheory NumberField Set
open scoped ENNReal NNReal InnerProductSpace NumberField.AdeleRing

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3

variable {F : Type*} [Field F] [NumberField F]

local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "μ" => ideleClassTamagawaMeasure F
local notation "ℓ" => logIdeleClassNorm F
local notation "W(" a "," b "," s ")" => CompactIntervalSobolev μ ℓ a b s
local notation "ν(" a "," b "," s ")" => intervalSobolevMeasure μ ℓ a b s
local notation "Θ(" a "," h "," hs ")" => globalThetaSobolev F a h hs

set_option maxHeartbeats 1500000 in
/-- The representative-preserving inclusion for nested strips takes wide theta
into narrow theta, including when only one endpoint moves. -/
theorem exists_globalThetaSobolev_nestedIntervalInclusion (twist aW aN bN bW s : ℝ)
    (hLeft : aW ≤ aN) (hN : aN ≤ bN) (hRight : bN ≤ bW) (hs : 0 ≤ s) :
    let hW : aW ≤ bW := hLeft.trans (hN.trans hRight)
    ∃ I : W(aW,bW,s) →L[ℂ] W(aN,bN,s), ‖I‖ ≤ 1 ∧
      (∀ v, (I v : C → ℂ) =ᵐ[μ] (v : C → ℂ)) ∧
      ∀ v ∈ Θ(twist,hW,hs), I v ∈ Θ(twist,hN,hs) := by
  intro hW
  have hl : Continuous ℓ :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun x ↦ NNReal.coe_ne_zero.2 (ideleClassNorm F x).ne_zero)
  obtain ⟨UW, hUW⟩ :=
    exists_intervalSobolev_translate_endpoints_isometry μ ℓ hl.measurable 0 aW bW s
  obtain ⟨UN, hUN⟩ :=
    exists_intervalSobolev_translate_endpoints_isometry μ ℓ hl.measurable 0 aN bN s
  obtain ⟨J, hj, _, hchart⟩ := exists_intervalSobolevInclusion_recenter μ ℓ hl.measurable
    0 0 aW bW aN bN s (by simpa only [zero_add] using hLeft)
    (by simpa only [zero_add] using hN) (by simpa only [zero_add] using hRight) UW UN hUW hUN
  let I : W(aW,bW,s) →L[ℂ] W(aN,bN,s) :=
    UN.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (J.comp UW.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hi : ‖I‖ ≤ 1 := by
    apply I.opNorm_le_bound zero_le_one
    intro v
    change ‖UN (J (UW.symm v))‖ ≤ 1 * ‖v‖
    rw [UN.norm_map, one_mul]
    calc
      _ ≤ ‖J‖ * ‖UW.symm v‖ := J.le_opNorm _
      _ ≤ 1 * ‖UW.symm v‖ := mul_le_mul_of_nonneg_right hj (norm_nonneg _)
      _ = ‖v‖ := by rw [one_mul, UW.symm.norm_map]
  have hI (v : W(aW,bW,s)) : (I v : C → ℂ) =ᵐ[μ] (v : C → ℂ) := by
    change (UN (J (UW.symm v)) : C → ℂ) =ᵐ[μ] (v : C → ℂ)
    simpa only [sub_self, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using hchart v
  refine ⟨I, hi, hI, ?_⟩
  let eW := (existsUnique_globalThetaSobolevEmbedding (F := F) twist aW bW s hW hs).exists
  let eN := (existsUnique_globalThetaSobolevEmbedding (F := F) twist aN bN s hN hs).exists
  have hgen (q : GlobalPolarFreeThetaSpace F) : I (eW.choose q) = eN.choose q := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    apply Lp.ext
    apply (withDensity_absolutelyContinuous _ _).ae_eq
    exact (hI _).trans ((eW.choose_spec.2 f).trans (eN.choose_spec.2 f).symm)
  intro x hx
  change x ∈ closure (Set.range eW.choose) at hx
  change I x ∈ closure (Set.range eN.choose)
  have hc : I '' Set.range eW.choose ⊆ Set.range eN.choose := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, (hgen q).symm⟩
  exact closure_mono hc
    (image_closure_subset_closure_image I.continuous (Set.mem_image_of_mem I hx))

set_option maxHeartbeats 2000000 in
/-- For nested asymmetric strips the mixed spectral projection factors into
narrow theta. A nuclear difference between a return into wide theta and a bare
operator then has trace equal to the negative bare trace. -/
theorem exists_nestedInterval_mixedWidthTraceDefect (twist aW aN bN bW s : ℝ)
    (hLeft : aW ≤ aN) (hN : aN ≤ bN) (hRight : bN ≤ bW) (hs : 0 ≤ s) :
    let hW : aW ≤ bW := hLeft.trans (hN.trans hRight)
    let ΘW := Θ(twist,hW,hs)
    let ΘN := Θ(twist,hN,hs)
    ∃ (I : W(aW,bW,s) →L[ℂ] W(aN,bN,s)) (D : W(aW,bW,s) →L[ℂ] ΘN),
      ‖I‖ ≤ 1 ∧ (∀ v, (I v : C → ℂ) =ᵐ[μ] (v : C → ℂ)) ∧
      ΘN.subtypeL.comp D = I.comp ΘWᗮ.starProjection - ΘNᗮ.starProjection.comp I ∧
      (∀ v ∈ ΘW, D v = 0) ∧
      ∀ (R : ΘN →L[ℂ] W(aW,bW,s)) (_hR : ∀ x, R x ∈ ΘW)
        (S B : nuclearEndomorphisms W(aW,bW,s)),
        S.val = R.comp D - B.val → hilbertTrace S = -hilbertTrace B := by
  intro hW ΘW ΘN
  obtain ⟨I, hi, hI, htheta⟩ :=
    exists_globalThetaSobolev_nestedIntervalInclusion (F := F) twist aW aN bN bW s
      hLeft hN hRight hs
  let : CompleteSpace ΘW :=
    (globalThetaSobolev_closed_complete_separable (F := F) twist hW hs).2.1
  let : CompleteSpace ΘN :=
    (globalThetaSobolev_closed_complete_separable (F := F) twist hN hs).2.1
  let A := I.comp ΘWᗮ.starProjection - ΘNᗮ.starProjection.comp I
  have hRange (v : W(aW,bW,s)) : A v ∈ ΘN := by
    have hP := starProjection_orthogonal_transport_apply ΘN ΘW I htheta v
    change I (ΘWᗮ.starProjection v) - ΘNᗮ.starProjection (I v) ∈ ΘN
    rw [hP, ΘN.starProjection_orthogonal_val, sub_sub_cancel]
    exact (ΘN.orthogonalProjectionOnto (I (ΘWᗮ.starProjection v))).property
  let D := A.codRestrict ΘN hRange
  have hKill (v : W(aW,bW,s)) (hv : v ∈ ΘW) : D v = 0 := by
    apply Subtype.ext
    change I (ΘWᗮ.starProjection v) - ΘNᗮ.starProjection (I v) = 0
    rw [ΘW.starProjection_orthogonal_apply_eq_zero hv,
      ΘN.starProjection_orthogonal_apply_eq_zero (htheta v hv), map_zero, sub_zero]
  refine ⟨I, D, hi, hI, ContinuousLinearMap.subtypeL_comp_codRestrict .., hKill, ?_⟩
  intro R hR S B hS
  let T := S + B
  have hT : T.val = R.comp D := by
    change S.val + B.val = _
    rw [hS, sub_add_cancel]
  let P := ΘW.starProjection
  have hLeftT : P * T.val = T.val := by
    ext1 v
    change P (T.val v) = T.val v
    rw [hT, ContinuousLinearMap.comp_apply]
    exact ΘW.starProjection_eq_self_iff.mpr (hR _)
  have hRightT : T.val * P = 0 := by
    ext1 v
    change T.val (P v) = 0
    rw [hT, ContinuousLinearMap.comp_apply]
    rw [hKill _ (ΘW.starProjection_apply_mem v), map_zero]
  have hTrace := spectralRestriction_cyclic P T
  have hL : (⟨P * T.val, mul_mem_nuclearEndomorphisms_left P T⟩ :
      nuclearEndomorphisms W(aW,bW,s)) = T := Subtype.ext hLeftT
  have hR' : (⟨T.val * P, mul_mem_nuclearEndomorphisms_right P T⟩ :
      nuclearEndomorphisms W(aW,bW,s)) = 0 := Subtype.ext hRightT
  rw [hL, hR'] at hTrace
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := W(aW,bW,s))
  have hz : tr S + tr B = 0 := by
    rw [← map_add, htr, show S + B = T from rfl, hTrace, ← htr 0, map_zero]
  rw [← htr, ← htr]
  exact eq_neg_of_add_eq_zero_left hz

end NestedStripTheta

section InversionOddExterior

open Filter Function MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "μ" => ideleClassTamagawaMeasure F
local notation "m" => continuousIdeleClassNorm F
local notation "ord(" χ "," z ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ z
local notation "FourierMellin(" φ "," c ")" =>
  modulatedFourierMellin m univ
    ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ φ c

private theorem inversionOddExterior_order (χ : PontryaginDual C) (z : ℂ) :
    ord(χ⁻¹, 1 - z) = ord(χ, z) := by
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec χ
  obtain ⟨hD, hDeq⟩ := continuedCompletedHeckeL_spec χ⁻¹
  obtain ⟨ε, hε, hne, hFE⟩ :=
    completedHeckeL_continuation_functionalEquation χ _ _ hL heq hD hDeq
  have hcomp : meromorphicOrderAt (fun s ↦ continuedCompletedHeckeL χ⁻¹ (1 - s)) z =
      meromorphicOrderAt (continuedCompletedHeckeL χ⁻¹) (1 - z) := by
    simpa [Function.comp_def] using
      meromorphicOrderAt_comp_of_deriv_ne_zero (f := continuedCompletedHeckeL χ⁻¹)
        (show AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) z by fun_prop)
        (show deriv (fun s : ℂ ↦ 1 - s) z ≠ 0 by simp)
  rw [show (fun s ↦ continuedCompletedHeckeL χ⁻¹ (1 - s)) =
    ε * continuedCompletedHeckeL χ from funext hFE,
    meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt z) (hne z)] at hcomp
  rw [MeromorphicOn.divisor_apply hD.meromorphicOn (mem_univ _),
    MeromorphicOn.divisor_apply hL.meromorphicOn (mem_univ _), ← hcomp]

private theorem inversionOddExterior_re_lt_one (χ : PontryaginDual C) (z : ℂ)
    (h : 0 < ord(χ, z)) : z.re < 1 := by
  rcases le_or_gt z.re 0 with hz | hz
  · exact hz.trans_lt zero_lt_one
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec χ
  have ho : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) z := by
    rw [MeromorphicOn.divisor_apply hL.meromorphicOn (mem_univ _)] at h
    cases he : meromorphicOrderAt (continuedCompletedHeckeL χ) z with
    | top => simp
    | coe k =>
      rw [he, WithTop.untop₀_coe] at h
      exact_mod_cast h
  exact completedHeckeL_continuation_zeros χ _ hL heq hz ho

private theorem inversionOddExterior_half (χ : PontryaginDual C) (z : ℂ)
    (h : 0 < ord(χ, z)) : |z.re - 1 / 2| < 1 / 2 := by
  have hi := inversionOddExterior_re_lt_one χ z h
  have hj := inversionOddExterior_re_lt_one χ⁻¹ (1 - z)
    ((inversionOddExterior_order χ z).symm ▸ h)
  rw [Complex.sub_re, Complex.one_re] at hj
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem inversionOddExterior_twist (χ : PontryaginDual C) (r : ℂ) (g : C) :
    ideleClassNormTwist χ⁻¹ (-r) g = ideleClassNormTwist χ r g⁻¹ := by
  change (((χ⁻¹ g : Circle)) : ℂ) * ((((ideleClassNorm F g : ℝ≥0) : ℝ)) : ℂ) ^ (-r) =
    ((χ g⁻¹ : Circle) : ℂ) * ((((ideleClassNorm F g⁻¹ : ℝ≥0) : ℝ)) : ℂ) ^ r
  have hx : 0 < ((ideleClassNorm F g : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  have harg : (((ideleClassNorm F g : ℝ≥0) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  rw [map_inv χ g, map_inv (ideleClassNorm F) g, Units.val_inv_eq_inv_val, NNReal.coe_inv,
    Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]
  congr 1

private theorem inversionOddExterior_mellin
    (φ : BruhatCompactSupport C) (hφ : ∀ g, φ.val g⁻¹ = -φ.val g)
    (χ : PontryaginDual C) (r : ℂ) :
    FourierMellin(φ.val, ideleClassNormTwist χ⁻¹ (-r)) =
      -FourierMellin(φ.val, ideleClassNormTwist χ r) := by
  simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, Set.indicator_univ]
  rw [← integral_inv_eq_self _ μ, ← integral_neg]
  congr 1
  funext g
  rw [hφ, inversionOddExterior_twist, inv_inv, neg_mul]

/-- The exterior zero sum of a Bruhat test odd under inversion vanishes by the
completed functional equation, including the zeros on both strip edges. -/
theorem hasSum_exteriorZeros_zero_of_inversion_odd
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C) (hφ : ∀ g, φ.val g⁻¹ = -φ.val g) (α : ℝ) :
    let Z := {z : {χ : PontryaginDual C // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦ (ord(z.val.1.val, z.val.2) : ℂ) *
      FourierMellin(φ.val, ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  classical
  intro Z
  let χs := {χ : PontryaginDual C // ∀ t : ℝ≥0ˣ, χ (τ t) = 1}
  let term (z : χs × ℂ) : ℂ := (ord(z.1.val, z.2) : ℂ) *
    FourierMellin(φ.val, ideleClassNormTwist z.1.val (z.2 - 1 / 2))
  let allZeros := {z : χs × ℂ // 0 < ord(z.1.val, z.2) ∧ |z.2.re - 1 / 2| < 1 / 2}
  obtain ⟨a, b, _, _, _, hall⟩ := traceFormula_of_half_le τ hτ φ (le_refl (1 / 2 : ℝ))
  let j (z : Z) : allZeros := ⟨z.val, z.property.1,
    inversionOddExterior_half z.val.1.val z.val.2 z.property.1⟩
  have hj : Injective j := fun z w h ↦
    Subtype.ext (congrArg (fun x : allZeros ↦ x.val) h)
  have hsum : Summable (fun z : Z ↦ term z.val) := by
    simpa only [Function.comp_def, j, term] using hall.summable.comp_injective hj
  let reflect (z : χs × ℂ) : χs × ℂ :=
    (⟨z.1.val⁻¹, fun t ↦ by change (z.1.val (τ t))⁻¹ = 1; rw [z.1.property, inv_one]⟩,
      1 - z.2)
  have hreflect (z : χs × ℂ) : reflect (reflect z) = z := by
    apply Prod.ext
    · apply Subtype.ext
      exact inv_inv _
    · change 1 - (1 - z.2) = z.2
      ring
  let f (z : Z) : Z := ⟨reflect z.val, by
    constructor
    · change 0 < ord(z.val.1.val⁻¹, 1 - z.val.2)
      rw [inversionOddExterior_order]
      exact z.property.1
    · change α ≤ |(1 - z.val.2).re - 1 / 2|
      rw [show (1 - z.val.2).re - 1 / 2 = -(z.val.2.re - 1 / 2) by
        rw [Complex.sub_re, Complex.one_re]; ring, abs_neg]
      exact z.property.2⟩
  let e : Z ≃ Z := ⟨f, f, fun z ↦ Subtype.ext (hreflect z.val),
    fun z ↦ Subtype.ext (hreflect z.val)⟩
  have hterm (z : Z) : term (e z).val = -term z.val := by
    change (ord(z.val.1.val⁻¹, 1 - z.val.2) : ℂ) *
      FourierMellin(φ.val, ideleClassNormTwist z.val.1.val⁻¹ (1 - z.val.2 - 1 / 2)) = _
    rw [inversionOddExterior_order, show 1 - z.val.2 - (1 / 2 : ℂ) = -(z.val.2 - 1 / 2) by ring,
      inversionOddExterior_mellin φ hφ]
    simp only [term, mul_neg]
  have hpair := e.hasSum_iff.mpr hsum.hasSum
  simp only [Function.comp_def, hterm] at hpair
  have hcancel := hsum.hasSum.neg.unique hpair
  have hzero : (∑' z : Z, term z.val) = 0 := by linear_combination -hcancel / 2
  exact hzero ▸ hsum.hasSum


private theorem inversionOddExterior_bruhatSmooth_inv {G : Type*}
    [CommGroup G] [TopologicalSpace G] {f : G → ℂ} (hf : IsBruhatSmooth f) :
    IsBruhatSmooth (fun x ↦ f x⁻¹) := by
  intro p
  obtain ⟨k, hk, hper, hdesc⟩ := hf p
  refine ⟨k, hk, ?_, ?_⟩
  · intro y x
    simpa only [mul_inv_rev, mul_comm, Subgroup.coe_inv] using hper y⁻¹ x⁻¹
  · intro a ha
    obtain ⟨f₀, hf₀, hsm⟩ := hdesc a ha
    refine ⟨fun x ↦ f₀ x⁻¹, fun x ↦ ?_, ?_⟩
    · change f₀ ((QuotientGroup.mk x)⁻¹) = f ((x : G)⁻¹)
      rw [← QuotientGroup.mk_inv]
      exact hf₀ x⁻¹
    · intro e z b
      convert (hsm e (-z) (-b)).comp contDiff_id.neg using 1
      funext xt
      change f₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCover xt z b)))⁻¹ = _
      rw [← map_inv]
      change f₀ (e.equiv.symm (Multiplicative.ofAdd (-(elementaryCover xt z b)))) =
        f₀ (e.equiv.symm (Multiplicative.ofAdd (elementaryCover (-xt) (-z) (-b))))
      apply congrArg (fun y ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd y)))
      simp [elementaryCover]
      funext i
      exact (AddCircle.coe_neg (1 : ℝ)).symm

private theorem inversionOddExterior_integrable (φ : BruhatCompactSupport C)
    (c : QuasiCharacter C) : Integrable (fun x ↦ φ.val x * c x) μ :=
  ((continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)).mul
    (map_continuous c)).integrable_of_hasCompactSupport φ.property.2.mul_right

local notation "exteriorSum(" τ "," α "," φ ")" =>
  HasSum (fun z : {z : {χ : PontryaginDual C // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|} ↦
      (ord(z.val.1.val, z.val.2) : ℂ) *
        FourierMellin((φ : BruhatCompactSupport C).val,
          ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0

/-- Exterior cancellation on tests vanishing on the norm-one classes reduces
to the inversion-even tests with that same vanishing condition. -/
theorem exteriorZeros_cancellation_iff_inversion_even
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F)) (α : ℝ) :
    (∀ φ : BruhatCompactSupport C,
      (∀ g : (ideleClassNorm F).ker, φ.val g = 0) → exteriorSum(τ,α,φ)) ↔
    (∀ φ : BruhatCompactSupport C,
      (∀ g : (ideleClassNorm F).ker, φ.val g = 0) →
      (∀ g : C, φ.val g⁻¹ = φ.val g) → exteriorSum(τ,α,φ)) := by
  constructor
  · exact fun h φ hφ _ ↦ h φ hφ
  intro h φ hφ
  let χ : BruhatCompactSupport C := ⟨fun x ↦ φ.val x⁻¹,
    (mem_bruhatSmoothSubmodule_iff _).mpr
      (inversionOddExterior_bruhatSmooth_inv ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)),
    φ.property.2.comp_homeomorph (Homeomorph.inv C)⟩
  let ψ : BruhatCompactSupport C := (1 / 2 : ℂ) • (φ + χ)
  let ν : BruhatCompactSupport C := φ - ψ
  have hψ (x : C) : ψ.val x = (1 / 2 : ℂ) * (φ.val x + φ.val x⁻¹) := rfl
  have hν (x : C) : ν.val x = φ.val x - ψ.val x := rfl
  have hψzero (g : (ideleClassNorm F).ker) : ψ.val g = 0 := by
    rw [hψ, hφ g, show φ.val ((g : C)⁻¹) = 0 from hφ g⁻¹]
    simp
  have hψeven (x : C) : ψ.val x⁻¹ = ψ.val x := by rw [hψ, hψ, inv_inv, add_comm]
  have hνodd (x : C) : ν.val x⁻¹ = -ν.val x := by
    rw [hν, hν, hψeven, hψ]
    ring
  have hsum := (h ψ hψzero hψeven).add
    (hasSum_exteriorZeros_zero_of_inversion_odd τ hτ ν hνodd α)
  rw [zero_add] at hsum
  refine hsum.congr_fun fun z ↦ ?_
  simp only [← mul_add]
  congr 1
  simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, Set.indicator_univ]
  rw [← integral_add (inversionOddExterior_integrable ψ _) (inversionOddExterior_integrable ν _)]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by dsimp only; rw [hν]; ring

local notation "normalizedSites(" τ ")" =>
  {χ : PontryaginDual C // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ
local notation "allExteriorSites(" τ "," α ")" =>
  {z : normalizedSites(τ) // 0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "rightExteriorSites(" τ "," α ")" =>
  {z : normalizedSites(τ) // 0 < ord(z.1.val, z.2) ∧ α ≤ z.2.re - 1 / 2}
local notation "exteriorSiteTerm(" φ "," z ")" =>
  (ord((z).1.val, (z).2) : ℂ) *
    FourierMellin((φ : BruhatCompactSupport C).val,
      ideleClassNormTwist (z).1.val ((z).2 - 1 / 2))

private theorem inversionEvenExterior_mellin
    (φ : BruhatCompactSupport C) (hφ : ∀ g, φ.val g⁻¹ = φ.val g)
    (χ : PontryaginDual C) (r : ℂ) :
    FourierMellin(φ.val, ideleClassNormTwist χ⁻¹ (-r)) =
      FourierMellin(φ.val, ideleClassNormTwist χ r) := by
  simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, Set.indicator_univ]
  rw [← integral_inv_eq_self _ μ]
  congr 1
  funext g
  rw [hφ, inversionOddExterior_twist, inv_inv]

set_option maxHeartbeats 800000 in
/-- At positive half-width, the two closed exterior wings pair by the functional
equation. An inversion-even test contributes the same term at paired sites. -/
theorem hasSum_exteriorZeros_twice_iff_right_of_inversion_even
    (τ : ℝ≥0ˣ →ₜ* C) (φ : BruhatCompactSupport C) (hφ : ∀ g, φ.val g⁻¹ = φ.val g)
    {α : ℝ} (hα : 0 < α) (s : ℂ) :
    HasSum (fun z : allExteriorSites(τ,α) ↦ exteriorSiteTerm(φ,z.val)) (2 * s) ↔
    HasSum (fun z : rightExteriorSites(τ,α) ↦ exteriorSiteTerm(φ,z.val)) s := by
  classical
  let X := normalizedSites(τ)
  let Z := allExteriorSites(τ,α)
  let R := rightExteriorSites(τ,α)
  let δ (z : X) : ℝ := z.2.re - 1 / 2
  let term (z : X) : ℂ := exteriorSiteTerm(φ,z)
  let reflect (z : X) : X :=
    (⟨z.1.val⁻¹, fun t ↦ by change (z.1.val (τ t))⁻¹ = 1; rw [z.1.property, inv_one]⟩,
      1 - z.2)
  have hreflect (z : X) : reflect (reflect z) = z := by
    apply Prod.ext
    · apply Subtype.ext
      exact inv_inv _
    · change 1 - (1 - z.2) = z.2
      ring
  have hδ (z : X) : δ (reflect z) = -δ z := by
    change (1 - z.2).re - 1 / 2 = -(z.2.re - 1 / 2)
    rw [Complex.sub_re, Complex.one_re]
    ring
  have hOrd (z : X) : ord((reflect z).1.val, (reflect z).2) = ord(z.1.val, z.2) :=
    inversionOddExterior_order _ _
  have hTerm (z : X) : term (reflect z) = term z := by
    change (ord(z.1.val⁻¹, 1 - z.2) : ℂ) *
      FourierMellin(φ.val, ideleClassNormTwist z.1.val⁻¹ (1 - z.2 - 1 / 2)) = term z
    rw [inversionOddExterior_order, show 1 - z.2 - (1 / 2 : ℂ) = -(z.2 - 1 / 2) by ring,
      inversionEvenExterior_mellin φ hφ]
  let right (z : R) : Z := ⟨z.val, z.property.1, z.property.2.trans (le_abs_self _)⟩
  let left (z : R) : Z := ⟨reflect z.val, by
    refine ⟨(hOrd z.val).symm ▸ z.property.1, ?_⟩
    change α ≤ |δ (reflect z.val)|
    rw [hδ, abs_neg]
    exact z.property.2.trans (le_abs_self _)⟩
  have hRight : Injective right := fun a b hab ↦
    Subtype.ext (congrArg (fun z : Z ↦ z.val) hab)
  have hLeft : Injective left := fun a b hab ↦ Subtype.ext
    ((hreflect a.val).symm.trans ((congrArg (fun z : Z ↦ reflect z.val) hab).trans (hreflect b.val)))
  have hDisjoint (a b : R) : right a ≠ left b := by
    intro hab
    have h := congrArg (fun z : Z ↦ δ z.val) hab
    change δ a.val = δ (reflect b.val) at h
    rw [hδ] at h
    have ha : α ≤ δ a.val := a.property.2
    have hb : α ≤ δ b.val := b.property.2
    linarith
  let fold : R ⊕ R → Z := Sum.elim right left
  have hFold : Bijective fold := by
    constructor
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (hRight hab)
      · exact (hDisjoint a b hab).elim
      · exact (hDisjoint b a hab.symm).elim
      · exact congrArg Sum.inr (hLeft hab)
    · intro z
      have hz : α ≤ |δ z.val| := z.property.2
      rcases le_or_gt 0 (δ z.val) with h | h
      · rw [abs_of_nonneg h] at hz
        exact ⟨Sum.inl ⟨z.val, z.property.1, hz⟩, Subtype.ext rfl⟩
      · rw [abs_of_neg h] at hz
        refine ⟨Sum.inr ⟨reflect z.val, (hOrd z.val).symm ▸ z.property.1, ?_⟩, ?_⟩
        · change α ≤ δ (reflect z.val)
          rwa [hδ]
        · exact Subtype.ext (hreflect z.val)
  let e : R ⊕ R ≃ Z := Equiv.ofBijective fold hFold
  have hDouble (a : ℂ) (h : HasSum (fun z : R ↦ term z.val) a) :
      HasSum (fun z : Z ↦ term z.val) (2 * a) := by
    have h₁ : HasSum ((fun z : R ⊕ R ↦ term (e z).val) ∘ Sum.inl) a := h
    have h₂ : HasSum ((fun z : R ⊕ R ↦ term (e z).val) ∘ Sum.inr) a :=
      h.congr_fun fun z ↦ hTerm z.val
    rw [two_mul]
    exact e.hasSum_iff.mp (h₁.sum h₂)
  change HasSum (fun z : Z ↦ term z.val) (2 * s) ↔ HasSum (fun z : R ↦ term z.val) s
  constructor
  · intro h
    have hcomp : Summable ((fun z : Z ↦ term z.val) ∘ right) :=
      h.summable.comp_injective hRight
    have hs : Summable (fun z : R ↦ term z.val) := hcomp
    have ha : 2 * (∑' z : R, term z.val) = 2 * s := (hDouble _ hs.hasSum).unique h
    have hb : (∑' z : R, term z.val) = s := by linear_combination ha / 2
    exact hb ▸ hs.hasSum
  · exact hDouble s

/-- The exterior cancellation in Theorem 12.5.1.1 at positive width is equivalent
to right-wing cancellation on inversion-even tests vanishing on the norm-one classes. -/
theorem exteriorZeros_cancellation_iff_right_of_inversion_even
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F)) {α : ℝ} (hα : 0 < α) :
    (∀ φ : BruhatCompactSupport C,
      (∀ g : (ideleClassNorm F).ker, φ.val g = 0) → exteriorSum(τ,α,φ)) ↔
    (∀ φ : BruhatCompactSupport C,
      (∀ g : (ideleClassNorm F).ker, φ.val g = 0) → (∀ g : C, φ.val g⁻¹ = φ.val g) →
      HasSum (fun z : rightExteriorSites(τ,α) ↦ exteriorSiteTerm(φ,z.val)) 0) := by
  rw [exteriorZeros_cancellation_iff_inversion_even τ hτ α]
  constructor <;> intro h φ hzero heven
  · apply (hasSum_exteriorZeros_twice_iff_right_of_inversion_even τ φ heven hα 0).mp
    simpa only [mul_zero] using h φ hzero heven
  · simpa only [mul_zero] using
      (hasSum_exteriorZeros_twice_iff_right_of_inversion_even τ φ heven hα 0).mpr
        (h φ hzero heven)

open scoped InnerProductSpace ENNReal

attribute [local instance] instSpectralQuotientPolynormableSec3

local notation "C₁" => (ideleClassNorm F).ker
local notation "Q(" a "," hI "," hs ")" => spectralSobolevQuotient F a hI hs
local notation "shift(" x "," y ")" => ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I
local notation "coordinateOrder(" χ "," z ")" =>
  meromorphicOrderAt (continuedCompletedHeckeL (F := F) (χ (z).1))
    shift((1 / 2 : ℝ) + (z).2.1,(z).2.2)
local notation "coordinateMellin(" φ "," χ "," z ")" =>
  FourierMellin((φ : BruhatCompactSupport C).val,
    ideleClassNormTwist (F := F) (χ (z).1) shift((z).2.1,(z).2.2))

private theorem rightExterior_order_ne_top (χ : PontryaginDual C) (z : ℂ) :
    meromorphicOrderAt (continuedCompletedHeckeL χ) z ≠ ⊤ := by
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec χ
  have h₂ : meromorphicOrderAt (continuedCompletedHeckeL χ) (2 : ℂ) ≠ ⊤ := by
    intro h
    have hp : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) (2 : ℂ) := by
      rw [h]
      exact WithTop.coe_lt_top (0 : ℤ)
    have hzero := completedHeckeL_continuation_zeros χ _ hL heq (by norm_num : 0 < (2 : ℂ).re) hp
    norm_num at hzero
  exact hL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ z) h₂

private theorem rightExterior_divisor_pos_iff (χ : PontryaginDual C) (z : ℂ) :
    0 < ord(χ,z) ↔ 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) z := by
  rw [MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec χ).1.meromorphicOn (mem_univ z)]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (rightExterior_order_ne_top χ z)
  rw [← hk, WithTop.untop₀_coe]
  exact_mod_cast Iff.rfl

private def asymmetricRightShellWeight (s b c x : ℝ) (n : ℕ) : ℕ :=
  if x = b then n - spectralBoundaryMultiplicity s n
  else if x ∈ Ioo b c then n else if x = c then spectralBoundaryMultiplicity s n else 0

private theorem asymmetricRightShellWeight_le (s b c x : ℝ) (n : ℕ) :
    asymmetricRightShellWeight s b c x n ≤ n := by
  unfold asymmetricRightShellWeight
  split_ifs
  · exact Nat.sub_le _ _
  · exact le_rfl
  · exact min_le_left _ _
  · exact Nat.zero_le _

set_option maxHeartbeats 3200000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. With the left endpoint fixed,
actual right-shell trace differences exhaust the normalized right exterior
as the two right endpoints tend from below to `α` and `1/2`. The edge at `α`
contributes its full order at every nonnegative Sobolev order. -/
theorem hasSum_rightExteriorDivisor_of_asymmetricStripTrace_tendsto
    {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (hχτ : ∀ ω t, χ ω (τ t) = 1) (φ : BruhatCompactSupport C)
    (l : ℝ) (lower upper : ℕ → ℝ) (hl : ∀ i, l < lower i) (hlp : ∀ i, 0 ≤ lower i)
    (hlt : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i) (hut : ∀ i, upper i < 1 / 2)
    (hll : Tendsto lower atTop (𝓝 α)) (hul : Tendsto upper atTop (𝓝 (1 / 2))) :
    let hL (i : ℕ) : l ≤ lower i := (hl i).le
    let hU (i : ℕ) : l ≤ upper i := ((hl i).trans ((hlt i).trans_le (hsep i))).le
    ∃ (hNL : ∀ i, IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hL i) hs φ))
      (hNU : ∀ i, IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hU i) hs φ))
      (L : ℂ),
      HasSum (fun z : rightExteriorSites(τ,α) ↦ exteriorSiteTerm(φ,z.val)) L ∧
      Tendsto (fun i ↦ hilbertTrace (H := Q(1 / 2,hU i,hs)) ⟨_, hNU i⟩ -
        hilbertTrace (H := Q(1 / 2,hL i,hs)) ⟨_, hNL i⟩) atTop (𝓝 L) := by
  classical
  intro hL hU
  let P := PontryaginDual C₁ × ℝ × ℝ
  let n (z : P) := (coordinateOrder(χ,z)).untop₀.toNat
  let q (z : P) : ℂ := if 0 < coordinateOrder(χ,z) then coordinateMellin(φ,χ,z) else 0
  let stage (b c : ℝ) (z : P) : ℂ := (asymmetricRightShellWeight s b c z.2.1 (n z) : ℂ) * q z
  have hStage (a b c : ℝ) (hab : a < b) (hbc : b < c) :
      ∃ (hNb : IsNuclearOperator (spectralConvolution (F := F) (1 / 2) hab.le hs φ))
        (hNc : IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hab.trans hbc).le hs φ)),
        HasSum (stage b c) (hilbertTrace (H := Q(1 / 2,(hab.trans hbc).le,hs)) ⟨_, hNc⟩ -
          hilbertTrace (H := Q(1 / 2,hab.le,hs)) ⟨_, hNb⟩) := by
    obtain ⟨hNc, hNb, hS⟩ := hasSum_asymmetricStripConvolution_rightEdgeTraceDifference
      (1 / 2) a b c hab hbc hs χ hχ φ
    refine ⟨hNb, hNc, hS.congr_fun ?_⟩
    intro z
    by_cases hz : 0 < coordinateOrder(χ,z)
    · simp only [stage, q, ite_eq_left hz, asymmetricRightShellWeight, Nat.cast_ite, Nat.cast_zero]
      rw [Nat.cast_sub (show spectralBoundaryMultiplicity s (n z) ≤ n z from min_le_left _ _)]
    · simp only [stage, q, ite_eq_right hz, mul_zero]
  obtain ⟨_, _, hWide⟩ := hStage (-2) (-1) 1 (by norm_num) (by norm_num)
  choose hNL hNU hTrace using fun i ↦ hStage l (lower i) (upper i) (hl i) ((hlt i).trans_le (hsep i))
  let A : Set P := {z | 0 < coordinateOrder(χ,z) ∧ α ≤ z.2.1 ∧ z.2.1 < 1 / 2}
  let term (z : P) : ℂ := (n z : ℂ) * coordinateMellin(φ,χ,z)
  let limit := A.indicator term
  have hWeightWide (z : P) (hz : z.2.1 ∈ Ioo (-1 : ℝ) 1) :
      stage (-1) 1 z = (n z : ℂ) * q z := by
    simp only [stage, asymmetricRightShellWeight, ite_eq_right (ne_of_gt hz.1), ite_eq_left hz]
  have hDom (i : ℕ) (z : P) : ‖stage (lower i) (upper i) z‖ ≤ ‖stage (-1) 1 z‖ := by
    by_cases hz : z.2.1 ∈ Ioo (-1 : ℝ) 1
    · rw [hWeightWide z hz]
      simp only [stage, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast asymmetricRightShellWeight_le s _ _ _ _)
        (norm_nonneg _)
    · have h₁ : z.2.1 ≠ lower i := by
        intro h
        apply hz
        rw [h]
        exact ⟨by linarith [hlp i], by linarith [hlt i, hsep i, hut i]⟩
      have h₂ : z.2.1 ∉ Ioo (lower i) (upper i) := fun h ↦ hz
        ⟨by linarith [h.1, hlp i], by linarith [h.2, hut i]⟩
      have h₃ : z.2.1 ≠ upper i := by
        intro h
        apply hz
        rw [h]
        exact ⟨by linarith [hsep i], by linarith [hut i]⟩
      simpa only [stage, asymmetricRightShellWeight, ite_eq_right h₁, ite_eq_right h₂,
        ite_eq_right h₃, Nat.cast_zero, zero_mul, norm_zero] using norm_nonneg (stage (-1) 1 z)
  have hPoint (z : P) : Tendsto (fun i ↦ stage (lower i) (upper i) z) atTop (𝓝 (limit z)) := by
    apply tendsto_const_nhds.congr'
    by_cases ho : 0 < coordinateOrder(χ,z)
    · by_cases hmin : α ≤ z.2.1
      · by_cases hmax : z.2.1 < 1 / 2
        · have hzA : z ∈ A := ⟨ho, hmin, hmax⟩
          filter_upwards [hul.eventually (Ioi_mem_nhds hmax)] with i hi
          have hLo := (hlt i).trans_le hmin
          have hHi : z.2.1 < upper i := hi
          have hI : z.2.1 ∈ Ioo (lower i) (upper i) := ⟨hLo, hHi⟩
          simp only [limit, Set.indicator_of_mem hzA, stage, asymmetricRightShellWeight,
            ite_eq_right hLo.ne', ite_eq_left hI, term, q, ite_eq_left ho]
        · have hzA : z ∉ A := fun h ↦ hmax h.2.2
          filter_upwards with i
          have hLo := (hlt i).trans_le hmin
          have hHi := (hut i).trans_le (le_of_not_gt hmax)
          have hI : z.2.1 ∉ Ioo (lower i) (upper i) := fun h ↦ hHi.not_gt h.2
          simp only [limit, Set.indicator_of_notMem hzA, stage, asymmetricRightShellWeight,
            ite_eq_right hLo.ne', ite_eq_right hI, ite_eq_right hHi.ne', Nat.cast_zero, zero_mul]
      · have hzA : z ∉ A := fun h ↦ hmin h.2.1
        filter_upwards [hll.eventually (Ioi_mem_nhds (lt_of_not_ge hmin))] with i hi
        have hLo : z.2.1 < lower i := hi
        have hHi := (hLo.trans (hlt i)).trans_le (hsep i)
        have hI : z.2.1 ∉ Ioo (lower i) (upper i) := fun h ↦ hLo.not_gt h.1
        simp only [limit, Set.indicator_of_notMem hzA, stage, asymmetricRightShellWeight,
          ite_eq_right hLo.ne, ite_eq_right hI, ite_eq_right hHi.ne, Nat.cast_zero, zero_mul]
    · have hzA : z ∉ A := fun h ↦ ho h.1
      exact Eventually.of_forall fun i ↦ by
        simp only [limit, Set.indicator_of_notMem hzA, stage, q, ite_eq_right ho, mul_zero]
  have hlim := tendsto_tsum_of_dominated_convergence hWide.summable.norm hPoint
    (Eventually.of_forall hDom)
  have hlimTerm : Summable limit := by
    apply Summable.of_norm
    refine hWide.summable.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    intro z
    by_cases hz : z ∈ A
    · have hWideDom : z.2.1 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      rw [hWeightWide z hWideDom]
      simp only [limit, Set.indicator_of_mem hz, term, q, ite_eq_left hz.1, le_rfl]
    · simp only [limit, Set.indicator_of_notMem hz, norm_zero, norm_nonneg]
  have hA := (hasSum_subtype_iff_indicator (s := A) (f := term)).mpr hlimTerm.hasSum
  let Z := rightExteriorSites(τ,α)
  let p (z : A) : ℂ := shift((1 / 2 : ℝ) + z.val.2.1,z.val.2.2)
  have hpRe (z : A) : (p z).re - 1 / 2 = z.val.2.1 := by simp [p]
  have hpIm (z : A) : (p z).im = z.val.2.2 := by simp [p]
  let e (z : A) : Z := ⟨(⟨χ z.val.1, hχτ z.val.1⟩, p z),
    (rightExterior_divisor_pos_iff _ _).mpr z.property.1, by rw [hpRe]; exact z.property.2.1⟩
  let restriction : C₁ →ₜ* C := ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  have he : Bijective e := by
    constructor
    · intro z w h
      have hχeq := congrArg (fun q : Z ↦ q.val.1.val) h
      have hw : p z = p w := congrArg (fun q : Z ↦ q.val.2) h
      have hω : z.val.1 = w.val.1 := by
        rw [← hχ z.val.1, ← hχ w.val.1]
        exact congrArg (fun ψ : PontryaginDual C ↦ ψ.comp restriction) hχeq
      have hre : z.val.2.1 = w.val.2.1 := by
        simpa only [hpRe] using congrArg (fun w : ℂ ↦ w.re - 1 / 2) hw
      have him : z.val.2.2 = w.val.2.2 := by simpa only [hpIm] using congrArg Complex.im hw
      exact Subtype.ext (Prod.ext hω (Prod.ext hre him))
    · rintro ⟨⟨ψ, ρ⟩, hρpos, hρα⟩
      let ω := ψ.val.comp restriction
      have hψ : χ ω = ψ.val := normalizedHecke_eq_basepointLift τ hτ χ hχ hχτ ψ.val ψ.property
      have hρ : shift((1 / 2 : ℝ) + (ρ.re - 1 / 2),ρ.im) = ρ := by
        apply Complex.ext <;> simp
      have hρwide : ρ.re - 1 / 2 < 1 / 2 :=
        (le_abs_self _).trans_lt (inversionOddExterior_half ψ.val ρ hρpos)
      let z : A := ⟨(ω, ρ.re - 1 / 2, ρ.im), by
        refine ⟨?_, hρα, hρwide⟩
        change 0 < meromorphicOrderAt (continuedCompletedHeckeL (χ ω))
          shift((1 / 2 : ℝ) + (ρ.re - 1 / 2),ρ.im)
        rw [hψ, hρ]
        exact (rightExterior_divisor_pos_iff _ _).mp hρpos⟩
      exact ⟨z, Subtype.ext (Prod.ext (Subtype.ext hψ) hρ)⟩
  refine ⟨hNL, hNU, ∑' z : P, limit z, (Equiv.ofBijective e he).hasSum_iff.mp ?_, ?_⟩
  · refine hA.congr_fun fun (z : A) ↦ ?_
    have hshift : p z - (1 / 2 : ℂ) = shift(z.val.2.1,z.val.2.2) := by
      dsimp only [p]
      push_cast
      ring
    have horder : ord(χ z.val.1,p z) = (coordinateOrder(χ,z.val)).untop₀ :=
      MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec _).1.meromorphicOn (mem_univ _)
    have hnonneg : 0 ≤ (coordinateOrder(χ,z.val)).untop₀ :=
      horder ▸ ((rightExterior_divisor_pos_iff _ _).mpr z.property.1).le
    have hcast : (ord(χ z.val.1,p z) : ℂ) = ((n z.val) : ℂ) := by
      rw [horder, show (n z.val : ℂ) = ((n z.val : ℤ) : ℂ) from rfl, Int.toNat_of_nonneg hnonneg]
    change (ord(χ z.val.1,p z) : ℂ) *
      FourierMellin(φ.val,ideleClassNormTwist (χ z.val.1) (p z - 1 / 2)) = term z.val
    rw [hcast, hshift]
  · exact hlim.congr fun i ↦ (hTrace i).tsum_eq

set_option maxHeartbeats 1200000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. Exterior cancellation is equivalent
to vanishing of the cofinal right-shell trace differences on inversion-even
Bruhat tests vanishing on the norm-one classes. -/
theorem exteriorZeros_cancellation_iff_asymmetricRightShellTrace_zero
    {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (l : ℝ) (lower upper : ℕ → ℝ) (hl : ∀ i, l < lower i) (hlp : ∀ i, 0 ≤ lower i)
    (hlt : ∀ i, lower i < α) (hsep : ∀ i, α ≤ upper i) (hut : ∀ i, upper i < 1 / 2)
    (hll : Tendsto lower atTop (𝓝 α)) (hul : Tendsto upper atTop (𝓝 (1 / 2))) :
    let hL (i : ℕ) : l ≤ lower i := (hl i).le
    let hU (i : ℕ) : l ≤ upper i := ((hl i).trans ((hlt i).trans_le (hsep i))).le
    (∀ φ : BruhatCompactSupport C,
      (∀ g : C₁, φ.val g = 0) → exteriorSum(τ,α,φ)) ↔
    (∀ φ : BruhatCompactSupport C, (∀ g : C₁, φ.val g = 0) →
      (∀ g : C, φ.val g⁻¹ = φ.val g) →
      ∃ (hNL : ∀ i, IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hL i) hs φ))
        (hNU : ∀ i, IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hU i) hs φ)),
        Tendsto (fun i ↦ hilbertTrace (H := Q(1 / 2,hU i,hs)) ⟨_, hNU i⟩ -
          hilbertTrace (H := Q(1 / 2,hL i,hs)) ⟨_, hNL i⟩) atTop (𝓝 0)) := by
  intro hL hU
  rw [exteriorZeros_cancellation_iff_right_of_inversion_even τ hτ hα]
  have hStage (ψ : BruhatCompactSupport C) :=
    hasSum_rightExteriorDivisor_of_asymmetricStripTrace_tendsto
      hα hs τ hτ χ hχ hχτ ψ l lower upper hl hlp hlt hsep hut hll hul
  constructor <;> intro h φ hv he
  · obtain ⟨hNL, hNU, L, hS, hLim⟩ := hStage φ
    exact ⟨hNL, hNU, (hS.unique (h φ hv he)) ▸ hLim⟩
  · obtain ⟨hNL, hNU, L, hS, hLim⟩ := hStage φ
    obtain ⟨_, _, hZero⟩ := h φ hv he
    exact (tendsto_nhds_unique hLim hZero) ▸ hS

set_option maxHeartbeats 2600000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. The exact fixed-width trace lies
between the two one-sided limits in the sense of the edge multiplicities.
The difference from below counts the admitted edge jets, and the difference
to above counts the remaining edge jets with the same sign. -/
theorem hasSum_asymmetricStripConvolution_occupiedRightEdgeSplit
    (l b : ℝ) (hlb : l < b) {s : ℝ} (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C) (lower upper : ℕ → ℝ)
    (hLeft : ∀ i, l < lower i) (hBelow : ∀ i, lower i < b) (hAbove : ∀ i, b < upper i)
    (hLower : Tendsto lower atTop (𝓝 b)) (hUpper : Tendsto upper atTop (𝓝 b)) :
    let hL (i : ℕ) : l ≤ lower i := (hLeft i).le
    let hU (i : ℕ) : l ≤ upper i := (hlb.trans (hAbove i)).le
    let Edge := {z : PontryaginDual C₁ × ℝ × ℝ // 0 < coordinateOrder(χ,z) ∧ z.2.1 = b}
    let n (z : Edge) := (coordinateOrder(χ,z.val)).untop₀.toNat
    let d (z : Edge) := spectralBoundaryMultiplicity s (n z)
    ∃ (hN : IsNuclearOperator (spectralConvolution (F := F) (1 / 2) hlb.le hs φ))
      (hNL : ∀ i, IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hL i) hs φ))
      (hNU : ∀ i, IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hU i) hs φ))
      (admitted remaining : ℂ),
      HasSum (fun z : Edge ↦ (d z : ℂ) * coordinateMellin(φ,χ,z.val)) admitted ∧
      HasSum (fun z : Edge ↦ ((n z : ℂ) - (d z : ℂ)) * coordinateMellin(φ,χ,z.val)) remaining ∧
      HasSum (fun z : Edge ↦ (n z : ℂ) * coordinateMellin(φ,χ,z.val)) (admitted + remaining) ∧
      Tendsto (fun i ↦ hilbertTrace (H := Q(1 / 2,hlb.le,hs)) ⟨_, hN⟩ -
        hilbertTrace (H := Q(1 / 2,hL i,hs)) ⟨_, hNL i⟩) atTop (𝓝 admitted) ∧
      Tendsto (fun i ↦ hilbertTrace (H := Q(1 / 2,hU i,hs)) ⟨_, hNU i⟩ -
        hilbertTrace (H := Q(1 / 2,hlb.le,hs)) ⟨_, hN⟩) atTop (𝓝 remaining) := by
  classical
  intro hL hU Edge nEdge dEdge
  let P := PontryaginDual C₁ × ℝ × ℝ
  let n (z : P) := (coordinateOrder(χ,z)).untop₀.toNat
  let d (z : P) := spectralBoundaryMultiplicity s (n z)
  let q (z : P) : ℂ := if 0 < coordinateOrder(χ,z) then coordinateMellin(φ,χ,z) else 0
  let stage (u v : ℝ) (z : P) : ℂ := (asymmetricRightShellWeight s u v z.2.1 (n z) : ℂ) * q z
  have hStage (a u v : ℝ) (hau : a < u) (huv : u < v) :
      ∃ (hNu : IsNuclearOperator (spectralConvolution (F := F) (1 / 2) hau.le hs φ))
        (hNv : IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hau.trans huv).le hs φ)),
        HasSum (stage u v) (hilbertTrace (H := Q(1 / 2,(hau.trans huv).le,hs)) ⟨_, hNv⟩ -
          hilbertTrace (H := Q(1 / 2,hau.le,hs)) ⟨_, hNu⟩) := by
    obtain ⟨hNv, hNu, hS⟩ := hasSum_asymmetricStripConvolution_rightEdgeTraceDifference
      (1 / 2) a u v hau huv hs χ hχ φ
    refine ⟨hNu, hNv, hS.congr_fun ?_⟩
    intro z
    by_cases hz : 0 < coordinateOrder(χ,z)
    · simp only [stage, q, ite_eq_left hz, asymmetricRightShellWeight, Nat.cast_ite, Nat.cast_zero]
      rw [Nat.cast_sub (show d z ≤ n z from min_le_left _ _)]
    · simp only [stage, q, ite_eq_right hz, mul_zero]
  obtain ⟨_, _, hWide⟩ := hStage (b - 2) (b - 1) (b + 1) (by linarith) (by linarith)
  choose hNL hNLower hTraceL using fun i ↦ hStage l (lower i) b (hLeft i) (hBelow i)
  choose hNUpper hNU hTraceU using fun i ↦ hStage l b (upper i) hlb (hAbove i)
  let A : Set P := {z | 0 < coordinateOrder(χ,z) ∧ z.2.1 = b}
  let t (r : Bool) (z : P) : ℂ :=
    (if r then ((n z : ℂ) - (d z : ℂ)) else (d z : ℂ)) * coordinateMellin(φ,χ,z)
  let edge (r : Bool) := A.indicator (t r)
  have hWideEq (z : P) (hz : z.2.1 ∈ Ioo (b - 1) (b + 1)) :
      stage (b - 1) (b + 1) z = (n z : ℂ) * q z := by
    simp only [stage, asymmetricRightShellWeight, ite_eq_right hz.1.ne', ite_eq_left hz]
  have hDom (u v : ℝ) (hu : b - 1 < u) (hv : v < b + 1) (huv : u < v) (z : P) :
      ‖stage u v z‖ ≤ ‖stage (b - 1) (b + 1) z‖ := by
    by_cases hz : z.2.1 ∈ Ioo (b - 1) (b + 1)
    · rw [hWideEq z hz]
      simp only [stage, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast asymmetricRightShellWeight_le s _ _ _ _)
        (norm_nonneg _)
    · have h₁ : z.2.1 ≠ u := by
        intro h
        apply hz
        rw [h]
        exact ⟨hu, huv.trans hv⟩
      have h₂ : z.2.1 ∉ Ioo u v := fun h ↦ hz ⟨hu.trans h.1, h.2.trans hv⟩
      have h₃ : z.2.1 ≠ v := by
        intro h
        apply hz
        rw [h]
        exact ⟨hu.trans huv, hv⟩
      simpa only [stage, asymmetricRightShellWeight, ite_eq_right h₁, ite_eq_right h₂,
        ite_eq_right h₃, Nat.cast_zero, zero_mul, norm_zero] using norm_nonneg (stage (b - 1) (b + 1) z)
  have hTerm (z : P) : ∀ᶠ i in atTop,
      stage (lower i) b z = edge false z ∧ stage b (upper i) z = edge true z := by
    by_cases ho : 0 < coordinateOrder(χ,z)
    · rcases lt_trichotomy z.2.1 b with h | h | h
      · have hA : z ∉ A := fun hz ↦ h.ne hz.2
        filter_upwards [hLower.eventually (Ioi_mem_nhds h)] with i hi
        have hlow : z.2.1 < lower i := hi
        have hhigh := h.trans (hAbove i)
        have hIL : z.2.1 ∉ Ioo (lower i) b := fun hI ↦ hlow.not_gt hI.1
        have hIU : z.2.1 ∉ Ioo b (upper i) := fun hI ↦ h.not_gt hI.1
        simp only [stage, edge, Set.indicator_of_notMem hA, asymmetricRightShellWeight,
          ite_eq_right hlow.ne, ite_eq_right hIL, ite_eq_right hIU, ite_eq_right h.ne,
          ite_eq_right hhigh.ne, Nat.cast_zero, zero_mul, and_self]
      · have hA : z ∈ A := ⟨ho, h⟩
        filter_upwards with i
        have hne : z.2.1 ≠ lower i := h.symm ▸ (hBelow i).ne'
        have hIL : z.2.1 ∉ Ioo (lower i) b := fun hI ↦ hI.2.ne h
        simp only [stage, edge, Set.indicator_of_mem hA, asymmetricRightShellWeight, t, q,
          ite_eq_left ho, ite_eq_right hne, ite_eq_right hIL, ite_eq_left h, Bool.false_eq_true,
          ite_false, ite_true, d, true_and]
        rw [Nat.cast_sub (show spectralBoundaryMultiplicity s (n z) ≤ n z from min_le_left _ _)]
      · have hA : z ∉ A := fun hz ↦ h.ne' hz.2
        filter_upwards [hUpper.eventually (Iio_mem_nhds h)] with i hi
        have hhigh : upper i < z.2.1 := hi
        have hlow := (hBelow i).trans h
        have hIL : z.2.1 ∉ Ioo (lower i) b := fun hI ↦ h.not_gt hI.2
        have hIU : z.2.1 ∉ Ioo b (upper i) := fun hI ↦ hhigh.not_gt hI.2
        simp only [stage, edge, Set.indicator_of_notMem hA, asymmetricRightShellWeight,
          ite_eq_right hlow.ne', ite_eq_right hIL, ite_eq_right hIU, ite_eq_right h.ne',
          ite_eq_right hhigh.ne', Nat.cast_zero, zero_mul, and_self]
    · have hA : z ∉ A := fun hz ↦ ho hz.1
      exact Eventually.of_forall fun i ↦ by
        simp only [stage, edge, Set.indicator_of_notMem hA, q, ite_eq_right ho, mul_zero, and_self]
  have hPointL (z : P) : Tendsto (fun i ↦ stage (lower i) b z) atTop (𝓝 (edge false z)) :=
    tendsto_const_nhds.congr' ((hTerm z).mono fun _ hz ↦ hz.1.symm)
  have hPointU (z : P) : Tendsto (fun i ↦ stage b (upper i) z) atTop (𝓝 (edge true z)) :=
    tendsto_const_nhds.congr' ((hTerm z).mono fun _ hz ↦ hz.2.symm)
  have hLimL := tendsto_tsum_of_dominated_convergence hWide.summable.norm hPointL (by
    filter_upwards [hLower.eventually (Ioi_mem_nhds (show b - 1 < b by linarith))] with i hi z
    exact hDom (lower i) b hi (by linarith) (hBelow i) z)
  have hLimU := tendsto_tsum_of_dominated_convergence hWide.summable.norm hPointU (by
    filter_upwards [hUpper.eventually (Iio_mem_nhds (show b < b + 1 by linarith))] with i hi z
    exact hDom b (upper i) (by linarith) hi (hAbove i) z)
  have hEdgeSummable (r : Bool) : Summable (edge r) := by
    apply Summable.of_norm
    refine hWide.summable.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    intro z
    by_cases hz : z ∈ A
    · have hIw : z.2.1 ∈ Ioo (b - 1) (b + 1) := ⟨by linarith [hz.2], by linarith [hz.2]⟩
      rw [hWideEq z hIw]
      have hd : d z ≤ n z := min_le_left _ _
      have hcast : ((n z : ℂ) - (d z : ℂ)) = ((n z - d z : ℕ) : ℂ) := (Nat.cast_sub hd).symm
      cases r
      · simp only [edge, Set.indicator_of_mem hz, t, q, ite_eq_left hz.1, Bool.false_eq_true,
          ite_false, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (norm_nonneg _)
      · simp only [edge, Set.indicator_of_mem hz, t, q, ite_eq_left hz.1, ite_true, hcast,
          norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (n z) (d z)) (norm_nonneg _)
    · simp only [edge, Set.indicator_of_notMem hz, norm_zero, norm_nonneg]
  have hSA := (hasSum_subtype_iff_indicator (s := A) (f := t false)).mpr (hEdgeSummable false).hasSum
  have hSR := (hasSum_subtype_iff_indicator (s := A) (f := t true)).mpr (hEdgeSummable true).hasSum
  have hFull : HasSum (fun z : Edge ↦ (nEdge z : ℂ) * coordinateMellin(φ,χ,z.val))
      ((∑' z : P, edge false z) + ∑' z : P, edge true z) := by
    refine (hSA.add hSR).congr_fun fun z ↦ ?_
    change (n z.val : ℂ) * coordinateMellin(φ,χ,z.val) = t false z.val + t true z.val
    simp only [t, Bool.false_eq_true, ite_false, ite_true]
    ring
  refine ⟨hNLower 0, hNL, hNU, _, _, hSA, hSR, hFull, ?_, ?_⟩
  · exact hLimL.congr fun i ↦ (hTraceL i).tsum_eq
  · exact hLimU.congr fun i ↦ (hTraceU i).tsum_eq

set_option maxHeartbeats 1700000 in
/-- Paper: Theorem 12.5.1.1, pp. 519–520. With the inner right endpoint
held exactly at the target, the limiting right-shell trace subtracts the
edge jets already admitted in the fixed inner quotient. -/
theorem hasSum_rightExteriorDivisor_sub_occupiedEdge_of_fixedAsymmetricStripTrace_tendsto
    {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C₁ → PontryaginDual C) (hχ : IsSpectralBasepointChoice χ)
    (hχτ : ∀ ω t, χ ω (τ t) = 1) (φ : BruhatCompactSupport C)
    (l : ℝ) (hl : l < α) (upper : ℕ → ℝ) (hsep : ∀ i, α ≤ upper i)
    (hut : ∀ i, upper i < 1 / 2) (hul : Tendsto upper atTop (𝓝 (1 / 2))) :
    let hU (i : ℕ) : l ≤ upper i := (hl.trans_le (hsep i)).le
    let Edge := {z : PontryaginDual C₁ × ℝ × ℝ // 0 < coordinateOrder(χ,z) ∧ z.2.1 = α}
    ∃ (hN : IsNuclearOperator (spectralConvolution (F := F) (1 / 2) hl.le hs φ))
      (hNU : ∀ i, IsNuclearOperator (spectralConvolution (F := F) (1 / 2) (hU i) hs φ))
      (L admitted : ℂ),
      HasSum (fun z : rightExteriorSites(τ,α) ↦ exteriorSiteTerm(φ,z.val)) L ∧
      HasSum (fun z : Edge ↦
        (spectralBoundaryMultiplicity s (coordinateOrder(χ,z.val)).untop₀.toNat : ℂ) *
          coordinateMellin(φ,χ,z.val)) admitted ∧
      Tendsto (fun i ↦ hilbertTrace (H := Q(1 / 2,hU i,hs)) ⟨_, hNU i⟩ -
        hilbertTrace (H := Q(1 / 2,hl.le,hs)) ⟨_, hN⟩) atTop (𝓝 (L - admitted)) := by
  intro hU Edge
  let r (i : ℕ) : ℝ := ((↑(i + 1) : ℝ))⁻¹
  have hr (i : ℕ) : 0 < r i := by dsimp only [r]; positivity
  have hrle (i : ℕ) : r i ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos i)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  let δ : ℝ := min (α / 2) ((α - l) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  let lower (i : ℕ) : ℝ := α - δ * r i
  have hBound (i : ℕ) : δ * r i ≤ δ := mul_le_of_le_one_right hδ.le (hrle i)
  have hLeft (i : ℕ) : l < lower i := by
    dsimp only [lower]
    linarith [hBound i, show δ ≤ (α - l) / 2 from min_le_right _ _]
  have hlp (i : ℕ) : 0 ≤ lower i := by
    dsimp only [lower]
    linarith [hBound i, show δ ≤ α / 2 from min_le_left _ _]
  have hlt (i : ℕ) : lower i < α := sub_lt_self _ (mul_pos hδ (hr i))
  have hll : Tendsto lower atTop (𝓝 α) := by
    simpa only [lower, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := α)).sub (hr0.const_mul δ)
  let near (i : ℕ) : ℝ := α + r i
  have hAbove (i : ℕ) : α < near i := lt_add_of_pos_right _ (hr i)
  have hNear : Tendsto near atTop (𝓝 α) := by
    simpa only [near, add_zero] using (tendsto_const_nhds (x := α)).add hr0
  obtain ⟨hNL₁, hNU, L, hRight, hLimRight⟩ :=
    hasSum_rightExteriorDivisor_of_asymmetricStripTrace_tendsto
      hα hs τ hτ χ hχ hχτ φ l lower upper hLeft hlp hlt hsep hut hll hul
  obtain ⟨hN, hNL₂, _, admitted, _, hAdmitted, _, _, hLimAdmitted, _⟩ :=
    hasSum_asymmetricStripConvolution_occupiedRightEdgeSplit
      l α hl hs χ hχ φ lower near hLeft hlt hAbove hll hNear
  refine ⟨hN, hNU, L, admitted, hRight, hAdmitted, ?_⟩
  exact (hLimRight.sub hLimAdmitted).congr fun i ↦ by ring

end InversionOddExterior

end RiemannMasullo.Isolated

/-! ## The concrete corrected prime-power band -/

section ConcreteForwardBandFit

open Classical Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo.Isolated

noncomputable section

section ConcreteForwardPrimeBand

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "U𝔽" => PontryaginDual C𝔽
local notation "V𝔽" => HeightOneSpectrum (𝓞 F)

/-- Log norm of the prime power, indexed by the prime and the positive exponent minus one. -/
def forwardPrimePowerLog (j : V𝔽 × ℕ) : ℝ :=
  ((j.2 + 1 : ℕ) : ℝ) * Real.log (j.1.asIdeal.absNorm : ℝ)

/-- The coefficient of the positive sample of the centered prime-power term. -/
def forwardPrimePowerWeight (χ : U𝔽) (j : V𝔽 × ℕ) : ℂ :=
  if (ideleClassNormTwist χ 0).IsUnramifiedAt j.1 then
    (Real.log j.1.asIdeal.absNorm * Real.exp (-forwardPrimePowerLog j / 2) : ℝ) *
      (ideleClassNormTwist χ 0).localValue j.1 ^ (j.2 + 1)
  else 0

/-- Sharp sample on the left-open, right-closed interval used in the forward comparison. -/
def forwardSharpSample (a c : ℝ) : ℝ → ℂ :=
  (Ioc a c).indicator (fun _ ↦ 1)

private theorem measurable_forwardSharpSample (a c : ℝ) :
    Measurable (forwardSharpSample a c) :=
  measurable_const.indicator measurableSet_Ioc

private theorem finite_forwardPrimePowerLog_le (U : ℝ) :
    {j : V𝔽 × ℕ | forwardPrimePowerLog j ≤ U}.Finite := by
  let N := ⌊Real.exp U⌋₊
  refine ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) N).prod
    (finite_Iio N)).subset ?_
  intro j hj
  have hp := HeightOneSpectrum.one_lt_absNorm j.1
  have hp0 : 0 < (j.1.asIdeal.absNorm : ℝ) := by exact_mod_cast (zero_lt_one.trans hp)
  have he : Real.exp (forwardPrimePowerLog j) =
      ((j.1.asIdeal.absNorm ^ (j.2 + 1) : ℕ) : ℝ) := by
    rw [forwardPrimePowerLog, Real.exp_nat_mul, Real.exp_log hp0, Nat.cast_pow]
  have hN : j.1.asIdeal.absNorm ^ (j.2 + 1) ≤ N := by
    apply Nat.le_floor
    rw [← he]
    exact Real.exp_le_exp.mpr hj
  refine ⟨?_, ?_⟩
  · exact (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hN
  · exact ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self).trans_le
      ((Nat.pow_le_pow_left hp _).trans hN)

/-- The sharp positive prime-power band in the centered explicit formula. -/
def forwardSharpPrimeBand (χ : U𝔽) (a c t : ℝ) : ℂ :=
  ∑' j : V𝔽 × ℕ,
    forwardPrimePowerWeight χ j * forwardSharpSample a c (forwardPrimePowerLog j - t)

private theorem forwardSharpPrimeBand_eq_sum (χ : U𝔽) (a c t U : ℝ) (ht : t + c ≤ U) :
    forwardSharpPrimeBand χ a c t =
      ∑ j ∈ (finite_forwardPrimePowerLog_le (F := F) U).toFinset,
        forwardPrimePowerWeight χ j * forwardSharpSample a c (forwardPrimePowerLog j - t) := by
  classical
  unfold forwardSharpPrimeBand
  refine tsum_eq_sum fun j hj ↦ ?_
  have hU : ¬ forwardPrimePowerLog j ≤ U := fun h ↦
    hj ((finite_forwardPrimePowerLog_le (F := F) U).mem_toFinset.mpr h)
  have hband : forwardPrimePowerLog j - t ∉ Ioc a c := fun h ↦
    hU ((sub_le_iff_le_add.mp h.2).trans (by simpa only [add_comm] using ht))
  simp [forwardSharpSample, hband]

/-- Every fixed band is measurable as an eventually exact limit of finite truncations. -/
theorem measurable_forwardSharpPrimeBand (χ : U𝔽) (a c : ℝ) :
    Measurable (forwardSharpPrimeBand χ a c) := by
  classical
  let g (n : ℕ) (t : ℝ) : ℂ :=
    ∑ j ∈ (finite_forwardPrimePowerLog_le (F := F) n).toFinset,
      forwardPrimePowerWeight χ j * forwardSharpSample a c (forwardPrimePowerLog j - t)
  have hg (n : ℕ) : Measurable (g n) := by
    dsimp only [g]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
      ((measurable_forwardSharpSample a c).comp (by fun_prop))
  refine measurable_of_tendsto_metrizable' atTop hg ?_
  rw [tendsto_pi_nhds]
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ⌈t + c⌉₊] with n hn
  exact forwardSharpPrimeBand_eq_sum χ a c t n
    ((Nat.le_ceil _).trans (by exact_mod_cast hn))

/-- The window obtained by averaging the indicator against a measure of shifts. -/
def forwardSmoothedSample (ν : Measure ℝ) (a c x : ℝ) : ℂ :=
  ∫ d, forwardSharpSample a c (x - d) ∂ν

private theorem integrable_forwardSharpSample_sub (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a c x : ℝ) : Integrable (fun d ↦ forwardSharpSample a c (x - d)) ν := by
  have hmeas : Measurable (fun d : ℝ ↦ x - d) := by fun_prop
  have h := (integrable_const (μ := ν) (1 : ℂ)).indicator
    (measurableSet_Ioc.preimage hmeas : MeasurableSet ((fun d : ℝ ↦ x - d) ⁻¹' Ioc a c))
  convert h using 1
  funext d
  unfold forwardSharpSample
  by_cases hd : x - d ∈ Ioc a c
  · rw [indicator_of_mem hd, indicator_of_mem (show d ∈ (fun d : ℝ ↦ x - d) ⁻¹' Ioc a c from hd)]
  · rw [indicator_of_notMem hd,
      indicator_of_notMem (show d ∉ (fun d : ℝ ↦ x - d) ⁻¹' Ioc a c from hd)]

/-- A bounded set of shifts gives an exact centered prime-power fit. Every term that can
contribute lies in one finite norm truncation, so only finite linearity is needed. -/
theorem forwardSharpPrimeBand_integral_eq (χ : U𝔽) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a c t U : ℝ) (hν : ∀ᵐ d ∂ν, d ≤ U) :
    Integrable (fun d ↦ forwardSharpPrimeBand χ a c (t + d)) ν ∧
      (∫ d, forwardSharpPrimeBand χ a c (t + d) ∂ν) =
        ∑' j : V𝔽 × ℕ,
          forwardPrimePowerWeight χ j * forwardSmoothedSample ν a c (forwardPrimePowerLog j - t) := by
  classical
  let T := t + U + c
  let S := (finite_forwardPrimePowerLog_le (F := F) T).toFinset
  let f (j : V𝔽 × ℕ) (d : ℝ) : ℂ :=
    forwardPrimePowerWeight χ j * forwardSharpSample a c (forwardPrimePowerLog j - t - d)
  have hf (j : V𝔽 × ℕ) : Integrable (f j) ν :=
    (integrable_forwardSharpSample_sub ν a c (forwardPrimePowerLog j - t)).const_mul _
  have hsum : (fun d ↦ forwardSharpPrimeBand χ a c (t + d)) =ᵐ[ν]
      (fun d ↦ ∑ j ∈ S, f j d) := by
    filter_upwards [hν] with d hd
    rw [forwardSharpPrimeBand_eq_sum χ a c (t + d) T (by dsimp [T]; linarith)]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    rw [sub_sub]
  refine ⟨(integrable_finsetSum S (fun j _ ↦ hf j)).congr hsum.symm, ?_⟩
  rw [integral_congr_ae hsum, integral_finsetSum S (fun j _ ↦ hf j)]
  have hout (j : V𝔽 × ℕ) (hj : j ∉ S) :
      forwardPrimePowerWeight χ j * forwardSmoothedSample ν a c (forwardPrimePowerLog j - t) = 0 := by
    have hT : ¬ forwardPrimePowerLog j ≤ T := fun h ↦
      hj ((finite_forwardPrimePowerLog_le (F := F) T).mem_toFinset.mpr h)
    have hb : (fun d ↦ forwardSharpSample a c (forwardPrimePowerLog j - t - d)) =ᵐ[ν]
        (fun _ ↦ 0) := by
      filter_upwards [hν] with d hd
      have hband : forwardPrimePowerLog j - t - d ∉ Ioc a c := fun h ↦
        hT (by have := h.2; dsimp [T]; linarith)
      simp [forwardSharpSample, hband]
    simp only [forwardSmoothedSample, integral_congr_ae hb, integral_zero, mul_zero]
  rw [tsum_eq_sum (s := S) hout]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- A smoothed sample supported to the right of zero kills the negative argument in the
prime-power summand of the centered explicit formula. -/
theorem forwardPositivePrimeTerm_eq (χ : U𝔽) (f : ℝ → ℂ)
    (hf : ∀ x ≤ 0, f x = 0) (j : V𝔽 × ℕ) :
    (if (ideleClassNormTwist χ 0).IsUnramifiedAt j.1 then
      (Real.log j.1.asIdeal.absNorm * Real.exp (-forwardPrimePowerLog j / 2) : ℝ) *
        ((ideleClassNormTwist χ 0).localValue j.1 ^ (j.2 + 1) * f (forwardPrimePowerLog j) +
          (ideleClassNormTwist χ⁻¹ 0).localValue j.1 ^ (j.2 + 1) * f (-forwardPrimePowerLog j))
      else 0) = forwardPrimePowerWeight χ j * f (forwardPrimePowerLog j) := by
  have hp : (1 : ℝ) < j.1.asIdeal.absNorm := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm j.1
  have hx : 0 ≤ forwardPrimePowerLog j := by
    unfold forwardPrimePowerLog
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp.le)
  unfold forwardPrimePowerWeight
  rw [hf _ (neg_nonpos.mpr hx)]
  split_ifs <;> simp [mul_assoc]


/-- The continuum subtracts the positive real pole only for the trivial Hecke character. -/
def forwardPrincipalBandMass (a c : ℝ) : ℝ :=
  ∫ x in Ioc a c, Real.exp (x / 2)

private theorem ofReal_exp_half_eq (x : ℝ) :
    (Real.exp (x / 2) : ℂ) = Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The subtracted band mass is the Mellin value of the sharp sample at one half. -/
theorem forwardPrincipalBandMass_toComplex_integral (a c : ℝ) :
    (forwardPrincipalBandMass a c : ℂ) =
      ∫ x : ℝ, Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) * forwardSharpSample a c x := by
  rw [forwardPrincipalBandMass, ← integral_complex_ofReal, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc a c
  · simpa only [forwardSharpSample, indicator_of_mem hx, mul_one] using ofReal_exp_half_eq x
  · simp [forwardSharpSample, hx]

/-- At one half the complex Laplace moment of the shift measure is its real exponential moment. -/
theorem forwardHalfShiftMoment_toComplex_integral (ν : Measure ℝ) :
    Complex.ofReal (∫ d, Real.exp (d / 2) ∂ν) =
      ∫ d : ℝ, Complex.exp ((1 / 2 : ℂ) * (d : ℂ)) ∂ν := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ ofReal_exp_half_eq)

/-- The real centered prime-power band after subtracting the principal continuum. -/
def forwardCorrectedPrimeBand (χ : U𝔽) (a c t : ℝ) : ℝ :=
  (forwardSharpPrimeBand χ a c t).re -
    if χ = 1 then Real.exp (t / 2) * forwardPrincipalBandMass a c else 0

/-- The corrected observation is measurable, including the principal continuum. -/
theorem measurable_forwardCorrectedPrimeBand (χ : U𝔽) (a c : ℝ) :
    Measurable (forwardCorrectedPrimeBand χ a c) := by
  have hp := Complex.continuous_re.measurable.comp (measurable_forwardSharpPrimeBand χ a c)
  have hc : Measurable (fun t : ℝ ↦
      if χ = 1 then Real.exp (t / 2) * forwardPrincipalBandMass a c else 0) := by
    by_cases hχ : χ = 1
    · simp [hχ]
      exact (Real.continuous_exp.measurable.comp (by fun_prop)).mul measurable_const
    · simp [hχ]
  exact hp.sub hc

/-- Smoothing the corrected band transports the principal term by the exponential moment
of the positive measure of shifts, with no contribution from nonprincipal characters. -/
theorem forwardCorrectedPrimeBand_integral_eq (χ : U𝔽) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a c t U : ℝ) (hν : ∀ᵐ d ∂ν, d ≤ U) :
    Integrable (fun d ↦ forwardCorrectedPrimeBand χ a c (t + d)) ν ∧
      (∫ d, forwardCorrectedPrimeBand χ a c (t + d) ∂ν) =
        (∑' j : V𝔽 × ℕ,
          forwardPrimePowerWeight χ j * forwardSmoothedSample ν a c (forwardPrimePowerLog j - t)).re -
          if χ = 1 then Real.exp (t / 2) * (∫ d, Real.exp (d / 2) ∂ν) *
            forwardPrincipalBandMass a c else 0 := by
  obtain ⟨hp, hfit⟩ := forwardSharpPrimeBand_integral_eq χ ν a c t U hν
  have hpi : Integrable (fun d ↦ (forwardSharpPrimeBand χ a c (t + d)).re) ν := hp.re
  have hpeq : (∫ d, (forwardSharpPrimeBand χ a c (t + d)).re ∂ν) =
        (∑' j : V𝔽 × ℕ,
          forwardPrimePowerWeight χ j * forwardSmoothedSample ν a c (forwardPrimePowerLog j - t)).re := by
    rw [show (∫ d, (forwardSharpPrimeBand χ a c (t + d)).re ∂ν) =
      (∫ d, forwardSharpPrimeBand χ a c (t + d) ∂ν).re from integral_re hp, hfit]
  by_cases hχ : χ = 1
  · have hexp : Integrable (fun d : ℝ ↦ Real.exp ((t + d) / 2)) ν := by
      refine (integrable_const (Real.exp ((t + U) / 2))).mono' (by fun_prop) ?_
      filter_upwards [hν] with d hd
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsplit (d : ℝ) : Real.exp ((t + d) / 2) =
        Real.exp (t / 2) * Real.exp (d / 2) := by
      rw [← Real.exp_add, add_div]
    simp only [forwardCorrectedPrimeBand, ite_eq_left hχ]
    refine ⟨hpi.sub (hexp.mul_const _), ?_⟩
    rw [integral_sub hpi (hexp.mul_const _), hpeq, integral_mul_const]
    simp_rw [hsplit]
    rw [integral_const_mul]
  · simp only [forwardCorrectedPrimeBand, ite_eq_right hχ, sub_zero]
    exact ⟨hpi, hpeq⟩

end ConcreteForwardPrimeBand

end

end RiemannMasullo.Isolated


open Classical MeasureTheory Set Function NumberField
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo.Isolated

/-- On a translated positive-support test, the centered archimedean kernel is uniformly
integrable and bounded by a constant depending only on the support margin and test bound. -/
theorem heckeArchimedeanDigammaKernel_shift_bound
    {k δ M : ℝ} (hk : 0 < k) (hk₁ : k ≤ 1) (hδ : 0 < δ)
    {zPlus zMinus : ℂ} (hz : k / 2 ≤ zPlus.re)
    (f : ℝ → ℂ) (hf : Continuous f) (hzero : ∀ x ≤ δ, f x = 0)
    (hbound : ∀ x, ‖f x‖ ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (heckeArchimedeanDigammaKernel k zPlus zMinus (fun x ↦ f (x - u)))
      (Ioi (0 : ℝ)) ∧
    ‖∫ t in Ioi (0 : ℝ),
      heckeArchimedeanDigammaKernel k zPlus zMinus (fun x ↦ f (x - u)) t‖ ≤
      2 * M / (1 - Real.exp (-δ)) := by
  let d := 1 - Real.exp (-δ)
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0)
  let K := heckeArchimedeanDigammaKernel k zPlus zMinus (fun x ↦ f (x - u))
  have hK : Measurable K := by
    unfold K heckeArchimedeanDigammaKernel
    fun_prop
  have hmajor (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ‖K t‖ ≤ (k * M / d) * Real.exp (-(k / 2) * t) := by
    have ht₀ : 0 < t := ht
    have hz₀ : f (-u) = 0 := hzero _ (by linarith)
    have hneg : f (-(k * t) - u) = 0 := by
      exact hzero _ (by linarith [mul_nonneg hk.le ht₀.le])
    by_cases hsmall : t ≤ δ
    · have hpos : f (k * t - u) = 0 := by
        exact hzero _ (by linarith [mul_le_mul_of_nonneg_right hk₁ ht₀.le])
      simp only [K, heckeArchimedeanDigammaKernel, hz₀, hneg, hpos, zero_sub, mul_zero,
        zero_mul, zero_div, add_zero, sub_zero, norm_zero]
      positivity
    · have hden : 0 < 1 - Real.exp (-t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht₀))
      have hdenle : d ≤ 1 - Real.exp (-t) :=
        sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge hsmall))) 1
      have hexp : ‖Complex.exp (-zPlus * (t : ℂ))‖ ≤ Real.exp (-(k / 2) * t) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        simpa [Complex.mul_re] using mul_le_mul_of_nonneg_right (neg_le_neg hz) ht₀.le
      have hkreal : ‖(k : ℂ)‖ = k := by simpa using Real.norm_of_nonneg hk.le
      have hdenreal : ‖(1 : ℂ) - (Real.exp (-t) : ℂ)‖ = 1 - Real.exp (-t) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg hden.le]
      simp only [K, heckeArchimedeanDigammaKernel, zero_sub, hz₀, hneg, mul_zero, zero_mul,
        zero_div, add_zero, zero_sub, norm_mul, norm_neg, norm_div, hkreal, hdenreal]
      calc
        k * (‖f (k * t - u)‖ * ‖Complex.exp (-zPlus * (t : ℂ))‖ / (1 - Real.exp (-t))) ≤
            k * (M * Real.exp (-(k / 2) * t) / d) := by
          refine mul_le_mul_of_nonneg_left ?_ hk.le
          exact div_le_div_of_nonneg_right
            (mul_le_mul (hbound _) hexp (norm_nonneg _) hM) hden.le |>.trans
              (div_le_div_of_nonneg_left (mul_nonneg hM (Real.exp_nonneg _)) hd hdenle)
        _ = _ := by ring
  have hrate : -(k / 2) < 0 := by linarith
  have hg : IntegrableOn (fun t ↦ (k * M / d) * Real.exp (-(k / 2) * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi hrate 0).const_mul _
  have hmajorAe := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hmajor
  refine ⟨hg.mono' hK.aestronglyMeasurable hmajorAe, ?_⟩
  have hb := norm_integral_le_of_norm_le hg hmajorAe
  rw [integral_const_mul, integral_exp_mul_Ioi hrate] at hb
  refine hb.trans_eq ?_
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  change k * M / d * (1 / (k / 2)) = 2 * M / d
  field_simp [hk.ne', hd.ne']

section

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "U" => PontryaginDual C

local notation "annularArchTerm(" χ ", " w ", " f ")" =>
  (if hw : (w : InfinitePlace F).IsReal then
    let p := (realHeckeCharacter_parameters χ w hw).exists.choose
    (∫ t in Ioi (0 : ℝ), heckeArchimedeanDigammaKernel (1 / 2)
      ((1 / 2 + p.1 + p.2.val) / 2) ((1 / 2 - p.1 + p.2.val) / 2) f t) -
        (Real.log Real.pi : ℂ) * f 0
  else
    let p := (complexHeckeCharacter_parameters χ w
      (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
    (∫ t in Ioi (0 : ℝ), heckeArchimedeanDigammaKernel 1
      (1 / 2 + p.1 + (p.2.natAbs : ℂ) / 2)
      (1 / 2 - p.1 + (p.2.natAbs : ℂ) / 2) f t) -
        2 * (Real.log (2 * Real.pi) : ℂ) * f 0)

/-- The archimedean sum in the centered Hecke explicit formula stays bounded
as a bounded profile supported away from zero is translated to the right. -/
theorem heckeExplicitFormula_archSum_shift_bound (χ : U)
    {δ M : ℝ} (hδ : 0 < δ)
    (f : ℝ → ℂ) (hf : Continuous f) (hzero : ∀ x ≤ δ, f x = 0)
    (hbound : ∀ x, ‖f x‖ ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    ‖∑ w : InfinitePlace F, annularArchTerm(χ, w, (fun x ↦ f (x - u)))‖ ≤
      (Fintype.card (InfinitePlace F) : ℝ) * (2 * M / (1 - Real.exp (-δ))) := by
  classical
  have hzero' : f (0 - u) = 0 := hzero _ (by linarith)
  have h (w : InfinitePlace F) :
      ‖annularArchTerm(χ, w, (fun x ↦ f (x - u)))‖ ≤ 2 * M / (1 - Real.exp (-δ)) := by
    by_cases hw : w.IsReal
    · simp only [dite_eq_left hw, hzero', mul_zero, sub_zero]
      let p := (realHeckeCharacter_parameters χ w hw).exists.choose
      have hp : p.1.re = 0 := (realHeckeCharacter_parameters χ w hw).exists.choose_spec.1
      have hz : (1 / 2 : ℝ) / 2 ≤ ((1 / 2 + p.1 + p.2.val) / 2 : ℂ).re := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
        simp only [Complex.add_re, hp, add_zero, Complex.natCast_re]
        have he : ((1 : ℂ) / ((2 : ℝ) : ℂ)).re = 1 / 2 := by
          rw [Complex.div_ofReal_re, Complex.one_re]
        rw [he]
        linarith [Nat.cast_nonneg (α := ℝ) p.2.val]
      exact (heckeArchimedeanDigammaKernel_shift_bound (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        hδ (zMinus := ((1 / 2 - p.1 + p.2.val) / 2)) hz f hf hzero hbound hu).2
    · simp only [dite_eq_right hw, hzero', mul_zero, sub_zero]
      let wc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let p := (complexHeckeCharacter_parameters χ w wc).exists.choose
      have hp : p.1.re = 0 := (complexHeckeCharacter_parameters χ w wc).exists.choose_spec.1
      have hz : (1 : ℝ) / 2 ≤ (1 / 2 + p.1 + (p.2.natAbs : ℂ) / 2 : ℂ).re := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.add_re, Complex.div_ofReal_re]
        simp only [Complex.add_re, hp, add_zero, Complex.natCast_re]
        have he : ((1 : ℂ) / ((2 : ℝ) : ℂ)).re = 1 / 2 := by
          rw [Complex.div_ofReal_re, Complex.one_re]
        rw [he]
        linarith [Nat.cast_nonneg (α := ℝ) p.2.natAbs]
      exact (heckeArchimedeanDigammaKernel_shift_bound zero_lt_one le_rfl hδ
        (zMinus := (1 / 2 - p.1 + (p.2.natAbs : ℂ) / 2)) hz f hf hzero hbound hu).2
  calc
    _ ≤ ∑ w : InfinitePlace F, ‖annularArchTerm(χ, w, (fun x ↦ f (x - u)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _w : InfinitePlace F, (2 * M / (1 - Real.exp (-δ))) :=
      Finset.sum_le_sum (fun w _ ↦ h w)
    _ = _ := by simp

/-- At the normalized characters, removing the negative part of the signed divisor
subtracts the two simple principal poles. -/
theorem normalizedHeckeDivisor_eq_pos_sub_principal
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : U) (hχ : ∀ x : ℝ≥0ˣ, χ (τ x) = 1) (ρ : ℂ) :
    MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ ρ =
      max (MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ ρ) 0 -
        if χ = 1 ∧ (ρ = 0 ∨ ρ = 1) then 1 else 0 := by
  classical
  by_cases hp : χ = 1 ∧ (ρ = 0 ∨ ρ = 1)
  · rw [ite_eq_left hp]
    rcases hp with ⟨rfl, rfl | rfl⟩
    · rw [(idelicExplicitFormula_trivial_poles (F := F)).1]
      norm_num
    · rw [(idelicExplicitFormula_trivial_poles (F := F)).2]
      norm_num
  · have hd : 0 ≤ MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ ρ :=
      le_of_not_gt fun hneg ↦ hp (idelicExplicitFormula_chart_poles τ hτ χ hχ ρ hneg)
    simp only [ite_eq_right hp, sub_zero, max_eq_left hd]

end

/-- The log-Mellin transform is the two-sided Laplace transform. -/
theorem logMellin_eq_integral_cexp (f : ℝ → ℂ) (s : ℂ) :
    mellin (fun x ↦ f (Real.log x)) s = ∫ x : ℝ, Complex.exp (s * x) * f x := by
  rw [mellin, ← integral_comp_exp]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Real.log_exp, Complex.real_smul, smul_eq_mul]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  ring

/-- Translating the logarithmic test multiplies the centered Mellin transform by its
exponential translation factor. This is the exact multiplier at both principal poles. -/
theorem logMellin_shift_mul_exp (f : ℝ → ℂ) (s : ℂ) (u : ℝ) :
    mellin (fun x ↦ f (Real.log x - u)) s =
      Complex.exp (s * (u : ℂ)) * mellin (fun x ↦ f (Real.log x)) s := by
  rw [show (fun x : ℝ ↦ f (Real.log x - u)) = (fun x ↦ (fun y ↦ f (y - u)) (Real.log x)) from rfl,
    logMellin_eq_integral_cexp (fun y ↦ f (y - u)), logMellin_eq_integral_cexp f, ← integral_const_mul]
  rw [← integral_add_right_eq_self (μ := volume) (fun x : ℝ ↦ Complex.exp (s * (x : ℂ)) * f (x - u)) u]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

end RiemannMasullo.Isolated

open Classical MeasureTheory Set Function NumberField
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo.Isolated

section

variable {F : Type*} [Field F] [NumberField F]
local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "U" => PontryaginDual C

/-- The nonpositive centered zeros omitted from the right annulus are absolutely summable.
Their total contribution is uniformly bounded for shifts to the right. -/
theorem heckeExplicitFormula_nonpositiveCentered_sum_bound
    (χ : U) (H : ℂ → ℂ) {K : ℝ}
    (hH : ∀ w : ℂ, w.re ∈ Icc (-1 / 2 : ℝ) 0 →
      ‖H w‖ ≤ K / (1 + |w.im|) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    let D := MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ
    let a (z : ℂ) := if z.re ≤ (1 / 2 : ℝ) then
      Complex.ofReal (max (D z : ℝ) 0) * H (z - 1 / 2) * Complex.exp ((z - 1 / 2) * (t : ℂ))
      else 0
    Summable (fun z ↦ ‖a z‖) ∧
      ‖∑' z : ℂ, a z‖ ≤ K * ∑' z : ℂ, max (D z : ℝ) 0 / (1 + |z.im|) ^ 2 := by
  intro D a
  let m (z : ℂ) := max (D z : ℝ) 0
  let S := {z : ℂ | 0 < D z}
  let b (z : ℂ) := m z / (1 + |z.im|) ^ 2
  have hsub := explicitFormulaCompletedHeckeL_summable_divisor_div_sq χ
  have hSb : Summable (fun z : S ↦ b z.val) := by
    refine hsub.congr fun z ↦ ?_
    have hz : (0 : ℝ) < (D z.val : ℝ) := by exact_mod_cast z.property
    simp [b, m, max_eq_left hz.le, D]
  have hb : Summable b := by
    refine ((summable_subtype_iff_indicator (s := S) (f := b)).mp hSb).congr fun z ↦ ?_
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz b
    · have hnot : ¬ 0 < D z := hz
      have hnon : (D z : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hnot
      simp [indicator_of_notMem hz, b, m, max_eq_right hnon]
  have hK : 0 ≤ K := by
    simpa using (norm_nonneg (H 0)).trans (hH 0 (by norm_num))
  have hm (z : ℂ) : 0 ≤ m z := le_max_right _ _
  have hb' (z : ℂ) : 0 ≤ b z := by dsimp [b]; positivity
  have hbound (z : ℂ) : ‖a z‖ ≤ K * b z := by
    by_cases hz : z.re ≤ (1 / 2 : ℝ)
    · by_cases hp : 0 < D z
      · have hzstrip := explicitFormulaCompletedHeckeL_zero_re_mem χ hp
        have hreal : (z - 1 / 2 : ℂ).re = z.re - 1 / 2 := by
          simp [Complex.sub_re]
        have himag : (z - 1 / 2 : ℂ).im = z.im := by simp [Complex.sub_im]
        have hregion : (z - 1 / 2 : ℂ).re ∈ Icc (-1 / 2 : ℝ) 0 := by
          rw [hreal, mem_Icc]
          constructor <;> linarith [hzstrip.1]
        have hexp : ‖Complex.exp ((z - 1 / 2) * (t : ℂ))‖ ≤ 1 := by
          rw [Complex.norm_exp]
          apply Real.exp_le_one_iff.mpr
          simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg hregion.2 ht
        have hH' := hH (z - 1 / 2) hregion
        rw [himag] at hH'
        simp only [a, ite_eq_left hz, norm_mul, Complex.norm_real]
        change ‖m z‖ * ‖H (z - 1 / 2)‖ * ‖Complex.exp ((z - 1 / 2) * (t : ℂ))‖ ≤ K * b z
        rw [Real.norm_of_nonneg (hm z)]
        calc
          _ ≤ m z * ‖H (z - 1 / 2)‖ * 1 :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg (hm z) (norm_nonneg _))
          _ ≤ m z * (K / (1 + |z.im|) ^ 2) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hH' (hm z)
          _ = _ := by dsimp [b]; ring
      · have hn : (D z : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
        simp only [a, ite_eq_left hz, max_eq_right hn, Complex.ofReal_zero, zero_mul, norm_zero]
        exact mul_nonneg hK (hb' z)
    · simp only [a, ite_eq_right hz, norm_zero]
      exact mul_nonneg hK (hb' z)
  have ha : Summable (fun z ↦ ‖a z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (hb.mul_left K)
  refine ⟨ha, (norm_tsum_le_tsum_norm ha).trans ?_⟩
  rw [← tsum_mul_left]
  exact ha.tsum_le_tsum hbound (hb.mul_left K)

end

end RiemannMasullo.Isolated

open Classical MeasureTheory Set Function NumberField
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo.Isolated

section

variable {F : Type*} [Field F] [NumberField F]
local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "U" => PontryaginDual C

/-- Split the signed divisor of the centered explicit formula into its right annulus,
the omitted nonpositive centered zeros, and the two principal poles. -/
theorem heckeExplicitFormula_shiftedDivisor_tsum_split
    (χ : U) (H : ℂ → ℂ) (t : ℝ)
    (hdiv : ∀ z : ℂ,
      (MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ z : ℝ) =
        max (MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ z : ℝ) 0 -
          if χ = 1 ∧ (z = 0 ∨ z = 1) then 1 else 0) :
    let D := MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ
    let V (z : ℂ) := H (z - 1 / 2) * Complex.exp ((z - 1 / 2) * (t : ℂ))
    let l (z : ℂ) := if z.re ≤ (1 / 2 : ℝ) then Complex.ofReal (max (D z : ℝ) 0) * V z else 0
    Summable (fun z : ℂ ↦ (D z : ℂ) * V z) →
    Summable l →
    (∑' z : ℂ, (D z : ℂ) * V z) =
      -(UpperGaussianAbel.rightAnnularHeckeSeries χ 0 1 H t) + (∑' z : ℂ, l z) -
        (if χ = 1 then V 0 + V 1 else 0) := by
  intro D V l hs hl
  let r (z : ℂ) := if (1 / 2 : ℝ) < z.re then Complex.ofReal (max (D z : ℝ) 0) * V z else 0
  let p₀ (z : ℂ) := if z = 0 then V 0 else 0
  let p₁ (z : ℂ) := if z = 1 then V 1 else 0
  let p (z : ℂ) := if χ = 1 then p₀ z + p₁ z else 0
  have hp₀ : Summable p₀ := (hasSum_ite_eq 0 (V 0)).summable
  have hp₁ : Summable p₁ := (hasSum_ite_eq 1 (V 1)).summable
  have hp : Summable p := by
    by_cases hχ : χ = 1
    · simpa only [p, ite_eq_left hχ, Pi.add_apply] using hp₀.add hp₁
    · simp [p, hχ]
  have hpsum : (∑' z : ℂ, p z) = if χ = 1 then V 0 + V 1 else 0 := by
    by_cases hχ : χ = 1
    · rw [show p = (fun z ↦ p₀ z + p₁ z) by funext z; simp [p, hχ], hp₀.tsum_add hp₁]
      simp only [p₀, p₁, tsum_ite_eq, ite_eq_left hχ]
    · simp [p, hχ]
  have hpsing (z : ℂ) : p z = if χ = 1 ∧ (z = 0 ∨ z = 1) then V z else 0 := by
    by_cases hχ : χ = 1
    · by_cases h₀ : z = 0
      · simp [p, p₀, p₁, hχ, h₀]
      · by_cases h₁ : z = 1 <;> simp [p, p₀, p₁, hχ, h₀, h₁]
    · simp [p, hχ]
  have hsplit (z : ℂ) : (D z : ℂ) * V z = r z + l z - p z := by
    have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) (hdiv z)
    change ((D z : ℝ) : ℂ) = ((max (D z : ℝ) 0 -
      if χ = 1 ∧ (z = 0 ∨ z = 1) then 1 else 0 : ℝ) : ℂ) at hc
    have hcast : ((D z : ℝ) : ℂ) = (D z : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_sub] at hc
    rw [hc, sub_mul, hpsing]
    by_cases hz : (1 / 2 : ℝ) < z.re
    · simp only [r, l, ite_eq_left hz, ite_eq_right (not_le_of_gt hz), add_zero]
      split_ifs with h <;> simp
    · simp only [r, l, ite_eq_right hz, ite_eq_left (le_of_not_gt hz), zero_add]
      split_ifs with h <;> simp
  have hr : Summable r := by
    refine ((hs.add hp).sub hl).congr fun z ↦ ?_
    change (D z : ℂ) * V z + p z - l z = r z
    rw [hsplit]
    ring
  have hright : (∑' z : ℂ, r z) = -(UpperGaussianAbel.rightAnnularHeckeSeries χ 0 1 H t) := by
    rw [UpperGaussianAbel.rightAnnularHeckeSeries, ← tsum_neg]
    calc
      _ = ∑' z : ℂ, r (z + 1 / 2) :=
        (Equiv.tsum_eq (Equiv.addRight (1 / 2 : ℂ)) r).symm
      _ = _ := by
        apply tsum_congr
        intro z
        have hreal : (z + (1 / 2 : ℂ)).re = z.re + 1 / 2 := by
          norm_num [Complex.add_re, Complex.div_re]
        have hineq : ((1 / 2 : ℝ) < (z + (1 / 2 : ℂ)).re) ↔ 0 < z.re := by
          rw [hreal]
          constructor <;> intro h <;> linarith
        have harg (z : ℂ) : (z + 1 / 2 - 1 / 2 : ℂ) = z := add_sub_cancel_right _ _
        change r (z + 1 / 2) = -(-((if 0 < z.re ∧ z.re < 1 then
          max (D (z + 1 / 2) : ℝ) 0 else 0 : ℝ) : ℂ) * H z * Complex.exp (z * (t : ℂ)))
        rw [neg_mul, neg_mul, neg_neg]
        simp only [r, hineq, V, harg]
        by_cases hp : 0 < D (z + 1 / 2)
        · have hz := explicitFormulaCompletedHeckeL_zero_re_mem χ hp
          rw [hreal] at hz
          have hz₁ : z.re < 1 := by linarith [hz.2]
          by_cases hpos : 0 < z.re <;> simp [hpos, hz₁, mul_assoc]
        · have hnon : (D (z + 1 / 2) : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
          simp only [max_eq_right hnon, Complex.ofReal_zero, zero_mul]
          split_ifs <;> simp
  rw [tsum_congr hsplit, (hr.add hl).tsum_sub hp, hr.tsum_add hl, hright, hpsum]

end

end RiemannMasullo.Isolated
open Classical MeasureTheory Set Function NumberField
open scoped NNReal NumberField.AdeleRing SchwartzMap

namespace RiemannMasullo.Isolated

section

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
local notation "C" => IdeleClassGroup (𝓞 F) F
local notation "U" => PontryaginDual C
local notation "V𝔽" => IsDedekindDomain.HeightOneSpectrum (𝓞 F)

local notation "fitPrimeTerm(" χ ", " f ")" =>
  (fun j : V𝔽 × ℕ ↦
    if (ideleClassNormTwist χ 0).IsUnramifiedAt j.1 then
      let x := ((j.2 + 1 : ℕ) : ℝ) * Real.log (j.1.asIdeal.absNorm : ℝ)
      (Real.log j.1.asIdeal.absNorm * Real.exp (-x / 2) : ℝ) *
        ((ideleClassNormTwist χ 0).localValue j.1 ^ (j.2 + 1) * f x +
          (ideleClassNormTwist χ⁻¹ 0).localValue j.1 ^ (j.2 + 1) * f (-x))
    else (0 : ℂ))

local notation "fitArchTerm(" χ ", " w ", " f ")" =>
  (if hw : (w : InfinitePlace F).IsReal then
    let p := (realHeckeCharacter_parameters χ w hw).exists.choose
    (∫ t in Ioi (0 : ℝ), heckeArchimedeanDigammaKernel (1 / 2)
      ((1 / 2 + p.1 + p.2.val) / 2) ((1 / 2 - p.1 + p.2.val) / 2) f t) -
        (Real.log Real.pi : ℂ) * f 0
  else
    let p := (complexHeckeCharacter_parameters χ w
      (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
    (∫ t in Ioi (0 : ℝ), heckeArchimedeanDigammaKernel 1
      (1 / 2 + p.1 + (p.2.natAbs : ℂ) / 2)
      (1 / 2 - p.1 + (p.2.natAbs : ℂ) / 2) f t) -
        2 * (Real.log (2 * Real.pi) : ℂ) * f 0)

private theorem annularRemainder_algebra {Q A R L P₀ P₁ : ℂ}
    (h : -Q + A = -R + L - (P₀ + P₁)) : R - (Q - P₁) = L - P₀ - A := by
  linear_combination h

set_option maxHeartbeats 900000 in
/-- Clearing the positive principal pole makes the forward prime observation of a
translated profile fit the centered right annulus with uniformly bounded error. -/
theorem heckeExplicitFormula_shiftedRightAnnular_fits
    (τ : ℝ≥0ˣ →ₜ* C) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : U) (hχ : ∀ r : ℝ≥0ˣ, χ (τ r) = 1)
    (W : 𝓢(ℝ, ℂ)) {δ M K : ℝ} (hδ : 0 < δ)
    (hWzero : ∀ x ≤ δ, W x = 0) (hWbound : ∀ x, ‖W x‖ ≤ M)
    (hDecay : ∀ t ≥ 0, ExponentialDecay (W.compSubConstCLM ℂ t))
    (H : ℂ → ℂ) (hH : ∀ z, H z = mellin (fun x ↦ W (Real.log x)) z)
    (hHbound : ∀ w : ℂ, w.re ∈ Icc (-1 / 2 : ℝ) 0 →
      ‖H w‖ ≤ K / (1 + |w.im|) ^ 2)
    (Q : ℝ → ℂ) (hQ : ∀ t ≥ 0, Q t = ∑' j, fitPrimeTerm(χ, (fun x ↦ W (x - t))) j) :
    ∃ B : ℝ, ∀ t ≥ 0,
      |(UpperGaussianAbel.rightAnnularHeckeSeries χ 0 1 H t).re -
        (Q t - if χ = 1 then H (1 / 2) * Complex.exp ((1 / 2 : ℂ) * (t : ℂ)) else 0).re| ≤ B := by
  let D := MeromorphicOn.divisor (explicitFormulaCompletedHeckeL χ) univ
  let B₀ := K * ∑' z : ℂ, max (D z : ℝ) 0 / (1 + |z.im|) ^ 2
  let B₁ := (Fintype.card (InfinitePlace F) : ℝ) * (2 * M / (1 - Real.exp (-δ)))
  refine ⟨B₀ + ‖H (-(1 / 2))‖ + B₁, fun t ht ↦ ?_⟩
  let Wt := W.compSubConstCLM ℂ t
  let V (z : ℂ) := H (z - 1 / 2) * Complex.exp ((z - 1 / 2) * (t : ℂ))
  let L (z : ℂ) := if z.re ≤ (1 / 2 : ℝ) then Complex.ofReal (max (D z : ℝ) 0) * V z else 0
  let A := ∑ w : InfinitePlace F, fitArchTerm(χ, w, Wt)
  let R := UpperGaussianAbel.rightAnnularHeckeSeries χ 0 1 H t
  have hW0 : Wt 0 = 0 := hWzero _ (by linarith)
  have hArch : ‖A‖ ≤ B₁ :=
    heckeExplicitFormula_archSum_shift_bound χ hδ W W.continuous hWzero hWbound ht
  have hMel (z : ℂ) : mellin (fun x ↦ Wt (Real.log x)) (z - 1 / 2) = V z := by
    change mellin (fun x ↦ W (Real.log x - t)) (z - 1 / 2) = V z
    rw [logMellin_shift_mul_exp, ← hH]
    exact mul_comm _ _
  obtain ⟨hF, hAgree⟩ := explicitFormulaCompletedHeckeL_spec χ
  have hFormula := hasSum_heckeExplicitFormula χ Wt (hDecay t ht) _ hF hAgree
  change HasSum (fun z : ℂ ↦ (D z : ℂ) * mellin (fun x ↦ Wt (Real.log x)) (z - 1 / 2))
    ((heckeLogDiscriminantConductor χ : ℂ) * Wt 0 -
      (∑' j, fitPrimeTerm(χ, Wt) j) + A) at hFormula
  have hQ' : Q t = ∑' j, fitPrimeTerm(χ, Wt) j := hQ t ht
  rw [← hQ', hW0, mul_zero, zero_sub] at hFormula
  simp_rw [hMel] at hFormula
  have hdiv (z : ℂ) : (D z : ℝ) = max (D z : ℝ) 0 -
      if χ = 1 ∧ (z = 0 ∨ z = 1) then 1 else 0 := by
    have hz := normalizedHeckeDivisor_eq_pos_sub_principal τ hτ χ hχ z
    change D z = max (D z) 0 - if χ = 1 ∧ (z = 0 ∨ z = 1) then 1 else 0 at hz
    by_cases hz' : χ = 1 ∧ (z = 0 ∨ z = 1)
    · rw [ite_eq_left hz'] at hz ⊢
      exact_mod_cast hz
    · rw [ite_eq_right hz'] at hz ⊢
      exact_mod_cast hz
  have hleft := heckeExplicitFormula_nonpositiveCentered_sum_bound χ H hHbound ht
  have hleft' : Summable (fun z ↦ ‖L z‖) ∧ ‖∑' z, L z‖ ≤ B₀ := by
    simpa only [L, V, B₀, mul_assoc] using hleft
  have hsplit := heckeExplicitFormula_shiftedDivisor_tsum_split χ H t hdiv
    hFormula.summable hleft'.1.of_norm
  change (∑' z : ℂ, (D z : ℂ) * V z) =
    -R + (∑' z : ℂ, L z) - (if χ = 1 then V 0 + V 1 else 0) at hsplit
  rw [hFormula.tsum_eq] at hsplit
  have hpole : ‖if χ = 1 then V 0 else 0‖ ≤ ‖H (-(1 / 2))‖ := by
    by_cases hχ' : χ = 1
    · simp only [ite_eq_left hχ', V, zero_sub, norm_mul, Complex.norm_exp]
      apply mul_le_of_le_one_right (norm_nonneg _)
      apply Real.exp_le_one_iff.mpr
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
      have hquarter : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [hquarter]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht
    · simp [hχ']
  have hbalance : R - (Q t - if χ = 1 then V 1 else 0) =
      (∑' z : ℂ, L z) - (if χ = 1 then V 0 else 0) - A := by
    by_cases hχ' : χ = 1
    · simp only [ite_eq_left hχ'] at hsplit ⊢
      exact annularRemainder_algebra hsplit
    · simp only [ite_eq_right hχ'] at hsplit ⊢
      exact annularRemainder_algebra (P₀ := 0) (P₁ := 0)
        (by simpa only [add_zero] using hsplit)
  have hV : V 1 = H (1 / 2) * Complex.exp ((1 / 2 : ℂ) * (t : ℂ)) := by
    dsimp [V]
    rw [show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num]
  rw [← hV, ← Complex.sub_re]
  change |(R - (Q t - if χ = 1 then V 1 else 0)).re| ≤ _
  rw [hbalance]
  calc
    _ ≤ ‖(∑' z : ℂ, L z) - (if χ = 1 then V 0 else 0) - A‖ := Complex.abs_re_le_norm _
    _ ≤ ‖∑' z : ℂ, L z‖ + ‖if χ = 1 then V 0 else 0‖ + ‖A‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hleft'.2 hpole) hArch

end

end RiemannMasullo.Isolated


open MeasureTheory Set
open scoped Convolution ENNReal Pointwise SchwartzMap

namespace RiemannMasullo.Isolated

/-- A sharp band's bilateral exponential transform sees every frequency off
the imaginary axis. -/
theorem integral_cexp_mul_Ioc_ne_zero (a c : ℝ) (hac : a < c)
    (w : ℂ) (hw : w.re ≠ 0) :
    (∫ x in Ioc a c, Complex.exp (w * (x : ℂ))) ≠ 0 := by
  have hw0 : w ≠ 0 := fun h ↦ hw (h ▸ Complex.zero_re)
  rw [← intervalIntegral.integral_of_le hac.le, integral_exp_mul_complex hw0]
  refine div_ne_zero (sub_ne_zero.mpr ?_) hw0
  intro h
  have hn := congrArg norm h
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hn
  exact hac.ne' (mul_left_cancel₀ hw (Real.exp_injective hn))

/-- A positive smooth bump sees a frequency when the phase varies by less
than a right angle from the bump center. -/
theorem ContDiffBump.integral_cexp_mul_ne_zero_of_phase
    {d : ℝ} (b : ContDiffBump d) (w : ℂ)
    (hphase : b.rOut * |w.im| ≤ Real.pi / 2) :
    (∫ x : ℝ, Complex.exp (w * (x : ℂ)) * (b x : ℂ)) ≠ 0 := by
  let f (x : ℝ) := Complex.exp (w * ((x - d : ℝ) : ℂ)) * (b x : ℂ)
  have hc : Continuous f := by
    exact (by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (w * ((x - d : ℝ) : ℂ)))).mul
      (Complex.continuous_ofReal.comp b.continuous)
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall d b.rOut) fun x hx ↦ ?_
    have hdist : b.rOut ≤ dist x d := le_of_lt (by simpa [Metric.mem_closedBall] using hx)
    simp [f, b.zero_of_le_dist hdist]
  have hi : Integrable f := hc.integrable_of_hasCompactSupport hs
  have hre : 0 < (∫ x : ℝ, f x).re := by
    have hrew : (∫ x : ℝ, (f x).re) = (∫ x : ℝ, f x).re := integral_re hi
    rw [← hrew]
    refine integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp hc) hi.re
      (fun x ↦ ?_) (x := d) ?_
    · by_cases hx : x ∈ Metric.ball d b.rOut
      · have hx' : |x - d| < b.rOut := by simpa [Real.dist_eq] using hx
        have hprod : |w.im * (x - d)| < Real.pi / 2 := by
          rw [abs_mul]
          by_cases h0 : w.im = 0
          · simp [h0, Real.pi_pos]
          · exact (mul_lt_mul_of_pos_left hx' (abs_pos.mpr h0)).trans_le
              (by simpa only [mul_comm] using hphase)
        have hcos := Real.cos_pos_of_mem_Ioo (abs_lt.mp hprod)
        simpa [f, Complex.mul_re, Complex.mul_im, Complex.exp_re,
          mul_assoc] using (mul_nonneg (Real.exp_pos (w.re * (x - d))).le
            (mul_nonneg hcos.le (b.nonneg' x)))
      · have hdist : b.rOut ≤ dist x d := le_of_not_gt (by simpa [Metric.mem_ball] using hx)
        simp [f, b.zero_of_le_dist hdist]
    · have hbd : b d = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
      simp [f, hbd]
  have hf : (∫ x : ℝ, f x) ≠ 0 := by
    intro h
    simp [h] at hre
  have hsplit (x : ℝ) : Complex.exp (w * (x : ℂ)) * (b x : ℂ) =
      Complex.exp (w * (d : ℂ)) * f x := by
    dsimp [f]
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  simp_rw [hsplit]
  rw [integral_const_mul]
  exact mul_ne_zero (Complex.exp_ne_zero _) hf

/-- A visible nonnegative smooth probe can be placed at any center and
in any prescribed neighborhood of that center. -/
theorem exists_contDiffBump_visible (d ε : ℝ) (hε : 0 < ε) (w : ℂ) :
    ∃ b : ContDiffBump d, b.rOut < ε ∧
      (∫ x : ℝ, Complex.exp (w * (x : ℂ)) * (b x : ℂ)) ≠ 0 := by
  let r := min (ε / 2) (Real.pi / (4 * (|w.im| + 1)))
  have hr : 0 < r := by dsimp [r]; exact lt_min (by positivity) (by positivity)
  let b : ContDiffBump d := ⟨r / 2, r, by positivity, by linarith⟩
  have hphase : b.rOut * |w.im| ≤ Real.pi / 2 := by
    change r * |w.im| ≤ Real.pi / 2
    calc
      _ ≤ (Real.pi / (4 * (|w.im| + 1))) * |w.im| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos, abs_nonneg w.im]
  exact ⟨b, (min_le_left _ _).trans_lt (by linarith),
    ContDiffBump.integral_cexp_mul_ne_zero_of_phase b w hphase⟩

/-- Weighting by a bilateral exponential turns a convolution into a
convolution of the weighted factors. -/
theorem integral_cexp_mul_convolution (w : ℂ) (f g : ℝ → ℂ)
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) * f x))
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (w * (x : ℂ)) * g x)) :
    (∫ x : ℝ, Complex.exp (w * (x : ℂ)) * (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x) =
      (∫ x : ℝ, Complex.exp (w * (x : ℂ)) * f x) *
        ∫ x : ℝ, Complex.exp (w * (x : ℂ)) * g x := by
  let F (x : ℝ) := Complex.exp (w * (x : ℂ)) * f x
  let G (x : ℝ) := Complex.exp (w * (x : ℂ)) * g x
  have hweight (x : ℝ) : Complex.exp (w * (x : ℂ)) *
      (f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g) x =
      (F ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] G) x := by
    rw [convolution, convolution, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change Complex.exp (w * (x : ℂ)) * (f t * g (x - t)) =
      (Complex.exp (w * (t : ℂ)) * f t) * (Complex.exp (w * ((x - t : ℝ) : ℂ)) * g (x - t))
    calc
      _ = (Complex.exp (w * (t : ℂ)) * Complex.exp (w * ((x - t : ℝ) : ℂ))) *
          (f t * g (x - t)) := by
        rw [← Complex.exp_add]
        push_cast
        congr 2
        ring
      _ = _ := by ring
  simp_rw [hweight]
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℂ) hf hg

/-- A sharp negative band has a positive forward smoothing supported away from
zero that retains any chosen frequency with positive real part. -/
theorem exists_forward_bump_smoothedBand
    (a c : ℝ) (hac : a < c) (hc : c < 0) (w : ℂ) (hw : 0 < w.re) :
    ∃ (d : ℝ) (b : ContDiffBump d) (W : 𝓢(ℝ, ℂ)) (δ U : ℝ),
      0 ≤ d - b.rOut ∧ 0 < δ ∧
      Function.support (W : ℝ → ℂ) ⊆ Icc δ U ∧
      HasCompactSupport (W : ℝ → ℂ) ∧
      (∀ x, W x = ∫ y,
        (Ioc a c).indicator (fun _ : ℝ ↦ (1 : ℂ)) (x - y)
          ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (b y)))) ∧
      (∀ x, 0 ≤ (W x).re ∧ ((W x).re : ℂ) = W x) ∧
      (∀ z : ℂ, (∫ x : ℝ, Complex.exp (z * (x : ℂ)) * W x) =
        (∫ x in Ioc a c, Complex.exp (z * (x : ℂ))) *
          ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * (b x : ℂ)) ∧
      (∫ x : ℝ, Complex.exp (w * (x : ℂ)) * W x) ≠ 0 := by
  let d := 1 - a
  obtain ⟨b, hb, hBw⟩ := exists_contDiffBump_visible d 1 one_pos w
  let B : ℝ → ℂ := (Ioc a c).indicator (fun _ ↦ 1)
  let J (x : ℝ) : ℂ := b x
  let L := ContinuousLinearMap.mul ℝ ℂ
  let W : ℝ → ℂ := B ⋆[L, volume] J
  have hBc : HasCompactSupport B := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := c)) fun x hx ↦ ?_
    exact indicator_of_notMem (fun hx' ↦ hx (Ioc_subset_Icc_self hx')) _
  have hBi : Integrable B :=
    (((show Continuous (fun _ : ℝ ↦ (1 : ℂ)) from continuous_const).integrableOn_Icc (a := a) (b := c)).mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hJc : HasCompactSupport J := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hJs : ContDiff ℝ (⊤ : ℕ∞) J := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hWc : HasCompactSupport W := hBc.convolution L hJc
  have hWs : ContDiff ℝ (⊤ : ℕ∞) W :=
    hJc.contDiff_convolution_right L hBi.locallyIntegrable hJs
  let Ψ := hWc.toSchwartzMap hWs
  have hfact (z : ℂ) : (∫ x : ℝ, Complex.exp (z * (x : ℂ)) * W x) =
      (∫ x in Ioc a c, Complex.exp (z * (x : ℂ))) *
        ∫ x : ℝ, Complex.exp (z * (x : ℂ)) * (b x : ℂ) := by
    have hBf : (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) * B x) =
        (Ioc a c).indicator (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) := by
      ext x
      by_cases hx : x ∈ Ioc a c <;> simp [B, hx]
    have hBc' : Continuous (fun x : ℝ ↦ Complex.exp (z * (x : ℂ))) := by fun_prop
    have hBwi : Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) * B x) := by
      rw [hBf]
      exact ((hBc'.integrableOn_Icc (a := a) (b := c)).mono_set
        Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
    have hJwi : Integrable (fun x : ℝ ↦ Complex.exp (z * (x : ℂ)) * J x) :=
      (hBc'.mul hJs.continuous).integrable_of_hasCompactSupport hJc.mul_left
    dsimp only [W, L]
    rw [integral_cexp_mul_convolution z B J hBwi hJwi, hBf, integral_indicator measurableSet_Ioc]
  refine ⟨d, b, Ψ, a + d - b.rOut, c + d + b.rOut, ?_, ?_, ?_, hWc, ?_, ?_, hfact, ?_⟩
  · dsimp [d]
    linarith
  · dsimp [d]
    linarith
  · intro x hx
    have hsum : x ∈ Function.support B + Function.support J :=
      support_convolution_subset L (show x ∈ Function.support W from hx)
    rcases (Set.mem_add.mp hsum) with ⟨u, hu, v, hv, rfl⟩
    have hu' : u ∈ Ioc a c := by
      by_contra hn
      exact hu (indicator_of_notMem hn _)
    have hv' : |v - d| < b.rOut := by
      have hvb : v ∈ Function.support b := fun hzero ↦ hv (by simp [J, hzero])
      simpa [b.support_eq, Metric.mem_ball, Real.dist_eq] using hvb
    have hdiff := abs_lt.mp hv'
    exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  · intro x
    change W x = ∫ y, B (x - y) ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (b y)))
    rw [show W x = _ from convolution_eq_swap L]
    have hbm : Measurable (fun y : ℝ ↦ ENNReal.ofReal (b y)) :=
      ENNReal.measurable_ofReal.comp b.continuous.measurable
    have heq : (∫ y, B (x - y) ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (b y)))) =
        ∫ y, (ENNReal.ofReal (b y)).toReal • B (x - y) :=
      integral_withDensity_eq_integral_toReal_smul hbm
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
    rw [heq]
    apply integral_congr_ae
    refine ae_of_all _ fun y ↦ ?_
    change B (x - y) * (b y : ℂ) = (ENNReal.ofReal (b y)).toReal • B (x - y)
    rw [ENNReal.toReal_ofReal (b.nonneg' y), Complex.real_smul]
    exact mul_comm _ _
  · intro x
    have hreal : W x = (((∫ y : ℝ,
        (Ioc a c).indicator (fun _ : ℝ ↦ (1 : ℝ)) y * b (x - y)) : ℝ) : ℂ) := by
      dsimp only [W]
      rw [convolution, ← integral_complex_ofReal]
      apply integral_congr_ae
      refine ae_of_all _ fun y ↦ ?_
      by_cases hy : y ∈ Ioc a c <;> simp [B, J, L, hy]
    change 0 ≤ (W x).re ∧ ((W x).re : ℂ) = W x
    rw [hreal, Complex.ofReal_re]
    refine ⟨integral_nonneg (fun y ↦ ?_), rfl⟩
    exact mul_nonneg (by by_cases hy : y ∈ Ioc a c <;> simp [hy]) (b.nonneg' _)
  · change (∫ x : ℝ, Complex.exp (w * (x : ℂ)) * W x) ≠ 0
    rw [hfact]
    exact mul_ne_zero (integral_cexp_mul_Ioc_ne_zero a c hac w hw.ne') hBw

end RiemannMasullo.Isolated


open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace RiemannMasullo.Isolated

/-- Smooth compact support gives exponential decay in the sense used by the
centered Hecke explicit formula. -/
theorem exponentialDecay_of_logProfile_compactSupport
    (W : 𝓢(ℝ, ℂ)) (hW : HasCompactSupport (W : ℝ → ℂ)) : ExponentialDecay W := by
  have hz (j : ℕ) : iteratedDeriv j (W : ℝ → ℂ) =ᶠ[cocompact ℝ] 0 := by
    have hh := hW.iteratedFDeriv (𝕜 := ℝ) j
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact] at hh
    filter_upwards [hh] with x hx
    rw [iteratedDeriv_eq_iteratedFDeriv, hx]
    rfl
  exact ⟨fun j _ _ ↦ ((hz j).filter_mono atTop_le_cocompact).trans_isBigO
    (Asymptotics.isBigO_zero _ _), fun j _ _ ↦ ((hz j).filter_mono atBot_le_cocompact).trans_isBigO
    (Asymptotics.isBigO_zero _ _)⟩

/-- The Schwartz translation preserves the decay condition of a compact
logarithmic profile. -/
theorem compSubConstCLM_exponentialDecay_of_hasCompactSupport
    (W : 𝓢(ℝ, ℂ)) (hW : HasCompactSupport (W : ℝ → ℂ)) (t : ℝ) :
    ExponentialDecay (W.compSubConstCLM ℂ t) := by
  apply exponentialDecay_of_logProfile_compactSupport
  change HasCompactSupport (fun x : ℝ ↦ W (x - t))
  convert hW.comp_homeomorph (Homeomorph.addRight (-t)) using 1
  funext x
  change W (x - t) = W (x + -t)
  rw [sub_eq_add_neg]

/-- The inverse-square height bound can include height zero by compactness. -/
theorem exists_logMellin_inverseSquare_of_exponentialDecay
    (W : 𝓢(ℝ, ℂ)) (hW : ExponentialDecay W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, z.re ∈ Icc (-1 : ℝ) 1 →
      ‖mellin (fun x ↦ W (Real.log x)) z‖ ≤ K / (1 + |z.im|) ^ 2 := by
  let H : ℂ → ℂ := mellin (fun x ↦ W (Real.log x))
  obtain ⟨A, hA, htall⟩ := mellin_heightBound_of_exponentialDecay W hW
    (-1) 1 (by norm_num) 2 (by norm_num)
  have hcont : Continuous H := (differentiable_mellin_of_exponentialDecay W hW).continuous
  obtain ⟨B, hshort⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨4 * (A + max B 0), by positivity, fun z hz ↦ ?_⟩
  have hd : 0 < (1 + |z.im|) ^ 2 := by positivity
  change ‖H z‖ ≤ _
  by_cases hy : |z.im| ≤ 1
  · have hb : z ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
        linarith [abs_le.mpr hz])
    have hh := (hshort z hb).trans (le_max_left B 0)
    apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ max B 0 * 4 := mul_le_mul hh (by nlinarith [abs_nonneg z.im]) hd.le (le_max_right B 0)
      _ ≤ _ := by linarith
  · have hy' : 1 < |z.im| := lt_of_not_ge hy
    have hne : z.im ≠ 0 := fun h ↦ by simp [h] at hy'; linarith
    have hpos : 0 < |z.im| ^ 2 := by positivity
    have hbound : ‖H z‖ ≤ A / |z.im| ^ 2 := by
      simpa only [Complex.re_add_im] using htall z.re hz z.im hne
    refine hbound.trans ?_
    apply (div_le_div_iff₀ hpos hd).mpr
    calc
      _ ≤ A * (4 * |z.im| ^ 2) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (|z.im| - 1)]) hA.le
      _ ≤ _ := by nlinarith [mul_nonneg (le_max_right B 0) hpos.le]

end RiemannMasullo.Isolated

namespace RiemannMasullo.Isolated

section ConcreteForwardProfileFields

open Filter MeasureTheory Set
open scoped ENNReal _root_.SchwartzMap Topology

/-- A nonzero nonnegative real profile has positive real Mellin values and the
conjugation symmetry needed by the Hecke annular detector. -/
theorem logMellin_real_positive_of_nonnegative_profile
    (W : 𝓢(ℝ, ℂ)) (hW : HasCompactSupport (W : ℝ → ℂ))
    (hreal : ∀ x, 0 ≤ (W x).re ∧ ((W x).re : ℂ) = W x)
    (w : ℂ) (hvis : (∫ x : ℝ, Complex.exp (w * (x : ℂ)) * W x) ≠ 0) :
    (∀ z, mellin (fun x ↦ W (Real.log x)) (star z) =
      star (mellin (fun x ↦ W (Real.log x)) z)) ∧
    (∀ x : ℝ, 0 < (mellin (fun y ↦ W (Real.log y)) x).re) := by
  constructor
  · intro z
    rw [logMellin_eq_integral_cexp, logMellin_eq_integral_cexp]
    change (∫ x : ℝ, Complex.exp (star z * (x : ℂ)) * W x) =
      starRingEnd ℂ (∫ x : ℝ, Complex.exp (z * (x : ℂ)) * W x)
    rw [← integral_conj]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    change Complex.exp (starRingEnd ℂ z * (x : ℂ)) * W x =
      starRingEnd ℂ (Complex.exp (z * (x : ℂ)) * W x)
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← (hreal x).2,
      Complex.conj_ofReal]
  · intro s
    obtain ⟨x, hx⟩ : ∃ x, W x ≠ 0 := by
      by_contra! h
      exact hvis (by simp [h])
    have hre : (W x).re ≠ 0 := fun h ↦ hx (by rw [← (hreal x).2, h, Complex.ofReal_zero])
    let f (y : ℝ) := Real.exp (s * y) * (W y).re
    have hcont : Continuous f := by
      dsimp [f]
      exact (by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (s * y))).mul
        (Complex.continuous_re.comp W.continuous)
    have hcompact : HasCompactSupport f := (hW.comp_left Complex.zero_re).mul_left
    have hpos : 0 < ∫ y : ℝ, f y :=
      integral_pos_of_integrable_nonneg_ne_zero hcont
        (hcont.integrable_of_hasCompactSupport hcompact) (x := x)
        (fun y ↦ mul_nonneg (Real.exp_nonneg _) (hreal y).1)
        (mul_ne_zero (Real.exp_pos _).ne' hre)
    rw [logMellin_eq_integral_cexp]
    have hpoint (y : ℝ) : Complex.exp ((s : ℂ) * (y : ℂ)) * W y = (f y : ℂ) := by
      dsimp [f]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, (hreal y).2]
    simp_rw [hpoint]
    simpa only [integral_complex_ofReal, Complex.ofReal_re] using hpos

/-- The bump density defines a finite positive measure and its exponential
moments are uniformly bounded on a family of bounded rates. -/
theorem forwardBumpMeasure_bounds {d : ℝ} (b : ContDiffBump d)
    (hforward : 0 ≤ d - b.rOut) (s : ℕ → ℝ) (S : ℝ)
    (hS : 0 ≤ S) (hs : ∀ n, s n ≤ S) :
    let ν := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (b x))
    IsFiniteMeasure ν ∧
      (∀ᵐ x ∂ν, x ∈ Icc 0 (d + b.rOut)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
        (∫⁻ x, ENNReal.ofReal (Real.exp (s n * x)) ∂ν) ≤ ENNReal.ofReal K := by
  let ν := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (b x))
  have hb : Measurable (fun x : ℝ ↦ ENNReal.ofReal (b x)) :=
    ENNReal.measurable_ofReal.comp b.continuous.measurable
  have hbi : Integrable (fun x : ℝ ↦ b x) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hfin : IsFiniteMeasure ν := ⟨by
    simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ b.nonneg')).mp hbi.hasFiniteIntegral⟩
  let _ : IsFiniteMeasure ν := hfin
  have hsupp : ∀ᵐ x ∂ν, x ∈ Icc 0 (d + b.rOut) := by
    change ∀ᵐ x ∂volume.withDensity (fun y ↦ ENNReal.ofReal (b y)), _
    rw [ae_withDensity_iff hb]
    apply ae_of_all
    intro x hx
    have hb' : x ∈ Function.support b := fun he ↦ hx (by simp [he])
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hb'
    have hbd := abs_lt.mp hb'
    exact ⟨by linarith, by linarith⟩
  let K := Real.exp (S * (d + b.rOut)) * ν.real univ
  refine ⟨hfin, hsupp, K, by dsimp [K]; positivity, fun n ↦ ?_⟩
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (Real.exp (S * (d + b.rOut))) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hsupp] with x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (hs n) hx.1).trans
          (mul_le_mul_of_nonneg_left hx.2 hS)))
    _ = _ := by
      rw [lintegral_const, show ENNReal.ofReal K =
        ENNReal.ofReal (Real.exp (S * (d + b.rOut))) * ν univ by
        dsimp [K, Measure.real]
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal
          (measure_ne_top ν univ)]]

end ConcreteForwardProfileFields


section ConcretePrimeBandReduction

open Classical Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing _root_.SchwartzMap Topology

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "μ𝔽" => ideleClassTamagawaMeasure F

set_option maxHeartbeats 1500000 in
/-- The signed negative-part Abel estimate on one fixed, corrected prime-power
band implies the closed exterior cancellation of Theorem 12.5.1.1, pp. 519–520.
The annular fit follows from the centered explicit formula for a positive
forward smoothing of the sharp band. -/
theorem traceFormula_exteriorZeros_of_correctedPrimeBandAbel
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : (ideleClassNorm F).ker, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) (a c : ℝ) (hac : a < c) (hc : c < 0)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hband : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
      (∀ n, IntegrableOn
        (fun t ↦ Real.exp (-(α + e n) * t) * max (-(forwardCorrectedPrimeBand χ a c t)) 0)
        (Ioi 0)) ∧
      Tendsto (fun n ↦ e n * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(α + e n) * t) * max (-(forwardCorrectedPrimeBand χ a c t)) 0)
        atTop (𝓝 0)) :
    let Z := {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.1.val) univ z.2 ∧
        α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦
      (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.val.1.val) univ z.val.2 : ℂ) *
        modulatedFourierMellin m𝔽 univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 φ.val
          (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  let D (χ : PontryaginDual C𝔽) := forwardCorrectedPrimeBand χ a c
  apply traceFormula_exteriorZeros_of_forwardBandAbel τ hτ φ hφ hα D e he he0
  · intro χ hχ
    exact ⟨measurable_forwardCorrectedPrimeBand χ a c, hband χ hχ⟩
  intro χ hχ w hw _ _
  obtain ⟨d, b, W, δ, U, hforward, hδ, hsupport, hWc, hWavg, hWreal, hWfact, hWvis⟩ :=
    exists_forward_bump_smoothedBand a c hac hc w (hα.trans_le hw)
  let ν := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (b x))
  let H : ℂ → ℂ := mellin (fun x ↦ W (Real.log x))
  let g (t : ℝ) := ∫ d, D χ (t + d) ∂ν
  let Q (t : ℝ) := ∑' j, forwardPrimePowerWeight χ j * W (forwardPrimePowerLog j - t)
  obtain ⟨L, hL, heL⟩ := (Metric.isBounded_range_of_tendsto e he0).exists_pos_norm_le
  have hrates (n : ℕ) : α + e n ≤ α + L := by
    have hn := heL (e n) (mem_range_self n)
    rw [Real.norm_eq_abs] at hn
    linarith [le_abs_self (e n)]
  obtain ⟨hνfin, hνsupp, K, hK, hweight⟩ :=
    forwardBumpMeasure_bounds b hforward (fun n ↦ α + e n) (α + L) (by linarith) hrates
  let _ : IsFiniteMeasure ν := hνfin
  have hνlo : ∀ᵐ v ∂ν, 0 ≤ v := hνsupp.mono fun _ hv ↦ hv.1
  have hνhi : ∀ᵐ v ∂ν, v ≤ d + b.rOut := hνsupp.mono fun _ hv ↦ hv.2
  have hgMeas : Measurable g := by
    have hcomp : Measurable (fun p : ℝ × ℝ ↦ D χ (p.1 + p.2)) :=
      (measurable_forwardCorrectedPrimeBand χ a c).comp (by fun_prop)
    exact hcomp.stronglyMeasurable.integral_prod_right'.measurable
  have hmatch (x : ℝ) : W x = forwardSmoothedSample ν a c x := hWavg x
  have hzero (x : ℝ) (hx : x ≤ δ / 2) : W x = 0 := by
    by_contra hn
    have h := hsupport hn
    linarith [h.1]
  obtain ⟨hHc, hHp⟩ := logMellin_real_positive_of_nonnegative_profile W hWc hWreal w hWvis
  have hHvis : H w ≠ 0 := by
    dsimp [H]
    rw [logMellin_eq_integral_cexp]
    exact hWvis
  obtain ⟨A, _, hHdecay⟩ :=
    exists_logMellin_inverseSquare_of_exponentialDecay W
      (exponentialDecay_of_logProfile_compactSupport W hWc)
  have hhalfB : (∫ x in Ioc a c, Complex.exp ((1 / 2 : ℂ) * (x : ℂ))) =
      (forwardPrincipalBandMass a c : ℂ) := by
    rw [forwardPrincipalBandMass_toComplex_integral, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioc a c <;> simp [forwardSharpSample, hx]
  have hhalfJ : (∫ x : ℝ, Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) * (b x : ℂ)) =
      ((∫ v, Real.exp (v / 2) ∂ν : ℝ) : ℂ) := by
    rw [forwardHalfShiftMoment_toComplex_integral]
    have hm : Measurable (fun v : ℝ ↦ ENNReal.ofReal (b v)) :=
      ENNReal.measurable_ofReal.comp b.continuous.measurable
    have heq : (∫ x : ℝ, Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) ∂ν) =
        ∫ x : ℝ, (ENNReal.ofReal (b x)).toReal • Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) :=
      integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
    rw [heq]
    apply integral_congr_ae
    refine ae_of_all _ fun x ↦ ?_
    change Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) * (b x : ℂ) =
      (ENNReal.ofReal (b x)).toReal • Complex.exp ((1 / 2 : ℂ) * (x : ℂ))
    rw [ENNReal.toReal_ofReal (b.nonneg' x), Complex.real_smul, mul_comm]
  have hHhalf : H (1 / 2) =
      ((forwardPrincipalBandMass a c * (∫ v, Real.exp (v / 2) ∂ν) : ℝ) : ℂ) := by
    dsimp [H]
    rw [logMellin_eq_integral_cexp, hWfact, hhalfB, hhalfJ, Complex.ofReal_mul]
  have hObs (t : ℝ) := forwardCorrectedPrimeBand_integral_eq χ ν a c t (d + b.rOut) hνhi
  have hgQ (t : ℝ) : g t =
      (Q t - if χ = 1 then H (1 / 2) * Complex.exp ((1 / 2 : ℂ) * (t : ℂ)) else 0).re := by
    have h := (hObs t).2
    simp_rw [← hmatch] at h
    change g t = (Q t).re -
      (if χ = 1 then Real.exp (t / 2) * (∫ v, Real.exp (v / 2) ∂ν) *
        forwardPrincipalBandMass a c else 0) at h
    have hexp := (ofReal_exp_half_eq t).symm
    by_cases hχ1 : χ = 1
    · simp only [h, ite_eq_left hχ1, hHhalf, hexp, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      ring
    · simp [h, hχ1]
  obtain ⟨C, hclose⟩ := heckeExplicitFormula_shiftedRightAnnular_fits τ hτ χ hχ
    W (show 0 < δ / 2 by linarith) hzero
    (fun x ↦ W.norm_le_seminorm ℂ x)
    (fun t _ ↦ compSubConstCLM_exponentialDecay_of_hasCompactSupport W hWc t)
    H (fun _ ↦ rfl)
    (fun z hz ↦ hHdecay z ⟨by linarith [hz.1], hz.2.trans (by norm_num)⟩)
    Q (fun t ht ↦ by
      apply tsum_congr
      intro j
      exact (forwardPositivePrimeTerm_eq χ (fun x ↦ W (x - t))
        (fun x hx ↦ hzero _ (by linarith)) j).symm)
  exact ⟨H, g, ν, A, C, K, hHc, fun x _ _ ↦ hHp x,
    fun z hz₀ hz₁ ↦ hHdecay z ⟨by linarith, hz₁.le⟩, hHvis, hgMeas,
    fun t ht ↦ by rw [hgQ]; exact hclose t ht.le, hνfin, hνlo,
    fun t _ ↦ (hObs t).1, fun _ _ ↦ rfl, hK, hweight⟩

end ConcretePrimeBandReduction


end RiemannMasullo.Isolated

end ConcreteForwardBandFit

section FirstPrimeBandReduction

open Classical Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo.Isolated

noncomputable section

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "U𝔽" => PontryaginDual C𝔽
local notation "V𝔽" => HeightOneSpectrum (𝓞 F)
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "μ𝔽" => ideleClassTamagawaMeasure F

/-- The sharp band restricted to the first power of each prime ideal. -/
def forwardSharpFirstPrimeBand (χ : U𝔽) (a c t : ℝ) : ℂ :=
  ∑' v : V𝔽,
    forwardPrimePowerWeight χ (v, 0) * forwardSharpSample a c (forwardPrimePowerLog (v, 0) - t)

/-- The first-prime band with the same principal continuum as the prime-power band. -/
def forwardCorrectedFirstPrimeBand (χ : U𝔽) (a c t : ℝ) : ℝ :=
  (forwardSharpFirstPrimeBand χ a c t).re -
    if χ = 1 then Real.exp (t / 2) * forwardPrincipalBandMass a c else 0

private theorem measurable_forwardCorrectedFirstPrimeBand (χ : U𝔽) (a c : ℝ) :
    Measurable (forwardCorrectedFirstPrimeBand χ a c) := by
  let : Countable V𝔽 := countable_primeIdeals F
  have hp : Measurable (forwardSharpFirstPrimeBand χ a c) := by
    unfold forwardSharpFirstPrimeBand
    refine Measurable.tsum fun v ↦ measurable_const.mul ?_
    exact (measurable_forwardSharpSample a c).comp (by fun_prop)
  unfold forwardCorrectedFirstPrimeBand
  refine (Complex.continuous_re.measurable.comp hp).sub ?_
  by_cases hχ : χ = 1
  · simp only [hχ, ite_true]
    exact (Real.continuous_exp.measurable.comp (by fun_prop)).mul measurable_const
  · simp [hχ]

private theorem forwardSharpPrimeBand_sub_first (χ : U𝔽) (a c t : ℝ) :
    forwardSharpPrimeBand χ a c t - forwardSharpFirstPrimeBand χ a c t =
      ∑' j : V𝔽 × ℕ, forwardPrimePowerWeight χ (j.1, j.2 + 1) *
        forwardSharpSample a c (forwardPrimePowerLog (j.1, j.2 + 1) - t) := by
  classical
  let f (j : V𝔽 × ℕ) :=
    forwardPrimePowerWeight χ j * forwardSharpSample a c (forwardPrimePowerLog j - t)
  let S := (finite_forwardPrimePowerLog_le (F := F) (t + c)).toFinset
  have hf : Summable f := summable_of_ne_finset_zero (s := S) fun j hj ↦ by
    have hband : forwardPrimePowerLog j - t ∉ Ioc a c := fun h ↦
      hj ((finite_forwardPrimePowerLog_le (F := F) (t + c)).mem_toFinset.mpr (by
        change forwardPrimePowerLog j ≤ t + c
        simpa only [add_comm] using sub_le_iff_le_add.mp h.2))
    simp [f, forwardSharpSample, hband]
  have hfirst : Summable (fun v : V𝔽 ↦ f (v, 0)) :=
    hf.comp_injective (fun _ _ h ↦ congrArg Prod.fst h)
  have hinj : Injective (fun j : V𝔽 × ℕ ↦ (j.1, j.2 + 1)) := by
    intro j k h
    change (j.1, j.2 + 1) = (k.1, k.2 + 1) at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (Nat.succ.inj h₂)
  have htail : Summable (fun j : V𝔽 × ℕ ↦ f (j.1, j.2 + 1)) := hf.comp_injective hinj
  change (∑' j, f j) - (∑' v, f (v, 0)) = ∑' j : V𝔽 × ℕ, f (j.1, j.2 + 1)
  rw [sub_eq_iff_eq_add', hf.tsum_prod, htail.tsum_prod]
  have hsum : ∑' v, (f (v, 0) + ∑' k, f (v, k + 1)) =
      (∑' v, f (v, 0)) + ∑' v, ∑' k, f (v, k + 1) := hfirst.tsum_add htail.prod
  rw [← hsum]
  exact tsum_congr fun v ↦ (hf.prod_factor v).tsum_eq_zero_add

private theorem summable_forwardHigherPrimePowerExp {β : ℝ} (hβ : 1 / 2 < β) :
    Summable (fun j : V𝔽 × ℕ ↦ Real.exp (-β * forwardPrimePowerLog (j.1, j.2 + 1))) := by
  have hβ₀ : 0 < β := by linarith
  have hu : Summable (fun v : V𝔽 ↦ (v.asIdeal.absNorm : ℝ) ^ (-(2 * β))) :=
    (summable_absNorm_rpow F (by linarith)).comp_injective
      (fun _ _ h ↦ HeightOneSpectrum.ext h)
  let r := Real.exp (-β * Real.log 2)
  have hr₀ : 0 ≤ r := Real.exp_nonneg _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ₀)
    (Real.log_pos (by norm_num)))
  have hg := summable_geometric_of_lt_one hr₀ hr₁
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun j ↦ ?_)
    (hu.mul_of_nonneg hg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ ↦ pow_nonneg hr₀ _))
  have hN : (2 : ℝ) ≤ j.1.asIdeal.absNorm := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm j.1
  have hN₀ : (0 : ℝ) < j.1.asIdeal.absNorm := by linarith
  have hlog : Real.log 2 ≤ Real.log (j.1.asIdeal.absNorm : ℝ) :=
    Real.log_le_log (by norm_num) hN
  have he : -β * forwardPrimePowerLog (j.1, j.2 + 1) =
      Real.log (j.1.asIdeal.absNorm : ℝ) * (-(2 * β)) +
        (j.2 : ℝ) * (-β * Real.log (j.1.asIdeal.absNorm : ℝ)) := by
    simp only [forwardPrimePowerLog, Nat.cast_add, Nat.cast_one]
    ring
  rw [he, Real.exp_add, Real.exp_nat_mul, Real.rpow_def_of_pos hN₀]
  have hbase := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hβ₀.le)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hbase) _) (Real.exp_nonneg _)

/-- Higher prime powers in the fixed negative band are bounded by any positive exponential. -/
theorem forwardCorrectedPrimeBand_sub_first_le (χ : U𝔽) (a c : ℝ) (hc : c < 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ,
      |forwardCorrectedPrimeBand χ a c t - forwardCorrectedFirstPrimeBand χ a c t| ≤
        C * Real.exp (δ * t) := by
  let η := δ / 2
  have hη : 0 < η := half_pos hδ
  let B (j : V𝔽 × ℕ) := Real.exp (-(1 / 2 + η) * forwardPrimePowerLog (j.1, j.2 + 1))
  have hB : Summable B := summable_forwardHigherPrimePowerExp (by linarith)
  refine ⟨η⁻¹ * ∑' j, B j, fun t ↦ ?_⟩
  unfold forwardCorrectedPrimeBand forwardCorrectedFirstPrimeBand
  rw [sub_sub_sub_cancel_right, ← Complex.sub_re, forwardSharpPrimeBand_sub_first]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hscale : HasSum (fun j ↦ (η⁻¹ * Real.exp (δ * t)) * B j)
      ((η⁻¹ * ∑' j, B j) * Real.exp (δ * t)) := by
    simpa only [mul_right_comm η⁻¹] using hB.hasSum.mul_left (η⁻¹ * Real.exp (δ * t))
  refine tsum_of_norm_bounded hscale fun j ↦ ?_
  let x := forwardPrimePowerLog (j.1, j.2 + 1)
  let q : ℝ := j.1.asIdeal.absNorm
  have hq : 1 ≤ q := by
    change (1 : ℝ) ≤ (j.1.asIdeal.absNorm : ℝ)
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm j.1).le
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  change ‖forwardPrimePowerWeight χ (j.1, j.2 + 1) * forwardSharpSample a c (x - t)‖ ≤ _
  by_cases hj : x - t ∈ Ioc a c
  · have hxt : x ≤ t := sub_nonpos.mp (hj.2.trans hc.le)
    have hlogx : Real.log q ≤ x := by
      dsimp [x, q, forwardPrimePowerLog]
      calc
        _ = 1 * Real.log (j.1.asIdeal.absNorm : ℝ) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          exact_mod_cast (show 1 ≤ j.2 + 1 + 1 from Nat.succ_pos _)) hlog
    have hxe : x ≤ η⁻¹ * Real.exp (η * x) := by
      rw [inv_mul_eq_div, le_div_iff₀ hη]
      linarith [Real.add_one_le_exp (η * x)]
    have hpow : ‖forwardPrimePowerWeight χ (j.1, j.2 + 1)‖ ≤
        Real.log q * Real.exp (-x / 2) := by
      unfold forwardPrimePowerWeight
      split_ifs
      · rw [norm_mul, norm_pow, norm_ideleClassNormTwist_zero_localValue, one_pow, mul_one,
          Complex.norm_of_nonneg (mul_nonneg hlog (Real.exp_nonneg _))]
      · simpa only [norm_zero] using mul_nonneg hlog (Real.exp_nonneg (-x / 2))
    simp only [forwardSharpSample, indicator_of_mem hj, mul_one]
    calc
      _ ≤ Real.log q * Real.exp (-x / 2) := hpow
      _ ≤ (η⁻¹ * Real.exp (η * x)) * Real.exp (-x / 2) :=
        mul_le_mul_of_nonneg_right (hlogx.trans hxe) (Real.exp_nonneg _)
      _ = (η⁻¹ * Real.exp (δ * x)) * B j := by
        change (η⁻¹ * Real.exp (η * x)) * Real.exp (-x / 2) =
          (η⁻¹ * Real.exp (δ * x)) * Real.exp (-(1 / 2 + η) * x)
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        dsimp [η]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt hδ.le)) (inv_nonneg.mpr hη.le))
        (Real.exp_nonneg _)
  · simp only [forwardSharpSample, indicator_of_notMem hj, mul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) (Real.exp_nonneg _)) (Real.exp_nonneg _)

/-- A signed negative-part Abel estimate on the corrected band of first prime-ideal
powers implies the closed exterior cancellation of Theorem 12.5.1.1, pp. 519–520.
For `0 < α`, higher powers give a decaying error after the strip tilt. -/
theorem traceFormula_exteriorZeros_of_correctedFirstPrimeBandAbel
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : (ideleClassNorm F).ker, φ.val g = 0)
    {α : ℝ} (hα : 0 < α) (a c : ℝ) (hac : a < c) (hc : c < 0)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hband : ∀ χ : U𝔽, (∀ t, χ (τ t) = 1) →
      (∀ n, IntegrableOn
        (fun t ↦ Real.exp (-(α + e n) * t) * max (-(forwardCorrectedFirstPrimeBand χ a c t)) 0)
        (Ioi 0)) ∧
      Tendsto (fun n ↦ e n * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(α + e n) * t) * max (-(forwardCorrectedFirstPrimeBand χ a c t)) 0)
        atTop (𝓝 0)) :
    let Z := {z : {χ : U𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
      0 < MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.1.val) univ z.2 ∧
        α ≤ |z.2.re - 1 / 2|}
    HasSum (fun z : Z ↦
      (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) z.val.1.val) univ z.val.2 : ℂ) *
        modulatedFourierMellin m𝔽 univ
          ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 φ.val
          (ideleClassNormTwist z.val.1.val (z.val.2 - 1 / 2))) 0 := by
  apply traceFormula_exteriorZeros_of_correctedPrimeBandAbel τ hτ φ hφ hα a c hac hc e he he0
  intro χ hχ
  obtain ⟨hint, hlim⟩ := hband χ hχ
  obtain ⟨C, hC⟩ := forwardCorrectedPrimeBand_sub_first_le χ a c hc (half_pos hα)
  let D := forwardCorrectedPrimeBand χ a c
  let P := forwardCorrectedFirstPrimeBand χ a c
  let normBand (g : ℝ → ℝ) (t : ℝ) := Real.exp (-α * t) * g t
  have hmD : Measurable (normBand D) :=
    (Real.continuous_exp.measurable.comp (by fun_prop)).mul
      (measurable_forwardCorrectedPrimeBand χ a c)
  have hmP : Measurable (normBand P) :=
    (Real.continuous_exp.measurable.comp (by fun_prop)).mul
      (measurable_forwardCorrectedFirstPrimeBand χ a c)
  have hclose (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) :
      |normBand D t - normBand P t| ≤ C * Real.exp (-(α / 2) * t) := by
    change |Real.exp (-α * t) * D t - Real.exp (-α * t) * P t| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-α * t) * (C * Real.exp (α / 2 * t)) :=
        mul_le_mul_of_nonneg_left (hC t) (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  let A (g : ℝ → ℝ) (ε t : ℝ) := Real.exp (-(α + ε) * t) * max (-g t) 0
  have hweight (g : ℝ → ℝ) (ε : ℝ) :
      (fun t ↦ Real.exp (-ε * t) * max (-(normBand g t)) 0) = A g ε := by
    funext t
    have hmax : max (-(normBand g t)) 0 = Real.exp (-α * t) * max (-g t) 0 := by
      rw [mul_max_of_nonneg _ _ (Real.exp_nonneg _), mul_zero, mul_neg]
    rw [hmax, ← mul_assoc, ← Real.exp_add]
    dsimp [A]
    congr 2
    ring
  have hstep (n : ℕ) := integrable_negativeAbel_and_bound_of_exp_error
    (normBand D) (normBand P) hmD hmP (he n) (half_pos hα) hclose
    (by rw [hweight]; exact hint n)
  refine ⟨fun n ↦ ?_, ?_⟩
  · have h := (hstep n).1
    rw [hweight] at h
    exact h
  let mean (g : ℝ → ℝ) (n : ℕ) := e n * ∫ t in Ioi (0 : ℝ), A g (e n) t
  change Tendsto (mean D) atTop (𝓝 0)
  have hsmall (n : ℕ) : |mean D n - mean P n| ≤ e n * C / (e n + α / 2) := by
    have h := (hstep n).2
    rw [hweight, hweight] at h
    exact h
  have hbound : Tendsto (fun n ↦ e n * C / (e n + α / 2)) atTop (𝓝 0) := by
    have hd : Tendsto ((fun n ↦ e n * C) / (fun n ↦ e n + α / 2))
        atTop (𝓝 (0 * C / (0 + α / 2))) :=
      (he0.mul (tendsto_const_nhds (x := C))).div
        (he0.add (tendsto_const_nhds (x := α / 2))) (by simpa using (half_pos hα).ne')
    change Tendsto (fun n ↦ e n * C / (e n + α / 2)) atTop (𝓝 (0 * C / (0 + α / 2))) at hd
    simpa only [zero_mul, zero_div] using hd
  have habs : Tendsto (fun n ↦ |mean D n - mean P n|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hsmall hbound
  have hsub : Tendsto (fun n ↦ mean D n - mean P n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  change Tendsto (mean P) atTop (𝓝 0) at hlim
  simpa only [sub_add_cancel, add_zero] using hsub.add hlim

end

end RiemannMasullo.Isolated

end FirstPrimeBandReduction

section CausalVaughanTilt

namespace RiemannMasullo.Isolated

/-- The causal Vaughan weight is a fixed combination of three consecutive gamma
weights. `degree + 3` is the largest gamma shape and `rate` is the inverse scale. -/
def causalVaughanGammaWeight (σ rate : ℝ) (degree : ℕ) (u : ℝ) : ℝ :=
  if 0 < u then
    let c := 1 - σ + rate
    Real.exp (-rate * u) * rate ^ (degree + 3) *
      (c ^ 2 * u ^ (degree + 2) / ((degree + 2).factorial : ℝ) -
        2 * c * u ^ (degree + 1) / ((degree + 1).factorial : ℝ) +
        u ^ degree / (degree.factorial : ℝ))
  else 0

/-- Raising the tilt changes the inverse scale by the same increment. This
keeps the center and the one-sided support of the arithmetic packet fixed. -/
theorem causalVaughanGammaWeight_tilt (σ rate δ u : ℝ) (degree : ℕ) (hr : rate ≠ 0) :
    Real.exp (δ * u) * causalVaughanGammaWeight (σ + δ) (rate + δ) degree u =
      ((rate + δ) / rate) ^ (degree + 3) * causalVaughanGammaWeight σ rate degree u := by
  by_cases hu : 0 < u
  · have hc : 1 - (σ + δ) + (rate + δ) = 1 - σ + rate := by ring
    have he : Real.exp (δ * u) * Real.exp (-(rate + δ) * u) = Real.exp (-rate * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hp : ((rate + δ) / rate) ^ (degree + 3) * rate ^ (degree + 3) =
        (rate + δ) ^ (degree + 3) := by
      rw [← mul_pow, div_mul_cancel₀ _ hr]
    simp only [causalVaughanGammaWeight, hu, ite_true, hc]
    let c := 1 - σ + rate
    let p := c ^ 2 * u ^ (degree + 2) / ((degree + 2).factorial : ℝ) -
      2 * c * u ^ (degree + 1) / ((degree + 1).factorial : ℝ) + u ^ degree / (degree.factorial : ℝ)
    change Real.exp (δ * u) * (Real.exp (-(rate + δ) * u) * (rate + δ) ^ (degree + 3) * p) =
      ((rate + δ) / rate) ^ (degree + 3) * (Real.exp (-rate * u) * rate ^ (degree + 3) * p)
    calc
      _ = (Real.exp (δ * u) * Real.exp (-(rate + δ) * u)) *
          ((rate + δ) ^ (degree + 3) * p) := by ac_rfl
      _ = _ := by rw [he, ← hp]; ac_rfl
  · simp [causalVaughanGammaWeight, hu]

/-- The causal weight on a finite set of arithmetic factors, with its tilt applied
at each product log norm. The set may encode the product window and both factor cutoffs. -/
def causalVaughanPacket {ι : Type*} (S : Finset ι) (logNorm : ι → ℝ) (a : ι → ℂ)
    (σ rate : ℝ) (degree : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ S, a j * ((Real.exp (-σ * logNorm j) *
    causalVaughanGammaWeight σ rate degree (x - logNorm j) : ℝ) : ℂ)

/-- The causal packet only sees factors whose product log norm is at most the center. -/
theorem causalVaughanPacket_filter_logNorm_le {ι : Type*} (S : Finset ι) (logNorm : ι → ℝ)
    (a : ι → ℂ) (σ rate : ℝ) (degree : ℕ) (x : ℝ) :
    causalVaughanPacket (S.filter fun j ↦ logNorm j ≤ x) logNorm a σ rate degree x =
      causalVaughanPacket S logNorm a σ rate degree x := by
  classical
  unfold causalVaughanPacket
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : logNorm j ≤ x
  · simp [hj]
  · have hu : ¬ 0 < x - logNorm j := fun h ↦ hj (sub_pos.mp h).le
    simp [hj, causalVaughanGammaWeight, hu]

/-- The exact tilt transfer for the causal packet in the arithmetic comparison
for Theorem 12.5.1.1, pp. 519–520. It uses the original finite set of factors at
both tilts, so the sharp product gate and prime cutoffs stay at the same center. -/
theorem causalVaughanPacket_tilt {ι : Type*} (S : Finset ι) (logNorm : ι → ℝ) (a : ι → ℂ)
    (σ rate δ : ℝ) (degree : ℕ) (x : ℝ) (hr : rate ≠ 0) :
    causalVaughanPacket S logNorm a (σ + δ) (rate + δ) degree x =
      ((Real.exp (-δ * x) * ((rate + δ) / rate) ^ (degree + 3) : ℝ) : ℂ) *
        causalVaughanPacket S logNorm a σ rate degree x := by
  unfold causalVaughanPacket
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let y := logNorm j
  change a j * ((Real.exp (-(σ + δ) * y) *
      causalVaughanGammaWeight (σ + δ) (rate + δ) degree (x - y) : ℝ) : ℂ) = _
  have he : Real.exp (-(σ + δ) * y) =
      Real.exp (-δ * x) * Real.exp (-σ * y) * Real.exp (δ * (x - y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hw : Real.exp (-(σ + δ) * y) *
        causalVaughanGammaWeight (σ + δ) (rate + δ) degree (x - y) =
      (Real.exp (-δ * x) * ((rate + δ) / rate) ^ (degree + 3)) *
        (Real.exp (-σ * y) * causalVaughanGammaWeight σ rate degree (x - y)) := by
    calc
      _ = Real.exp (-δ * x) * Real.exp (-σ * y) *
          (Real.exp (δ * (x - y)) *
            causalVaughanGammaWeight (σ + δ) (rate + δ) degree (x - y)) := by rw [he]; ring
      _ = _ := by rw [causalVaughanGammaWeight_tilt σ rate δ (x - y) degree hr]; ring
  rw [hw, Complex.ofReal_mul]
  dsimp only [y]
  ac_rfl

end RiemannMasullo.Isolated

end CausalVaughanTilt

namespace RiemannMasullo.Isolated

section ForcedMoebiusLcm

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

/-- A divisor row subject to `k ∣ n` is a sum of progressions with moduli `lcm k d`. -/
theorem sum_forced_divisor_weight_lcm {R : Type*} [CommSemiring R]
    (k U X : ℕ) (f w : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 X, if k ∣ n then (∑ d ∈ n.divisors with d ≤ U, f d) * w n else 0) =
      ∑ d ∈ Finset.Icc 1 U, f d * ∑ n ∈ Finset.Icc 1 X with k.lcm d ∣ n, w n := by
  classical
  calc
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 U,
        if k ∣ n ∧ d ∣ n then f d * w n else 0 := by
      refine sum_congr rfl fun n hn ↦ ?_
      have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hd : (n.divisors.filter fun d ↦ d ≤ U) = (Finset.Icc 1 U).filter fun d ↦ d ∣ n := by
        ext d
        simp only [mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hnpos, h.2⟩, h.1.1⟩,
          fun h ↦ ⟨⟨h.2, hnpos.ne'⟩, h.1.2⟩⟩
      by_cases hk : k ∣ n
      · rw [ite_eq_left hk, hd, sum_mul, sum_filter]
        simp [hk]
      · simp [hk]
    _ = _ := by
      rw [sum_comm]
      simp only [← Nat.lcm_dvd_iff, mul_sum, sum_filter, mul_ite, mul_zero]

/-- A nonunit divisibility constraint turns the long rational Vaughan row into a
short Möbius divisor sum. The arithmetic comparison for Theorem 12.5.1.1,
pp. 519–520 uses these least-common-multiple moduli in its Type I estimate. -/
theorem sum_forced_large_moebius_weight_lcm (k U X : ℕ) (hk : 1 < k) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 X, if k ∣ n then (∑ d ∈ n.divisors with U < d, (μ d : ℂ)) * w n else 0) =
      -(∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * ∑ n ∈ Finset.Icc 1 X with k.lcm d ∣ n, w n) := by
  classical
  rw [← sum_forced_divisor_weight_lcm k U X (fun d ↦ (μ d : ℂ)) w, ← sum_neg_distrib]
  refine sum_congr rfl fun n hn ↦ ?_
  by_cases hd : k ∣ n
  · have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnOne : 1 < n := hk.trans_le (Nat.le_of_dvd hnpos hd)
    have hz : (∑ d ∈ n.divisors, μ d) = 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply,
        ite_eq_right hnOne.ne']
    have hc : (∑ d ∈ n.divisors, (μ d : ℂ)) = 0 := by exact_mod_cast hz
    have hsplit : (∑ d ∈ n.divisors with U < d, (μ d : ℂ)) +
        (∑ d ∈ n.divisors with d ≤ U, (μ d : ℂ)) = 0 := by
      simpa only [not_lt, hc] using
        sum_filter_add_sum_filter_not n.divisors (fun d ↦ U < d) (fun d ↦ (μ d : ℂ))
    simp only [hd, ite_true, eq_neg_of_add_eq_zero_left hsplit, neg_mul]
  · simp [hd]

/-- The coprime part of a paired finite sum separates through two divisor rows. -/
theorem sum_coprime_pair_weight_moebius {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (a : ι → ℕ) (b : κ → ℕ) (f : ι → ℂ) (g : κ → ℂ) (K : ℕ)
    (hK : ∀ i ∈ A, ∀ j ∈ B, 0 < (a i).gcd (b j) ∧ (a i).gcd (b j) ≤ K) :
    (∑ i ∈ A, ∑ j ∈ B with (a i).Coprime (b j), f i * g j) =
      ∑ k ∈ Finset.Icc 1 K, (μ k : ℂ) *
        (∑ i ∈ A with k ∣ a i, f i) * (∑ j ∈ B with k ∣ b j, g j) := by
  classical
  have hdiv (n : ℕ) (hn : 0 < n) (hnK : n ≤ K) :
      (Finset.Icc 1 K).filter (fun k ↦ k ∣ n) = n.divisors := by
    ext k
    simp only [mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, hn.ne'⟩,
      fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, (Nat.le_of_dvd hn h.1).trans hnK⟩, h.1⟩⟩
  have hsum (n : ℕ) : (∑ k ∈ n.divisors, (μ k : ℂ)) = if n = 1 then 1 else 0 := by
    have hz : (∑ k ∈ n.divisors, μ k) = if n = 1 then (1 : ℤ) else 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    exact_mod_cast hz
  calc
    _ = ∑ i ∈ A, ∑ j ∈ B, (∑ k ∈ Finset.Icc 1 K,
        if k ∣ a i ∧ k ∣ b j then (μ k : ℂ) else 0) * (f i * g j) := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [sum_filter]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [← Nat.dvd_gcd_iff]
      rw [← sum_filter, hdiv _ (hK i hi j hj).1 (hK i hi j hj).2, hsum]
      by_cases h : (a i).gcd (b j) = 1 <;> simp [h, Nat.Coprime]
    _ = ∑ i ∈ A, ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ B,
        if k ∣ a i ∧ k ∣ b j then (μ k : ℂ) * (f i * g j) else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [sum_mul, ite_mul, zero_mul]
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [sum_filter, sum_filter, mul_assoc (μ k : ℂ), sum_mul, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hi : k ∣ a i <;> by_cases hj : k ∣ b j <;> simp [hi, hj]

/-- At the unit cutoff the rational long Möbius coefficient is `-1` on every
nonunit. This is the pure-prime causal comparison for Theorem 12.5.1.1,
pp. 519–520. -/
theorem sum_nonunit_moebius_divisors (n : ℕ) (hn : 1 < n) :
    (∑ d ∈ n.divisors with 1 < d, (μ d : ℂ)) = -1 := by
  have hz : (∑ d ∈ n.divisors, μ d) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply,
      ite_eq_right hn.ne']
  have hc : (∑ d ∈ n.divisors, (μ d : ℂ)) = 0 := by exact_mod_cast hz
  have hone : n.divisors.filter (fun d ↦ ¬1 < d) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton, not_lt]
    refine ⟨fun h ↦ le_antisymm h.2 (Nat.pos_of_dvd_of_pos h.1.1 (by omega)), ?_⟩
    rintro rfl
    exact ⟨⟨one_dvd n, by omega⟩, le_rfl⟩
  have hsplit := sum_filter_add_sum_filter_not n.divisors (fun d ↦ 1 < d) (fun d ↦ (μ d : ℂ))
  rw [hone, sum_singleton, moebius_apply_one, Int.cast_one, hc] at hsplit
  exact eq_neg_of_add_eq_zero_left hsplit

/-- Above the product ceiling of the causal test, distinct designated primes
cannot contribute to a common divisor of the two product norms. -/
theorem coprime_prime_products_iff_of_mul_lt {p q a b X : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpa : p * a ≤ X) (hqb : q * b ≤ X) (hX : X < p * q)
    (ha : 0 < a) (hb : 0 < b) : (p * a).Coprime (q * b) ↔ a.Coprime b := by
  have haq : a < q := by
    by_contra! h
    exact hX.not_ge (le_trans (Nat.mul_le_mul_left p h) hpa)
  have hbp : b < p := by
    by_contra! h
    have hb' : q * p ≤ X := le_trans (Nat.mul_le_mul_left q h) hqb
    rw [Nat.mul_comm q p] at hb'
    exact hX.not_ge hb'
  have hpb : p.Coprime b := hp.coprime_iff_not_dvd.mpr fun h ↦
    hbp.not_ge (Nat.le_of_dvd hb h)
  have haq' : a.Coprime q := (hq.coprime_iff_not_dvd.mpr fun h ↦
    haq.not_ge (Nat.le_of_dvd ha h)).symm
  have hpq' : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h ↦
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  constructor
  · intro h
    exact h.of_dvd (dvd_mul_left a p) (dvd_mul_left b q)
  · intro h
    exact (hpq'.mul_right hpb).mul_left (haq'.mul_right h)

end ForcedMoebiusLcm

end RiemannMasullo.Isolated
