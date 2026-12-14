module

public import RiemannMasullo.AppC_LCTVS.Sec2a_part2
public import RiemannMasullo.AppC_LCTVS.Sec2b
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import RiemannMasullo.ForMathlib.Analysis.Calculus.FDeriv.Symmetric
import RiemannMasullo.ForMathlib.Analysis.Calculus.IteratedDeriv.UnitCube
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Complete
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.TensorProduct.Bounded
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import RiemannMasullo.ForMathlib.Analysis.InnerProductSpace.PiL2
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SmoothFamily
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Separation
import RiemannMasullo.ForMathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Measure
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.Bochner.Regular
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Measure.Haar.Unique
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Support
import RiemannMasullo.ForMathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.ProdRegular
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.RegularDomination
import Mathlib.Analysis.Normed.Lp.lpSpace
import RiemannMasullo.ForMathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Algebra.Group.TransferInstance
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.StrongBidual
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.StrongDual

/-!
# Fourier analysis and Schwartz spaces of elementary abelian Lie groups

Masullo, §§D.1.1–D.1.3, pp. 980–998.
-/

@[expose] public noncomputable section

open Bornology Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal NNReal TensorProduct Topology ZeroAtInfty

namespace RiemannMasullo

section Pontryagin

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

-- Retain `T2Space G` in the existing signature.
set_option linter.unusedSectionVars false in
/-- Paper: Theorem D.1.1.1(1), p. 980. The Pontryagin dual is Hausdorff and locally compact.
Mathlib supplies its abelian topological group structure and precomposition functor
`PontryaginDual.map`, with `PontryaginDual.map_one` and `PontryaginDual.map_comp`. -/
theorem pontryaginDual_basic : T2Space (PontryaginDual G) ∧
    LocallyCompactSpace (PontryaginDual G) := by
  exact ⟨inferInstance, inferInstance⟩

/-- Paper: Theorem D.1.1.1(2), p. 980. Characters separate points of the group, and
evaluation separates characters. -/
theorem pontryaginDual_pairing_separates :
    Function.Injective (fun (x : G) (χ : PontryaginDual G) ↦ χ x) ∧
    Function.Injective (fun (χ : PontryaginDual G) (x : G) ↦ χ x) := by
  constructor
  · intro x y h
    by_contra hxy
    obtain ⟨χ, hχ⟩ := exists_pontryaginDual_apply_ne_one (div_ne_one.mpr hxy)
    exact hχ (by simp [map_div, congrFun h χ])
  · intro χ ψ h
    exact PontryaginDual.ext (congrFun h)

omit [T2Space G] in
/-- Paper: (D.1.1.3), p. 980. Evaluating characters at a point gives a continuous
homomorphism from the group into its bidual. -/
def pontryaginDual_eval : G →ₜ* PontryaginDual (PontryaginDual G) := by
  have hEval : Continuous (fun p : PontryaginDual G × G ↦ p.1 p.2) :=
    (continuous_eval (F := C(G, Circle))).comp
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_fst).prodMk continuous_snd)
  let atPoint (x : G) : PontryaginDual (PontryaginDual G) :=
    { toFun := fun χ ↦ χ x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := hEval.comp (continuous_id.prodMk continuous_const) }
  refine
    { toFun := atPoint
      map_one' := PontryaginDual.ext fun χ ↦ map_one χ
      map_mul' := fun x y ↦ PontryaginDual.ext fun χ ↦ map_mul χ x y
      continuous_toFun := ?_ }
  exact ContinuousMonoidHom.continuous_of_continuous_uncurry atPoint
    (hEval.comp (continuous_snd.prodMk continuous_fst))

/-- Paper: Theorem D.1.1.1(2), p. 980. Every identity neighborhood contains the points
where a suitable compact set of characters is uniformly within distance `1 / 4` of `1`.
One can use a positive-definite bump supported in the neighborhood and a compact set
carrying most of its Bochner measure. -/
theorem exists_pontryaginDual_compact_test {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : Set (PontryaginDual G), IsCompact K ∧
      ∀ x : G, (∀ χ ∈ K, dist (χ x) 1 < 1 / 4) → x ∈ U := by
  exact exists_compact_pontryaginDual_test hU

/-- Paper: Theorem D.1.1.1(2), p. 980. Evaluation embeds the group as a closed subgroup
of its bidual. -/
theorem isClosedEmbedding_pontryaginDual_eval :
    IsClosedEmbedding (pontryaginDual_eval (G := G)) := by
  let e := pontryaginDual_eval (G := G)
  have hInducing : IsInducing e := by
    rw [IsTopologicalGroup.isInducing_iff_nhds_one]
    refine le_antisymm ?_ ?_
    · have h : Tendsto e (𝓝 1) (𝓝 (e 1)) := e.continuous.tendsto 1
      rw [map_one] at h
      exact h.le_comap
    · intro U hU
      obtain ⟨K, hK, hTest⟩ := exists_pontryaginDual_compact_test hU
      let V : Set (PontryaginDual (PontryaginDual G)) :=
        {ψ | MapsTo ψ K (Metric.ball 1 (1 / 4))}
      have hV : IsOpen V :=
        (ContinuousMap.isOpen_setOfPred_mapsTo hK Metric.isOpen_ball).preimage
          (ContinuousMonoidHom.isInducing_toContinuousMap (PontryaginDual G) Circle).continuous
      refine Filter.mem_comap.mpr ⟨V, hV.mem_nhds ?_, fun x hx ↦ hTest x (fun χ hχ ↦ hx hχ)⟩
      intro χ _
      simp [Metric.mem_ball]
  have hInjective : Function.Injective e := by
    intro x y h
    exact pontryaginDual_pairing_separates.1 (funext fun χ ↦ DFunLike.congr_fun h χ)
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  let : UniformSpace (PontryaginDual (PontryaginDual G)) := IsTopologicalGroup.rightUniformSpace _
  let : IsUniformGroup G := isUniformGroup_of_commGroup
  let : IsUniformGroup (PontryaginDual (PontryaginDual G)) := isUniformGroup_of_commGroup
  let : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  exact (MonoidHom.isUniformEmbedding_of_isEmbedding (f := e)
    ⟨hInducing, hInjective⟩).isClosedEmbedding

open scoped Pointwise in
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
/-- If a character of the dual is orthogonal to evaluations against a finite inner
regular measure, it is orthogonal to every character of the dual. Evaluation functions
form a point-separating self-adjoint algebra after taking their complex linear span. -/
theorem pontryaginDual_integral_mul_eq_zero
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν] [ν.InnerRegular]
    (η : PontryaginDual (PontryaginDual G))
    (h : ∀ x : G, ∫ χ, (η χ : ℂ) * (χ x : ℂ) ∂ν = 0)
    (ψ : PontryaginDual (PontryaginDual G)) : ∫ χ, (η χ : ℂ) * (ψ χ : ℂ) ∂ν = 0 := by
  -- The space of abstract characters is compact in the pointwise topology.
  let B : Set (G → Circle) := {f | f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y}
  have hB : IsClosed B := by
    rw [show B = {f : G → Circle | f 1 = 1} ∩
      ⋂ x, ⋂ y, {f : G → Circle | f (x * y) = f x * f y} by ext; simp [B]]
    exact (isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x * y)) ((continuous_apply x).mul (continuous_apply y)))
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let emb : PontryaginDual G → B := fun χ ↦ ⟨χ, map_one χ, map_mul χ⟩
  have hEmb : Continuous emb := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x ↦ (continuous_eval_const (F := C(G, Circle)) x).comp
      (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous
  have hInj : Function.Injective emb := fun _ _ hEq ↦
    DFunLike.coe_injective (congrArg Subtype.val hEq)
  let coord : G →* C(B, ℂ) :=
    { toFun := fun x ↦ ⟨fun b ↦ (b.1 x : ℂ),
        continuous_subtype_val.comp ((continuous_apply x).comp continuous_subtype_val)⟩
      map_one' := ContinuousMap.ext fun b ↦ by
        show (b.1 1 : ℂ) = 1
        rw [b.2.1, Circle.coe_one]
      map_mul' := fun x y ↦ ContinuousMap.ext fun b ↦ by
        show (b.1 (x * y) : ℂ) = _
        rw [b.2.2, Circle.coe_mul]
        rfl }
  have hStar (x : G) : star (coord x) = coord x⁻¹ := by
    ext b
    change star (b.1 x : ℂ) = (b.1 x⁻¹ : ℂ)
    have hInv : b.1 x⁻¹ = (b.1 x)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← b.2.2, inv_mul_cancel, b.2.1]
    rw [hInv, Circle.coe_inv_eq_conj, Complex.star_def]
  let A := StarAlgebra.adjoin ℂ (Set.range coord)
  have hSep : A.SeparatesPoints := by
    intro a b hab
    obtain ⟨x, hx⟩ : ∃ x, a.1 x ≠ b.1 x := by
      by_contra! hEq
      exact hab (Subtype.ext (funext hEq))
    exact ⟨coord x, ⟨coord x, StarAlgebra.subset_adjoin _ _ (mem_range_self x), rfl⟩,
      fun hEq ↦ hx (Subtype.ext hEq)⟩
  have hSpan : A.toSubalgebra.toSubmodule ≤ Submodule.span ℂ (Set.range coord) := by
    rw [StarAlgebra.adjoin_eq_span]
    apply Submodule.span_mono
    suffices Submonoid.closure (Set.range coord ∪ star (Set.range coord)) ≤
        MonoidHom.mrange coord from this
    apply Submonoid.closure_le.mpr
    rintro z (hMem | hMem)
    · exact hMem
    · obtain ⟨x, hx⟩ := Set.mem_star.mp hMem
      exact ⟨x⁻¹, (hStar x).symm.trans (by rw [hx, star_star])⟩
  let test (F : C(B, ℂ)) (χ : PontryaginDual G) := (η χ : ℂ) * F (emb χ)
  have hBound (F : C(B, ℂ)) (χ : PontryaginDual G) : ‖test F χ‖ ≤ ‖F‖ := by
    simp [test, ContinuousMap.norm_coe_le_norm]
  have hInt (F : C(B, ℂ)) : Integrable (test F) ν :=
    Integrable.of_bound ((continuous_subtype_val.comp η.continuous).mul
      (F.continuous.comp hEmb)).aestronglyMeasurable ‖F‖ (.of_forall (hBound F))
  let L : C(B, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun F ↦ ∫ χ, test F χ ∂ν
      map_add' := fun F H ↦ by
        simp only [test, ContinuousMap.add_apply, mul_add]
        exact integral_add (hInt F) (hInt H)
      map_smul' := fun c F ↦ by
        simp only [test, ContinuousMap.smul_apply, mul_smul_comm,
          RingHom.id_apply, integral_smul] }
    (ν.real univ) fun F ↦ by
      simpa [mul_comm] using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall (hBound F))
  -- Stone–Weierstrass extends the vanishing from evaluations to all continuous tests.
  have hL : ∀ F, L F = 0 := by
    have hDense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hSep
    intro F
    have hClosed : IsClosed {H | L H = 0} := isClosed_eq L.continuous continuous_const
    refine closure_minimal (s := (A : Set C(B, ℂ))) ?_ hClosed ?_
    · intro H hH
      have hKer : Submodule.span ℂ (Set.range coord) ≤ L.toLinearMap.ker :=
        Submodule.span_le.mpr (fun _ ⟨x, hx⟩ ↦ hx ▸ h x)
      exact hKer (hSpan hH)
    · have hF : F ∈ A.topologicalClosure := hDense ▸ StarSubalgebra.mem_top
      exact hF
  let target (χ : PontryaginDual G) : ℂ := ψ χ
  have hTarget : Continuous target := continuous_subtype_val.comp ψ.continuous
  have hTargetInt : Integrable (fun χ ↦ (η χ : ℂ) * target χ) ν :=
    Integrable.of_bound
      ((continuous_subtype_val.comp η.continuous).mul hTarget).aestronglyMeasurable
      1 (.of_forall fun χ ↦ by simp [target])
  -- Extend the target from a compact set carrying nearly all the mass of ν.
  by_contra hNe
  let ε := ‖∫ χ, (η χ : ℂ) * target χ ∂ν‖
  have hε : 0 < ε := norm_pos_iff.mpr hNe
  obtain ⟨K, -, hK, hTail⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (μ := ν) (measure_ne_top ν _) (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 3)).ne'
  rw [← compl_eq_univ_sdiff] at hTail
  have hTail' : ν.real Kᶜ < ε / 3 := by
    simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 3)] using
      (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr hTail
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let incl : K → B := emb ∘ Subtype.val
  have hIncl : IsClosedEmbedding incl :=
    (hEmb.comp continuous_subtype_val).isClosedEmbedding (hInj.comp Subtype.val_injective)
  let re : C(K, ℝ) := ⟨fun χ ↦ (target χ.1).re,
    Complex.continuous_re.comp (hTarget.comp continuous_subtype_val)⟩
  let im : C(K, ℝ) := ⟨fun χ ↦ (target χ.1).im,
    Complex.continuous_im.comp (hTarget.comp continuous_subtype_val)⟩
  obtain ⟨R, hR, hRe⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
    (BoundedContinuousFunction.mkOfCompact re) hIncl
  obtain ⟨I, hI, hIm⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
    (BoundedContinuousFunction.mkOfCompact im) hIncl
  have hR₁ : ‖R‖ ≤ 1 := hR.le.trans <| (BoundedContinuousFunction.norm_le zero_le_one).2
    fun χ ↦ (Complex.abs_re_le_norm (target χ.1)).trans (by simp [target])
  have hI₁ : ‖I‖ ≤ 1 := hI.le.trans <| (BoundedContinuousFunction.norm_le zero_le_one).2
    fun χ ↦ (Complex.abs_im_le_norm (target χ.1)).trans (by simp [target])
  let F : C(B, ℂ) := ⟨fun b ↦ (R b : ℂ) + (I b : ℂ) * Complex.I, by fun_prop⟩
  have hF (b : B) : ‖F b‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    simpa [F, norm_mul, one_add_one_eq_two] using add_le_add
      ((BoundedContinuousFunction.norm_coe_le_norm R b).trans hR₁)
      ((BoundedContinuousFunction.norm_coe_le_norm I b).trans hI₁)
  have hAgree : ∀ χ ∈ K, F (emb χ) = target χ := by
    intro χ hχ
    have hr := congrFun hRe ⟨χ, hχ⟩
    have hi := congrFun hIm ⟨χ, hχ⟩
    change R (emb χ) = (target χ).re at hr
    change I (emb χ) = (target χ).im at hi
    simp only [F, ContinuousMap.coe_mk, hr, hi, Complex.re_add_im]
  have hDiff (χ : PontryaginDual G) : ‖(η χ : ℂ) * target χ - test F χ‖ ≤ 3 := by
    change ‖(η χ : ℂ) * target χ - (η χ : ℂ) * F (emb χ)‖ ≤ 3
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]
    calc
      _ ≤ ‖target χ‖ + ‖F (emb χ)‖ := norm_sub_le _ _
      _ ≤ 1 + 2 := add_le_add (by simp [target]) (hF (emb χ))
      _ = 3 := by norm_num
  let diff (χ : PontryaginDual G) := (η χ : ℂ) * target χ - test F χ
  have hDiffInt : Integrable diff ν := hTargetInt.sub (hInt F)
  have hKZero : ∫ χ in K, diff χ ∂ν = 0 := by
    calc
      _ = ∫ _ in K, (0 : ℂ) ∂ν := by
        exact setIntegral_congr_fun hK.isClosed.measurableSet fun χ hχ ↦ by
          simp [diff, test, hAgree χ hχ]
      _ = 0 := integral_zero _ _
  have hFull : (∫ χ in Kᶜ, diff χ ∂ν) = ∫ χ, (η χ : ℂ) * target χ ∂ν := by
    rw [← zero_add (∫ χ in Kᶜ, diff χ ∂ν), ← hKZero,
      integral_add_compl hK.isClosed.measurableSet hDiffInt]
    change (∫ χ, (η χ : ℂ) * target χ - test F χ ∂ν) = _
    rw [integral_sub hTargetInt (hInt F)]
    change _ - L F = _
    rw [hL, sub_zero]
  have hLe := norm_setIntegral_le_of_norm_le_const (f := diff) (measure_lt_top ν Kᶜ)
    (fun χ _ ↦ hDiff χ)
  rw [hFull] at hLe
  linarith

/-- Paper: Theorem D.1.1.1(3), p. 980. A locally compact abelian group is compact
exactly when its dual is discrete. -/
theorem compactSpace_iff_discretePontryaginDual :
    CompactSpace G ↔ DiscreteTopology (PontryaginDual G) := by
  constructor
  · intro h
    infer_instance
  · intro h
    exact (isClosedEmbedding_pontryaginDual_eval (G := G)).compactSpace

end Pontryagin

section Fourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

local instance : MeasurableSpace (PontryaginDual G) := borel _

variable (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- Paper: (D.1.1.4), p. 981. Evaluate the Fourier transform by integrating against
the complex conjugate of a character. -/
def lcaFourier (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ x, f x * star (χ x : ℂ) ∂μ

-- Retain the existing signature, including the unused integrability hypothesis.
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Paper: (D.1.1.4), p. 981. At the trivial character the transform is the integral
of the original function. -/
theorem lcaFourier_one (f : G → ℂ) (hf : Integrable f μ) :
    lcaFourier μ f 1 = ∫ x, f x ∂μ := by
  simp [lcaFourier, PontryaginDual.one_apply]

/-- Paper: (D.1.1.5), p. 981. Multiplicative convolution integrates the product with
the left translate of the second function. -/
def lcaConvolution (μ : Measure G) (f g : G → ℂ) (x : G) : ℂ :=
  ∫ y, f y * g (y⁻¹ * x) ∂μ

/-- Paper: (D.1.1.5), p. 981. Convolution on a one-point group is multiplication
scaled by its total Haar mass. -/
theorem lcaConvolution_subsingleton [Subsingleton G] (f g : G → ℂ) (x : G) :
    lcaConvolution μ f g x = (μ univ).toReal * f x * g x := by
  unfold lcaConvolution
  calc
    (∫ y, f y * g (y⁻¹ * x) ∂μ) = ∫ _ : G, f x * g x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y ↦ by
        change f y * g (y⁻¹ * x) = f x * g x
        rw [Subsingleton.elim y x, Subsingleton.elim (x⁻¹ * x) x]
    _ = (μ univ).toReal * f x * g x := by
      simp only [integral_const, measureReal_def, Complex.real_smul, mul_assoc]

open scoped Pointwise in
/-- A product-measurable representative for the convolution kernel, carried on a
rectangle with σ-finite sides. The two sectionwise identities avoid any measurability
assumption on multiplication for the product σ-algebra. -/
private theorem lcaConvolution_kernel {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∃ (S : Set G) (k : G × G → ℂ), SigmaFinite (μ.restrict S) ∧ StronglyMeasurable k ∧
      Function.support k ⊆ S ×ˢ S ∧
      (∀ x, ∀ᵐ y ∂μ, k (x, y) = f y * g (y⁻¹ * x)) ∧
      (∀ᵐ y ∂μ, ∀ᵐ x ∂μ, k (x, y) = f y * g (y⁻¹ * x)) := by
  obtain ⟨F, hF, cF, tF⟩ := exists_tendsto_ae_compactSupport hf
  obtain ⟨H, hH, cH, tH⟩ := exists_tendsto_ae_compactSupport hg
  let K n := tsupport (F n) ∪ tsupport (F n) * tsupport (H n)
  have hK (n) : IsCompact (K n) := (hF n).isCompact.union ((hF n).isCompact.mul (hH n).isCompact)
  let S := ⋃ n, K n
  have hS : MeasurableSet S := MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet
  have hσ : SigmaFinite (μ.restrict S) := by
    refine ⟨⟨⟨fun n ↦ K n ∪ Sᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply ((hK n).isClosed.measurableSet.union hS.compl),
        union_inter_distrib_right, compl_inter_self, union_empty]
      exact (measure_mono inter_subset_left).trans_lt (hK n).measure_lt_top
    · rw [← iUnion_union]
      exact union_compl_self S
  let P (n : ℕ) (p : G × G) := F n p.2 * H n (p.2⁻¹ * p.1)
  have hP (n) : Function.support (P n) ⊆ K n ×ˢ K n := by
    rintro ⟨x, y⟩ hp
    have hfy := subset_tsupport (F n) ((mul_ne_zero_iff.mp hp).1)
    have hgy := subset_tsupport (H n) ((mul_ne_zero_iff.mp hp).2)
    exact ⟨Or.inr ⟨y, hfy, y⁻¹ * x, hgy, mul_inv_cancel_left y x⟩, Or.inl hfy⟩
  have mP (n) : StronglyMeasurable (P n) := by
    have hcompact : HasCompactSupport (P n) := HasCompactSupport.intro ((hK n).prod (hK n))
      (fun p hp ↦ Function.notMem_support.mp (fun h ↦ hp (hP n h)))
    exact hcompact.stronglyMeasurable_of_prod ((cF n).comp continuous_snd |>.mul
      ((cH n).comp (continuous_snd.inv.mul continuous_fst)))
  let k (p : G × G) := limUnder atTop (fun n ↦ P n p)
  refine ⟨S, k, hσ, StronglyMeasurable.limUnder mP, ?_, ?_, ?_⟩
  · intro p hp
    by_contra h
    have hz (n) : P n p = 0 := Function.notMem_support.mp fun hn ↦
      h ⟨mem_iUnion.mpr ⟨n, (hP n hn).1⟩, mem_iUnion.mpr ⟨n, (hP n hn).2⟩⟩
    have ht : Tendsto (fun n ↦ P n p) atTop (𝓝 0) := by
      simp only [hz]
      exact tendsto_const_nhds
    exact hp ht.limUnder_eq
  · intro x
    have hmp := (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
    filter_upwards [tF, hmp.quasiMeasurePreserving.tendsto_ae.eventually tH] with y hy hy'
    exact (hy.mul hy').limUnder_eq
  · filter_upwards [tF] with y hy
    have hmp := measurePreserving_mul_left μ y⁻¹
    filter_upwards [hmp.quasiMeasurePreserving.tendsto_ae.eventually tH] with x hx
    exact (hy.mul hx).limUnder_eq

/-- Paper: (D.1.1.5)–(D.1.1.6), p. 981. The fibre integrals of two L¹ functions
exist almost everywhere and their convolution is L¹ with the product norm bound. -/
theorem lcaConvolution_integrable {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∀ᵐ x ∂μ, Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ) ∧
      Integrable (lcaConvolution μ f g) μ ∧
      eLpNorm (lcaConvolution μ f g) 1 μ ≤ eLpNorm f 1 μ * eLpNorm g 1 μ := by
  obtain ⟨S, k, hσ, hk, hs, hrow, hcol⟩ := lcaConvolution_kernel μ hf hg
  have hzero (p : G × G) (hp : p ∉ S ×ˢ S) : k p = 0 :=
    Function.notMem_support.mp fun h ↦ hp (hs h)
  let N (x : G) := ∫⁻ y in S, ‖k (x, y)‖ₑ ∂μ
  have hN : Measurable N := hk.eNorm.lintegral_prod_right'
  have hfull (x) : N x = ∫⁻ y, ‖k (x, y)‖ₑ ∂μ := by
    apply setLIntegral_eq_of_support_subset
    intro y hy
    by_contra h
    exact hy (by simp [hzero (x, y) (fun hp ↦ h hp.2)])
  have hconv (x) : (∫ y in S, k (x, y) ∂μ) = lcaConvolution μ f g x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ hzero (x, y) (fun hp ↦ hy hp.2))).trans (integral_congr_ae (hrow x))
  have hm : StronglyMeasurable (lcaConvolution μ f g) := (funext hconv) ▸ hk.integral_prod_right'
  -- Tonelli applies on the supporting rectangle, even when Haar measure on G is not σ-finite.
  have hbound : ∫⁻ x, N x ∂μ ≤ eLpNorm f 1 μ * eLpNorm g 1 μ := calc
    _ = ∫⁻ x in S, N x ∂μ := by
      symm
      apply setLIntegral_eq_of_support_subset
      intro x hx
      by_contra h
      exact hx (by simp [N, fun y ↦ hzero (x, y) (fun hp ↦ h hp.1)])
    _ = ∫⁻ y in S, ∫⁻ x in S, ‖k (x, y)‖ₑ ∂μ ∂μ := lintegral_lintegral_swap hk.eNorm.aemeasurable
    _ ≤ ∫⁻ y, ∫⁻ x, ‖k (x, y)‖ₑ ∂μ ∂μ :=
      lintegral_mono' Measure.restrict_le_self fun y ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ‖f y‖ₑ * eLpNorm g 1 μ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hcol] with y hy
      calc
        _ = ∫⁻ x, ‖f y‖ₑ * ‖g (y⁻¹ * x)‖ₑ ∂μ := lintegral_congr_ae <|
          hy.mono fun x hx ↦ by rw [hx, eNorm_mul]
        _ = _ := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_mul_left_eq_self (fun z ↦ ‖g z‖ₑ),
            eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    _ = _ := by
      rw [lintegral_mul_const'' _ hf.aestronglyMeasurable.eNorm,
        eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  have hfin := hbound.trans_lt (ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hf)
    (memLp_one_iff_integrable.2 hg))
  have hle : ∫⁻ x, ‖lcaConvolution μ f g x‖ₑ ∂μ ≤ ∫⁻ x, N x ∂μ :=
    lintegral_mono fun x ↦ hconv x ▸ eNorm_integral_le_lintegral_eNorm _
  refine ⟨?_, ⟨hm.aestronglyMeasurable, hle.trans_lt hfin⟩, ?_⟩
  · filter_upwards [ae_lt_top hN hfin.ne] with x hx
    have hInt : Integrable (fun y ↦ k (x, y)) μ :=
      ⟨(hk.comp_measurable measurable_prodMk_left).aestronglyMeasurable, (hfull x).symm.trans_lt hx⟩
    exact hInt.congr (hrow x)
  · rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    exact hle.trans hbound

/-- Paper: (D.1.1.5), p. 981. The convolution product of two L¹ classes is the
class of the integral convolution of their representatives. -/
def lcaConvolutionL1 (f g : Lp ℂ 1 μ) : Lp ℂ 1 μ :=
  Integrable.toL1 (lcaConvolution μ f g)
    (lcaConvolution_integrable μ (L1.integrable_coeFn f) (L1.integrable_coeFn g)).2.1

/-- Paper: (D.1.1.5), p. 981. For any integrable representatives, the L¹ product
agrees almost everywhere with the integral convolution of those representatives. -/
theorem lcaConvolutionL1_toL1 {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ⇑(lcaConvolutionL1 μ (hf.toL1 f) (hg.toL1 g)) =ᵐ[μ] lcaConvolution μ f g := by
  calc
    _ =ᵐ[μ] lcaConvolution μ (hf.toL1 f) (hg.toL1 g) := Integrable.coeFn_toL1 _
    _ =ᵐ[μ] lcaConvolution μ f g := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      apply integral_congr_ae
      have hpres := (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
      filter_upwards [hf.coeFn_toL1, hpres.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toL1]
        with y hy hz
      exact congrArg₂ (· * ·) hy hz

/-- Paper: Paragraph after (D.1.1.6), p. 981. Convolution on L¹ is complex bilinear. -/
theorem lcaConvolutionL1_isBilinearMap : IsBilinearMap ℂ (lcaConvolutionL1 μ) := by
  have hInt (f g : Lp ℂ 1 μ) :=
    lcaConvolution_integrable μ (L1.integrable_coeFn f) (L1.integrable_coeFn g)
  have hcoe (f g : Lp ℂ 1 μ) : ⇑(lcaConvolutionL1 μ f g) =ᵐ[μ] lcaConvolution μ f g :=
    (hInt f g).2.1.coeFn_toL1
  have hrep (f g : Lp ℂ 1 μ) {F H : G → ℂ} (hF : ⇑f =ᵐ[μ] F) (hH : ⇑g =ᵐ[μ] H) :
      ⇑(lcaConvolutionL1 μ f g) =ᵐ[μ] lcaConvolution μ F H := by
    refine (hcoe f g).trans (.of_forall fun x ↦ ?_)
    have hmp := (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
    exact integral_congr_ae (hF.mul (hmp.quasiMeasurePreserving.ae_eq_comp hH))
  constructor
  · intro f₁ f₂ g
    apply Lp.ext
    filter_upwards [hrep (f₁ + f₂) g (Lp.coeFn_add f₁ f₂) EventuallyEq.rfl,
      (Lp.coeFn_add _ _).trans ((hcoe f₁ g).add (hcoe f₂ g)),
      (hInt f₁ g).1, (hInt f₂ g).1] with x hleft hright h₁ h₂
    rw [hleft, hright]
    simpa only [lcaConvolution, Pi.add_apply, add_mul] using integral_add h₁ h₂
  · intro c f g
    apply Lp.ext
    filter_upwards [hrep (c • f) g (Lp.coeFn_smul c f) EventuallyEq.rfl,
      (Lp.coeFn_smul c _).trans ((hcoe f g).const_smul c)] with x hleft hright
    rw [hleft, hright]
    simp only [lcaConvolution, Pi.smul_apply, smul_mul_assoc, integral_smul]
  · intro f g₁ g₂
    apply Lp.ext
    filter_upwards [hrep f (g₁ + g₂) EventuallyEq.rfl (Lp.coeFn_add g₁ g₂),
      (Lp.coeFn_add _ _).trans ((hcoe f g₁).add (hcoe f g₂)),
      (hInt f g₁).1, (hInt f g₂).1] with x hleft hright h₁ h₂
    rw [hleft, hright]
    simpa only [lcaConvolution, Pi.add_apply, mul_add] using integral_add h₁ h₂
  · intro c f g
    apply Lp.ext
    filter_upwards [hrep f (c • g) EventuallyEq.rfl (Lp.coeFn_smul c g),
      (Lp.coeFn_smul c _).trans ((hcoe f g).const_smul c)] with x hleft hright
    rw [hleft, hright]
    simp only [lcaConvolution, Pi.smul_apply, mul_smul_comm, integral_smul]

/-- Integral convolution agrees almost everywhere with the product of the classes. -/
private theorem lcaConvolutionL1_assoc_ae {f g : G → ℂ} {F H : Lp ℂ 1 μ}
    (hf : ⇑F =ᵐ[μ] f) (hg : ⇑H =ᵐ[μ] g) :
    ⇑(lcaConvolutionL1 μ F H) =ᵐ[μ] lcaConvolution μ f g := by
  have h := (lcaConvolution_integrable μ (L1.integrable_coeFn F)
    (L1.integrable_coeFn H)).2.1
  exact h.coeFn_toL1.trans (Eventually.of_forall fun x ↦ by
    apply integral_congr_ae
    have hm := (measurePreserving_mul_right μ x).comp (Measure.measurePreserving_inv μ)
    exact hf.mul (hm.quasiMeasurePreserving.ae_eq_comp hg))

/-- Fubini and a left translation give pointwise associativity on compactly supported inputs. -/
private theorem lcaConvolutionL1_assoc_compact (f g h : CompactlySupportedContinuousMap G ℂ) (x : G) :
    lcaConvolution μ (lcaConvolution μ f g) h x =
      lcaConvolution μ f (lcaConvolution μ g h) x := by
  let k (t y : G) := f y * g (y⁻¹ * t) * h (t⁻¹ * x)
  have hc : Continuous (Function.uncurry k) := by
    change Continuous (fun p : G × G ↦ f p.2 * g (p.2⁻¹ * p.1) * h (p.1⁻¹ * x))
    fun_prop
  have hs : HasCompactSupport (Function.uncurry k) := by
    refine HasCompactSupport.intro ((f.hasCompactSupport.isCompact.mul
      g.hasCompactSupport.isCompact).prod f.hasCompactSupport.isCompact) ?_
    intro p hp
    contrapose! hp
    change f p.2 * g (p.2⁻¹ * p.1) * h (p.1⁻¹ * x) ≠ 0 at hp
    obtain ⟨hfy, hgy⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1
    have hf := subset_tsupport f hfy
    have hg := subset_tsupport g hgy
    exact ⟨⟨p.2, hf, p.2⁻¹ * p.1, hg, mul_inv_cancel_left _ _⟩, hf⟩
  calc
    _ = ∫ t, ∫ y, k t y ∂μ ∂μ := by
      simp only [lcaConvolution, k, integral_mul_const]
    _ = ∫ y, ∫ t, k t y ∂μ ∂μ := integral_integral_swap_of_hasCompactSupport hc hs
    _ = _ := by
      simp only [lcaConvolution, ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun y ↦ ?_
      change (∫ t, k t y ∂μ) = ∫ z, f y * (g z * h (z⁻¹ * (y⁻¹ * x))) ∂μ
      rw [← integral_mul_left_eq_self (μ := μ) (k · y) y]
      simp only [k, inv_mul_cancel_left, mul_inv_rev, mul_assoc]

/-- The product bound controls the change in convolution under changes in both inputs. -/
private theorem lcaConvolutionL1_assoc_continuous :
    Continuous (fun p : Lp ℂ 1 μ × Lp ℂ 1 μ ↦ lcaConvolutionL1 μ p.1 p.2) := by
  let conv := lcaConvolutionL1 μ
  have hint (a b : Lp ℂ 1 μ) :=
    lcaConvolution_integrable μ (L1.integrable_coeFn a) (L1.integrable_coeFn b)
  have hnorm (a b : Lp ℂ 1 μ) : ‖conv a b‖ ≤ ‖a‖ * ‖b‖ := by
    have hcoe := lcaConvolutionL1_assoc_ae μ (F := a) (H := b) EventuallyEq.rfl EventuallyEq.rfl
    change ‖lcaConvolutionL1 μ a b‖ ≤ ‖a‖ * ‖b‖
    rw [Lp.norm_def (lcaConvolutionL1 μ a b), Lp.norm_def a, Lp.norm_def b,
      eLpNorm_congr_ae hcoe, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top a) (Lp.eLpNorm_ne_top b))
      (hint a b).2.2
  have hsub (a b c d : Lp ℂ 1 μ) :
      conv a b - conv c d = conv (a - c) b + conv c (b - d) := by
    apply Lp.ext
    have hleft := (Lp.coeFn_sub (conv a b) (conv c d)).trans
      ((lcaConvolutionL1_assoc_ae μ (F := a) (H := b) EventuallyEq.rfl EventuallyEq.rfl).sub
        (lcaConvolutionL1_assoc_ae μ (F := c) (H := d) EventuallyEq.rfl EventuallyEq.rfl))
    have hright := (Lp.coeFn_add (conv (a - c) b) (conv c (b - d))).trans
      ((lcaConvolutionL1_assoc_ae μ (Lp.coeFn_sub a c) (H := b) EventuallyEq.rfl).add
        (lcaConvolutionL1_assoc_ae μ (F := c) EventuallyEq.rfl (Lp.coeFn_sub b d)))
    refine hleft.trans (EventuallyEq.trans ?_ hright.symm)
    filter_upwards [(hint a b).1, (hint c d).1, (hint c b).1] with x hab hcd hcb
    simp only [Pi.sub_apply, Pi.add_apply, lcaConvolution, sub_mul, mul_sub,
      integral_sub hab hcb, integral_sub hcb hcd]
    abel
  apply continuous_iff_continuousAt.mpr
  intro p
  let bound (q : Lp ℂ 1 μ × Lp ℂ 1 μ) := ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖
  have hbound : Continuous bound := by fun_prop
  have hzero : Tendsto bound (𝓝 p) (𝓝 0) := by
    have hz : bound p = 0 := by simp [bound]
    rw [← hz]
    exact hbound.continuousAt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hzero
  change ‖conv q.1 q.2 - conv p.1 p.2‖ ≤ bound q
  rw [hsub]
  exact (norm_add_le _ _).trans (add_le_add (hnorm _ _) (hnorm _ _))

/-- Paper: Paragraph after (D.1.1.6), p. 981. The convolution product on L¹ is associative. -/
theorem lcaConvolutionL1_assoc (f g h : Lp ℂ 1 μ) :
    lcaConvolutionL1 μ (lcaConvolutionL1 μ f g) h =
      lcaConvolutionL1 μ f (lcaConvolutionL1 μ g h) := by
  let A (v : CompactlySupportedContinuousMap G ℂ) : Lp ℂ 1 μ :=
    (v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).toL1 v
  have hA : DenseRange A := by
    apply EMetric.dense_iff.mpr
    intro u ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨v, hv, hvc, hvs⟩ := exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top
      (Lp.memLp u) hδ.ne'
    let w : CompactlySupportedContinuousMap G ℂ := ⟨⟨v, hvc⟩, hvs⟩
    refine ⟨A w, ?_, ⟨w, rfl⟩⟩
    change edist (A w) u < ε
    rw [edist_comm, Lp.edist_def,
      eLpNorm_congr_ae (EventuallyEq.rfl.sub (Integrable.coeFn_toL1 _))]
    exact hv.trans_lt hδε
  have hc := lcaConvolutionL1_assoc_continuous μ
  refine isClosed_property3 (p := fun a b c ↦
    lcaConvolutionL1 μ (lcaConvolutionL1 μ a b) c =
      lcaConvolutionL1 μ a (lcaConvolutionL1 μ b c)) hA ?_ ?_ f g h
  · exact isClosed_eq
      (hc.comp ((hc.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))
      (hc.comp (continuous_fst.prodMk (hc.comp continuous_snd)))
  · intro a b c
    apply Lp.ext
    have hrep (v : CompactlySupportedContinuousMap G ℂ) : ⇑(A v) =ᵐ[μ] ⇑v :=
      Integrable.coeFn_toL1 _
    have hab := lcaConvolutionL1_assoc_ae μ (hrep a) (hrep b)
    have hbc := lcaConvolutionL1_assoc_ae μ (hrep b) (hrep c)
    have hassoc : lcaConvolution μ (lcaConvolution μ a b) c =ᵐ[μ]
        lcaConvolution μ a (lcaConvolution μ b c) :=
      Eventually.of_forall (lcaConvolutionL1_assoc_compact μ a b c)
    exact (lcaConvolutionL1_assoc_ae μ hab (hrep c)).trans
      (hassoc.trans (lcaConvolutionL1_assoc_ae μ (hrep a) hbc).symm)

/-- Paper: Paragraph after (D.1.1.6), p. 981. The convolution product on L¹ is commutative. -/
theorem lcaConvolutionL1_comm (f g : Lp ℂ 1 μ) :
    lcaConvolutionL1 μ f g = lcaConvolutionL1 μ g f := by
  apply Lp.ext
  have hcoe (a b : Lp ℂ 1 μ) : ⇑(lcaConvolutionL1 μ a b) =ᵐ[μ] lcaConvolution μ a b :=
    Integrable.coeFn_toL1 _
  filter_upwards [hcoe f g, hcoe g f] with x hfg hgf
  rw [hfg, hgf]
  change (∫ y, f y * g (y⁻¹ * x) ∂μ) = ∫ y, g y * f (y⁻¹ * x) ∂μ
  rw [← integral_div_left_eq_self (fun y ↦ g y * f (y⁻¹ * x)) μ x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [inv_mul_eq_div, div_div_cancel, mul_comm (f y)]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.Regular] in
/-- Multiplication by a conjugated character preserves integrability. -/
theorem integrable_fourierIntegrand {f : G → ℂ} (hf : Integrable f μ)
    (χ : PontryaginDual G) : Integrable (fun x ↦ f x * star (χ x : ℂ)) μ := by
  exact hf.mul_bdd (c := 1) ((continuous_subtype_val.comp χ.continuous).star.aestronglyMeasurable)
    (.of_forall fun x ↦ by simp)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
    [μ.IsHaarMeasure] [μ.Regular] in
/-- The Fourier integral is bounded by the integral of the absolute value. -/
theorem norm_lcaFourier_le_integral_norm (f : G → ℂ) (χ : PontryaginDual G) :
    ‖lcaFourier μ f χ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
  simpa only [lcaFourier, norm_mul, norm_star, Circle.norm_coe, mul_one] using
    norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x * star (χ x : ℂ))

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
/-- Uniform convergence of characters on compact sets controls the integral, since
the integral of the norm of an L¹ function outside a suitable compact set is small. -/
theorem continuous_lcaFourier {f : G → ℂ} (hf : Integrable f μ) :
    Continuous (lcaFourier μ f) := by
  rw [continuous_iff_continuousAt]
  intro ψ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, -, hK, hTail⟩ := exists_isCompact_integral_norm_sdiff_lt hf
    MeasurableSet.univ (show 0 < ε / 4 by positivity)
  rw [← compl_eq_univ_sdiff] at hTail
  let I := ∫ x, ‖f x‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let δ := ε / 2 / (I + 1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  let d (p : PontryaginDual G × G) : ℂ := star (p.1 p.2 : ℂ) - star (ψ p.2 : ℂ)
  have he : Continuous (fun p : PontryaginDual G × G ↦ p.1 p.2) :=
    (continuous_eval (F := C(G, Circle))).comp
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_fst).prodMk continuous_snd)
  have hd : Continuous d := (continuous_subtype_val.comp he).star.sub
    ((continuous_subtype_val.comp ψ.continuous).comp continuous_snd).star
  have hNear : ∀ᶠ χ in 𝓝 ψ, ∀ x ∈ K, ‖d (χ, x)‖ < δ :=
    hK.eventually_forall_of_forall_eventually fun x _ ↦
      (isOpen_lt hd.norm continuous_const).mem_nhds (by simpa [d] using hδ)
  filter_upwards [hNear] with χ hχ
  let q (x : G) := f x * d (χ, x)
  have hq : Integrable q μ := by
    refine ((integrable_fourierIntegrand μ hf χ).sub
      (integrable_fourierIntegrand μ hf ψ)).congr (.of_forall fun x ↦ ?_)
    change f x * star (χ x : ℂ) - f x * star (ψ x : ℂ) =
      f x * (star (χ x : ℂ) - star (ψ x : ℂ))
    exact (mul_sub _ _ _).symm
  have hOn : ‖∫ x in K, q x ∂μ‖ ≤ ε / 2 := by
    have hBound := norm_integral_le_of_norm_le (μ := μ.restrict K) (f := q)
      (hf.norm.const_mul δ).integrableOn
      ((ae_restrict_mem hK.isClosed.measurableSet).mono fun x hx ↦ by
        change ‖f x * d (χ, x)‖ ≤ _
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hχ x hx).le (norm_nonneg _))
    rw [integral_const_mul] at hBound
    refine hBound.trans ((mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hf.norm (.of_forall fun _ ↦ norm_nonneg _)) hδ.le).trans ?_)
    calc
      δ * I ≤ δ * (I + 1) := by gcongr; linarith
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  have hOff : ‖∫ x in Kᶜ, q x ∂μ‖ < ε / 2 := by
    have hBound := norm_integral_le_of_norm_le (μ := μ.restrict Kᶜ) (f := q)
      (hf.norm.const_mul 2).integrableOn (.of_forall fun x ↦ by
        change ‖f x * d (χ, x)‖ ≤ _
        rw [norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        simp [one_add_one_eq_two])
    rw [integral_const_mul] at hBound
    exact hBound.trans_lt (by linarith)
  have hEq : (∫ x, q x ∂μ) = lcaFourier μ f χ - lcaFourier μ f ψ := by
    simp only [q, d, lcaFourier, mul_sub]
    exact integral_sub (integrable_fourierIntegrand μ hf χ) (integrable_fourierIntegrand μ hf ψ)
  rw [dist_eq_norm, ← hEq, ← integral_add_compl hK.isClosed.measurableSet hq]
  exact (norm_add_le _ _).trans_lt (by linarith)

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
/-- Left translation multiplies the Fourier transform by the corresponding character value. -/
theorem lcaFourier_translate (f : G → ℂ) (a : G) (χ : PontryaginDual G) :
    lcaFourier μ (fun x ↦ f (a * x)) χ = (χ a : ℂ) * lcaFourier μ f χ := by
  have hUnit : (χ a : ℂ) * star (χ a : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  unfold lcaFourier
  rw [← integral_mul_left_eq_self (μ := μ) (fun x ↦ f x * star (χ x : ℂ)) a,
    ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change f (a * x) * star (χ x : ℂ) =
      (χ a : ℂ) * (f (a * x) * star (χ (a * x) : ℂ))
    have hMul : (χ (a * x) : ℂ) = (χ a : ℂ) * (χ x : ℂ) := by
      simp only [map_mul, Circle.coe_mul]
    rw [hMul, star_mul]
    symm
    calc
      _ = ((χ a : ℂ) * star (χ a : ℂ)) * (f (a * x) * star (χ x : ℂ)) := by ring
      _ = _ := by rw [hUnit, one_mul]

omit [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
/-- A small L¹ translation difference bounds the transform times the displacement
of the character at the translating element. -/
private theorem norm_mul_lcaFourier_le_translation {f : G → ℂ} (hf : Integrable f μ)
    (a : G) (χ : PontryaginDual G) :
    ‖(χ a : ℂ) - 1‖ * ‖lcaFourier μ f χ‖ ≤
      ‖Lp.compMeasurePreserving (a * ·) (measurePreserving_mul_left μ a)
        ((memLp_one_iff_integrable.mpr hf).toLp f) - (memLp_one_iff_integrable.mpr hf).toLp f‖ := by
  let f₁ := (memLp_one_iff_integrable.mpr hf).toLp f
  let T := Lp.compMeasurePreserving (a * ·) (measurePreserving_mul_left μ a) f₁
  have hF : (f₁ : G → ℂ) =ᵐ[μ] f := MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf)
  have hT : (T : G → ℂ) =ᵐ[μ] fun x ↦ f (a * x) :=
    (Lp.coeFn_compMeasurePreserving f₁ _).trans
      ((measurePreserving_mul_left μ a).quasiMeasurePreserving.ae_eq_comp hF)
  have hDiff : ((T - f₁ : Lp ℂ 1 μ) : G → ℂ) =ᵐ[μ] fun x ↦ f (a * x) - f x :=
    (Lp.coeFn_sub T f₁).trans (hT.sub hF)
  have hTransform : lcaFourier μ (T - f₁ : Lp ℂ 1 μ) χ =
      ((χ a : ℂ) - 1) * lcaFourier μ f χ := by
    unfold lcaFourier at *
    calc
      _ = ∫ x, (f (a * x) - f x) * star (χ x : ℂ) ∂μ :=
        integral_congr_ae (hDiff.mono fun x hx ↦ by rw [hx])
      _ = (∫ x, f (a * x) * star (χ x : ℂ) ∂μ) -
          ∫ x, f x * star (χ x : ℂ) ∂μ := by
        simp_rw [sub_mul]
        exact integral_sub
          (integrable_fourierIntegrand μ
            ((measurePreserving_mul_left μ a).integrable_comp_of_integrable hf) χ) (integrable_fourierIntegrand μ hf χ)
      _ = _ := by
        rw [sub_mul, one_mul]
        exact congrArg (· - _) (lcaFourier_translate μ f a χ)
  rw [← norm_mul, ← hTransform, L1.norm_eq_integral_norm (T - f₁)]
  exact norm_lcaFourier_le_integral_norm μ _ χ

/-- Paper: Lemma D.1.1.2(1), p. 981. The Fourier transform of an L¹ function
is continuous and vanishes at infinity on the dual group. -/
theorem lcaFourier_zeroAtInfty {f : G → ℂ} (hf : Integrable f μ) :
    ∃ F : C₀(PontryaginDual G, ℂ), ∀ χ, F χ = lcaFourier μ f χ := by
  refine ⟨⟨⟨lcaFourier μ f, continuous_lcaFourier μ hf⟩, ?_⟩, fun _ ↦ rfl⟩
  apply NormedAddGroup.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r, hr, hPolar⟩ := exists_isCompact_pontryaginDual_polar (G := G)
  let f₁ := (memLp_one_iff_integrable.mpr hf).toLp f
  let T (a : G) := Lp.compMeasurePreserving (a * ·) (measurePreserving_mul_left μ a) f₁
  have hc : Continuous T := by
    have hMul : Continuous fun a : G ↦ ContinuousMap.mulLeft (X := G) a :=
      (ContinuousMap.curry
        ⟨fun p : G × G ↦ p.1 * p.2, continuous_mul⟩).continuous
    exact continuous_const.compMeasurePreservingLp hMul _ ENNReal.one_ne_top
  have hOne : T 1 = f₁ := by
    apply Lp.ext
    simpa [T, Function.comp_def] using
      Lp.coeFn_compMeasurePreserving f₁ (measurePreserving_mul_left μ (1 : G))
  let U := {a | ‖T a - f₁‖ < r * ε}
  have hU : U ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds
      (by
        change ‖T 1 - f₁‖ < r * ε
        rw [hOne, sub_self, norm_zero]
        exact mul_pos hr hε)
  refine mem_cocompact.mpr ⟨_, hPolar U hU, fun χ hχ ↦ ?_⟩
  have hOut : ¬ ∀ a ∈ U, χ a ∈ Metric.closedBall 1 r := hχ
  push Not at hOut
  obtain ⟨a, ha, hFar⟩ := hOut
  have hDist : r ≤ ‖(χ a : ℂ) - 1‖ := by
    have hd : r < dist (χ a) 1 := lt_of_not_ge hFar
    change r < dist (χ a : ℂ) ((1 : Circle) : ℂ) at hd
    simpa only [Circle.coe_one, dist_eq_norm] using hd.le
  have hle := norm_mul_lcaFourier_le_translation μ hf a χ
  change _ ≤ ‖T a - f₁‖ at hle
  change ‖T a - f₁‖ < r * ε at ha
  exact (mul_lt_mul_iff_of_pos_left hr).mp
    ((mul_le_mul_of_nonneg_right hDist (norm_nonneg _)).trans_lt (hle.trans_lt ha))

omit [μ.IsHaarMeasure] in
/-- An integrable function whose Fourier transform is zero vanishes almost everywhere. -/
theorem ae_eq_zero_of_lcaFourier_eq_zero {f : G → ℂ} (hf : Integrable f μ)
    (h : ∀ χ, lcaFourier μ f χ = 0) : f =ᵐ[μ] 0 := by
  let e (x : G) : PontryaginDual G →* Circle :=
    { toFun := fun χ ↦ χ x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hInj : Function.Injective e := fun _ _ hEq ↦
    pontryaginDual_pairing_separates.1 (funext (DFunLike.congr_fun hEq))
  refine ae_eq_zero_of_integral_mul_circle_eq_zero e (fun χ ↦ χ.continuous) hInj hf ?_
  intro χ
  have hinv (x : G) : star (χ⁻¹ x : ℂ) = (χ x : ℂ) := by
    change star (((χ x)⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
  change (∫ x, f x * (χ x : ℂ) ∂μ) = 0
  simpa only [lcaFourier, hinv] using h χ⁻¹

/-- Paper: Lemma D.1.1.2(2), p. 981. The integral formula gives an injective
complex-linear map on L¹ equivalence classes with operator norm at most one. -/
theorem lcaFourier_L1 :
    ∃ F : Lp ℂ 1 μ →ₗ[ℂ] C₀(PontryaginDual G, ℂ),
      (∀ f χ, F f χ = lcaFourier μ (f : G → ℂ) χ) ∧
      Function.Injective F ∧ ∀ f, ‖F f‖ ≤ ‖f‖ := by
  choose transform hTransform using fun f : Lp ℂ 1 μ ↦
    lcaFourier_zeroAtInfty μ (L1.integrable_coeFn f)
  let F : Lp ℂ 1 μ →ₗ[ℂ] C₀(PontryaginDual G, ℂ) :=
    { toFun := transform
      map_add' f g := ZeroAtInftyContinuousMap.ext fun χ ↦ by
        change transform (f + g) χ = transform f χ + transform g χ
        rw [hTransform, hTransform, hTransform]
        unfold lcaFourier
        calc
          _ = ∫ x, (f x + g x) * star (χ x : ℂ) ∂μ :=
            integral_congr_ae ((Lp.coeFn_add f g).mono fun x hx ↦ by rw [hx]; rfl)
          _ = _ := by
            simp_rw [add_mul]
            exact integral_add (integrable_fourierIntegrand μ (L1.integrable_coeFn f) χ)
              (integrable_fourierIntegrand μ (L1.integrable_coeFn g) χ)
      map_smul' c f := ZeroAtInftyContinuousMap.ext fun χ ↦ by
        change transform (c • f) χ = c • transform f χ
        rw [hTransform, hTransform]
        unfold lcaFourier
        calc
          _ = ∫ x, c • (f x * star (χ x : ℂ)) ∂μ :=
            integral_congr_ae ((Lp.coeFn_smul c f).mono fun x hx ↦ by
              rw [hx]
              exact smul_mul_assoc c (f x) _)
          _ = _ := integral_smul c _ }
  refine ⟨F, hTransform, LinearMap.ker_eq_bot.mp ?_, fun f ↦ ?_⟩
  · apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hZero (χ : PontryaginDual G) : lcaFourier μ (f : G → ℂ) χ = 0 := by
      rw [← hTransform f χ]
      exact DFunLike.congr_fun hf χ
    exact Lp.ext ((ae_eq_zero_of_lcaFourier_eq_zero μ (L1.integrable_coeFn f) hZero).trans
      (Lp.coeFn_zero ℂ 1 μ).symm)
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro χ
    change ‖transform f χ‖ ≤ ‖f‖
    rw [hTransform, L1.norm_eq_integral_norm]
    exact norm_lcaFourier_le_integral_norm μ _ χ

/-- Each fibre of an `L²` convolution is integrable, with the Cauchy–Schwarz bound. -/
lemma integrable_lcaConvolution_L2 {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (x : G) :
    Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ ∧
      ‖lcaConvolution μ f g x‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hpres : MeasurePreserving (fun y : G ↦ x / y) μ μ :=
    Measure.measurePreserving_div_left μ x
  have hfun : (fun y ↦ g (y⁻¹ * x)) = g ∘ fun y ↦ x / y := by
    ext y
    simp [div_eq_mul_inv, mul_comm]
  have hg' : MemLp (fun y ↦ g (y⁻¹ * x)) 2 μ := hfun ▸ hg.comp_measurePreserving hpres
  have hnorm : eLpNorm (fun y ↦ g (y⁻¹ * x)) 2 μ = eLpNorm g 2 μ := by
    rw [hfun]
    exact eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hpres
  have hmul : MemLp (fun y ↦ f y * g (y⁻¹ * x)) 1 μ := hf.mul hg'
  have hint : Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ := memLp_one_iff_integrable.mp hmul
  have hprod : eLpNorm (fun y ↦ f y * g (y⁻¹ * x)) 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    have hsmul := eLpNorm_smul_le_mul_eLpNorm (μ := μ) (p := 2) (q := 2) (r := 1)
      (φ := f) (f := fun y ↦ g (y⁻¹ * x)) hf.aestronglyMeasurable hg'.aestronglyMeasurable
    have hEq : (fun y ↦ f y * g (y⁻¹ * x)) = f • fun y ↦ g (y⁻¹ * x) := by
      ext y
      simp [smul_eq_mul]
    simpa [hEq, hnorm] using hsmul
  refine ⟨hint, ?_⟩
  have hfin : eLpNorm f 2 μ * eLpNorm g 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  have hI : ‖∫ y, f y * g (y⁻¹ * x) ∂μ‖ₑ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    calc
      ‖∫ y, f y * g (y⁻¹ * x) ∂μ‖ₑ
          ≤ ∫⁻ y, ‖f y * g (y⁻¹ * x)‖ₑ ∂μ :=
            eNorm_integral_le_lintegral_eNorm (fun y ↦ f y * g (y⁻¹ * x))
      _ ≤ eLpNorm (fun y ↦ f y * g (y⁻¹ * x)) 1 μ := lintegral_eNorm_le_eLpNorm_one
      _ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := hprod
  simpa [lcaConvolution, toReal_eNorm', ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hI

/-- Translation in `L²` makes the convolution of two `L²` functions continuous. -/
lemma continuous_lcaConvolution_L2 {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Continuous (lcaConvolution μ f g) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let gInv : G → ℂ := fun y ↦ g y⁻¹
  have hgInv : MemLp gInv 2 μ := hg.comp_measurePreserving (Measure.measurePreserving_inv μ)
  let F : Lp ℂ 2 μ := hf.toLp f
  let H : Lp ℂ 2 μ := hgInv.toLp gInv
  let pairing := (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 2 2
  have hshift : Continuous fun x : G ↦ DomMulAct.mk x⁻¹ • H :=
    (continuous_smul (M := Gᵈᵐᵃ) (X := Lp ℂ 2 μ)).comp
      ((DomMulAct.continuous_mk.comp continuous_inv).prodMk continuous_const)
  have hcont : Continuous (fun x : G ↦ pairing F (DomMulAct.mk x⁻¹ • H)) :=
    (pairing F).continuous.comp hshift
  refine hcont.congr fun x ↦ ?_
  rw [ContinuousLinearMap.lpPairing_eq_integral, lcaConvolution]
  simp only [ContinuousLinearMap.mul_apply']
  apply integral_congr_ae
  have hF : (F : G → ℂ) =ᵐ[μ] f := hf.coeFn_toLp
  have hH : (H : G → ℂ) =ᵐ[μ] gInv := hgInv.coeFn_toLp
  have hleft : (fun y ↦ (H : G → ℂ) (x⁻¹ * y)) =ᵐ[μ] fun y ↦ gInv (x⁻¹ * y) :=
    (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae_eq_comp hH
  have hAct := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk x⁻¹) H
  simp only [Equiv.symm_apply_apply, smul_eq_mul] at hAct
  have htrans : (DomMulAct.mk x⁻¹ • H : Lp ℂ 2 μ) =ᵐ[μ] fun y ↦ g (y⁻¹ * x) := by
    refine hAct.trans (hleft.trans ?_)
    filter_upwards with y
    simp [gInv, mul_inv_rev, inv_inv]
  filter_upwards [hF, htrans] with y hyF hyT
  simp only [hyF, hyT]

/-- Paper: Lemma D.1.1.2(3), p. 981. The fibre integrals of two L² functions
exist everywhere and give a continuous function vanishing at infinity with the product norm bound. -/
theorem lcaConvolution_L2 {f g : G → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∀ x, Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ) ∧
      ∃ F : C₀(G, ℂ), (∀ x, F x = lcaConvolution μ f g x) ∧
        ‖F‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hint : ∀ x, Integrable (fun y ↦ f y * g (y⁻¹ * x)) μ :=
    fun x ↦ (integrable_lcaConvolution_L2 μ hf hg x).1
  have hpoint : ∀ x, ‖lcaConvolution μ f g x‖ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal :=
    fun x ↦ (integrable_lcaConvolution_L2 μ hf hg x).2
  have hcont : Continuous (lcaConvolution μ f g) := continuous_lcaConvolution_L2 μ hf hg
  let A := (eLpNorm f 2 μ).toReal
  let B := (eLpNorm g 2 μ).toReal
  have hzero : Tendsto (lcaConvolution μ f g) (cocompact G) (𝓝 (0 : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hCpos : 0 < A + B + 1 := by positivity
    let δr : ℝ := min 1 (ε / (2 * (A + B + 1)))
    have hδpos : 0 < δr := by
      have : 0 < ε / (2 * (A + B + 1)) := by positivity
      exact lt_min one_pos this
    have hδle : δr ≤ 1 := min_le_left _ _
    have hδmul : δr * (A + B + 1) ≤ ε / 2 := by
      have hle : δr ≤ ε / (2 * (A + B + 1)) := min_le_right _ _
      calc
        δr * (A + B + 1) ≤ ε / (2 * (A + B + 1)) * (A + B + 1) :=
          mul_le_mul_of_nonneg_right hle hCpos.le
        _ = ε / 2 := by field_simp [hCpos.ne']
    obtain ⟨f', hf'diff, hf'cont, hf'supp⟩ :=
      exists_hasCompactSupport_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top hf
        (ENNReal.ofReal_pos.mpr hδpos).ne'
    obtain ⟨g', hg'diff, hg'cont, hg'supp⟩ :=
      exists_hasCompactSupport_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top hg
        (ENNReal.ofReal_pos.mpr hδpos).ne'
    have hf' : MemLp f' 2 μ := hf'cont.memLp_of_hasCompactSupport (p := 2) hf'supp
    have hg' : MemLp g' 2 μ := hg'cont.memLp_of_hasCompactSupport (p := 2) hg'supp
    have hδf : (eLpNorm (f - f') 2 μ).toReal ≤ δr := by
      simpa [ENNReal.toReal_ofReal hδpos.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hf'diff
    have hδg : (eLpNorm (g - g') 2 μ).toReal ≤ δr := by
      simpa [ENNReal.toReal_ofReal hδpos.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hg'diff
    have hf'norm : (eLpNorm f' 2 μ).toReal ≤ A + δr := by
      have hle : eLpNorm f' 2 μ ≤ eLpNorm (f - f') 2 μ + eLpNorm f 2 μ := by
        calc
          eLpNorm f' 2 μ = eLpNorm (f + -(f - f')) 2 μ := by
            congr 1
            ext y
            simp [Pi.add_apply, Pi.sub_apply]
          _ ≤ eLpNorm f 2 μ + eLpNorm (-(f - f')) 2 μ :=
            eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          _ = eLpNorm (f - f') 2 μ + eLpNorm f 2 μ := by rw [eLpNorm_neg, add_comm]
      have hfin1 : eLpNorm (f - f') 2 μ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf'diff
      have hfin : eLpNorm (f - f') 2 μ + eLpNorm f 2 μ ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hfin1, hf.eLpNorm_ne_top⟩
      calc
        (eLpNorm f' 2 μ).toReal ≤ (eLpNorm (f - f') 2 μ + eLpNorm f 2 μ).toReal :=
          ENNReal.toReal_mono hfin hle
        _ = (eLpNorm (f - f') 2 μ).toReal + A := by
          rw [ENNReal.toReal_add hfin1 hf.eLpNorm_ne_top]
        _ ≤ δr + A := by gcongr
        _ = A + δr := add_comm _ _
    open scoped Pointwise in
    let K := tsupport f' * tsupport g'
    have hK : IsCompact K := hf'supp.isCompact.mul hg'supp.isCompact
    rw [eventually_iff, mem_cocompact']
    refine ⟨K, hK, ?_⟩
    intro x hx
    have hx' : ¬ dist (lcaConvolution μ f g x) 0 < ε := by
      simpa [mem_compl_iff, mem_ofPred] using hx
    by_contra hxK
    have htail : lcaConvolution μ f' g' x = 0 := by
      rw [lcaConvolution]
      rw [show (fun y ↦ f' y * g' (y⁻¹ * x)) = (0 : G → ℂ) by
        ext y
        by_contra hne
        have hy1 : y ∈ tsupport f' :=
          subset_tsupport f' (Function.mem_support.2 (left_ne_zero_of_mul hne))
        have hy2 : y⁻¹ * x ∈ tsupport g' :=
          subset_tsupport g' (Function.mem_support.2 (right_ne_zero_of_mul hne))
        exact hxK ⟨y, hy1, y⁻¹ * x, hy2, mul_inv_cancel_left y x⟩]
      exact integral_zero _ _
    have hsplit : lcaConvolution μ f g x - lcaConvolution μ f' g' x =
        lcaConvolution μ (f - f') g x + lcaConvolution μ f' (g - g') x := by
      have h1 := (integrable_lcaConvolution_L2 μ (hf.sub hf') hg x).1
      have h2 := (integrable_lcaConvolution_L2 μ hf' (hg.sub hg') x).1
      simp only [lcaConvolution]
      have hfg := hint x
      have hfg' := (integrable_lcaConvolution_L2 μ hf' hg' x).1
      rw [← integral_sub hfg hfg', ← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.sub_apply]
      ring
    have hdist : ‖lcaConvolution μ f g x‖ ≤
        (eLpNorm (f - f') 2 μ).toReal * B + (eLpNorm f' 2 μ).toReal * (eLpNorm (g - g') 2 μ).toReal := by
      calc
        ‖lcaConvolution μ f g x‖ =
            ‖lcaConvolution μ f g x - lcaConvolution μ f' g' x‖ := by rw [htail, sub_zero]
        _ = ‖lcaConvolution μ (f - f') g x + lcaConvolution μ f' (g - g') x‖ := by rw [hsplit]
        _ ≤ ‖lcaConvolution μ (f - f') g x‖ + ‖lcaConvolution μ f' (g - g') x‖ := norm_add_le _ _
        _ ≤ (eLpNorm (f - f') 2 μ).toReal * (eLpNorm g 2 μ).toReal +
              (eLpNorm f' 2 μ).toReal * (eLpNorm (g - g') 2 μ).toReal :=
            add_le_add (integrable_lcaConvolution_L2 μ (hf.sub hf') hg x).2
              (integrable_lcaConvolution_L2 μ hf' (hg.sub hg') x).2
    have hsmall : ‖lcaConvolution μ f g x‖ < ε := by
      calc
        ‖lcaConvolution μ f g x‖ ≤
            (eLpNorm (f - f') 2 μ).toReal * B +
              (eLpNorm f' 2 μ).toReal * (eLpNorm (g - g') 2 μ).toReal := hdist
        _ ≤ δr * B + (A + δr) * δr := by
            gcongr
        _ ≤ δr * B + (A + 1) * δr := by
            gcongr
        _ = δr * (A + B + 1) := by ring
        _ ≤ ε / 2 := hδmul
        _ < ε := by linarith
    exact hx' <| by simpa [dist_zero_right] using hsmall
  let F : C₀(G, ℂ) :=
    { toFun := lcaConvolution μ f g
      continuous_toFun := hcont
      zero_at_infty' := hzero }
  refine ⟨hint, F, fun _ ↦ rfl, ?_⟩
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le_of_nonempty (f := F.toBCF)).2 fun x ↦ by
    simpa [F, dist_eq_norm] using hpoint x

/-- Paper: Lemma D.1.1.2(4), p. 981. A Plancherel measure is a regular Haar measure
on the dual for which the Fourier transform preserves the finite L² norm on L¹ ∩ L². -/
def IsLCAPlancherelMeasure (μ : Measure G) (ν : Measure (PontryaginDual G)) : Prop :=
  ν.IsHaarMeasure ∧ ν.Regular ∧
    ∀ (f : G → ℂ), Integrable f μ → MemLp f 2 μ →
      MemLp (lcaFourier μ f) 2 ν ∧ eLpNorm (lcaFourier μ f) 2 ν = eLpNorm f 2 μ

/-- Paper: Lemma D.1.1.2(4), p. 981. On the one-point group the two
total masses must be reciprocals. -/
theorem isLCAPlancherelMeasure_subsingleton [Subsingleton G]
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular] :
    IsLCAPlancherelMeasure μ ν ↔ ν univ = (μ univ)⁻¹ := by
  let : Subsingleton (PontryaginDual G) :=
    ⟨fun χ ψ ↦ PontryaginDual.ext fun x ↦ by
      rw [Subsingleton.elim x 1, map_one, map_one]⟩
  have hμPos : 0 < μ univ := isOpen_univ.measure_pos μ univ_nonempty
  have hμTop : μ univ ≠ ⊤ := measure_ne_top μ univ
  have hμNorm : ‖μ.real univ‖ₑ = μ univ := by
    rw [← ofReal_norm, Measure.real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal hμTop
  have hFourier (c : ℂ) :
      lcaFourier μ (fun _ ↦ c) = fun _ ↦ μ.real univ • c := by
    funext χ
    rw [Subsingleton.elim χ 1, lcaFourier_one μ _ (integrable_const c), integral_const]
  have hScale :
      μ univ * ν univ ^ (1 / 2 : ℝ) =
        μ univ ^ (1 / 2 : ℝ) * (μ univ * ν univ) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.rpow_add _ _ hμPos.ne' hμTop]
    norm_num
  constructor
  · intro h
    have hNorm := (h.2.2 (fun _ ↦ (1 : ℂ)) (integrable_const _) (memLp_const _)).2
    simp only [hFourier, eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, eNorm_smul, hμNorm, eNorm_one, mul_one, one_mul, hScale] at hNorm
    have hCancel := (ENNReal.mul_right_inj
      (ENNReal.rpow_pos hμPos hμTop).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hμTop).ne).mp
      (hNorm.trans (mul_one _).symm)
    have hMass : μ univ * ν univ = 1 :=
      (ENNReal.strictMono_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).injective
        (hCancel.trans (ENNReal.one_rpow _).symm)
    exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hMass)
  · intro h
    refine ⟨inferInstance, inferInstance, fun f _ _ ↦ ?_⟩
    have hf : f = fun _ ↦ f 1 := funext fun x ↦ congrArg f (Subsingleton.elim x 1)
    rw [hf, hFourier]
    refine ⟨memLp_const _, ?_⟩
    simp only [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
      eNorm_smul, hμNorm]
    rw [mul_comm (μ univ) ‖f 1‖ₑ, mul_assoc, hScale, h,
      ENNReal.mul_inv_cancel hμPos.ne' hμTop, ENNReal.one_rpow, mul_one]

omit [μ.Regular] in
/-- The Fourier norm of a single nonzero compactly supported test function fixes the
scalar between two regular Haar measures satisfying Plancherel. -/
private theorem isLCAPlancherelMeasure_unique
    {ν₁ ν₂ : Measure (PontryaginDual G)}
    (h₁ : IsLCAPlancherelMeasure μ ν₁) (h₂ : IsLCAPlancherelMeasure μ ν₂) : ν₁ = ν₂ := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let := h₁.1
  let := h₁.2.1
  let := h₂.1
  let := h₂.2.1
  let c := ν₁.haarScalarFactor ν₂
  have hc : ν₁ = c • ν₂ := Measure.isMulLeftInvariant_eq_smul_of_regular _ _
  obtain ⟨g, hgK, -, hg₁⟩ := exists_continuous_nonneg_pos (1 : G)
  let f : G → ℂ := fun x ↦ g x
  have hfC : Continuous f := Complex.continuous_ofReal.comp g.continuous
  have hfK : HasCompactSupport f := hgK.comp_left Complex.ofReal_zero
  have hf₁ := hfC.integrable_of_hasCompactSupport (μ := μ) hfK
  have hf₂ := hfC.memLp_of_hasCompactSupport (μ := μ) (p := 2) hfK
  have hnorm : eLpNorm f 2 μ ≠ 0 := by
    intro hzero
    have hae := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hzero
    have hEq : f = 0 := Measure.eq_of_ae_eq hae hfC continuous_const
    exact hg₁ (Complex.ofReal_eq_zero.mp (congrFun hEq 1))
  have hScale := (h₁.2.2 f hf₁ hf₂).2
  rw [hc, eLpNorm_smul_measure_of_ne_top' (by simp : (2 : ℝ≥0∞) ≠ ⊤) _
    _ (h₂.2.2 f hf₁ hf₂).1.aestronglyMeasurable, (h₂.2.2 f hf₁ hf₂).2] at hScale
  change (↑(c ^ ((2 : ℝ≥0∞).toReal)⁻¹) : ℝ≥0∞) * eLpNorm f 2 μ = eLpNorm f 2 μ at hScale
  rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)] at hScale
  have hRoot : (c : ℝ≥0∞) ^ ((2 : ℝ≥0∞).toReal)⁻¹ = 1 :=
    (ENNReal.mul_left_inj hnorm hf₂.eLpNorm_ne_top).mp (hScale.trans (one_mul _).symm)
  have hc₁ : c = 1 := by
    apply ENNReal.coe_injective
    apply (ENNReal.strictMono_rpow_of_pos (by norm_num : 0 < ((2 : ℝ≥0∞).toReal)⁻¹)).injective
    simpa only [ENNReal.coe_one, ENNReal.one_rpow] using hRoot
  rw [hc, hc₁, one_smul]

/-- A Fourier norm identity for compactly supported continuous functions extends to
integrable square-integrable functions by approximation in both norms. -/
private theorem isLCAPlancherelMeasure_of_compactSupport
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (h : ∀ (f : G → ℂ), Continuous f → HasCompactSupport f →
      eLpNorm (lcaFourier μ f) 2 ν = eLpNorm f 2 μ) :
    IsLCAPlancherelMeasure μ ν := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  have hp : 1 ≤ (2 : ℝ≥0∞) := by norm_num
  have hsub {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
      lcaFourier μ (f - g) = lcaFourier μ f - lcaFourier μ g := by
    funext χ
    simp only [lcaFourier, Pi.sub_apply, sub_mul]
    exact integral_sub (integrable_fourierIntegrand μ hf χ) (integrable_fourierIntegrand μ hg χ)
  have hApprox (f : G → ℂ) (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
      ∃ (g : ℕ → G → ℂ), (∀ n, Continuous (g n) ∧ HasCompactSupport (g n)) ∧
        Tendsto (fun n ↦ eLpNorm (g n - f) 2 μ) atTop (𝓝 0) ∧
        ∀ χ, Tendsto (fun n ↦ lcaFourier μ (g n) χ) atTop (𝓝 (lcaFourier μ f χ)) := by
    let ε (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, Function.comp_def, Nat.cast_add, Nat.cast_one] using
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    choose g hgC hgK hg₁ hg₂ using fun n : ℕ ↦
      exists_hasCompactSupport_eLpNorm_sub_le_two le_rfl hp ENNReal.one_ne_top
        (by simp) (memLp_one_iff_integrable.mpr hf₁) hf₂ (ε := ε n) (by simp [ε])
    have hlim (p : ℝ≥0∞) (hg : ∀ n, eLpNorm (f - g n) p μ ≤ ε n) :
        Tendsto (fun n ↦ eLpNorm (g n - f) p μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ ↦ bot_le)
        (fun n ↦ (eLpNorm_sub_comm _ _ _ _).le.trans (hg n))
    refine ⟨g, fun n ↦ ⟨hgC n, hgK n⟩, hlim 2 hg₂, fun χ ↦ ?_⟩
    have hmem (n : ℕ) := ((hgC n).integrable_of_hasCompactSupport (μ := μ) (hgK n)).sub hf₁
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hlim' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim 1 hg₁)
    simp only [ENNReal.toReal_zero, Function.comp_def] at hlim'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hEq : (eLpNorm (g n - f) 1 μ).toReal = ∫ x, ‖(g n - f) x‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hmem n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hmem n),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [hEq, ← Pi.sub_apply, ← hsub
      ((hgC n).integrable_of_hasCompactSupport (hgK n)) hf₁]
    exact norm_lcaFourier_le_integral_norm μ _ χ
  -- Pointwise convergence of the transforms and Fatou give the bound for arbitrary inputs.
  have hupper (f : G → ℂ) (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
      eLpNorm (lcaFourier μ f) 2 ν ≤ eLpNorm f 2 μ := by
    obtain ⟨g, hg, hlim₂, hlimF⟩ := hApprox f hf₁ hf₂
    have hg₁ (n : ℕ) : Integrable (g n) μ :=
      (hg n).1.integrable_of_hasCompactSupport (hg n).2
    have hg₂ (n : ℕ) : MemLp (g n) 2 μ := (hg n).1.memLp_of_hasCompactSupport (hg n).2
    have hnorm : Tendsto (fun n ↦ eLpNorm (g n) 2 μ) atTop (𝓝 (eLpNorm f 2 μ)) := by
      have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg₂ f hf₂).mpr hlim₂
      simpa only [Lp.eNorm_toLp] using ht.eNorm
    calc
      eLpNorm (lcaFourier μ f) 2 ν ≤ liminf (fun n ↦ eLpNorm (lcaFourier μ (g n)) 2 ν) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun n ↦ (continuous_lcaFourier μ (hg₁ n)).aestronglyMeasurable)
          _ (continuous_lcaFourier μ hf₁).aestronglyMeasurable (.of_forall hlimF)
      _ = eLpNorm f 2 μ := by
        simp_rw [h _ (hg _).1 (hg _).2]
        exact hnorm.liminf_eq
  refine ⟨inferInstance, inferInstance, fun f hf₁ hf₂ ↦ ?_⟩
  have hfF : MemLp (lcaFourier μ f) 2 ν :=
    (hupper f hf₁ hf₂).trans_lt hf₂.eLpNorm_lt_top
  obtain ⟨g, hg, hlim₂, -⟩ := hApprox f hf₁ hf₂
  have hg₁ (n : ℕ) : Integrable (g n) μ :=
    (hg n).1.integrable_of_hasCompactSupport (hg n).2
  have hg₂ (n : ℕ) : MemLp (g n) 2 μ := (hg n).1.memLp_of_hasCompactSupport (hg n).2
  have hgF (n : ℕ) : MemLp (lcaFourier μ (g n)) 2 ν :=
    (h (g n) (hg n).1 (hg n).2).trans_lt (hg₂ n).eLpNorm_lt_top
  -- The bound applied to differences gives convergence of the transformed sequence in L².
  have hlimF : Tendsto (fun n ↦ eLpNorm (lcaFourier μ (g n) - lcaFourier μ f) 2 ν)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim₂
      (fun _ ↦ bot_le) (fun n ↦ ?_)
    rw [← hsub (hg₁ n) hf₁]
    exact hupper _ ((hg₁ n).sub hf₁) ((hg₂ n).sub hf₂)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg₂ f hf₂).mpr hlim₂
  have htF := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hgF _ hfF).mpr hlimF
  refine ⟨hfF, tendsto_nhds_unique (l := atTop)
    (f := fun n ↦ eLpNorm (lcaFourier μ (g n)) 2 ν) ?_ ?_⟩
  · simpa only [Lp.eNorm_toLp] using htF.eNorm
  · simp_rw [h _ (hg _).1 (hg _).2]
    simpa only [Lp.eNorm_toLp] using ht.eNorm

open scoped CompactlySupported in
/-- The autocorrelation of a continuous compactly supported function is the
Fourier–Stieltjes transform of a finite regular positive measure on the dual.
This is the autocorrelation case of Bochner's theorem. -/
theorem exists_lcaAutocorrelation_measure (f : C_c(G, ℂ)) :
    ∃ ρ : Measure (PontryaginDual G), IsFiniteMeasure ρ ∧ ρ.Regular ∧
      ∀ x : G, (∫ χ, (χ x : ℂ) ∂ρ) =
        lcaConvolution μ f (fun y ↦ star (f y⁻¹)) x := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨ρ, hFinite, hRegular, hρ⟩ := exists_haar_autocorrelation_measure μ (f := (f : G → ℂ))
    (f.continuous.memLp_of_hasCompactSupport (p := 2) f.hasCompactSupport)
  exact ⟨ρ, hFinite, hRegular, fun x ↦ by
    simpa only [lcaConvolution, mul_inv_rev, inv_inv] using hρ x⟩

open scoped CompactlySupported Pointwise in
/-- The autocorrelation has compact support, and its Fourier integral is the
squared modulus of the Fourier integral of the original function. -/
private theorem lcaFourier_autocorrelation (f : C_c(G, ℂ)) :
    HasCompactSupport (lcaConvolution μ f (fun y ↦ star (f y⁻¹))) ∧
    ∀ χ, lcaFourier μ (lcaConvolution μ f (fun y ↦ star (f y⁻¹))) χ =
      (‖lcaFourier μ f χ‖ ^ 2 : ℝ) := by
  let K := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  have hout (x y : G) (hx : x ∉ K * K⁻¹) : f y * star (f (x⁻¹ * y)) = 0 := by
    by_contra h
    have hy : y ∈ K := subset_tsupport f fun hy ↦ h (by simp [hy])
    have hz : x⁻¹ * y ∈ K := subset_tsupport f fun hz ↦ h (by simp [hz])
    apply hx
    refine ⟨y, hy, (x⁻¹ * y)⁻¹, by simpa, ?_⟩
    simp [mul_inv_rev]
  constructor
  · refine HasCompactSupport.intro (hK.mul hK.inv) fun x hx ↦ ?_
    simp only [lcaConvolution, mul_inv_rev, inv_inv, hout x _ hx, integral_zero]
  intro χ
  let k (x y : G) := f y * star (f (x⁻¹ * y)) * star (χ x : ℂ)
  have hk : Continuous (Function.uncurry k) :=
    ((f.continuous.comp continuous_snd).mul
      (f.continuous.comp (continuous_fst.inv.mul continuous_snd)).star).mul
      ((continuous_subtype_val.comp χ.continuous).comp continuous_fst).star
  have hkK : HasCompactSupport (Function.uncurry k) := by
    refine HasCompactSupport.intro ((hK.mul hK.inv).prod hK) ?_
    rintro ⟨x, y⟩ h
    change f y * star (f (x⁻¹ * y)) * star (χ x : ℂ) = 0
    by_cases hx : x ∈ K * K⁻¹
    · rw [image_eq_zero_of_notMem_tsupport (fun hy ↦ h ⟨hx, hy⟩), zero_mul, zero_mul]
    · rw [hout x y hx, zero_mul]
  have hrow (x : G) : lcaConvolution μ f (fun y ↦ star (f y⁻¹)) x *
      star (χ x : ℂ) = ∫ y, k x y ∂μ := by
    simp only [k, lcaConvolution, mul_inv_rev, inv_inv, integral_mul_const]
  have hcol (y : G) : (∫ x, k x y ∂μ) =
      f y * star (χ y : ℂ) * star (lcaFourier μ f χ) := by
    calc
      _ = ∫ z, k (y * z⁻¹) y ∂μ := by
        rw [integral_inv_eq_self (fun z ↦ k (y * z) y) μ,
          integral_mul_left_eq_self (fun z ↦ k z y) y]
      _ = ∫ z, (f y * star (χ y : ℂ)) * star (f z * star (χ z : ℂ)) ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun z ↦ by
          have hχ : (χ (y * z⁻¹) : ℂ) = (χ y : ℂ) * star (χ z : ℂ) := by
            simp only [map_mul, Circle.coe_mul, map_inv, Circle.coe_inv_eq_conj, Complex.star_def]
          simp only [k, hχ, mul_inv_rev, inv_inv, inv_mul_cancel_right, star_mul, star_star]
          ring
      _ = _ := (integral_const_mul _ _).trans
        (congrArg (fun z : ℂ ↦ (f y * star (χ y : ℂ)) * z)
          (integral_conj (f := fun z ↦ f z * star (χ z : ℂ))))
  calc
    _ = ∫ x, ∫ y, k x y ∂μ ∂μ := by simp only [lcaFourier, hrow]
    _ = ∫ y, ∫ x, k x y ∂μ ∂μ := integral_integral_swap_of_hasCompactSupport hk hkK
    _ = _ := by
      simp only [hcol, integral_mul_const]
      change lcaFourier μ f χ * star (lcaFourier μ f χ) = _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A Fourier density under a finite regular spectral measure corresponds to
convolution with the Fourier–Stieltjes transform of that measure. -/
private theorem integral_lcaFourier_mul_char
    (τ : Measure (PontryaginDual G)) [IsFiniteMeasure τ] [τ.Regular]
    {u : G → ℂ} (hu : Continuous u) (huK : HasCompactSupport u) (x : G) :
    (∫ χ, lcaFourier μ u χ * (χ x : ℂ) ∂τ) =
      lcaConvolution μ u (fun z ↦ ∫ χ, (χ z : ℂ) ∂τ) x := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨S, hS, hτ⟩ := exists_isSigmaCompact_ae_mem τ
  let K := tsupport u
  have hK : IsCompact K := huK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  let : Fact (μ K < ⊤) := ⟨hK.measure_lt_top⟩
  let k (p : G × PontryaginDual G) := u p.1 * (p.2 (p.1⁻¹ * x) : ℂ)
  have he : Continuous (fun p : G × PontryaginDual G ↦ p.2 (p.1⁻¹ * x)) :=
    (continuous_eval (F := C(G, Circle))).comp
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_snd).prodMk (continuous_fst.inv.mul continuous_const))
  have hk : Continuous k := (hu.comp continuous_fst).mul (continuous_subtype_val.comp he)
  let q := (K ×ˢ S).indicator k
  have hq : Measurable q := measurable_indicator_prod_of_isSigmaCompact hk hK.isSigmaCompact hS
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖u y‖ ≤ C := hu.bounded_above_of_compact_support huK
  have hInt : Integrable q ((μ.restrict K).prod τ) := by
    apply Integrable.of_bound hq.aestronglyMeasurable C
    exact .of_forall fun p ↦ by
      by_cases hp : p ∈ K ×ˢ S
      · simpa [q, hp, k, norm_mul] using hC p.1
      · simpa [q, hp] using (norm_nonneg (u p.1)).trans (hC p.1)
  have hrow : ∀ᵐ y ∂μ.restrict K, (∫ χ, q (y, χ) ∂τ) =
      u y * ∫ χ, (χ (y⁻¹ * x) : ℂ) ∂τ := by
    filter_upwards [ae_restrict_mem hKm] with y hy
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hτ] with χ hχ
    exact indicator_of_mem (s := K ×ˢ S) (a := (y, χ)) ⟨hy, hχ⟩ k
  have hcol : ∀ᵐ χ ∂τ, (∫ y in K, q (y, χ) ∂μ) = lcaFourier μ u χ * (χ x : ℂ) := by
    filter_upwards [hτ] with χ hχ
    let r (y : G) := u y * star (χ y : ℂ) * (χ x : ℂ)
    calc
      _ = ∫ y in K, r y ∂μ := by
        refine setIntegral_congr_fun hKm fun y hy ↦ ?_
        rw [show q (y, χ) = k (y, χ) from
          indicator_of_mem (s := K ×ˢ S) (a := (y, χ)) ⟨hy, hχ⟩ k]
        simp only [k, r, map_mul, Circle.coe_mul, map_inv, Circle.coe_inv_eq_conj,
          Complex.star_def, mul_assoc]
      _ = ∫ y, r y ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero <| fun y hy ↦ by
        have hz : u y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [r, hz, zero_mul]
      _ = _ := integral_mul_const _ _
  calc
    _ = ∫ χ, ∫ y in K, q (y, χ) ∂μ ∂τ := integral_congr_ae (hcol.mono fun _ h ↦ h.symm)
    _ = ∫ y in K, ∫ χ, q (y, χ) ∂τ ∂μ :=
      (integral_integral_swap (f := fun y χ ↦ q (y, χ)) hInt).symm
    _ = _ := (integral_congr_ae hrow).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]))

/-- A finite regular measure on the dual is determined by its integrals against
the evaluation characters. -/
private theorem lcaSpectral_measure_ext
    (τ₁ τ₂ : Measure (PontryaginDual G)) [IsFiniteMeasure τ₁] [τ₁.Regular]
    [IsFiniteMeasure τ₂] [τ₂.Regular]
    (h : ∀ x : G, (∫ χ, (χ x : ℂ) ∂τ₁) = ∫ χ, (χ x : ℂ) ∂τ₂) : τ₁ = τ₂ := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let τ := τ₁ + τ₂
  let h₁ : τ₁ ≪ τ := Measure.AbsolutelyContinuous.rfl.add_right _
  let h₂ : τ₂ ≪ τ := Measure.AbsolutelyContinuous.rfl.add_right' _
  let : τ.InnerRegular := inferInstanceAs (τ₁ + τ₂).InnerRegular
  let : τ.Regular := inferInstance
  let d₁ (χ : PontryaginDual G) : ℂ := (τ₁.rnDeriv τ χ).toReal
  let d₂ (χ : PontryaginDual G) : ℂ := (τ₂.rnDeriv τ χ).toReal
  have hInt₁ : Integrable d₁ τ := by
    simpa only [d₁, Complex.real_smul, mul_one] using
      (integrable_rnDeriv_smul_iff (f := fun _ ↦ (1 : ℂ)) h₁).2 (integrable_const _)
  have hInt₂ : Integrable d₂ τ := by
    simpa only [d₂, Complex.real_smul, mul_one] using
      (integrable_rnDeriv_smul_iff (f := fun _ ↦ (1 : ℂ)) h₂).2 (integrable_const _)
  have hc (x : G) : Continuous (fun χ : PontryaginDual G ↦ (χ x : ℂ)) :=
    continuous_subtype_val.comp (pontryaginDual_eval (G := G) x).continuous
  have hEq : (d₁ - d₂) =ᵐ[τ] 0 := by
    refine ae_eq_zero_of_integral_mul_circle_eq_zero
      (fun χ : PontryaginDual G ↦ χ.toMonoidHom)
      (fun x ↦ (pontryaginDual_eval (G := G) x).continuous)
      (fun χ ψ heq ↦ PontryaginDual.ext fun x ↦ congrArg (fun e : G →* Circle ↦ e x) heq)
      (hInt₁.sub hInt₂) fun x ↦ ?_
    change (∫ χ, (d₁ χ - d₂ χ) * (χ x : ℂ) ∂τ) = 0
    simp only [sub_mul]
    rw [integral_sub
      (hInt₁.mul_bdd (hc x).aestronglyMeasurable (.of_forall fun χ ↦ (Circle.norm_coe _).le))
      (hInt₂.mul_bdd (hc x).aestronglyMeasurable (.of_forall fun χ ↦ (Circle.norm_coe _).le))]
    simp only [d₁, d₂, ← Complex.real_smul, integral_rnDeriv_smul, h₁, h₂, h,
      sub_self]
  rw [← Measure.withDensity_rnDeriv_eq τ₁ τ h₁, ← Measure.withDensity_rnDeriv_eq τ₂ τ h₂]
  apply withDensity_congr_ae
  filter_upwards [hEq, Measure.rnDeriv_lt_top τ₁ τ, Measure.rnDeriv_lt_top τ₂ τ] with χ he ht₁ ht₂
  have hr := Complex.ofReal_injective (sub_eq_zero.mp he)
  rw [← ENNReal.ofReal_toReal ht₁.ne, ← ENNReal.ofReal_toReal ht₂.ne, hr]

open scoped CompactlySupported in
/-- The translate of one spectral measure and the other spectral measure agree after
weighting each by the squared Fourier magnitude of the other function. -/
private theorem lcaAutocorrelation_weighted_translate
    (f g : C_c(G, ℂ)) (ρ σ : Measure (PontryaginDual G))
    [IsFiniteMeasure ρ] [ρ.Regular] [IsFiniteMeasure σ] [σ.Regular]
    (hρ : ∀ x : G, (∫ χ, (χ x : ℂ) ∂ρ) =
      lcaConvolution μ f (fun y ↦ star (f y⁻¹)) x)
    (hσ : ∀ x : G, (∫ χ, (χ x : ℂ) ∂σ) =
      lcaConvolution μ g (fun y ↦ star (g y⁻¹)) x)
    (a : PontryaginDual G) :
    (ρ.map (a * ·)).withDensity (fun χ ↦ ‖lcaFourier μ g χ‖ₑ ^ 2) =
      σ.withDensity (fun χ ↦ ‖lcaFourier μ f (a⁻¹ * χ)‖ₑ ^ 2) := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let A (h : C_c(G, ℂ)) := lcaConvolution μ h (fun y ↦ star (h y⁻¹))
  have hAc (h : C_c(G, ℂ)) : Continuous (A h) := by
    apply continuous_lcaConvolution_L2 μ (h.continuous.memLp_of_hasCompactSupport h.hasCompactSupport)
    exact (h.continuous.comp continuous_inv).star.memLp_of_hasCompactSupport
      ((h.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)).comp_left (star_zero ℂ))
  let u (x : G) := (a x : ℂ) * A f x
  have huc : Continuous u := (continuous_subtype_val.comp a.continuous).mul (hAc f)
  have huK : HasCompactSupport u := (lcaFourier_autocorrelation μ f).1.mul_left
  let e := Homeomorph.mulLeft a
  let τ := ρ.map e
  let : IsFiniteMeasure τ := ρ.isFiniteMeasure_map e
  let : τ.Regular := Measure.Regular.map e
  have hτ (x : G) : (∫ χ, (χ x : ℂ) ∂τ) = u x := by
    rw [show τ = Measure.map e.toMeasurableEquiv ρ from rfl,
      integral_map_equiv]
    change (∫ χ, ((a x * χ x : Circle) : ℂ) ∂ρ) = u x
    simp only [Circle.coe_mul, integral_const_mul, hρ, u, A]
  have hF (χ : PontryaginDual G) : lcaFourier μ u χ =
      (‖lcaFourier μ f (a⁻¹ * χ)‖ ^ 2 : ℝ) := by
    rw [← (lcaFourier_autocorrelation μ f).2 (a⁻¹ * χ)]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      change (a y : ℂ) * A f y * star (χ y : ℂ) =
        A f y * star ((a⁻¹ * χ) y : ℂ)
      have hinv : ((a⁻¹ * χ) y : ℂ) = star (a y : ℂ) * (χ y : ℂ) := by
        change (((a y)⁻¹ * χ y : Circle) : ℂ) = _
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
      rw [hinv, star_mul, star_star]
      ring
  let w (h : C_c(G, ℂ)) (χ : PontryaginDual G) : ℝ≥0 := ‖lcaFourier μ h χ‖₊ ^ 2
  have hw (h : C_c(G, ℂ)) : Continuous (w h) :=
    (continuous_lcaFourier μ h.integrable).nnNorm.pow 2
  have hw' : Continuous (fun χ ↦ w f (a⁻¹ * χ)) :=
    (hw f).comp (continuous_const.mul continuous_id)
  have hBound (h : C_c(G, ℂ)) (χ : PontryaginDual G) :
      (w h χ : ℝ≥0∞) ≤ ENNReal.ofReal ((∫ x, ‖h x‖ ∂μ) ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (norm_lcaFourier_le_integral_norm μ h χ) 2)
  have hReg (v : Measure (PontryaginDual G)) [IsFiniteMeasure v] [v.Regular]
      (p : PontryaginDual G → ℝ≥0∞) (C : ℝ) (hp : ∀ χ, p χ ≤ ENNReal.ofReal C) :
      IsFiniteMeasure (v.withDensity p) ∧ (v.withDensity p).Regular := by
    let c := Real.toNNReal C
    let cv := c • v
    have hle : v.withDensity p ≤ cv := by
      change _ ≤ (ENNReal.ofReal C) • v
      rw [← withDensity_const]
      exact withDensity_mono (.of_forall hp)
    let : IsFiniteMeasure cv := inferInstanceAs (IsFiniteMeasure (c • v))
    let : cv.Regular := inferInstanceAs (c • v).Regular
    exact ⟨isFiniteMeasure_of_le cv hle, regular_of_le_finite_regular _ cv hle⟩
  obtain ⟨h₁fin, h₁reg⟩ := hReg τ (fun χ ↦ (w g χ : ℝ≥0∞)) _ (hBound g)
  obtain ⟨h₂fin, h₂reg⟩ := hReg σ (fun χ ↦ (w f (a⁻¹ * χ) : ℝ≥0∞)) _
    (fun χ ↦ hBound f (a⁻¹ * χ))
  let := h₁fin
  let := h₁reg
  let := h₂fin
  let := h₂reg
  suffices heq : τ.withDensity (fun χ ↦ (w g χ : ℝ≥0∞)) =
      σ.withDensity (fun χ ↦ (w f (a⁻¹ * χ) : ℝ≥0∞)) by
    have he : (e : PontryaginDual G → PontryaginDual G) = (a * ·) := rfl
    simpa only [τ, he, w, ENNReal.coe_pow, eNorm_eq_nnNorm] using heq
  apply lcaSpectral_measure_ext
  intro x
  rw [integral_withDensity_eq_integral_smul (hw g).measurable,
    integral_withDensity_eq_integral_smul hw'.measurable]
  have hl (χ : PontryaginDual G) :
      w g χ • (χ x : ℂ) = lcaFourier μ (A g) χ * (χ x : ℂ) := by
    rw [(lcaFourier_autocorrelation μ g).2 χ]
    simp [w, NNReal.smul_def, Complex.real_smul]
  have hr (χ : PontryaginDual G) :
      w f (a⁻¹ * χ) • (χ x : ℂ) = lcaFourier μ u χ * (χ x : ℂ) := by
    rw [hF]
    simp [w, NNReal.smul_def, Complex.real_smul]
  simp_rw [hl, hr]
  rw [integral_lcaFourier_mul_char μ τ (hAc g) (lcaFourier_autocorrelation μ g).1,
    integral_lcaFourier_mul_char μ σ huc huK, funext hτ, funext hσ]
  let q (y : G) := A g y * u (y⁻¹ * x)
  have hcomm (y : G) : q (x * y⁻¹) = u y * A g (y⁻¹ * x) := by
    simp only [q, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    rw [mul_comm x y⁻¹, mul_comm]
  change (∫ y, q y ∂μ) = ∫ y, u y * A g (y⁻¹ * x) ∂μ
  rw [← integral_mul_left_eq_self q x]
  calc
    (∫ y, q (x * y) ∂μ) = ∫ y, q (x * y⁻¹) ∂μ :=
      (integral_inv_eq_self (fun y ↦ q (x * y)) μ).symm
    _ = _ := integral_congr_ae (.of_forall hcomm)

open scoped CompactlySupported in
/-- Averaging the weighted spectral measures of two autocorrelations over dual
translations gives this identity on each measurable set. For a dual character `a`,
the spectral measure of `f` modulated by `a` is the translate of its spectral
measure by `a`. Weight that translate by the squared Fourier magnitude of `g`,
or weight the spectral measure of `g` by the shifted squared Fourier magnitude
of `f`. The two measures have the same Fourier–Stieltjes transform by
commutativity of convolution. Integrate the resulting identity over `a`
against the fixed Haar measure `η`. -/
theorem lcaAutocorrelation_measure_mul_lintegral
    (η : Measure (PontryaginDual G)) [η.IsHaarMeasure] [η.Regular]
    (f g : C_c(G, ℂ)) (ρ σ : Measure (PontryaginDual G))
    [IsFiniteMeasure ρ] [ρ.Regular] [IsFiniteMeasure σ] [σ.Regular]
    (hρ : ∀ x : G, (∫ χ, (χ x : ℂ) ∂ρ) =
      lcaConvolution μ f (fun y ↦ star (f y⁻¹)) x)
    (hσ : ∀ x : G, (∫ χ, (χ x : ℂ) ∂σ) =
      lcaConvolution μ g (fun y ↦ star (g y⁻¹)) x)
    {s : Set (PontryaginDual G)} (hs : MeasurableSet s) :
    (∫⁻ χ, ‖lcaFourier μ f χ‖ₑ ^ 2 ∂η) * σ s =
      ρ univ * (∫⁻ χ in s, ‖lcaFourier μ g χ‖ₑ ^ 2 ∂η) := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let w (h : C_c(G, ℂ)) (χ : PontryaginDual G) : ℝ≥0 := ‖lcaFourier μ h χ‖₊ ^ 2
  have hw (h : C_c(G, ℂ)) : Continuous (w h) :=
    (continuous_lcaFourier μ h.integrable).nnNorm.pow 2
  have hwMeas (h : C_c(G, ℂ)) : Measurable (fun χ ↦ (w h χ : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp (hw h)).measurable
  have hCarrier (h : C_c(G, ℂ)) :
      ∃ S : Set (PontryaginDual G), IsSigmaCompact S ∧ Function.support (w h) ⊆ S := by
    obtain ⟨F, hF⟩ := lcaFourier_zeroAtInfty μ h.integrable
    have hlim : Tendsto (w h) (cocompact (PontryaginDual G)) (𝓝 0) := by
      simpa only [w, ← hF, nnNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (zero_at_infty F).nnNorm.pow 2
    obtain ⟨ε, -, hε, hεlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0) < 1)
    let K (n : ℕ) := {χ | ε n ≤ w h χ}
    have hK (n : ℕ) : IsCompact (K n) := by
      obtain ⟨L, hL, hLK⟩ := mem_cocompact.mp (hlim (Iio_mem_nhds (hε n).1))
      exact hL.of_isClosed_subset (isClosed_le continuous_const (hw h)) (by
        intro χ hχ
        by_contra hn
        exact (not_lt_of_ge hχ) (hLK hn))
    refine ⟨⋃ n, K n, ⟨K, hK, rfl⟩, fun χ hχ ↦ ?_⟩
    have hh : ∀ᶠ n in atTop, ε n < w h χ :=
      hεlim (Iio_mem_nhds (pos_iff_ne_zero.mpr hχ))
    obtain ⟨n, hn⟩ := hh.exists
    exact mem_iUnion.mpr ⟨n, le_of_lt hn⟩
  obtain ⟨S, hS, hfS⟩ := hCarrier f
  obtain ⟨T, hT, hgT⟩ := hCarrier g
  let I := ∫⁻ χ, (w f χ : ℝ≥0∞) ∂η
  let ν₁ := I • σ
  let ν₂ := ρ univ • η.withDensity (fun χ ↦ (w g χ : ℝ≥0∞))
  -- Average the translated identity against each compactly supported continuous test.
  have hTests (p : C_c(PontryaginDual G, ℝ≥0)) :
      (∫⁻ χ, (p χ : ℝ≥0∞) ∂ν₁) = ∫⁻ χ, (p χ : ℝ≥0∞) ∂ν₂ := by
    let v (χ : PontryaginDual G) := w g χ * p χ
    have hv : Continuous v := (hw g).mul p.continuous
    have hvT : Function.support v ⊆ T := fun χ hχ ↦ hgT (mul_ne_zero_iff.mp hχ).1
    have hp : Measurable (fun χ ↦ (p χ : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp p.continuous).measurable
    have hpoint (a : PontryaginDual G) :
        (∫⁻ χ, (w f (a⁻¹ * χ) : ℝ≥0∞) * (p χ : ℝ≥0∞) ∂σ) =
          ∫⁻ χ, (v (a * χ) : ℝ≥0∞) ∂ρ := by
      have h := congrArg (fun m : Measure (PontryaginDual G) ↦ ∫⁻ χ, (p χ : ℝ≥0∞) ∂m)
        (lcaAutocorrelation_weighted_translate μ f g ρ σ hρ hσ a).symm
      simp only [eNorm_eq_nnNorm, ← ENNReal.coe_pow] at h
      change (∫⁻ χ, (p χ : ℝ≥0∞) ∂σ.withDensity (fun χ ↦ (w f (a⁻¹ * χ) : ℝ≥0∞))) =
        ∫⁻ χ, (p χ : ℝ≥0∞) ∂(ρ.map (a * ·)).withDensity (fun χ ↦ (w g χ : ℝ≥0∞)) at h
      have hshift : Measurable (fun χ ↦ (w f (a⁻¹ * χ) : ℝ≥0∞)) :=
        (hwMeas f).comp (continuous_const.mul continuous_id).measurable
      rw [lintegral_withDensity_eq_lintegral_mul _ hshift hp,
        lintegral_withDensity_eq_lintegral_mul _ (hwMeas g) hp] at h
      have hm : Measurable (fun χ ↦ (v χ : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.comp hv).measurable
      calc
        _ = ∫⁻ χ, (v χ : ℝ≥0∞) ∂(ρ.map (a * ·)) := by
          simpa only [Pi.mul_apply, v, ENNReal.coe_mul] using h
        _ = _ := lintegral_map hm (continuous_const.mul continuous_id).measurable
    rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (hwMeas g) hp]
    calc
      I * (∫⁻ χ, (p χ : ℝ≥0∞) ∂σ) =
          ∫⁻ a, ∫⁻ χ, (w f (a * χ) : ℝ≥0∞) * (p χ : ℝ≥0∞) ∂σ ∂η :=
        (lintegral_lintegral_mul_translate η σ (hw f) p.continuous hS hfS).symm
      _ = ∫⁻ a, ∫⁻ χ, (w f (a⁻¹ * χ) : ℝ≥0∞) * (p χ : ℝ≥0∞) ∂σ ∂η :=
        (lintegral_inv_eq_self (fun a ↦ ∫⁻ χ, (w f (a * χ) : ℝ≥0∞) *
          (p χ : ℝ≥0∞) ∂σ)).symm
      _ = ∫⁻ a, ∫⁻ χ, (v (a * χ) : ℝ≥0∞) ∂ρ ∂η := lintegral_congr hpoint
      _ = ρ univ * ∫⁻ χ, (w g χ : ℝ≥0∞) * (p χ : ℝ≥0∞) ∂η := by
        simpa only [ENNReal.coe_one, mul_one, lintegral_const, one_mul, v, ENNReal.coe_mul] using
          (lintegral_lintegral_mul_translate η ρ hv
            (v := fun _ ↦ (1 : ℝ≥0)) continuous_const hT hvT).trans (mul_comm _ _)
  let C := Real.toNNReal ((∫ x, ‖g x‖ ∂μ) ^ 2)
  have hBound (χ : PontryaginDual G) : (w g χ : ℝ≥0∞) ≤ C := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (norm_lcaFourier_le_integral_norm μ g χ) 2)
  let ν := η.withDensity (fun χ ↦ (w g χ : ℝ≥0∞))
  have hνle : ν ≤ C • η := by
    change _ ≤ (C : ℝ≥0∞) • η
    rw [← withDensity_const]
    exact withDensity_mono (.of_forall hBound)
  let : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ (hνle K).trans_lt
    (hK.measure_lt_top (μ := C • η))⟩
  let : ν.InnerRegular := innerRegular_withDensity_of_le_of_isSigmaCompact η hBound hT
    (fun χ hχ ↦ hgT (by simpa using hχ))
  let : ν₂.InnerRegular := inferInstanceAs (ρ univ • ν).InnerRegular
  let : IsLocallyFiniteMeasure ν₂ := ν.isLocallyFiniteMeasure_smul (measure_ne_top ρ univ)
  let : σ.InnerRegular := inferInstance
  let : ν₁.InnerRegular := inferInstanceAs (I • σ).InnerRegular
  -- Local finiteness of the weighted Haar measure suffices to identify both measures.
  have hEq := congrArg (fun m : Measure (PontryaginDual G) ↦ m s)
    (measure_eq_of_lintegral_eq_on_compactlySupported_nnreal ν₁ ν₂ hTests)
  simpa only [ν₁, ν₂, I, w, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ENNReal.coe_pow, eNorm_eq_nnNorm] using hEq

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.Regular] in
open scoped CompactlySupported in
/-- Evaluating the Fourier–Stieltjes representation at the identity identifies
the total mass with the integral of the squared source norm. -/
private theorem lcaAutocorrelation_measure_univ (f : C_c(G, ℂ))
    (ρ : Measure (PontryaginDual G)) [IsFiniteMeasure ρ]
    (hρ : ∀ x : G, (∫ χ, (χ x : ℂ) ∂ρ) =
      lcaConvolution μ f (fun y ↦ star (f y⁻¹)) x) :
    ρ univ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have hSqC : Continuous (fun x ↦ ‖f x‖ ^ 2) := f.continuous.norm.pow 2
  have hSqK : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) :=
    f.hasCompactSupport.norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hAuto : lcaConvolution μ f (fun y ↦ star (f y⁻¹)) 1 =
      ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [lcaConvolution, ← integral_complex_ofReal]
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := congrArg Complex.re (hρ 1)
  simp only [map_one, Circle.coe_one, integral_const, Complex.real_smul, mul_one,
    Complex.ofReal_re, hAuto] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
  change ENNReal.ofReal (ρ.real univ) = _
  rw [h, ofReal_integral_eq_lintegral_ofReal (hSqC.integrable_of_hasCompactSupport hSqK)
    (.of_forall fun x ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

open scoped CompactlySupported in
/-- A nonnegative compactly supported bump fixes the normalization of Haar measure
on the dual. Its spectral measure gives positive mass to a compact set, so the
averaging identity on that set ensures its squared Fourier integral is finite. -/
private theorem exists_lcaFourier_weighted_haar
    (ρ : C_c(G, ℂ) → Measure (PontryaginDual G))
    (hρ : ∀ f, IsFiniteMeasure (ρ f) ∧ (ρ f).Regular ∧
      ∀ x : G, (∫ χ, (χ x : ℂ) ∂(ρ f)) =
        lcaConvolution μ f (fun y ↦ star (f y⁻¹)) x) :
    ∃ ν : Measure (PontryaginDual G), ν.IsHaarMeasure ∧ ν.Regular ∧
      ∀ f : C_c(G, ℂ), ν.withDensity (fun χ ↦ ‖lcaFourier μ f χ‖ₑ ^ 2) = ρ f := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let η : Measure (PontryaginDual G) := MeasureTheory.Measure.haar
  let (g : C_c(G, ℂ)) : IsFiniteMeasure (ρ g) := (hρ g).1
  let (g : C_c(G, ℂ)) : (ρ g).Regular := (hρ g).2.1
  obtain ⟨b, hbK, hb₀, hb₁⟩ := exists_continuous_nonneg_pos (1 : G)
  let f : C_c(G, ℂ) := ⟨⟨fun x ↦ (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩,
    hbK.comp_left Complex.ofReal_zero⟩
  let w (g : C_c(G, ℂ)) (χ : PontryaginDual G) := ‖lcaFourier μ g χ‖ₑ ^ 2
  have hf₁ : f 1 ≠ 0 := Complex.ofReal_ne_zero.mpr hb₁
  have hw (g : C_c(G, ℂ)) : Continuous (w g) :=
    ENNReal.continuous_coe.comp ((continuous_lcaFourier μ g.integrable).nnNorm.pow 2)
  have hfSq : Continuous (fun x ↦ ‖f x‖ₑ ^ 2) :=
    ENNReal.continuous_coe.comp (f.continuous.nnNorm.pow 2)
  have hM : ρ f univ ≠ 0 := by
    rw [lcaAutocorrelation_measure_univ μ f (ρ f) (hρ f).2.2]
    apply ne_of_gt
    apply (lintegral_pos_iff_support hfSq.measurable).2
    exact (isOpen_ne_fun hfSq continuous_const).measure_pos μ
      ⟨1, show ‖f 1‖ₑ ^ 2 ≠ 0 by simpa using hf₁⟩
  have hF₁ : lcaFourier μ f 1 ≠ 0 := by
    rw [lcaFourier_one μ f f.integrable]
    change (∫ x, (b x : ℂ) ∂μ) ≠ 0
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr
      (b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hbK hb₀ hb₁).ne'
  let I : ℝ≥0∞ := ∫⁻ χ, w f χ ∂η
  have hI₀ : I ≠ 0 := by
    apply ne_of_gt
    apply (lintegral_pos_iff_support (hw f).measurable).2
    exact (isOpen_ne_fun (hw f) continuous_const).measure_pos η
      ⟨1, show w f 1 ≠ 0 by simpa [w] using hF₁⟩
  obtain ⟨K, -, hK, hKpos⟩ := MeasurableSet.univ.exists_lt_isCompact (pos_iff_ne_zero.mpr hM)
  have hI_top : I ≠ ⊤ := by
    intro h
    have hAvg := lcaAutocorrelation_measure_mul_lintegral μ η f f (ρ f) (ρ f)
      (hρ f).2.2 (hρ f).2.2 hK.isClosed.measurableSet
    change I * ρ f K = ρ f univ * (∫⁻ χ in K, w f χ ∂η) at hAvg
    rw [h, ENNReal.top_mul hKpos.ne'] at hAvg
    have hBound (χ : PontryaginDual G) : w f χ ≤ ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) ^ 2 := by
      change ‖lcaFourier μ f χ‖ₑ ^ 2 ≤ _
      rw [← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal
        (norm_lcaFourier_le_integral_norm μ f χ)) _
    have hFinite : (∫⁻ χ in K, w f χ ∂η) < ⊤ := by
      refine (lintegral_mono hBound).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hK.measure_lt_top
    exact (ENNReal.mul_lt_top (measure_lt_top (ρ f) univ) hFinite).ne hAvg.symm
  let c := ρ f univ * I⁻¹
  have hc₀ : c ≠ 0 := mul_ne_zero hM (ENNReal.inv_ne_zero.mpr hI_top)
  have hc_top : c ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top (ρ f) univ) (ENNReal.inv_ne_top.mpr hI₀)
  refine ⟨c • η, Measure.IsHaarMeasure.smul η hc₀ hc_top, Measure.Regular.smul hc_top, ?_⟩
  intro g
  ext1 s hs
  have hAvg := lcaAutocorrelation_measure_mul_lintegral μ η f g (ρ f) (ρ g)
    (hρ f).2.2 (hρ g).2.2 hs
  change I * ρ g s = ρ f univ * (∫⁻ χ in s, w g χ ∂η) at hAvg
  change (c • η).withDensity (w g) s = _
  rw [withDensity_apply _ hs, setLIntegral_smul_measure, smul_eq_mul]
  calc
    c * (∫⁻ χ in s, w g χ ∂η) = I⁻¹ * (ρ f univ * (∫⁻ χ in s, w g χ ∂η)) := by
      dsimp [c]
      ac_rfl
    _ = ρ g s := by rw [← hAvg, ← mul_assoc, ENNReal.inv_mul_cancel hI₀ hI_top, one_mul]

open scoped CompactlySupported in
/-- There is a regular Haar measure on the dual for which the Fourier transform
preserves the L² norm of every continuous compactly supported function. It suffices
to construct this measure by Fourier inversion at the identity for autocorrelations
of such functions. -/
theorem exists_lcaFourier_eLpNorm_eq_of_hasCompactSupport :
    ∃ ν : Measure (PontryaginDual G), ν.IsHaarMeasure ∧ ν.Regular ∧
      ∀ (f : G → ℂ), Continuous f → HasCompactSupport f →
        eLpNorm (lcaFourier μ f) 2 ν = eLpNorm f 2 μ := by
  choose ρ hρ using exists_lcaAutocorrelation_measure μ
  obtain ⟨ν, hHaar, hRegular, hDensity⟩ := exists_lcaFourier_weighted_haar μ ρ hρ
  refine ⟨ν, hHaar, hRegular, fun f hf hs ↦ ?_⟩
  let g : C_c(G, ℂ) := ⟨⟨f, hf⟩, hs⟩
  let : IsFiniteMeasure (ρ g) := (hρ g).1
  have hMass : ρ g univ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ :=
    lcaAutocorrelation_measure_univ μ g (ρ g) (hρ g).2.2
  have hSqEq : (∫⁻ χ, ‖lcaFourier μ f χ‖ₑ ^ 2 ∂ν) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    have h := congrArg (fun m : Measure (PontryaginDual G) ↦ m univ) (hDensity g)
    change (ν.withDensity (fun χ ↦ ‖lcaFourier μ f χ‖ₑ ^ 2)) univ = ρ g univ at h
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hMass] at h
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  have hFourier := continuous_lcaFourier μ (hf.integrable_of_hasCompactSupport (μ := μ) hs)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hFourier.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [hSqEq]

/-- Paper: Lemma D.1.1.2(4), p. 981. There is exactly one Plancherel measure. -/
theorem lcaPlancherelMeasure_existsUnique :
    ∃! ν : Measure (PontryaginDual G), IsLCAPlancherelMeasure μ ν := by
  obtain ⟨ν, hHaar, hReg, hNorm⟩ := exists_lcaFourier_eLpNorm_eq_of_hasCompactSupport μ
  let := hHaar
  let := hReg
  have hν := isLCAPlancherelMeasure_of_compactSupport μ ν hNorm
  exact ⟨ν, hν, fun ν' hν' ↦ isLCAPlancherelMeasure_unique μ hν' hν⟩

/-- The range of an L² Fourier isometry has trivial orthogonal complement.
Orthogonality to translates of each integrable test function forces the product of its
conjugated transform with the orthogonal vector to vanish almost everywhere. -/
private theorem lcaFourier_isometry_surjective
    {ν : Measure (PontryaginDual G)} [ν.Regular]
    (U : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν)
    (hU : ∀ (f : G → ℂ), Integrable f μ → ∀ (h₂ : MemLp f 2 μ),
      (U (h₂.toLp f) : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ f) :
    Function.Surjective U := by
  classical
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let R := U.toLinearMap.range
  have hClosed : IsClosed (R : Set (Lp ℂ 2 ν)) := U.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace R := hClosed.isComplete.completeSpace_coe
  suffices R = ⊤ from LinearMap.range_eq_top.mp this
  refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr ?_)
  intro g hg
  have hInner (f : G → ℂ) (hf : Integrable f μ) (h₂ : MemLp f 2 μ) :
      ∫ χ, g χ * star (lcaFourier μ f χ) ∂ν = 0 := by
    have hZero := (R.mem_orthogonal g).mp hg _ (U.toLinearMap.mem_range_self (h₂.toLp f))
    change inner ℂ (U (h₂.toLp f)) g = 0 at hZero
    rw [L2.inner_def] at hZero
    refine (integral_congr_ae ((hU f hf h₂).mono fun χ hχ ↦ ?_)).trans hZero
    rw [RCLike.inner_apply, starRingEnd_apply, hχ]
  have hProduct (f : G → ℂ) (hf : Integrable f μ) (h₂ : MemLp f 2 μ) :
      (fun χ ↦ g χ * star (lcaFourier μ f χ)) =ᵐ[ν] 0 := by
    have hInt : Integrable (fun χ ↦ g χ * star (lcaFourier μ f χ)) ν :=
      (L2.integrable_inner (𝕜 := ℂ) (U (h₂.toLp f)) g).congr
        ((hU f hf h₂).mono fun χ hχ ↦ by
          change inner ℂ (U (h₂.toLp f) χ) (g χ) = _
          rw [RCLike.inner_apply, starRingEnd_apply, hχ])
    refine ae_eq_zero_of_integral_mul_circle_eq_zero (X := PontryaginDual G) (D := G)
      (fun χ : PontryaginDual G ↦ χ.toMonoidHom)
      (fun a ↦ (continuous_eval_const (F := C(G, Circle)) a).comp
        (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous)
      (fun _ _ h ↦ PontryaginDual.ext (fun a ↦ congrArg (fun k : G →* Circle ↦ k a) h))
      hInt ?_
    intro a
    let m := measurePreserving_mul_left μ a⁻¹
    have hZero := hInner (fun x ↦ f (a⁻¹ * x)) (m.integrable_comp_of_integrable hf)
      (h₂.comp_measurePreserving m)
    refine (integral_congr_ae (.of_forall fun χ ↦ ?_)).trans hZero
    change g χ * star (lcaFourier μ f χ) * (χ a : ℂ) = _
    rw [lcaFourier_translate μ f a⁻¹ χ, star_mul, map_inv, Circle.coe_inv_eq_conj,
      ← Complex.star_def, star_star]
    ring
  -- A modulated indicator of a compact neighborhood gives a transform nonzero at each point.
  obtain ⟨K, hK, hK₁⟩ := exists_compact_mem_nhds (1 : G)
  have hKm := hK.isClosed.measurableSet
  have hKfin := (hK.measure_lt_top (μ := μ)).ne
  have hKpos : 0 < μ K := (isOpen_interior.measure_pos μ
    ⟨1, mem_interior_iff_mem_nhds.mpr hK₁⟩).trans_le (measure_mono interior_subset)
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKfin
  let f (ψ : PontryaginDual G) : G → ℂ := K.indicator fun x ↦ (ψ x : ℂ)
  have hfLp (ψ : PontryaginDual G) (p : ℝ≥0∞) : MemLp (f ψ) p μ :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr <|
      MemLp.of_bound (continuous_subtype_val.comp ψ.continuous).aestronglyMeasurable
        1 (.of_forall fun x ↦ (Circle.norm_coe (ψ x)).le)
  have hf (ψ : PontryaginDual G) : Integrable (f ψ) μ :=
    memLp_one_iff_integrable.mp (hfLp ψ 1)
  have hNonzero (ψ : PontryaginDual G) : lcaFourier μ (f ψ) ψ ≠ 0 := by
    unfold lcaFourier
    rw [show (fun x ↦ f ψ x * star (ψ x : ℂ)) = K.indicator (fun _ ↦ (1 : ℂ)) by
      funext x
      by_cases hx : x ∈ K
      · simp only [f, indicator_of_mem hx, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one]
      · simp [f, hx]]
    rw [integral_indicator hKm, integral_const, Measure.real, Measure.restrict_apply_univ,
      Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hKpos.ne' hKfin).ne'
  let O (ψ : PontryaginDual G) := {χ | lcaFourier μ (f ψ) χ ≠ 0}
  have hOpen (ψ : PontryaginDual G) : IsOpen (O ψ) :=
    isOpen_ne_fun (continuous_lcaFourier μ (hf ψ)) continuous_const
  have hLocal (ψ : PontryaginDual G) : ∀ᵐ χ ∂ν.restrict (O ψ), g χ = 0 := by
    filter_upwards [ae_restrict_of_ae (hProduct (f ψ) (hf ψ) (hfLp ψ 2)),
      ae_restrict_mem (hOpen ψ).measurableSet] with χ hχ hmem
    exact (mul_eq_zero.mp hχ).resolve_right (star_ne_zero.mpr hmem)
  have hCompact (L : Set (PontryaginDual G)) (hL : IsCompact L) :
      ∀ᵐ χ ∂ν.restrict L, g χ = 0 := by
    obtain ⟨t, -, ht⟩ := hL.elim_nhds_subcover O (fun ψ _ ↦ (hOpen ψ).mem_nhds (hNonzero ψ))
    exact ae_mono (Measure.restrict_mono ht le_rfl)
      ((ae_restrict_biUnion_finset_iff O t _).mpr (fun ψ _ ↦ hLocal ψ))
  -- Compact approximation of the integrable squared norm avoids a countability assumption.
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [L2.inner_def]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_lt_add
  intro ε hε
  let q (χ : PontryaginDual G) := inner ℂ (g χ) (g χ)
  have hq : Integrable q ν := L2.integrable_inner g g
  obtain ⟨L, -, hL, hTail⟩ := exists_isCompact_integral_norm_sdiff_lt hq MeasurableSet.univ hε
  have hZero : ∫ χ in L, q χ ∂ν = 0 := by
    have hqZero : q =ᵐ[ν.restrict L] (0 : PontryaginDual G → ℂ) :=
      (hCompact L hL).mono fun χ hχ ↦ by simp [q, hχ]
    rw [integral_congr_ae hqZero, Pi.zero_def, integral_zero]
  have hEq : (∫ χ, q χ ∂ν) = ∫ χ in Lᶜ, q χ ∂ν := by
    rw [← integral_add_compl hL.isClosed.measurableSet hq, hZero, zero_add]
  change ‖∫ χ, q χ ∂ν‖ < 0 + ε
  rw [hEq, zero_add]
  exact (norm_integral_le_integral_norm q).trans_lt (by rwa [← compl_eq_univ_sdiff] at hTail)

/-- Paper: Lemma D.1.1.2(4), p. 981. The Fourier transform on L¹ ∩ L²
extends uniquely to a unitary isomorphism on L². -/
theorem lcaFourier_unitary (ν : Measure (PontryaginDual G))
    (hν : IsLCAPlancherelMeasure μ ν) :
    ∃! U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν,
      ∀ (f : G → ℂ) (hf : Integrable f μ) (h₂ : MemLp f 2 μ),
        (U (h₂.toLp f) : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ f := by
  let : ν.Regular := hν.2.1
  let D : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {f | Integrable (f : G → ℂ) μ}
      zero_mem' := (integrable_zero G ℂ μ).congr (Lp.coeFn_zero ℂ 2 μ).symm
      add_mem' := fun {_ _} hf hg ↦ (hf.add hg).congr (Lp.coeFn_add _ _).symm
      smul_mem' := fun c _ hf ↦ (hf.smul c).congr (Lp.coeFn_smul c _).symm }
  have hDense : DenseRange D.subtype := by
    apply (Lp.simpleFunc.dense (E := ℂ) (p := 2) (μ := μ) ENNReal.ofNat_ne_top).mono
    intro f hf
    let g : Lp.simpleFunc ℂ 2 μ := ⟨f, hf⟩
    have hInt : Integrable (Lp.simpleFunc.toSimpleFunc g) μ :=
      (SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).mp (Lp.simpleFunc.memLp g)
    exact ⟨⟨f, hInt.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun g)⟩, rfl⟩
  have hPlancherel (f : D) := hν.2.2 f f.2 (Lp.memLp (f : Lp ℂ 2 μ))
  let transform (f : D) : Lp ℂ 2 ν := (hPlancherel f).1.toLp (lcaFourier μ f)
  have hTransform (f : D) : (transform f : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ f :=
    MemLp.coeFn_toLp _
  let F : D →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := transform
      map_add' f g := by
        apply Lp.ext
        filter_upwards [hTransform (f + g), hTransform f, hTransform g,
          Lp.coeFn_add (transform f) (transform g)] with χ hfg hf hg hAdd
        change transform (f + g) χ = (transform f + transform g) χ
        rw [hfg, hAdd, Pi.add_apply, hf, hg]
        unfold lcaFourier
        calc
          _ = ∫ x, ((f : Lp ℂ 2 μ) x + (g : Lp ℂ 2 μ) x) * star (χ x : ℂ) ∂μ :=
            integral_congr_ae ((Lp.coeFn_add (f : Lp ℂ 2 μ) g).mono fun x hx ↦ by
              change ((f : Lp ℂ 2 μ) + (g : Lp ℂ 2 μ)) x * _ = _
              rw [hx]
              rfl)
          _ = _ := by
            simp_rw [add_mul]
            exact integral_add (integrable_fourierIntegrand μ f.2 χ)
              (integrable_fourierIntegrand μ g.2 χ)
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [hTransform (c • f), hTransform f, Lp.coeFn_smul c (transform f)]
          with χ hcf hf hSmul
        change transform (c • f) χ = (c • transform f) χ
        rw [hcf, hSmul, Pi.smul_apply, hf]
        unfold lcaFourier
        calc
          _ = ∫ x, c • ((f : Lp ℂ 2 μ) x * star (χ x : ℂ)) ∂μ :=
            integral_congr_ae ((Lp.coeFn_smul c (f : Lp ℂ 2 μ)).mono fun x hx ↦ by
              change ((c • (f : Lp ℂ 2 μ)) : Lp ℂ 2 μ) x * _ = _
              rw [hx, Pi.smul_apply]
              exact smul_mul_assoc _ _ _)
          _ = _ := integral_smul c _ }
  have hNorm (f : D) : ‖F f‖ = ‖D.subtype f‖ := by
    change ‖(hPlancherel f).1.toLp (lcaFourier μ f)‖ = ‖(f : Lp ℂ 2 μ)‖
    rw [Lp.norm_toLp, Lp.norm_def, (hPlancherel f).2]
  let U := F.extendOfIsometry hDense hNorm
  have hU (f : G → ℂ) (hf : Integrable f μ) (h₂ : MemLp f 2 μ) :
      (U (h₂.toLp f) : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ f := by
    let x : D := ⟨h₂.toLp f, hf.congr h₂.coeFn_toLp.symm⟩
    have hEq : U (D.subtype x) = F x := F.extendOfIsometry_eq hDense hNorm x
    change (U (D.subtype x) : PontryaginDual G → ℂ) =ᵐ[ν] _
    rw [hEq]
    refine (hTransform x).trans (.of_forall fun χ ↦ integral_congr_ae ?_)
    exact h₂.coeFn_toLp.mono fun y hy ↦ by change _ * _ = _ * _; rw [hy]
  let e := LinearIsometryEquiv.ofSurjective U (lcaFourier_isometry_surjective μ U hU)
  refine ⟨e, hU, fun V hV ↦ ?_⟩
  apply LinearIsometryEquiv.ext
  intro f
  refine hDense.induction_on (p := fun w ↦ V w = e w) f
    (isClosed_eq V.continuous e.continuous) fun x ↦ ?_
  have hx := Lp.memLp (x : Lp ℂ 2 μ)
  have hEq : hx.toLp (x : G → ℂ) = D.subtype x := Lp.toLp_coeFn _ hx
  rw [← hEq]
  exact Lp.ext ((hV x x.2 hx).trans (hU x x.2 hx).symm)

omit [μ.IsHaarMeasure] in
/-- Pairing the inverse Fourier integral with an integrable function is adjoint to
the forward Fourier integral. Compactly supported approximations give a
product-measurable kernel on a rectangle with σ-finite sides. -/
private theorem lcaFourier_inversion_pairing
    (ν : Measure (PontryaginDual G)) [ν.Regular]
    {q : G → ℂ} {g : PontryaginDual G → ℂ} (hq : Integrable q μ) (hg : Integrable g ν) :
    (∫ x, (∫ χ, g χ * (χ x : ℂ) ∂ν) * star (q x) ∂μ) =
      ∫ χ, g χ * star (lcaFourier μ q χ) ∂ν := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨S, hSm, hqS, hS⟩ := hq.aefinStronglyMeasurable.exists_set_sigmaFinite
  obtain ⟨T, hTm, hgT, hT⟩ := hg.aefinStronglyMeasurable.exists_set_sigmaFinite
  let := hS
  let := hT
  obtain ⟨Q, hQK, hQC, hQ⟩ := exists_tendsto_ae_compactSupport hq
  obtain ⟨F, hFK, hFC, hF⟩ := exists_tendsto_ae_compactSupport hg
  let K (x : G) (χ : PontryaginDual G) := g χ * (χ x : ℂ) * star (q x)
  let A (n : ℕ) (p : G × PontryaginDual G) := F n p.2 * (p.2 p.1 : ℂ) * star (Q n p.1)
  have hEval : Continuous (fun p : G × PontryaginDual G ↦ (p.2 p.1 : ℂ)) :=
    continuous_subtype_val.comp ((continuous_eval (F := C(G, Circle))).comp
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_snd).prodMk continuous_fst))
  have hA (n : ℕ) : StronglyMeasurable (A n) := by
    apply HasCompactSupport.stronglyMeasurable_of_prod
      (((hFC n).comp continuous_snd |>.mul hEval).mul ((hQC n).comp continuous_fst).star)
    refine HasCompactSupport.intro ((hQK n).prod (hFK n)) ?_
    intro p hp
    by_cases hx : p.1 ∈ tsupport (Q n)
    · simp [image_eq_zero_of_notMem_tsupport (fun hχ ↦ hp ⟨hx, hχ⟩)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  let k (p : G × PontryaginDual G) := limUnder atTop (fun n ↦ A n p)
  have hk : StronglyMeasurable k := StronglyMeasurable.limUnder hA
  have hLimit (x : G) (χ : PontryaginDual G)
      (hx : Tendsto (fun n ↦ Q n x) atTop (𝓝 (q x)))
      (hχ : Tendsto (fun n ↦ F n χ) atTop (𝓝 (g χ))) : k (x, χ) = K x χ :=
    ((hχ.mul tendsto_const_nhds).mul hx.star).limUnder_eq
  have hInt : Integrable k ((μ.restrict S).prod (ν.restrict T)) := by
    apply (integrable_prod_iff hk.aestronglyMeasurable).2
    have hRow (x : G) : Integrable (K x) ν :=
      (hg.mul_bdd (c := 1) (hEval.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (.of_forall fun χ ↦ (Circle.norm_coe (χ x)).le)).mul_const _
    have heq : ∀ᵐ x ∂μ.restrict S, (fun χ ↦ k (x, χ)) =ᵐ[ν.restrict T] K x :=
      (ae_restrict_of_ae hQ).mono fun x hx ↦ (ae_restrict_of_ae hF).mono fun χ hχ ↦
        hLimit x χ hx hχ
    refine ⟨heq.mono fun x hx ↦ (hRow x).restrict.congr hx.symm,
      (hq.norm.const_mul (∫ χ in T, ‖g χ‖ ∂ν)).restrict.congr ?_⟩
    filter_upwards [heq] with x hx
    symm
    calc
      _ = ∫ χ in T, ‖K x χ‖ ∂ν := integral_congr_ae (hx.mono fun _ h ↦ congrArg norm h)
      _ = _ := by simp only [K, norm_mul, Circle.norm_coe, mul_one, norm_star, integral_mul_const]
  have hRow : ∀ᵐ x ∂μ, (∫ χ in T, k (x, χ) ∂ν) = ∫ χ, K x χ ∂ν := by
    filter_upwards [hQ] with x hx
    rw [integral_congr_ae ((ae_restrict_of_ae hF).mono fun χ hχ ↦ hLimit x χ hx hχ)]
    exact setIntegral_eq_integral_of_ae_compl_eq_zero
      ((ae_restrict_iff' hTm.compl).mp hgT |>.mono fun χ hχ hm ↦ by simp [K, hχ hm])
  have hCol : ∀ᵐ χ ∂ν, (∫ x in S, k (x, χ) ∂μ) = ∫ x, K x χ ∂μ := by
    filter_upwards [hF] with χ hχ
    rw [integral_congr_ae ((ae_restrict_of_ae hQ).mono fun x hx ↦ hLimit x χ hx hχ)]
    exact setIntegral_eq_integral_of_ae_compl_eq_zero
      ((ae_restrict_iff' hSm.compl).mp hqS |>.mono fun x hx hm ↦ by simp [K, hx hm])
  calc
    _ = ∫ x, ∫ χ, K x χ ∂ν ∂μ := by simp_rw [K, integral_mul_const]
    _ = ∫ x in S, ∫ χ, K x χ ∂ν ∂μ := by
      symm
      exact setIntegral_eq_integral_of_ae_compl_eq_zero
        ((ae_restrict_iff' hSm.compl).mp hqS |>.mono fun x hx hm ↦ by simp [K, hx hm])
    _ = ∫ x in S, ∫ χ in T, k (x, χ) ∂ν ∂μ :=
      integral_congr_ae (ae_restrict_of_ae (hRow.mono fun _ h ↦ h.symm))
    _ = ∫ χ in T, ∫ x in S, k (x, χ) ∂μ ∂ν := integral_integral_swap hInt
    _ = ∫ χ in T, ∫ x, K x χ ∂μ ∂ν := integral_congr_ae (ae_restrict_of_ae hCol)
    _ = ∫ χ, ∫ x, K x χ ∂μ ∂ν := setIntegral_eq_integral_of_ae_compl_eq_zero
      ((ae_restrict_iff' hTm.compl).mp hgT |>.mono fun χ hχ hm ↦ by simp [K, hχ hm])
    _ = _ := by
      congr with χ
      simp only [K, mul_assoc, integral_const_mul, lcaFourier, Complex.star_def,
        ← integral_conj, map_mul, starRingEnd_self_apply]
      congr 1
      apply integral_congr_ae
      exact .of_forall fun x ↦ mul_comm _ _

/-- The nonzero set of a function vanishing at infinity has a σ-finite carrier. -/
private theorem lcaFourier_inversion_finStronglyMeasurable (u : C₀(G, ℂ)) :
    AEFinStronglyMeasurable (u : G → ℂ) μ := by
  let K (n : ℕ) : Set G := {x | 1 / ((n : ℝ) + 1) ≤ ‖u x‖}
  have hK (n : ℕ) : IsCompact (K n) := by
    have hc : IsClosed (K n) := isClosed_le continuous_const u.continuous.norm
    obtain ⟨L, hL, hsub⟩ := mem_cocompact.mp
      ((Metric.tendsto_nhds.mp u.zero_at_infty') _ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact hL.of_isClosed_subset hc fun x hx ↦ by
      by_contra hxL
      change 1 / ((n : ℝ) + 1) ≤ ‖u x‖ at hx
      have hlt : dist (u x) 0 < 1 / ((n : ℝ) + 1) := hsub hxL
      exact not_lt_of_ge hx (dist_zero_right (u x) ▸ hlt)
  let S := ⋃ n, K n
  have hS : MeasurableSet S := MeasurableSet.iUnion fun n ↦ (hK n).isClosed.measurableSet
  have hu : ∀ x ∈ Sᶜ, u x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne)
    exact hx (mem_iUnion.mpr ⟨n, hn.le⟩)
  have hσ : SigmaFinite (μ.restrict S) := by
    refine ⟨⟨⟨fun n ↦ K n ∪ Sᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply ((hK n).isClosed.measurableSet.union hS.compl),
        union_inter_distrib_right, compl_inter_self, union_empty]
      exact (measure_mono inter_subset_left).trans_lt (hK n).measure_lt_top
    · rw [← iUnion_union]
      exact union_compl_self S
  exact (u.continuous.stronglyMeasurable.finStronglyMeasurable_of_set_sigmaFinite
    hS hu hσ).aefinStronglyMeasurable

/-- The inverse integral of an integrable square-integrable function represents the
inverse of the Plancherel isometry, as shown by testing against finite-measure sets. -/
private theorem lcaFourier_inversion_adjoint
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (hU : ∀ (q : G → ℂ) (_hq : Integrable q μ) (hq₂ : MemLp q 2 μ),
      (U (hq₂.toLp q) : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ q)
    {g : PontryaginDual G → ℂ} (hg : Integrable g ν) (hg₂ : MemLp g 2 ν) :
    ∃ u : C₀(G, ℂ), (u : G → ℂ) =ᵐ[μ] (U.symm (hg₂.toLp g) : G → ℂ) ∧
      ∀ x, u x = ∫ χ, g χ * (χ x : ℂ) ∂ν := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  obtain ⟨H, hH⟩ := lcaFourier_zeroAtInfty ν hg
  let e : CocompactMap G (PontryaginDual (PontryaginDual G)) :=
    ⟨⟨pontryaginDual_eval, pontryaginDual_eval.continuous⟩,
      isClosedEmbedding_pontryaginDual_eval.tendsto_cocompact⟩
  let u : C₀(G, ℂ) := (H.comp e).comp
    ⟨⟨Inv.inv, continuous_inv⟩, (Homeomorph.inv G).isClosedEmbedding.tendsto_cocompact⟩
  have hu (x : G) : u x = lcaFourier ν g (pontryaginDual_eval x⁻¹) :=
    hH (pontryaginDual_eval x⁻¹)
  have hIntegral (x : G) : u x = ∫ χ, g χ * (χ x : ℂ) ∂ν := by
    rw [hu]
    apply integral_congr_ae
    exact .of_forall fun χ ↦ by
      change g χ * star (χ x⁻¹ : ℂ) = _
      rw [map_inv, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
  refine ⟨u, ?_, hIntegral⟩
  let v := U.symm (hg₂.toLp g)
  apply AEFinStronglyMeasurable.ae_eq_of_forall_setIntegral_eq _ _ _
    (lcaFourier_inversion_finStronglyMeasurable μ u)
    ((Lp.memLp v).aefinStronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top)
  · intro A _ hA
    let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hA.ne
    exact Integrable.of_bound u.continuous.aestronglyMeasurable ‖u.toBCF‖
      (.of_forall u.toBCF.norm_coe_le_norm)
  · exact fun A _ hA ↦ integrableOn_Lp_of_measure_ne_top v (by norm_num) hA.ne
  · intro A hA hAμ
    let q : G → ℂ := A.indicator fun _ ↦ 1
    have hq : Integrable q μ := memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 hA.nullMeasurableSet 1 (.inr hAμ.ne))
    have hq₂ : MemLp q 2 μ := memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr hAμ.ne)
    have hIndic (w : G → ℂ) : (∫ x, w x * star (q x) ∂μ) = ∫ x in A, w x ∂μ := by
      rw [← integral_indicator hA]
      congr with x
      by_cases hx : x ∈ A <;> simp [q, hx]
    have hv : (U v : PontryaginDual G → ℂ) =ᵐ[ν] g := by
      rw [show U v = hg₂.toLp g from U.apply_symm_apply _]
      exact hg₂.coeFn_toLp
    calc
      _ = ∫ x, (∫ χ, g χ * (χ x : ℂ) ∂ν) * star (q x) ∂μ := by
        simp_rw [← hIntegral]
        exact (hIndic u).symm
      _ = ∫ χ, g χ * star (lcaFourier μ q χ) ∂ν :=
        lcaFourier_inversion_pairing μ ν hq hg
      _ = inner ℂ (U (hq₂.toLp q)) (U v) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hv, hU q hq hq₂] with χ hχ hχ'
        rw [RCLike.inner_apply, starRingEnd_apply, hχ, hχ']
      _ = inner ℂ (hq₂.toLp q) v := U.inner_map_map _ _
      _ = _ := by
        rw [← hIndic v, L2.inner_def]
        exact integral_congr_ae (hq₂.coeFn_toLp.mono fun x hx ↦ by
          change inner ℂ ((hq₂.toLp q) x) (v x) = v x * star (q x)
          rw [RCLike.inner_apply, starRingEnd_apply, hx])

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
/-- A function carried by a σ-finite set and zero almost everywhere on every compact set
vanishes almost everywhere for a regular measure. -/
private theorem lcaFourier_inversion_ae_zero {d : G → ℂ}
    (hd : AEFinStronglyMeasurable d μ)
    (hCompact : ∀ K : Set G, IsCompact K → d =ᵐ[μ.restrict K] 0) : d =ᵐ[μ] 0 := by
  obtain ⟨S, hS, hZero, hσ⟩ := hd.exists_set_sigmaFinite
  let := hσ
  refine ae_of_ae_restrict_of_ae_restrict_compl S ?_ hZero
  rw [← Measure.restrict_univ (μ := μ.restrict S), ← iUnion_spanningSets (μ.restrict S)]
  apply (ae_restrict_iUnion_iff _ _).2
  intro n
  let A := spanningSets (μ.restrict S) n ∩ S
  have hAm : MeasurableSet A := (measurableSet_spanningSets (μ.restrict S) n).inter hS
  have hA : μ A < ⊤ := by
    rw [← Measure.restrict_apply (measurableSet_spanningSets (μ.restrict S) n)]
    exact measure_spanningSets_lt_top _ _
  rw [Measure.restrict_restrict (measurableSet_spanningSets (μ.restrict S) n)]
  change d =ᵐ[μ.restrict A] 0
  obtain ⟨d₀, hd₀, hEq⟩ := hd
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae hEq) ?_
  let B := {x | d₀ x ≠ 0}
  have hB : MeasurableSet B :=
    (hd₀.stronglyMeasurable.measurableSet_eq_fun stronglyMeasurable_zero).compl
  change ∀ᵐ x ∂μ.restrict A, d₀ x = 0
  rw [ae_iff]
  change μ.restrict A B = 0
  rw [Measure.restrict_apply hB]
  by_contra hpos
  obtain ⟨K, hKB, hK, hKpos⟩ := (hB.inter hAm).exists_lt_isCompact_of_ne_top
    ((measure_mono inter_subset_right).trans_lt hA).ne (pos_iff_ne_zero.mpr hpos)
  have hKZero : d₀ =ᵐ[μ.restrict K] 0 := Filter.EventuallyEq.trans (ae_restrict_of_ae hEq.symm) (hCompact K hK)
  obtain ⟨x, hx, hx0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hKpos.ne' hKZero
  exact (hKB hx).1 hx0

/-- Paper: Lemma D.1.1.2(5), p. 981. An integrable function with integrable Fourier
transform has a unique continuous representative. At the inverse of each group element
its value is the double Fourier transform at the corresponding evaluation character. -/
theorem lcaFourier_inversion {f : G → ℂ} (hf : Integrable f μ)
    (ν : Measure (PontryaginDual G)) (hν : IsLCAPlancherelMeasure μ ν)
    (hF : Integrable (lcaFourier μ f) ν) :
    ∃ u : C₀(G, ℂ), (u : G → ℂ) =ᵐ[μ] f ∧
      (∀ v : C(G, ℂ), (v : G → ℂ) =ᵐ[μ] f → ∀ x, v x = u x) ∧
      ∀ x : G, u x⁻¹ = lcaFourier ν (lcaFourier μ f) (pontryaginDual_eval x) := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  obtain ⟨U, hU, -⟩ := lcaFourier_unitary μ ν hν
  have hF₂ : MemLp (lcaFourier μ f) 2 ν := by
    apply (integrable_norm_rpow_iff hF.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (hF.norm.mul_const (∫ x, ‖f x‖ ∂μ)).mono' (hF.aestronglyMeasurable.norm.pow 2)
      (.of_forall fun χ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (norm_lcaFourier_le_integral_norm μ f χ)
          (norm_nonneg (lcaFourier μ f χ)))
  let v := U.symm (hF₂.toLp (lcaFourier μ f))
  have hv : (U v : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ f := by
    rw [show U v = _ from U.apply_symm_apply _]
    exact hF₂.coeFn_toLp
  let d : G → ℂ := f - v
  have hd := hf.aefinStronglyMeasurable.sub
    ((Lp.memLp v).aefinStronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top)
  -- The difference from the inverse Plancherel class pairs to zero with inverse integrals.
  have hOrth {g : PontryaginDual G → ℂ} (hg : Integrable g ν) (hg₂ : MemLp g 2 ν) :
      (∫ x, (∫ χ, g χ * (χ x : ℂ) ∂ν) * star (d x) ∂μ) = 0 := by
    obtain ⟨w, hw, hInt⟩ := lcaFourier_inversion_adjoint μ ν U hU hg hg₂
    have hw₂ : MemLp (w : G → ℂ) 2 μ := (Lp.memLp _).ae_eq hw.symm
    have hfw : Integrable (fun x ↦ w x * star (f x)) μ :=
      (hf.norm.mul_const ‖w.toBCF‖).mono'
        (w.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable.star)
        (.of_forall fun x ↦ by
          change ‖w x * star (f x)‖ ≤ ‖f x‖ * ‖w.toBCF‖
          rw [norm_mul, norm_star, mul_comm]
          exact mul_le_mul_of_nonneg_left (w.toBCF.norm_coe_le_norm x) (norm_nonneg (f x)))
    have hvw : Integrable (fun x ↦ w x * star (v x)) μ :=
      memLp_one_iff_integrable.mp (hw₂.fun_mul (Lp.memLp v).star)
    simp_rw [← hInt]
    change (∫ x, w x * star (f x - v x) ∂μ) = 0
    simp_rw [star_sub, mul_sub]
    rw [integral_sub hfw hvw, sub_eq_zero]
    calc
      _ = ∫ χ, g χ * star (lcaFourier μ f χ) ∂ν := by
        simp_rw [hInt]
        exact lcaFourier_inversion_pairing μ ν hf hg
      _ = inner ℂ (U v) (hg₂.toLp g) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hv, hg₂.coeFn_toLp] with χ hχ hχ'
        rw [RCLike.inner_apply, starRingEnd_apply, hχ, hχ']
      _ = inner ℂ v (U.symm (hg₂.toLp g)) := by
        simpa only [U.apply_symm_apply] using U.inner_map_map v (U.symm (hg₂.toLp g))
      _ = _ := by
        rw [L2.inner_def]
        exact integral_congr_ae (hw.mono fun x hx ↦ by
          change inner ℂ (v x) (U.symm (hg₂.toLp g) x) = w x * star (v x)
          rw [RCLike.inner_apply, starRingEnd_apply, ← hx])
  -- Modulated indicators produce inverse integrals nonzero at any prescribed point.
  obtain ⟨K, hK, hK₁⟩ := exists_compact_mem_nhds (1 : PontryaginDual G)
  have hKm := hK.isClosed.measurableSet
  have hKfin := (hK.measure_lt_top (μ := ν)).ne
  have hKpos : 0 < ν K := (isOpen_interior.measure_pos ν
    ⟨1, mem_interior_iff_mem_nhds.mpr hK₁⟩).trans_le (measure_mono interior_subset)
  let : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hKfin
  let g (a : G) : PontryaginDual G → ℂ := K.indicator (fun χ ↦ star (χ a : ℂ))
  have hg (a : G) (p : ℝ≥0∞) : MemLp (g a) p ν :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr <|
      MemLp.of_bound (continuous_subtype_val.comp (pontryaginDual_eval a).continuous).star.aestronglyMeasurable
        1 (.of_forall fun χ ↦ by simp)
  let w (a : G) (x : G) := ∫ χ, g a χ * (χ x : ℂ) ∂ν
  have hw (a : G) :
      Continuous (w a) ∧ MemLp (w a) 2 μ ∧ ∃ C : ℝ, ∀ x, ‖w a x‖ ≤ C := by
    obtain ⟨p, hp, hInt⟩ := lcaFourier_inversion_adjoint μ ν U hU
      (memLp_one_iff_integrable.mp (hg a 1)) (hg a 2)
    have he : (p : G → ℂ) = w a := funext hInt
    rw [← he]
    exact ⟨p.continuous, (Lp.memLp _).ae_eq hp.symm, ‖p.toBCF‖, p.toBCF.norm_coe_le_norm⟩
  have hNonzero (a : G) : w a a ≠ 0 := by
    change (∫ χ, g a χ * (χ a : ℂ) ∂ν) ≠ 0
    rw [show (fun χ ↦ g a χ * (χ a : ℂ)) = K.indicator (fun _ ↦ (1 : ℂ)) by
      funext χ
      by_cases hχ : χ ∈ K
      · simp only [g, indicator_of_mem hχ, mul_comm, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one]
      · simp [g, hχ]]
    rw [integral_indicator hKm, integral_const, Measure.real, Measure.restrict_apply_univ,
      Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hKpos.ne' hKfin).ne'
  have hLocal (a : G) : (fun x ↦ d x * star (w a x)) =ᵐ[μ] 0 := by
    obtain ⟨hwC, hw₂, C, hC⟩ := hw a
    have hfw : Integrable (fun x ↦ f x * star (w a x)) μ :=
      hf.mul_bdd hwC.star.aestronglyMeasurable
        (.of_forall fun x ↦ by simpa only [norm_star] using hC x)
    have hvw : Integrable (fun x ↦ v x * star (w a x)) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp v).fun_mul hw₂.star)
    apply ae_eq_zero_of_lcaFourier_eq_zero μ (by
      simpa only [d, Pi.sub_apply, sub_mul, Pi.sub_def] using hfw.sub hvw)
    intro ψ
    -- Translating the dual test multiplies its inverse integral by a character.
    let gψ (χ : PontryaginDual G) := g a (ψ⁻¹ * χ)
    have hgψ (p : ℝ≥0∞) : MemLp gψ p ν :=
      (hg a p).comp_measurePreserving (measurePreserving_mul_left ν ψ⁻¹)
    have hShift (x : G) : (∫ χ, gψ χ * (χ x : ℂ) ∂ν) = w a x * (ψ x : ℂ) := by
      rw [← integral_mul_left_eq_self (μ := ν) (fun χ ↦ gψ χ * (χ x : ℂ)) ψ]
      simp only [gψ, inv_mul_cancel_left, show ∀ χ : PontryaginDual G,
        ((ψ * χ) x : ℂ) = (ψ x : ℂ) * (χ x : ℂ) from
          fun χ ↦ Circle.coe_mul _ _]
      simp only [w, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun χ ↦ by ring)
    have h := hOrth (memLp_one_iff_integrable.mp (hgψ 1)) (hgψ 2)
    have hc := congrArg (starRingEnd ℂ) h
    rw [← integral_conj, map_zero] at hc
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hc
    change d x * star (w a x) * star (ψ x : ℂ) =
      star ((∫ χ, gψ χ * (χ x : ℂ) ∂ν) * star (d x))
    rw [hShift, star_mul, star_mul, star_star]
    ring
  -- Compact sets admit finite subcovers by the nonzero sets of these inverse integrals.
  have hZero : d =ᵐ[μ] 0 := by
    apply lcaFourier_inversion_ae_zero μ hd
    intro L hL
    let O (a : G) := {x | w a x ≠ 0}
    have hOpen (a : G) : IsOpen (O a) := isOpen_ne_fun (hw a).1 continuous_const
    have hO (a : G) : d =ᵐ[μ.restrict (O a)] 0 := by
      filter_upwards [ae_restrict_of_ae (hLocal a), ae_restrict_mem (hOpen a).measurableSet]
        with x hx hmem
      exact (mul_eq_zero.mp hx).resolve_right (star_ne_zero.mpr hmem)
    obtain ⟨t, -, ht⟩ := hL.elim_nhds_subcover O (fun a _ ↦ (hOpen a).mem_nhds (hNonzero a))
    exact ae_mono (Measure.restrict_mono ht le_rfl)
      ((ae_restrict_biUnion_finset_iff O t _).mpr (fun a _ ↦ hO a))
  have hfv : f =ᵐ[μ] (v : G → ℂ) := hZero.mono fun x hx ↦ sub_eq_zero.mp hx
  obtain ⟨u, hu, hIntegral⟩ := lcaFourier_inversion_adjoint μ ν U hU hF hF₂
  have huf := hu.trans hfv.symm
  refine ⟨u, huf, fun v hv x ↦ ?_, fun x ↦ ?_⟩
  · exact congrFun (Measure.eq_of_ae_eq (hv.trans huf.symm) v.continuous u.continuous) x
  · rw [hIntegral]
    apply integral_congr_ae
    exact .of_forall fun χ ↦ by
      change lcaFourier μ f χ * (χ x⁻¹ : ℂ) = lcaFourier μ f χ * star (χ x : ℂ)
      rw [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- The integral of an L¹ convolution is the product of the integrals of its factors. -/
theorem integral_lcaConvolution {f g : G → ℂ} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    (∫ x, lcaConvolution μ f g x ∂μ) = (∫ y, f y ∂μ) * (∫ z, g z ∂μ) := by
  obtain ⟨S, k, hσ, hk, hs, hrow, hcol⟩ := lcaConvolution_kernel μ hf hg
  have hzeroRow (x : G) (hx : x ∉ S) (y : G) : k (x, y) = 0 :=
    Function.notMem_support.mp fun h ↦ hx (hs h).1
  have hzeroCol (y : G) (hy : y ∉ S) (x : G) : k (x, y) = 0 :=
    Function.notMem_support.mp fun h ↦ hy (hs h).2
  -- Fubini applies to the kernel on its σ-finite supporting rectangle.
  have hInt : Integrable k ((μ.restrict S).prod (μ.restrict S)) := by
    refine (integrable_prod_iff' hk.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · apply ae_mono Measure.restrict_le_self
      filter_upwards [hcol] with y hy
      exact (((hg.comp_mul_left y⁻¹).const_mul (f y)).congr
        (hy.mono fun _ hx ↦ hx.symm)).restrict
    · refine (hf.norm.mul_const (∫ z, ‖g z‖ ∂μ)).restrict.congr ?_
      apply ae_mono Measure.restrict_le_self
      filter_upwards [hcol] with y hy
      symm
      calc
        _ = ∫ x, ‖k (x, y)‖ ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx ↦ by simp [hzeroRow x hx])
        _ = ∫ x, ‖f y * g (y⁻¹ * x)‖ ∂μ :=
          integral_congr_ae (hy.mono fun _ hx ↦ congrArg norm hx)
        _ = _ := by
          simp only [norm_mul, integral_const_mul, integral_mul_left_eq_self (fun z ↦ ‖g z‖)]
  have hrowIntegral (x : G) : (∫ y in S, k (x, y) ∂μ) = lcaConvolution μ f g x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hzeroCol · · x)).trans
      (integral_congr_ae (hrow x))
  calc
    _ = ∫ x in S, ∫ y in S, k (x, y) ∂μ ∂μ := by
      simp_rw [← hrowIntegral]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ by simp [hzeroRow x hx])).symm
    _ = ∫ y in S, ∫ x in S, k (x, y) ∂μ ∂μ := integral_integral_swap hInt
    _ = ∫ y, ∫ x, k (x, y) ∂μ ∂μ := by
      have hcolIntegral (y : G) : (∫ x in S, k (x, y) ∂μ) = ∫ x, k (x, y) ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (hzeroRow · · y)
      simp_rw [hcolIntegral]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy ↦ by simp [hzeroCol y hy])
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hcol] with y hy
      rw [integral_congr_ae hy, integral_const_mul, integral_mul_left_eq_self g]

/-- Paper: Lemma D.1.1.2(6), p. 981. The Fourier transform takes L¹ convolution
to pointwise multiplication on the dual. -/
theorem lcaFourier_convolution {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    lcaFourier μ (lcaConvolution μ f g) = lcaFourier μ f * lcaFourier μ g := by
  funext χ
  change (∫ x, lcaConvolution μ f g x * star (χ x : ℂ) ∂μ) =
    (∫ x, f x * star (χ x : ℂ) ∂μ) * (∫ x, g x * star (χ x : ℂ) ∂μ)
  rw [← integral_lcaConvolution μ (integrable_fourierIntegrand μ hf χ)
    (integrable_fourierIntegrand μ hg χ)]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    simp only [lcaConvolution, ← integral_mul_const]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      have hχ : (χ x : ℂ) = (χ y : ℂ) * (χ (y⁻¹ * x) : ℂ) := by
        rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
      rw [hχ, star_mul]
      ring

/-- Multiplying an L² function by a character translates its Plancherel transform. -/
private theorem lcaFourier_unitary_modulation (μ : Measure G)
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure]
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (hU : ∀ (f : G → ℂ), Integrable f μ → ∀ (hf : MemLp f 2 μ),
      (U (hf.toLp f) : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ f)
    (ψ : PontryaginDual G) (f : Lp ℂ 2 μ) :
    ∃ g : Lp ℂ 2 μ, (g : G → ℂ) =ᵐ[μ] (fun x ↦ (ψ x : ℂ) * f x) ∧
      (U g : PontryaginDual G → ℂ) =ᵐ[ν] (fun χ ↦ U f (ψ⁻¹ * χ)) := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let m := measurePreserving_mul_left ν ψ⁻¹
  let c (x : G) : ℂ := ψ x
  have hc : MemLp c ∞ μ := memLp_top_of_bound
    (continuous_subtype_val.comp ψ.continuous).aestronglyMeasurable 1
      (.of_forall fun x ↦ (Circle.norm_coe (ψ x)).le)
  have hMem (v : Lp ℂ 2 μ) : MemLp (fun x ↦ c x * v x) 2 μ :=
    hc.fun_mul (Lp.memLp v)
  let M (v : Lp ℂ 2 μ) := (hMem v).toLp (fun x ↦ c x * v x)
  have hM (v : Lp ℂ 2 μ) : (M v : G → ℂ) =ᵐ[μ] (fun x ↦ c x * v x) :=
    (hMem v).coeFn_toLp
  refine ⟨M f, hM f, ?_⟩
  let T := Lp.compMeasurePreservingₗᵢ ℂ (ψ⁻¹ * ·) m (p := 2) (E := ℂ)
  have hT (v : Lp ℂ 2 ν) : (T v : PontryaginDual G → ℂ) =ᵐ[ν] (fun χ ↦ v (ψ⁻¹ * χ)) :=
    Lp.coeFn_compMeasurePreserving v m
  suffices hEq : U (M f) = T (U f) by
    rw [hEq]
    exact hT (U f)
  have hMc : Continuous M := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro v w
    simp only [dist_eq_norm]
    have hNorm : ∀ᵐ x ∂μ, ‖(M v - M w) x‖ = ‖(v - w) x‖ := by
      filter_upwards [hM v, hM w, Lp.coeFn_sub (M v) (M w), Lp.coeFn_sub v w]
        with x hv hw h₁ h₂
      simp only [Pi.sub_apply] at h₁ h₂
      rw [h₁, h₂, hv, hw, ← mul_sub, norm_mul, Circle.norm_coe (ψ x), one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ h ↦ h.le))
      (Lp.norm_le_norm_of_ae_le (hNorm.mono fun _ h ↦ h.ge))
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) (p := 2) ENNReal.ofNat_ne_top).induction_on f
    (isClosed_eq (U.continuous.comp hMc) (T.continuous.comp U.continuous)) ?_
  intro s
  let v : Lp ℂ 2 μ := s
  have hv : Integrable (v : G → ℂ) μ :=
    ((SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).mp
      (Lp.simpleFunc.memLp s)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun s)
  have hMv : Integrable (fun x ↦ c x * v x) μ :=
    memLp_one_iff_integrable.mp (hc.fun_mul (memLp_one_iff_integrable.mpr hv))
  have hUv : (U v : PontryaginDual G → ℂ) =ᵐ[ν] lcaFourier μ v := by
    simpa only [Lp.toLp_coeFn] using hU _ hv (Lp.memLp v)
  change U (M v) = T (U v)
  apply Lp.ext
  filter_upwards [hU _ hMv (hMem v), hT (U v), m.quasiMeasurePreserving.ae_eq_comp hUv]
    with χ h₁ h₂ h₃
  rw [h₁, h₂, show U v (ψ⁻¹ * χ) = lcaFourier μ v (ψ⁻¹ * χ) from h₃]
  unfold lcaFourier
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    change c x * v x * star (χ x : ℂ) = v x * star (((ψ x)⁻¹ * χ x : Circle) : ℂ)
    rw [Circle.coe_mul, star_mul, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
    change (ψ x : ℂ) * v x * _ = _
    ring

/-- A nonzero L² function with orthogonal modulations gives a normalized measure
whose Fourier–Stieltjes coefficients vanish at those modulations. -/
private theorem probability_of_l2_orthogonality (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (f : Lp ℂ 2 μ) (hf : f ≠ 0) {V : Set (PontryaginDual G)}
    (hZero : ∀ ψ ∉ V, ∫ x, (ψ x : ℂ) * (‖f x‖ ^ 2 : ℝ) ∂μ = 0) :
    ∃ ν : Measure G, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧
      ∀ ψ ∉ V, ∫ x, (ψ x : ℂ) ∂ν = 0 := by
  let w (x : G) := ‖f x‖ ^ 2
  have hw : ∀ x, 0 ≤ w x := fun x ↦ sq_nonneg _
  have hSq (x : G) : inner ℂ (f x) (f x) = (w x : ℂ) := by
    change _ = ((‖f x‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (f x)
  have hInt : Integrable w μ := by
    simpa only [hSq, RCLike.re_to_complex, Complex.ofReal_re]
      using (L2.integrable_inner (𝕜 := ℂ) f f).re
  let ρ := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hρ {s : Set G} (hs : MeasurableSet s) :
      ρ s = ENNReal.ofReal (∫ x in s, w x ∂μ) := by
    rw [withDensity_apply _ hs,
      ofReal_integral_eq_lintegral_ofReal hInt.integrableOn (.of_forall hw)]
  have hMass : ρ univ = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [hρ MeasurableSet.univ, Measure.restrict_univ]
    congr 1
    have hSelf : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K f
    rw [L2.inner_def] at hSelf
    simp_rw [hSq, integral_complex_ofReal] at hSelf
    exact Complex.ofReal_injective hSelf
  have hFinite : IsFiniteMeasure ρ := ⟨hMass ▸ ENNReal.ofReal_lt_top⟩
  have hPos : ρ univ ≠ 0 := by
    rw [hMass]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hf))).ne'
  have hRegular : ρ.InnerRegular := by
    constructor
    intro s hs r hr
    have hrTop := hr.ne_top
    have hr' : r.toReal < ∫ x in s, w x ∂μ := by
      rw [hρ hs] at hr
      exact ENNReal.toReal_lt_of_lt_ofReal hr
    obtain ⟨K, hKs, hK, hTail⟩ := exists_isCompact_integral_norm_sdiff_lt hInt hs
      (sub_pos.mpr hr')
    simp only [Real.norm_of_nonneg (hw _)] at hTail
    refine ⟨K, hKs, hK, ?_⟩
    rw [hρ hK.isClosed.measurableSet, ← ENNReal.ofReal_toReal hrTop,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
    have hSplit := setIntegral_sdiff hK.isClosed.measurableSet hInt.integrableOn hKs
    linarith
  refine ⟨(ρ univ)⁻¹ • ρ, ⟨?_⟩, inferInstance, fun ψ hψ ↦ ?_⟩
  · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hPos (measure_ne_top ρ _)]
  · rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀
      hInt.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw _), Complex.real_smul, mul_comm (w _ : ℂ)]
    change _ * (∫ x, (ψ x : ℂ) * (‖f x‖ ^ 2 : ℝ) ∂μ) = 0
    rw [hZero ψ hψ, mul_zero]

end Fourier

section Pontryagin

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

open scoped Pointwise in
/-- For each identity neighborhood in the dual, there is an inner-regular probability
measure on the group whose Fourier–Stieltjes transform vanishes off that neighborhood.
One route is to take the autocorrelation of a bump on the dual and use Plancherel to
represent it by the squared modulus of the inverse transform of the bump. -/
theorem exists_pontryaginDual_localized_integral [MeasurableSpace G] [BorelSpace G]
    {V : Set (PontryaginDual G)} (hV : V ∈ 𝓝 (1 : PontryaginDual G)) :
    ∃ ν : Measure G, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧
      ∀ ψ ∉ V, ∫ x, (ψ x : ℂ) ∂ν = 0 := by
  let : MeasurableSpace (PontryaginDual G) := borel _
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨ν, hν, -⟩ := lcaPlancherelMeasure_existsUnique μ
  let : ν.IsHaarMeasure := hν.1
  obtain ⟨U, hU, -⟩ := lcaFourier_unitary μ ν hν
  -- Choose a compact neighborhood whose pairwise quotients lie in V.
  obtain ⟨W, hW, -, hWinv, hWV⟩ := exists_closed_nhds_one_inv_eq_mul_subset hV
  obtain ⟨K, ⟨hK₁, hK⟩, hKW⟩ := (compact_basis_nhds (1 : PontryaginDual G)).mem_iff.mp hW
  have hKm := hK.isClosed.measurableSet
  have hKfin := (hK.measure_lt_top (μ := ν)).ne
  have hKpos := (ν.measure_pos_of_mem_nhds hK₁).ne'
  let a := indicatorConstLp (μ := ν) 2 hKm hKfin (1 : ℂ)
  have ha : (a : PontryaginDual G → ℂ) =ᵐ[ν] K.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have haNe : a ≠ 0 := by
    intro hz
    have hn := norm_indicatorConstLp (p := 2) (μ := ν) (hs := hKm) (hμs := hKfin) (c := (1 : ℂ))
      (by norm_num) ENNReal.ofNat_ne_top
    have hp := ENNReal.toReal_pos hKpos hKfin
    change ‖a‖ = _ at hn
    simp only [hz, norm_zero, norm_one, one_mul] at hn
    exact (Real.rpow_pos_of_pos hp _).ne' hn.symm
  let f := U.symm a
  have hUf : U f = a := U.apply_symm_apply a
  refine probability_of_l2_orthogonality μ f (U.symm.map_eq_zero_iff.not.mpr haNe) ?_
  intro ψ hψ
  obtain ⟨g, hg, hUg⟩ := lcaFourier_unitary_modulation μ ν U hU ψ f
  -- The transforms of f and g have disjoint supports up to null sets.
  have hUtf : inner ℂ (U f) (U g) = 0 := by
    let m := measurePreserving_mul_left ν ψ⁻¹
    rw [hUf] at hUg
    rw [L2.inner_def, hUf]
    rw [← integral_zero (α := PontryaginDual G) (μ := ν) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [ha, hUg, m.quasiMeasurePreserving.ae_eq_comp ha] with χ hχ hχ' hShift
    change a χ = _ at hχ
    change U g χ = _ at hχ'
    rw [hχ, hχ', show a (ψ⁻¹ * χ) = _ from hShift]
    by_cases hχK : χ ∈ K
    · have hOutside : ψ⁻¹ * χ ∉ K := by
        intro h
        apply hψ
        apply hWV
        refine ⟨χ, hKW hχK, (ψ⁻¹ * χ)⁻¹, ?_, by simp [mul_comm]⟩
        rw [← hWinv]
        exact Set.inv_mem_inv.mpr (hKW h)
      simp [indicator_of_notMem hOutside]
    · simp [indicator_of_notMem hχK]
  rw [U.inner_map_map, L2.inner_def] at hUtf
  refine (integral_congr_ae (hg.mono fun x hx ↦ ?_)).trans hUtf
  rw [RCLike.inner_apply, starRingEnd_apply, hx, mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Paper: Theorem D.1.1.1(2), p. 980. Evaluation gives the canonical topological
group isomorphism with the double dual. -/
theorem pontryaginDual_bidual :
    ∃ e : G ≃ₜ* PontryaginDual (PontryaginDual G),
      ∀ x χ, e x χ = χ x := by
  let e := pontryaginDual_eval (G := G)
  have hEmb := isClosedEmbedding_pontryaginDual_eval (G := G)
  have hSurj : Function.Surjective e := by
    intro η
    by_contra hη
    -- Choose a transform that vanishes on the translate of the evaluation image by η⁻¹.
    let V := ((η * ·) ⁻¹' Set.range e)ᶜ
    have hV : V ∈ 𝓝 (1 : PontryaginDual (PontryaginDual G)) :=
      (hEmb.isClosed_range.preimage (continuous_const.mul continuous_id)).isOpen_compl.mem_nhds
        (by simpa [V] using hη)
    let : MeasurableSpace (PontryaginDual G) := borel _
    let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
    obtain ⟨ν, hν, hReg, hZero⟩ := exists_pontryaginDual_localized_integral hV
    let := hν
    let := hReg
    have hTest (x : G) : ∫ χ, (η⁻¹ χ : ℂ) * (χ x : ℂ) ∂ν = 0 := by
      have hx : η⁻¹ * e x ∉ V := by simp [V]
      exact hZero _ hx
    have hz := pontryaginDual_integral_mul_eq_zero ν η⁻¹ hTest η
    have hProd (χ : PontryaginDual G) : (η⁻¹ χ : ℂ) * (η χ : ℂ) = 1 := by
      rw [← Circle.coe_mul]
      change ((η⁻¹ * η) χ : ℂ) = 1
      rw [inv_mul_cancel, PontryaginDual.one_apply, Circle.coe_one]
    simp [hProd] at hz
  let equiv := MulEquiv.ofBijective e.toMonoidHom ⟨hEmb.injective, hSurj⟩
  have hOpen := hEmb.isInducing.isOpenMap (by rw [hSurj.range_eq]; exact isOpen_univ)
  exact ⟨equiv.toContinuousMulEquiv (fun _ ↦
    (hOpen.isQuotientMap e.continuous hSurj).isCoinducing.isOpen_preimage),
    fun _ _ ↦ rfl⟩

end Pontryagin

section Weil

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (H : Subgroup G) (hH : IsClosed (H : Set G))

local instance : MeasurableSpace (G ⧸ H) := borel _

/-- Paper: (D.1.2.1), p. 983. Integrate over the translate of the subgroup represented
by a quotient point. The representative is chosen by `Quotient.out`. -/
def lcaCosetIntegral (μH : Measure H) (f : G → ℂ) (q : G ⧸ H) : ℂ :=
  ∫ h : H, f (q.out * (h : G)) ∂μH

/-- Paper: (D.1.2.1), p. 983. If the fibre is integrable at a representative,
the quotient integral agrees with integration using that representative. -/
theorem lcaCosetIntegral_mk (μH : Measure H) [μH.IsHaarMeasure] (f : G → ℂ) (x : G)
    (hf : Integrable (fun h : H ↦ f (x * (h : G))) μH) :
    lcaCosetIntegral H μH f (QuotientGroup.mk x) =
      ∫ h : H, f (x * (h : G)) ∂μH := by
  rw [lcaCosetIntegral]
  set y : G := Quotient.out (QuotientGroup.mk x) with hydef
  have hy : QuotientGroup.mk y = QuotientGroup.mk x := Quotient.out_eq' _
  have hk : y⁻¹ * x ∈ H := QuotientGroup.eq.mp hy
  let k : H := ⟨y⁻¹ * x, hk⟩
  have hxe : x = y * (k : G) := by
    simp [k]
  rw [hxe]
  have hassoc : ∀ h : H, y * (k : G) * (h : G) = y * ((k * h : H) : G) := by
    intro h
    rw [Subgroup.coe_mul, mul_assoc]
  simp_rw [hassoc]
  exact (MeasureTheory.integral_mul_left_eq_self (fun h : H ↦ f (y * (h : G))) k).symm

/-- Paper: Theorem D.1.2.1, p. 983. A regular Haar measure on the quotient
is normalized by Weil's formula on continuous compactly supported test functions. -/
def IsWeilQuotientMeasure (μ : Measure G) (μH : Measure H) (ν : Measure (G ⧸ H)) : Prop :=
  ν.IsHaarMeasure ∧ ν.Regular ∧
    ∀ f : C(G, ℂ), HasCompactSupport f →
      (∫ x, f x ∂μ) = ∫ q, lcaCosetIntegral H μH f q ∂ν

/-- Paper: Theorem D.1.2.1, p. 983. Taking the quotient by the trivial
subgroup, normalized to mass one, recovers the pushforward of the group measure. -/
theorem isWeilQuotientMeasure_bot (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    IsWeilQuotientMeasure (⊥ : Subgroup G) μ Measure.count
      (μ.map (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G))) := by
  let : BorelSpace (G ⧸ (⊥ : Subgroup G)) := ⟨rfl⟩
  let e := (QuotientGroup.quotientBot (G := G)).symm
  let h := e.toEquiv.toHomeomorphOfContinuousOpen
    QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe
  refine ⟨e.isHaarMeasure_map μ h.continuous h.symm.continuous, Measure.Regular.map h, ?_⟩
  intro f _
  have hcoset (q : G ⧸ (⊥ : Subgroup G)) :
      lcaCosetIntegral (⊥ : Subgroup G) Measure.count f q = f (h.symm q) := by
    have hout : q.out = h.symm q :=
      h.injective ((Quotient.out_eq' q).trans (h.apply_symm_apply q).symm)
    simp [lcaCosetIntegral, Subsingleton.count_eq_dirac (1 : (⊥ : Subgroup G)), hout]
  simp_rw [hcoset]
  change (∫ x, f x ∂μ) = ∫ q, f (h.symm q) ∂(μ.map h)
  simpa only [Homeomorph.toMeasurableEquiv_coe, h.symm_apply_apply] using
    (integral_map_equiv (μ := μ) h.toMeasurableEquiv (fun q ↦ f (h.symm q))).symm

variable (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
variable (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]

include hH in
/-- Paper: Theorem D.1.2.1, p. 983. There is a unique quotient Haar measure
satisfying Weil's formula for compactly supported continuous functions. -/
theorem weilQuotientMeasure_existsUnique :
    ∃! ν : Measure (G ⧸ H), IsWeilQuotientMeasure H μ μH ν := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : IsClosed (H : Set G) := hH
  let h := TopologicalGroup.IsSES.ofClosedSubgroup H hH
  let ν₀ : Measure (G ⧸ H) := MeasureTheory.Measure.haar
  let μ₀ := h.inducedMeasure μH ν₀
  let c := Measure.haarScalarFactor μ μ₀
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'
  have hμ : μ = c • μ₀ := Measure.isMulLeftInvariant_eq_smul_of_regular μ μ₀
  let ν := c • ν₀
  let hνH : ν.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul ν₀ hc
  have hν : IsWeilQuotientMeasure H μ μH ν := by
    refine ⟨hνH, inferInstance, ?_⟩
    intro f hf
    let f' : CompactlySupportedContinuousMap G ℂ := ⟨f, hf⟩
    have hfib (q : G ⧸ H) : h.pushforward μH f' q = lcaCosetIntegral H μH f q := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change h.pushforward μH f' ((QuotientGroup.mk' H) x) = _
      rw [h.pushforward_apply_apply]
      exact (lcaCosetIntegral_mk H μH f x (h.pullback f' x).integrable).symm
    change (∫ x, f' x ∂μ) = ∫ q, lcaCosetIntegral H μH f q ∂(c • ν₀)
    rw [hμ, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_inducedMeasure_complex h μH ν₀ f', h.integrate_apply]
    simp_rw [hfib]
  refine ⟨ν, hν, ?_⟩
  intro ν' hν'
  let : ν'.IsHaarMeasure := hν'.1
  let : ν'.Regular := hν'.2.1
  let d := Measure.haarScalarFactor ν' ν
  have hνeq : ν' = d • ν := Measure.isMulLeftInvariant_eq_smul_of_regular ν' ν
  obtain ⟨g, hg, hnonneg, hpos⟩ := exists_continuous_nonneg_pos (1 : G)
  let f : C(G, ℂ) := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hf : HasCompactSupport (f : G → ℂ) := hg.comp_left Complex.ofReal_zero
  have hI : (∫ x, f x ∂μ) ≠ 0 := by
    change (∫ x, (g x : ℂ) ∂μ) ≠ 0
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr (g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hg hnonneg hpos).ne'
  have hscalar := hν'.2.2 f hf
  rw [hνeq, integral_smul_nnreal_measure, ← hν.2.2 f hf] at hscalar
  have hunit : d = 1 := by
    have he : (1 : ℂ) * (∫ x, f x ∂μ) = ((d : ℝ) : ℂ) * (∫ x, f x ∂μ) := by
      simpa only [one_mul, NNReal.smul_def, Complex.real_smul] using hscalar
    exact_mod_cast (mul_right_cancel₀ hI he).symm
  simpa [hunit] using hνeq

include hH in
/-- Left Haar measure of a fibre does not depend on the representative of the coset. -/
lemma fibreMeasure_eq_of_mk_eq {U : Set G} {x y : G}
    (hxy : (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk y) :
    μH {h : H | x * (h : G) ∈ U} = μH {h : H | y * (h : G) ∈ U} := by
  have hk : x⁻¹ * y ∈ H := QuotientGroup.eq.mp hxy
  let k : H := ⟨x⁻¹ * y, hk⟩
  have hy : y = x * (k : G) := by simp [k]
  have hset :
      {h : H | y * (h : G) ∈ U} =
        (fun h : H => k * h) ⁻¹' {h : H | x * (h : G) ∈ U} := by
    ext h
    simp only [mem_preimage, Set.mem_setOf_eq, hy, Subgroup.coe_mul, mul_assoc]
  have hembed : MeasurableEmbedding (fun h : H => k * h) :=
    (Homeomorph.mulLeft k).measurableEmbedding
  rw [hset, ← hembed.map_apply, map_mul_left_eq_self]

open scoped Pointwise in
include hH in
/-- The fibre measure of an open set, as a function on the quotient, is lower semicontinuous. -/
lemma fibreMeasure_open_lowerSemicontinuous {U : Set G} (hU : IsOpen U) :
    LowerSemicontinuous fun q : G ⧸ H => μH {h : H | q.out * (h : G) ∈ U} := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  rw [isOpen_iff_mem_nhds]
  intro q hq
  let x : G := q.out
  have hxq : QuotientGroup.mk x = q := Quotient.out_eq' q
  let V : Set H := {h : H | x * (h : G) ∈ U}
  have hVopen : IsOpen V :=
    hU.preimage ((continuous_const_mul x).comp continuous_subtype_val)
  have hVr : r < μH V := by simpa [V, x] using hq
  obtain ⟨K, hKV, hKc, hKμ⟩ :=
    (Measure.Regular.innerRegular (μ := μH)) hVopen r hVr
  let ι : H → G := fun h => x * (h : G)
  have hι : Continuous ι := (continuous_const_mul x).comp continuous_subtype_val
  have hKG : IsCompact (ι '' K) := hKc.image hι
  have hKGU : ι '' K ⊆ U := by
    rintro _ ⟨h, hh, rfl⟩
    exact hKV hh
  obtain ⟨W, hW, hWK⟩ := compact_open_separated_mul_left hKG hU hKGU
  have hWx : (fun v : G => v * x) '' W ∈ 𝓝 x := by
    have hmem : (Homeomorph.mulRight x) '' W ∈ 𝓝 (Homeomorph.mulRight x 1) := by
      rw [← (Homeomorph.mulRight x).map_nhds_eq (1 : G)]
      exact image_mem_map hW
    simpa [Homeomorph.coe_mulRight] using hmem
  have hπ : 𝓝 q = Filter.map (QuotientGroup.mk : G → G ⧸ H) (𝓝 x) := by
    simpa [hxq] using QuotientGroup.nhds_eq H x
  refine mem_of_superset (by
      rw [hπ]
      exact image_mem_map (m := (QuotientGroup.mk : G → G ⧸ H)) hWx) ?_
  rintro _ ⟨y, hyW, rfl⟩
  rw [mem_preimage, mem_Ioi]
  rcases hyW with ⟨v, hv, rfl⟩
  have hKy : K ⊆ {h : H | (v * x) * (h : G) ∈ U} := by
    intro h hh
    have hvK : v * (x * (h : G)) ∈ W * (ι '' K) := by
      exact Set.mul_mem_mul hv ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hWK hvK
  have hle : μH K ≤ μH {h : H | (v * x) * (h : G) ∈ U} := measure_mono hKy
  have hinv := fibreMeasure_eq_of_mk_eq H hH μH (U := U) (x := v * x)
    (y := (QuotientGroup.mk (v * x)).out)
    (Quotient.out_eq' (QuotientGroup.mk (v * x))).symm
  simpa [hinv] using hKμ.trans_le hle

include hH in
/-- Fibre integrals of a compactly supported continuous function are continuous on the quotient. -/
lemma continuous_realFibreIntegral {g : G → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    Continuous fun q : G ⧸ H => ∫ h : H, g (q.out * (h : G)) ∂μH := by
  haveI : IsClosed (H : Set G) := hH
  let ses : TopologicalGroup.IsSES (H.subtype) (QuotientGroup.mk' H) :=
    TopologicalGroup.IsSES.ofClosedSubgroup H hH
  let f' : CompactlySupportedContinuousMap G ℂ :=
    ⟨⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hg⟩, hgs.comp_left Complex.ofReal_zero⟩
  have hpt : ∀ q : G ⧸ H,
      ses.pushforward μH f' q =
        Complex.ofReal (∫ h : H, g (q.out * (h : G)) ∂μH) := by
    intro q
    have hfib : ses.pushforward μH f' q = lcaCosetIntegral H μH (f' : G → ℂ) q := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change ses.pushforward μH f' ((QuotientGroup.mk' H) x) = _
      rw [ses.pushforward_apply_apply]
      exact (lcaCosetIntegral_mk H μH (f' : G → ℂ) x (ses.pullback f' x).integrable).symm
    rw [hfib, lcaCosetIntegral]
    exact integral_complex_ofReal (μ := μH) (f := fun h : H => g (q.out * (h : G)))
  have hre : (fun q : G ⧸ H => ∫ h : H, g (q.out * (h : G)) ∂μH) =
      fun q => (ses.pushforward μH f' q).re := by
    ext q
    rw [hpt, Complex.ofReal_re]
  rw [hre]
  exact Complex.continuous_re.comp (ses.pushforward μH f').continuous

include hH in
/-- At a quotient point where a test function sits strictly under the fibre measure of an open
set, a compactly supported bump in that set has strictly larger fibre integral nearby. -/
lemma exists_fibreBump_lt (ν : Measure (G ⧸ H))
    (_hν : IsWeilQuotientMeasure H μ μH ν) {U : Set G} (hU : IsOpen U)
    {ψ : G ⧸ H → ℝ} (hψ : Continuous ψ)
    {q : G ⧸ H} {c : ℝ} (hc : 0 ≤ c)
    (hlt : ENNReal.ofReal c < μH {h : H | q.out * (h : G) ∈ U}) :
    ∃ V : Set (G ⧸ H), IsOpen V ∧ q ∈ V ∧ ∃ g : G → ℝ, Continuous g ∧ HasCompactSupport g ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧ (∀ x, x ∉ U → g x = 0) ∧
      ∀ q' ∈ V, c < ∫ h : H, g (q'.out * (h : G)) ∂μH := by
  let x : G := q.out
  have hxq : (QuotientGroup.mk x : G ⧸ H) = q := Quotient.out_eq' q
  let fibre : Set H := {h : H | x * (h : G) ∈ U}
  have hfibre : IsOpen fibre :=
    hU.preimage ((continuous_const_mul x).comp continuous_subtype_val)
  have hlt' : ENNReal.ofReal c < μH fibre := by
    simpa [fibre, x, hxq] using hlt
  obtain ⟨L, hLf, hLc, hLμ⟩ :=
    (Measure.Regular.innerRegular (μ := μH)) hfibre (ENNReal.ofReal c) hlt'
  let ι : H → G := fun h => x * (h : G)
  have hι : Continuous ι := (continuous_const_mul x).comp continuous_subtype_val
  have hLG : IsCompact (ι '' L) := hLc.image hι
  have hLGU : ι '' L ⊆ U := by
    rintro _ ⟨h, hh, rfl⟩
    exact hLf hh
  obtain ⟨⟨gC, gcont⟩, hg1, hg0, hgs, hg01⟩ :=
    exists_continuous_one_zero_of_isCompact hLG hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hLGU)
  have hgU : ∀ y, y ∉ U → gC y = 0 := by
    intro y hy
    exact hg0 hy
  have hint : c < ∫ h : H, gC (x * (h : G)) ∂μH := by
    haveI : IsClosed (H : Set G) := hH
    let ιH : H → G := fun h => x * (h : G)
    have hιemb : IsClosedEmbedding ιH :=
      (Homeomorph.mulLeft x).isClosedEmbedding.comp (IsClosedEmbedding.subtypeVal hH)
    have hsupp : HasCompactSupport (fun h : H => gC (ιH h)) :=
      HasCompactSupport.intro (hιemb.isProperMap.isCompact_preimage hgs) (by
        intro h hh
        exact image_eq_zero_of_notMem_tsupport hh)
    have hgint : Integrable (fun h : H => gC (ιH h)) μH :=
      (gcont.comp hιemb.continuous).integrable_of_hasCompactSupport hsupp
    have hone : (L.indicator (fun _ => (1 : ℝ≥0∞))) ≤ fun h => ENNReal.ofReal (gC (ιH h)) := by
      intro h
      by_cases hh : h ∈ L
      · have : gC (ιH h) = 1 := hg1 (mem_image_of_mem ι hh)
        simp [hh, this]
      · simp [hh]
    have hlin : μH L ≤ ENNReal.ofReal (∫ h, gC (ιH h) ∂μH) := by
      calc μH L = ∫⁻ h in L, (1 : ℝ≥0∞) ∂μH := (setLIntegral_one L).symm
        _ = ∫⁻ h, L.indicator (fun _ => (1 : ℝ≥0∞)) h ∂μH :=
            (lintegral_indicator hLc.measurableSet _).symm
        _ ≤ ∫⁻ h, ENNReal.ofReal (gC (ιH h)) ∂μH := lintegral_mono hone
        _ = ENNReal.ofReal (∫ h, gC (ιH h) ∂μH) :=
            (ofReal_integral_eq_lintegral_ofReal hgint
              (Eventually.of_forall fun h => (hg01 (ιH h)).1)).symm
    have hltL : ENNReal.ofReal c < ENNReal.ofReal (∫ h, gC (ιH h) ∂μH) := hLμ.trans_le hlin
    have hposint : 0 < ∫ h, gC (ιH h) ∂μH := by
      by_contra hle
      have heq : ∫ h, gC (ιH h) ∂μH = 0 :=
        le_antisymm (le_of_not_gt hle) (integral_nonneg fun h => (hg01 (ιH h)).1)
      have hμ0 : μH L = 0 := by
        have := hlin
        rw [heq, ENNReal.ofReal_zero] at this
        exact le_antisymm this bot_le
      rw [hμ0] at hLμ
      exact not_lt_of_ge bot_le hLμ
    exact (ENNReal.ofReal_lt_ofReal_iff hposint).mp hltL
  have hcont := continuous_realFibreIntegral H hH μH gcont hgs
  have hpos : ∀ᶠ q' in 𝓝 q, c < ∫ h : H, gC (q'.out * (h : G)) ∂μH := by
    have hgt : c < ∫ h : H, gC (q.out * (h : G)) ∂μH := by simpa [x] using hint
    exact tendsto_const_nhds.eventually_lt (hcont.tendsto q) hgt
  rw [eventually_nhds_iff] at hpos
  obtain ⟨V, hVq, hVo, hV⟩ := hpos
  refine ⟨V, hVo, hV, gC, gcont, hgs, fun y => (hg01 y).1, fun y => (hg01 y).2, hgU, hVq⟩

include hH in
/-- Weil's formula for a nonnegative compactly supported continuous function, in real form. -/
lemma integral_eq_integral_realFibreIntegral (ν : Measure (G ⧸ H))
    (hν : IsWeilQuotientMeasure H μ μH ν) {g : G → ℝ} (hg : Continuous g)
    (hgs : HasCompactSupport g) :
    ∫ x, g x ∂μ = ∫ q, (∫ h : H, g (q.out * (h : G)) ∂μH) ∂ν := by
  let fC : C(G, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hg⟩
  have hfC : HasCompactSupport (fC : G → ℂ) := hgs.comp_left Complex.ofReal_zero
  have hW := hν.2.2 fC hfC
  have hfib : ∀ q, lcaCosetIntegral H μH (fC : G → ℂ) q =
      Complex.ofReal (∫ h : H, g (q.out * (h : G)) ∂μH) := by
    intro q
    rw [lcaCosetIntegral]
    exact integral_complex_ofReal (μ := μH) (f := fun h : H => g (q.out * (h : G)))
  have hleft : ∫ x, fC x ∂μ = Complex.ofReal (∫ x, g x ∂μ) := integral_complex_ofReal
  have hright : ∫ q, lcaCosetIntegral H μH (fC : G → ℂ) q ∂ν =
      Complex.ofReal (∫ q, (∫ h : H, g (q.out * (h : G)) ∂μH) ∂ν) := by
    simp_rw [hfib]
    exact integral_complex_ofReal
  have hcont : Continuous fun q : G ⧸ H => ∫ h : H, g (q.out * (h : G)) ∂μH :=
    continuous_realFibreIntegral H hH μH hg hgs
  have hint : Integrable (fun q : G ⧸ H => ∫ h : H, g (q.out * (h : G)) ∂μH) ν := by
    let _ : BorelSpace (G ⧸ H) := ⟨rfl⟩
    haveI : ν.IsHaarMeasure := hν.1
    haveI : ν.Regular := hν.2.1
    haveI : IsClosed (H : Set G) := hH
    let ses := TopologicalGroup.IsSES.ofClosedSubgroup H hH
    let f' : CompactlySupportedContinuousMap G ℂ := ⟨fC, hfC⟩
    have heq : ∀ q, ses.pushforward μH f' q = lcaCosetIntegral H μH (fC : G → ℂ) q := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change ses.pushforward μH f' ((QuotientGroup.mk' H) x) = _
      rw [ses.pushforward_apply_apply]
      exact (lcaCosetIntegral_mk H μH (f' : G → ℂ) x (ses.pullback f' x).integrable).symm
    have hre : (fun q => ∫ h, g (q.out * (h : G)) ∂μH) =
        fun q => (ses.pushforward μH f' q).re := by
      ext q
      rw [heq, hfib]
      rfl
    rw [hre]
    exact (Complex.continuous_re.comp (ses.pushforward μH f').continuous).integrable_of_hasCompactSupport
      ((ses.pushforward μH f').hasCompactSupport.comp_left (Complex.zero_re))
  rw [hleft, hright, Complex.ofReal_inj] at hW
  exact hW

omit [T2Space G] [LocallyCompactSpace G] [μH.Regular] in
include hH in
private lemma weilTest_fibre_integrable {E : Type*} [NormedAddCommGroup E]
    {f : G → E} (hc : Continuous f) (hs : HasCompactSupport f) (q : G ⧸ H) :
    Integrable (fun h : H ↦ f (q.out * (h : G))) μH := by
  let i : H → G := fun h ↦ q.out * (h : G)
  have hi : IsClosedEmbedding i :=
    (Homeomorph.mulLeft q.out).isClosedEmbedding.comp (IsClosedEmbedding.subtypeVal hH)
  exact (hc.comp hi.continuous).integrable_of_hasCompactSupport
    (.intro (hi.isProperMap.isCompact_preimage hs) fun x hx ↦
      image_eq_zero_of_notMem_tsupport (f := f) (x := i x) hx)

omit [μH.Regular] in
include hH in
private lemma weilTest_average {f : G → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Continuous (lcaCosetIntegral H μH f) ∧ HasCompactSupport (lcaCosetIntegral H μH f) := by
  have : IsClosed (H : Set G) := hH
  let ses := TopologicalGroup.IsSES.ofClosedSubgroup H hH
  let g : CompactlySupportedContinuousMap G ℂ := ⟨⟨f, hc⟩, hs⟩
  have he : (ses.pushforward μH g : G ⧸ H → ℂ) = lcaCosetIntegral H μH f := by
    funext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change ses.pushforward μH g ((QuotientGroup.mk' H) x) = _
    rw [ses.pushforward_apply_apply]
    exact (lcaCosetIntegral_mk H μH f x (ses.pullback g x).integrable).symm
  rw [← he]
  exact ⟨(ses.pushforward μH g).continuous, (ses.pushforward μH g).hasCompactSupport⟩

omit [μH.Regular] in
include hH in
private lemma weilTest_realAverage_integrable (ν : Measure (G ⧸ H)) [ν.IsHaarMeasure]
    {g : G → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun q : G ⧸ H ↦ ∫ h : H, g (q.out * (h : G)) ∂μH) ν := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  obtain ⟨h₁, h₂⟩ := weilTest_average H hH μH (Complex.continuous_ofReal.comp hc)
    (hs.comp_left Complex.ofReal_zero)
  have he : (fun q : G ⧸ H ↦ ∫ h : H, g (q.out * (h : G)) ∂μH) =
      Complex.re ∘ lcaCosetIntegral H μH (Complex.ofReal ∘ g) := by
    funext q
    simp [Function.comp_def, lcaCosetIntegral, integral_complex_ofReal]
  rw [he]
  exact (Complex.continuous_re.comp h₁).integrable_of_hasCompactSupport
    (h₂.comp_left Complex.zero_re)

include hH in
/-- On a compact subset of a strict fibre level set, finitely many test bumps give a
single minorant for the open set upstairs. -/
private lemma weil_fibre_level_compact (ν : Measure (G ⧸ H))
    (hν : IsWeilQuotientMeasure H μ μH ν) {U : Set G} (hU : IsOpen U) (hUf : μ U ≠ ⊤)
    {K : Set (G ⧸ H)} (hK : IsCompact K) {c : ℝ} (hc : 0 ≤ c)
    (hlev : ∀ q ∈ K, ENNReal.ofReal c < μH {h : H | q.out * (h : G) ∈ U}) :
    ν.real K * c ≤ μ.real U := by
  classical
  have : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have : ν.IsHaarMeasure := hν.1
  choose V hVo hV g hgc hgs hg0 hg1 hgU hgt using fun q : K ↦
    exists_fibreBump_lt H hH μ μH ν hν hU (continuous_const (y := (0 : ℝ))) hc (hlev q q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVo (fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hV _⟩)
  let b (x : G) := min (∑ i ∈ t, g i x) 1
  have hbc : Continuous b := (continuous_finsetSum _ fun i _ ↦ hgc i).min continuous_const
  have hbs : HasCompactSupport b := by
    have hs : HasCompactSupport (∑ i ∈ t, g i) := by
      clear hbc b ht
      induction t using Finset.induction_on with
      | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : G → ℝ))
      | insert i t hi ih => simpa [hi] using (hgs i).add ih
    simpa only [Function.comp_def, Finset.sum_apply] using
      hs.comp_left (g := fun y : ℝ ↦ min y 1) (by norm_num)
  have hb0 x : 0 ≤ b x := le_min (Finset.sum_nonneg fun i _ ↦ hg0 i x) zero_le_one
  have hmajor : K.indicator (fun _ ↦ c) ≤ fun q ↦ ∫ h : H, b (q.out * (h : G)) ∂μH := by
    intro q
    by_cases hq : q ∈ K
    · rw [indicator_of_mem hq]
      obtain ⟨i, hi, hVq⟩ := mem_iUnion₂.mp (ht hq)
      refine (hgt i q hVq).le.trans (integral_mono_of_nonneg (.of_forall fun h ↦ hg0 i _)
        (weilTest_fibre_integrable H hH μH hbc hbs q) (.of_forall fun h ↦ ?_))
      exact le_min (Finset.single_le_sum (fun j _ ↦ hg0 j _) hi) (hg1 i _)
    · simpa [hq] using integral_nonneg (μ := μH) (fun h : H ↦ hb0 (q.out * (h : G)))
  have hle := integral_mono_of_nonneg (μ := ν)
    (.of_forall (indicator_nonneg (fun _ _ ↦ hc)))
    (weilTest_realAverage_integrable H hH μH ν hbc hbs) (.of_forall hmajor)
  rw [integral_indicator_const _ hK.isClosed.measurableSet,
    ← integral_eq_integral_realFibreIntegral H hH μ μH ν hν hbc hbs] at hle
  refine hle.trans ?_
  have hU1 := (integrable_indicator_iff hU.measurableSet).mpr
    (integrableOn_const (C := (1 : ℝ)) hUf)
  calc ∫ x, b x ∂μ ≤ ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        integral_mono_of_nonneg (.of_forall hb0) hU1 (.of_forall fun x ↦ by
          by_cases hx : x ∈ U
          · simp [hx, b]
          · simp [b, hx, fun i ↦ hgU i x hx])
    _ = μ.real U := by simp [integral_indicator_const _ hU.measurableSet]

include hH in
/-- Null sets upstairs are null on almost every fibre. Outer regularity lets us apply
the compact level estimate to open supersets of arbitrarily small measure. -/
private lemma ae_weil_fibre (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ μH ν)
    {P : G → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ q : G ⧸ H ∂ν, ∀ᵐ h : H ∂μH, P (q.out * (h : G)) := by
  have : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have : ν.IsHaarMeasure := hν.1
  have : ν.Regular := hν.2.1
  let S := {x | ¬ P x}
  let m (s : Set G) (q : G ⧸ H) := μH {h : H | q.out * (h : G) ∈ s}
  have hz : μ S = 0 := ae_iff.mp hP
  have hsmall (r : ℝ≥0) (hr : 0 < r) : ∀ᵐ q ∂ν, m S q ≤ r := by
    rw [ae_iff]
    by_contra hpos
    obtain ⟨a, ha, ha'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr hpos)
    obtain ⟨U, hSU, hU, hUf⟩ := S.exists_isOpen_lt_of_lt (μ := μ) (↑(a * r) : ℝ≥0∞)
      (by rw [hz, ENNReal.coe_pos]; exact mul_pos (ENNReal.coe_pos.mp ha) hr)
    have hsub : {q | ¬ m S q ≤ ↑r} ⊆ {q | ↑r < m U q} := fun q hq ↦
      (lt_of_not_ge hq).trans_le (measure_mono fun _ hh ↦ hSU hh)
    have ho : IsOpen {q | ↑r < m U q} :=
      (fibreMeasure_open_lowerSemicontinuous H hH μH hU).isOpen_preimage _
    obtain ⟨K, hKU, hK, haK⟩ := (Measure.Regular.innerRegular (μ := ν)) ho _
      (ha'.trans_le (measure_mono hsub))
    have hKf := hK.measure_lt_top (μ := ν)
    have h1 := weil_fibre_level_compact H hH μ μH ν hν hU (hUf.trans_le le_top).ne hK r.2
      (fun q hq ↦ by
        change ENNReal.ofReal (r : ℝ) < m U q
        rw [ENNReal.ofReal_coe_nnreal]
        exact hKU hq)
    have h2 : (a : ℝ) < ν.real K := by
      simpa [Measure.real] using (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hKf.ne).mpr haK
    have h3 : μ.real U < (a : ℝ) * r := by
      simpa [Measure.real] using (ENNReal.toReal_lt_toReal (hUf.trans_le le_top).ne
        ENNReal.coe_ne_top).mpr hUf
    exact (not_lt_of_ge h1) (h3.trans (mul_lt_mul_of_pos_right h2 hr))
  have hall : ∀ᵐ q ∂ν, ∀ r : ℚ, 0 < (r : ℝ).toNNReal → m S q ≤ ↑(r : ℝ).toNNReal :=
    ae_all_iff.mpr fun r ↦ by
      by_cases hr : 0 < (r : ℝ).toNNReal
      · filter_upwards [hsmall _ hr] with q hq using fun _ ↦ hq
      · exact .of_forall fun _ h ↦ (hr h).elim
  filter_upwards [hall] with q hq
  apply ae_iff.mpr
  change m S q = 0
  by_contra h
  obtain ⟨r, -, hr, hr'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp (pos_iff_ne_zero.mpr h)
  exact (not_lt_of_ge (hq r (ENNReal.coe_pos.mp hr))) hr'

include hH in
/-- The fibre integral of the norm of a compact test satisfies Weil in lower-integral form. -/
private lemma weilTest_fibreNorm (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ μH ν)
    {g : G → ℂ} (hc : Continuous g) (hs : HasCompactSupport g) :
    let B (q : G ⧸ H) := ∫⁻ h : H, ‖g (q.out * (h : G))‖ₑ ∂μH
    Measurable B ∧ (∫⁻ q, B q ∂ν) = ∫⁻ x, ‖g x‖ₑ ∂μ := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have : ν.IsHaarMeasure := hν.1
  dsimp only
  have he (q : G ⧸ H) := ofReal_integral_norm_eq_lintegral_eNorm
    (weilTest_fibre_integrable H hH μH hc hs q)
  simp_rw [← he]
  refine ⟨(continuous_realFibreIntegral H hH μH hc.norm hs.norm).measurable.ennreal_ofReal, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (weilTest_realAverage_integrable H hH μH ν hc.norm hs.norm)
      (.of_forall fun q ↦ integral_nonneg fun h ↦ norm_nonneg _),
    ← integral_eq_integral_realFibreIntegral H hH μ μH ν hν hc.norm hs.norm,
    ofReal_integral_norm_eq_lintegral_eNorm (hc.integrable_of_hasCompactSupport hs)]

include hH in
/-- Paper: Theorem D.1.2.1, p. 983. For an L¹ function the fibre
integrals exist quotient-almost everywhere, define an L¹ function and satisfy Weil's formula. -/
theorem weilQuotientIntegral_L1 (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ μH ν)
    {f : G → ℂ} (hf : Integrable f μ) :
    (∀ᵐ q ∂ν, Integrable (fun h : H ↦ f (q.out * (h : G))) μH) ∧
      Integrable (lcaCosetIntegral H μH f) ν ∧
      (∫ x, f x ∂μ) = ∫ q, lcaCosetIntegral H μH f q ∂ν := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  obtain ⟨g, hg, hs, he⟩ := exists_compactTest_tsum hf
  let B n (q : G ⧸ H) := ∫⁻ h : H, ‖g n (q.out * (h : G))‖ₑ ∂μH
  have hB n : Measurable (B n) ∧ (∫⁻ q, B n q ∂ν) = ∫⁻ x, ‖g n x‖ₑ ∂μ :=
    weilTest_fibreNorm H hH μ μH ν hν (hg n).1 (hg n).2
  have hsum : (∑' n, ∫⁻ q, B n q ∂ν) ≠ ⊤ := by simpa only [fun n ↦ (hB n).2] using hs
  have hfin : ∀ᵐ q ∂ν, ∑' n, B n q < ⊤ := by
    apply ae_lt_top' (.tsum fun n ↦ (hB n).1.aemeasurable)
    rwa [lintegral_tsum fun n ↦ (hB n).1.aemeasurable]
  let A n := lcaCosetIntegral H μH (g n)
  have hA n : AEStronglyMeasurable (A n) ν :=
    (weilTest_average H hH μH (hg n).1 (hg n).2).1.aestronglyMeasurable
  have hAsum : (∑' n, ∫⁻ q, ‖A n q‖ₑ ∂ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hsum (tsum_le_tsum (g := fun n ↦ ∫⁻ q, B n q ∂ν) fun n ↦ ?_)
    exact lintegral_mono fun q ↦ eNorm_integral_le_lintegral_eNorm _
  have hfib : ∀ᵐ q ∂ν, Integrable (fun h : H ↦ f (q.out * (h : G))) μH ∧
      lcaCosetIntegral H μH f q = ∑' n, A n q := by
    filter_upwards [hfin, ae_weil_fibre H hH μ μH ν hν he] with q hq heq
    have hm n := (weilTest_fibre_integrable H hH μH (hg n).1 (hg n).2 q).1
    exact ⟨(integrable_tsum_of_lintegral_eNorm hm hq.ne).congr (Filter.EventuallyEq.symm heq),
      (integral_congr_ae heq).trans (integral_tsum hm hq.ne)⟩
  have heA : lcaCosetIntegral H μH f =ᵐ[ν] fun q ↦ ∑' n, A n q := hfib.mono fun q hq ↦ hq.2
  refine ⟨hfib.mono fun q hq ↦ hq.1, (integrable_tsum_of_lintegral_eNorm hA hAsum).congr heA.symm, ?_⟩
  rw [integral_congr_ae he, integral_congr_ae heA, integral_tsum hA hAsum,
    integral_tsum (fun n ↦ (hg n).1.aestronglyMeasurable) hs]
  exact tsum_congr fun n ↦ hν.2.2 ⟨g n, (hg n).1⟩ (hg n).2

include hH in
/-- Paper: Theorem D.1.2.1, p. 983. Equal representatives of an L¹ class give equal
fibre integrals almost everywhere for the quotient measure. -/
theorem weilQuotientIntegral_congr_ae (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ μH ν)
    {f g : G → ℂ} (hf : Integrable f μ) (hfg : f =ᵐ[μ] g) :
    lcaCosetIntegral H μH f =ᵐ[ν] lcaCosetIntegral H μH g := by
  let d (x : G) : ℝ := ‖f x - g x‖
  let A (q : G ⧸ H) : ℝ := ∫ h : H, d (q.out * (h : G)) ∂μH
  have hd (x : G) : 0 ≤ d x := norm_nonneg _
  have hdC : Integrable (fun x ↦ (d x : ℂ)) μ := (hf.sub (hf.congr hfg)).norm.ofReal
  obtain ⟨hfibre, havg, hweil⟩ := weilQuotientIntegral_L1 H hH μ μH ν hν hdC
  have hA : lcaCosetIntegral H μH (fun x ↦ (d x : ℂ)) = fun q ↦ (A q : ℂ) :=
    funext fun _ ↦ integral_complex_ofReal
  rw [hA] at havg hweil
  have hd0 : d =ᵐ[μ] 0 := hfg.mono fun x hx ↦ by simp [d, hx]
  have hA0 : (∫ q, A q ∂ν) = 0 := by
    rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj,
      integral_congr_ae hd0] at hweil
    simpa only [Pi.zero_apply, integral_zero] using hweil.symm
  have hzero : A =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (f := A)
      (fun q ↦ integral_nonneg fun h : H ↦ hd (q.out * (h : G)))
      ((Integrable.iff_ofReal (𝕜 := ℂ)).mpr havg)).mp hA0
  filter_upwards [hfibre, hzero] with q hq hq0
  have heq := (integral_eq_zero_iff_of_nonneg (fun h : H ↦ hd (q.out * (h : G)))
    ((Integrable.iff_ofReal (𝕜 := ℂ)).mpr hq)).mp hq0
  exact integral_congr_ae (heq.mono fun _ hh ↦ sub_eq_zero.mp (norm_eq_zero.mp hh))

include hH in
/-- Paper: Theorem D.1.2.1, p. 983. Fibre integration is a contraction in the L¹ norm. -/
theorem weilQuotientIntegral_L1_norm_le (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ μH ν)
    {f : G → ℂ} (hf : Integrable f μ) :
    eLpNorm (lcaCosetIntegral H μH f) 1 ν ≤ eLpNorm f 1 μ := by
  let A (q : G ⧸ H) : ℝ := ∫ h : H, ‖f (q.out * (h : G))‖ ∂μH
  obtain ⟨_, havg, hweil⟩ := weilQuotientIntegral_L1 H hH μ μH ν hν hf
  have hnormInt : Integrable (fun x ↦ (‖f x‖ : ℂ)) μ := hf.norm.ofReal
  obtain ⟨_, hA, hnorm⟩ := weilQuotientIntegral_L1 H hH μ μH ν hν hnormInt
  have heq : lcaCosetIntegral H μH (fun x ↦ (‖f x‖ : ℂ)) = fun q ↦ (A q : ℂ) :=
    funext fun _ ↦ integral_complex_ofReal
  rw [heq] at hA hnorm
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at hnorm
  have hle : (∫ q, ‖lcaCosetIntegral H μH f q‖ ∂ν) ≤ ∫ q, A q ∂ν :=
    integral_mono havg.norm ((Integrable.iff_ofReal (𝕜 := ℂ)).mpr hA)
      (fun _ ↦ norm_integral_le_integral_norm _)
  rw [eLpNorm_one_eq_lintegral_eNorm havg.1, eLpNorm_one_eq_lintegral_eNorm hf.1,
    ← ofReal_integral_norm_eq_lintegral_eNorm havg, ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    hnorm]
  exact ENNReal.ofReal_le_ofReal hle

section HomogeneousSpace

open scoped CompactlySupported Pointwise in
/-- Right translation scales the integral of a compactly supported test by the modular character. -/
private theorem homogeneous_right_integral {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure] (g : C_c(K, ℝ)) (y : K) :
    (∫ x, g (x * y) ∂μ) = (Measure.modularCharacter y : ℝ) * ∫ x, g x ∂μ := by
  calc
    (∫ x, g (x * y) ∂μ) = ∫ x, g x ∂(μ.map (· * y)) :=
      (integral_map (measurable_mul_const y).aemeasurable
        g.continuous.aestronglyMeasurable).symm
    _ = (Measure.modularCharacter y : ℝ) * ∫ x, g x ∂μ := by
      change (∫ x, g.toContinuousMap x ∂(μ.map (· * y))) =
        (Measure.modularCharacter y : ℝ) * ∫ x, g.toContinuousMap x ∂μ
      rw [Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport
        (μ.map (· * y)) μ g.continuous g.hasCompactSupport,
        ← Measure.modularCharacterFun_eq_haarScalarFactor μ y, integral_smul_nnreal_measure]
      rfl

open scoped CompactlySupported Pointwise in
/-- The modular character is continuous, and it gives the weight for inversion on left Haar
measure. -/
private theorem homogeneous_modular_integrals {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure] :
    Continuous (fun y : K ↦ (Measure.modularCharacter y : ℝ)) ∧
      ∀ f : C_c(K, ℝ),
        (∫ y, (Measure.modularCharacter y : ℝ) * f y⁻¹ ∂μ) = ∫ y, f y ∂μ := by
  obtain ⟨g, hgc, hg0, hg1⟩ := exists_continuous_nonneg_pos (1 : K)
  let b : C_c(K, ℝ) := ⟨g, hgc⟩
  let c := ∫ x, g x ∂μ
  have hc : 0 < c := g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgc hg0 hg1
  let D (y : K) := ∫ z, g (z⁻¹ * y) ∂μ.inv
  have hD (y : K) : D y = (Measure.modularCharacter y : ℝ) * c := by
    change (∫ z, g (z⁻¹ * y) ∂(μ.map Inv.inv)) = _
    have hg' : Continuous (fun z : K ↦ g (z⁻¹ * y)) :=
      g.continuous.comp (continuous_inv.mul continuous_const)
    rw [integral_map measurable_inv.aemeasurable hg'.aestronglyMeasurable]
    simp_rw [inv_inv]
    exact homogeneous_right_integral μ b y
  have hcont : Continuous (fun y : K ↦ (Measure.modularCharacter y : ℝ)) := by
    have h : Continuous D := continuous_integral_apply_inv_mul g.continuous hgc
    convert h.div_const c using 1
    funext y
    rw [hD, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨hcont, fun f ↦ ?_⟩
  have h := Measure.integral_isMulLeftInvariant_isMulRightInvariant_combo (μ := μ) (ν := μ.inv)
    f.continuous f.hasCompactSupport g.continuous hgc hg0 hg1
  change (∫ x, f x ∂μ) = (∫ y, f y * (D y)⁻¹ ∂μ.inv) * c at h
  have hDc : Continuous D := continuous_integral_apply_inv_mul g.continuous hgc
  have hDn (y : K) : D y ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (by exact_mod_cast (Measure.modularCharacterFun_pos y).ne') hc.ne'
  have hfd : Continuous (fun y : K ↦ f y * (D y)⁻¹) :=
    f.continuous.mul (hDc.inv₀ hDn)
  rw [Measure.inv_def, integral_map measurable_inv.aemeasurable hfd.aestronglyMeasurable,
    ← integral_mul_const] at h
  rw [h]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  have hmodNN : Measure.modularCharacter y⁻¹ * Measure.modularCharacter y = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hmod : (Measure.modularCharacter y⁻¹ : ℝ) * Measure.modularCharacter y = 1 := by
    exact_mod_cast hmodNN
  have hne : (Measure.modularCharacter y⁻¹ : ℝ) ≠ 0 := by
    exact_mod_cast (Measure.modularCharacterFun_pos y⁻¹).ne'
  have hcancel : ((Measure.modularCharacter y⁻¹ : ℝ) * c)⁻¹ * c =
      (Measure.modularCharacter y : ℝ) := by
    rw [← div_eq_inv_mul]
    apply (div_eq_iff (mul_ne_zero hne hc.ne')).mpr
    rw [← mul_assoc, mul_comm (Measure.modularCharacter y : ℝ), hmod, one_mul]
  change (Measure.modularCharacter y : ℝ) * f y⁻¹ = f y⁻¹ * (D y⁻¹)⁻¹ * c
  rw [hD, mul_assoc, hcancel, mul_comm]

/-- The coset relation of a closed subgroup is closed, so the open quotient is Hausdorff. -/
private theorem homogeneousQuotient_t2 {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {J : Subgroup K} (hJ : IsClosed (J : Set K)) :
    T2Space (K ⧸ J) := by
  apply (t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk (N := J))).mpr
  simp_rw [QuotientGroup.eq]
  exact hJ.preimage (continuous_fst.inv.mul continuous_snd)

open scoped CompactlySupported Pointwise in
/-- Averaging over a closed subgroup sends compactly supported tests to compactly supported
quotient tests. -/
private theorem exists_homogeneousAverage {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] {J : Subgroup K}
    (hJ : IsClosed (J : Set K)) [MeasurableSpace J] [BorelSpace J]
    (μJ : Measure J) [μJ.IsHaarMeasure] :
    ∃ P : C_c(K, ℝ) →ₗ[ℝ] C_c(K ⧸ J, ℝ), ∀ (f : C_c(K, ℝ)) (x : K),
      P f (QuotientGroup.mk x) = ∫ j : J, f (x * (j : K)) ∂μJ := by
  let : T2Space (K ⧸ J) := homogeneousQuotient_t2 hJ
  let π : K → K ⧸ J := QuotientGroup.mk
  have hπ : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  have hsub : IsClosedEmbedding ((↑) : J → K) := IsClosedEmbedding.subtypeVal hJ
  let pull (f : C_c(K, ℝ)) (x : K) := f.pullback_monoidHom (φ := J.subtype) hsub x
  let avg (f : C_c(K, ℝ)) (q : K ⧸ J) := ∫ j, pull f q.out j ∂μJ
  have happ (f : C_c(K, ℝ)) (x : K) : avg f (π x) = ∫ j, pull f x j ∂μJ := by
    let y := (π x).out
    let j : J := ⟨y⁻¹ * x, QuotientGroup.eq.mp (Quotient.out_eq' (π x))⟩
    have hx : y * (j : K) = x := mul_inv_cancel_left y x
    change (∫ t, pull f y t ∂μJ) = ∫ t, pull f x t ∂μJ
    rw [← integral_mul_left_eq_self (μ := μJ) (pull f y) j]
    congr with t
    change f (y * ((j * t : J) : K)) = f (x * (t : K))
    rw [Subgroup.coe_mul, ← mul_assoc, hx]
  have hcont (f : C_c(K, ℝ)) : Continuous (avg f) := by
    rw [← hπ.continuous_comp_iff]
    change Continuous (fun x ↦ avg f (π x))
    simp_rw [happ]
    apply continuous_iff_continuousAt.2
    intro x
    obtain ⟨U, hU, hx⟩ := exists_compact_mem_nhds x
    let V := ((↑) : J → K) ⁻¹' (U⁻¹ * tsupport f)
    have hV : IsCompact V := hsub.isCompact_preimage (hU.inv.mul f.hasCompactSupport)
    have hc : ContinuousOn (fun y ↦ ∫ j, pull f y j ∂μJ) U := by
      apply continuousOn_integral_of_compact_support hV
      · exact (f.continuous.comp (continuous_fst.mul
          (continuous_subtype_val.comp continuous_snd))).continuousOn
      · intro y j hy hj
        change f (y * (j : K)) = 0
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact hj ⟨y⁻¹, Set.inv_mem_inv.mpr hy, y * (j : K), hs, inv_mul_cancel_left _ _⟩
    exact hc.continuousAt hx
  have hcomp (f : C_c(K, ℝ)) : HasCompactSupport (avg f) := by
    refine HasCompactSupport.intro (f.hasCompactSupport.image hπ.continuous) fun q hq ↦ ?_
    suffices ∀ j : J, pull f q.out j = 0 by simp [avg, this]
    intro j
    change f (q.out * (j : K)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hj
    exact hq ⟨q.out * (j : K), hj,
      (QuotientGroup.mk_mul_of_mem q.out j.property).trans (Quotient.out_eq' q)⟩
  let P : C_c(K, ℝ) →ₗ[ℝ] C_c(K ⧸ J, ℝ) :=
    { toFun := fun f ↦ ⟨⟨avg f, hcont f⟩, hcomp f⟩
      map_add' := fun f g ↦ by
        ext q
        exact integral_add (pull f q.out).integrable (pull g q.out).integrable
      map_smul' := fun c f ↦ by
        ext q
        exact integral_smul c (pull f q.out) }
  exact ⟨P, happ⟩

open scoped CompactlySupported Pointwise in
/-- Lift a quotient test by dividing by the fibre average of a cutoff, preserving nonnegativity. -/
private theorem homogeneousAverage_lift {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] {J : Subgroup K}
    (hJ : IsClosed (J : Set K)) [MeasurableSpace J] [BorelSpace J]
    (μJ : Measure J) [μJ.IsHaarMeasure]
    (P : C_c(K, ℝ) →ₗ[ℝ] C_c(K ⧸ J, ℝ))
    (hP : ∀ (f : C_c(K, ℝ)) (x : K), P f (QuotientGroup.mk x) = ∫ j : J, f (x * (j : K)) ∂μJ)
    (u : C_c(K ⧸ J, ℝ)) :
    ∃ v : C_c(K, ℝ), P v = u ∧ (0 ≤ u → 0 ≤ v) := by
  classical
  let π : K → K ⧸ J := QuotientGroup.mk
  have hπ : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  choose L hLc hLn using fun q : K ⧸ J ↦ exists_compact_mem_nhds q.out
  let U (q : K ⧸ J) := π '' interior (L q)
  have hUopen q : IsOpen (U q) := hπ.isOpenMap _ isOpen_interior
  have hUmem q : q ∈ U q := ⟨q.out, mem_interior_iff_mem_nhds.mpr (hLn q), Quotient.out_eq' q⟩
  obtain ⟨t, ht⟩ := u.hasCompactSupport.elim_finite_subcover U hUopen
    (fun q _ ↦ mem_iUnion.mpr ⟨q, hUmem q⟩)
  let C := ⋃ q ∈ t, L q
  have hC : IsCompact C := t.isCompact_biUnion fun q _ ↦ hLc q
  have hcover : tsupport u ⊆ π '' C := by
    intro q hq
    obtain ⟨q', hq't, x, hx, rfl⟩ := mem_iUnion₂.mp (ht hq)
    exact ⟨x, mem_iUnion₂.mpr ⟨q', hq't, interior_subset hx⟩, rfl⟩
  obtain ⟨a, ha1, hac, _, ha01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (subset_univ C)
  let w : C_c(K, ℝ) := ⟨a, hac⟩
  have hnonneg (q : K ⧸ J) : 0 ≤ P w q := by
    obtain ⟨x, rfl⟩ := hπ.surjective q
    rw [hP]
    exact integral_nonneg fun _ ↦ (ha01 _).1
  have hpos (q : K ⧸ J) (hq : q ∈ tsupport u) : 0 < P w q := by
    obtain ⟨x, hx, rfl⟩ := hcover hq
    rw [hP]
    let b := w.pullback_monoidHom (φ := J.subtype) (IsClosedEmbedding.subtypeVal hJ) x
    apply b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport
      (fun _ ↦ (ha01 _).1) (x := (1 : J))
    change a (x * ((1 : J) : K)) ≠ 0
    rw [Subgroup.coe_one, mul_one, ha1 hx, Pi.one_apply]
    exact one_ne_zero
  let B (q : K ⧸ J) := u q / P w q
  have hB : Continuous B := by
    apply continuous_iff_continuousAt.2
    intro q
    by_cases hq : q ∈ tsupport u
    · exact u.continuous.continuousAt.div (P w).continuous.continuousAt (hpos q hq).ne'
    · have hzero : B =ᶠ[𝓝 q] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hq] with q' hq'
        change u q' / P w q' = 0
        rw [hq', Pi.zero_apply, zero_div]
      exact (continuousAt_congr hzero).mpr continuousAt_const
  let v : C_c(K, ℝ) :=
    ⟨⟨fun x ↦ B (π x) * w x, (hB.comp hπ.continuous).mul w.continuous⟩,
      w.hasCompactSupport.mul_left⟩
  refine ⟨v, ?_, fun hu x ↦ mul_nonneg (div_nonneg (hu _) (hnonneg _)) (ha01 x).1⟩
  ext q
  obtain ⟨x, rfl⟩ := hπ.surjective q
  rw [hP]
  change (∫ j : J, B (π (x * (j : K))) * w (x * (j : K)) ∂μJ) = u (π x)
  have he (j : J) : π (x * (j : K)) = π x := QuotientGroup.mk_mul_of_mem x j.property
  simp_rw [he, integral_const_mul]
  rw [← hP, show B (π x) = u (π x) / P w (π x) from rfl]
  by_cases hx : π x ∈ tsupport u
  · exact div_mul_cancel₀ _ (hpos _ hx).ne'
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_div, zero_mul]

open scoped CompactlySupported Pointwise in
/-- When the modular characters agree, Fubini and inversion interchange the two tests in the
averaged pairing. -/
private theorem homogeneousAverage_integral_symm {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {J : Subgroup K} [LocallyCompactSpace J] (hJ : IsClosed (J : Set K))
    [MeasurableSpace J] [BorelSpace J]
    (μ : Measure K) [μ.IsHaarMeasure] (μJ : Measure J) [μJ.IsHaarMeasure]
    (P : C_c(K, ℝ) →ₗ[ℝ] C_c(K ⧸ J, ℝ))
    (hP : ∀ (f : C_c(K, ℝ)) (x : K), P f (QuotientGroup.mk x) = ∫ j : J, f (x * (j : K)) ∂μJ)
    (hmod : ∀ j : J, Measure.modularCharacter (j : K) = Measure.modularCharacter j)
    (f g : C_c(K, ℝ)) :
    (∫ x, f x * P g (QuotientGroup.mk x) ∂μ) =
      ∫ x, g x * P f (QuotientGroup.mk x) ∂μ := by
  let c (j : J) : ℝ := (Measure.modularCharacter j : ℝ)
  obtain ⟨hc, hinv⟩ := homogeneous_modular_integrals μJ
  have hsub : IsClosedEmbedding ((↑) : J → K) := IsClosedEmbedding.subtypeVal hJ
  have hs (a b : C_c(K, ℝ)) :
      HasCompactSupport (fun p : K × J ↦ a p.1 * b (p.1 * (p.2 : K))) := by
    refine HasCompactSupport.intro (a.hasCompactSupport.prod
      (hsub.isCompact_preimage (a.hasCompactSupport.inv.mul b.hasCompactSupport))) ?_
    rintro ⟨x, j⟩ hj
    by_contra h
    have ha : x ∈ tsupport a := subset_tsupport a (left_ne_zero_of_mul h)
    have hb : x * (j : K) ∈ tsupport b := subset_tsupport b (right_ne_zero_of_mul h)
    exact hj ⟨ha, x⁻¹, Set.inv_mem_inv.mpr ha, x * (j : K), hb, inv_mul_cancel_left _ _⟩
  have hright (j : J) :
      (∫ x, f x * g (x * (j : K)) ∂μ) =
        c j * ∫ x, g x * f (x * ((j⁻¹ : J) : K)) ∂μ := by
    let b := g * f.comp (Homeomorph.mulRight (j : K)⁻¹).toCocompactMap
    have h := homogeneous_right_integral μ b (j : K)
    change (∫ x, g (x * (j : K)) * f (x * (j : K) * (j : K)⁻¹) ∂μ) =
      (Measure.modularCharacter (j : K) : ℝ) * ∫ x, g x * f (x * (j : K)⁻¹) ∂μ at h
    simpa only [mul_inv_cancel_right, hmod j, Subgroup.coe_inv,
      mul_comm (g (_ * (j : K)))] using h
  calc
    (∫ x, f x * P g (QuotientGroup.mk x) ∂μ) =
        ∫ x, ∫ j : J, f x * g (x * (j : K)) ∂μJ ∂μ := by
      simp_rw [hP, integral_const_mul]
    _ = ∫ j : J, ∫ x, f x * g (x * (j : K)) ∂μ ∂μJ :=
      integral_integral_swap_of_hasCompactSupport
        ((f.continuous.comp continuous_fst).mul
          (g.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))))
        (hs f g)
    _ = ∫ j : J, ∫ x, c j * (g x * f (x * ((j⁻¹ : J) : K))) ∂μ ∂μJ := by
      simp_rw [integral_const_mul, hright]
    _ = ∫ x, ∫ j : J, c j * (g x * f (x * ((j⁻¹ : J) : K))) ∂μJ ∂μ := by
      symm
      apply integral_integral_swap_of_hasCompactSupport
      · exact (hc.comp continuous_snd).mul ((g.continuous.comp continuous_fst).mul
          (f.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd.inv))))
      · exact ((hs g f).comp_homeomorph
          ((Homeomorph.refl K).prodCongr (Homeomorph.inv J))).mul_left
    _ = ∫ x, g x * P f (QuotientGroup.mk x) ∂μ := by
      congr with x
      simp_rw [mul_left_comm (c _) (g x), integral_const_mul]
      rw [hP]
      exact congrArg (g x * ·) (hinv (f.pullback_monoidHom (φ := J.subtype) hsub x))

open scoped CompactlySupported Pointwise in
/-- An invariant quotient measure lifts to left Haar measure. Right translation of the same test
detects both modular characters. -/
private theorem homogeneous_modular_restriction {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {J : Subgroup K} [LocallyCompactSpace J] (hJ : IsClosed (J : Set K))
    [MeasurableSpace J] [BorelSpace J]
    [MeasurableSpace (K ⧸ J)] [BorelSpace (K ⧸ J)] (μJ : Measure J) [μJ.IsHaarMeasure]
    (P : C_c(K, ℝ) →ₗ[ℝ] C_c(K ⧸ J, ℝ))
    (hP : ∀ (f : C_c(K, ℝ)) (x : K), P f (QuotientGroup.mk x) = ∫ j : J, f (x * (j : K)) ∂μJ)
    (hleft : ∀ (x : K) (f : C_c(K, ℝ)),
      P (f.comp (Homeomorph.mulLeft x).toCocompactMap) =
        (P f).comp (Homeomorph.smul (α := K ⧸ J) x).toCocompactMap)
    (η : Measure (K ⧸ J)) [η.Regular] [SMulInvariantMeasure K (K ⧸ J) η] (hη : η ≠ 0) :
    ∀ j : J, Measure.modularCharacter (j : K) = Measure.modularCharacter j := by
  let : IsClosed (J : Set K) := hJ
  have hsub : IsClosedEmbedding ((↑) : J → K) := IsClosedEmbedding.subtypeVal hJ
  have hnonneg {f : C_c(K, ℝ)} (hf : 0 ≤ f) : 0 ≤ P f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hP]
    exact integral_nonneg fun y ↦ hf (x * (y : K))
  obtain ⟨a, hac, ha0, ha1⟩ := exists_continuous_nonneg_pos (1 : K)
  let a' : C_c(K, ℝ) := ⟨a, hac⟩
  let : η.IsOpenPosMeasure :=
    ⟨fun U ho hne ↦ (MeasureTheory.measure_isOpen_pos_of_smulInvariant_of_ne_zero K hη ho hne).ne'⟩
  let L : C_c(K, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f ↦ ∫ q, P f q ∂η
      map_add' := fun f g ↦ by
        simp only [map_add]
        exact integral_add (P f).integrable (P g).integrable
      map_smul' := fun c f ↦ by
        simp only [map_smul]
        exact integral_smul c (P f) }
    (fun _ hf ↦ integral_nonneg (hnonneg hf))
  let ρ := RealRMK.rieszMeasure L
  have hρ (f : C_c(K, ℝ)) : (∫ x, f x ∂ρ) = ∫ q, P f q ∂η :=
    RealRMK.integral_rieszMeasure L f
  have : ρ.IsMulLeftInvariant := by
    constructor
    intro x
    let e := Homeomorph.mulLeft x
    change ρ.map e = ρ
    have : (ρ.map e).Regular := Measure.Regular.map e
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    calc
      (∫ y, f y ∂(ρ.map e)) = ∫ y, f.comp e.toCocompactMap y ∂ρ :=
        e.toMeasurableEquiv.measurableEmbedding.integral_map f
      _ = ∫ q, P (f.comp e.toCocompactMap) q ∂η := hρ _
      _ = ∫ q, P f q ∂η := by
        rw [hleft]
        exact (measurePreserving_smul x η).integral_comp (measurableEmbedding_const_smul x) _
      _ = ∫ y, f y ∂ρ := (hρ _).symm
  have hPpos : 0 < P a' (QuotientGroup.mk (1 : K)) := by
    rw [hP]
    let b := a'.pullback_monoidHom (φ := J.subtype) hsub 1
    apply b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero b.hasCompactSupport
      (fun _ ↦ ha0 _) (x := (1 : J))
    change a (1 * ((1 : J) : K)) ≠ 0
    simpa only [Subgroup.coe_one, mul_one] using ha1
  have hI : 0 < ∫ x, a' x ∂ρ := by
    rw [hρ]
    exact (P a').continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (P a').hasCompactSupport (hnonneg ha0) hPpos.ne'
  have hne : ρ ≠ 0 := by
    intro hz
    simp [hz] at hI
  obtain ⟨C, hCc, hCne⟩ := Measure.Regular.exists_isCompact_not_null.mpr hne
  let : ρ.IsHaarMeasure :=
    { toIsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact C hCc hCne }
  intro j
  let f := a'.comp (Homeomorph.mulRight (j : K)).toCocompactMap
  have hright : (∫ x, f x ∂ρ) = (Measure.modularCharacter j : ℝ) * ∫ x, a' x ∂ρ := by
    rw [hρ, hρ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change P f (QuotientGroup.mk x) = (Measure.modularCharacter j : ℝ) * P a' (QuotientGroup.mk x)
    rw [hP, hP]
    change (∫ b : J, a' (x * (b : K) * (j : K)) ∂μJ) =
      (Measure.modularCharacter j : ℝ) * ∫ b : J, a' (x * (b : K)) ∂μJ
    have he := homogeneous_right_integral μJ (a'.pullback_monoidHom (φ := J.subtype) hsub x) j
    change (∫ b : J, a' (x * ((b * j : J) : K)) ∂μJ) =
      (Measure.modularCharacter j : ℝ) * ∫ b : J, a' (x * (b : K)) ∂μJ at he
    simpa only [Subgroup.coe_mul, mul_assoc] using he
  apply NNReal.coe_injective
  exact mul_right_cancel₀ hI.ne'
    ((homogeneous_right_integral ρ a' (j : K)).symm.trans hright)

open scoped CompactlySupported Pointwise in
/-- The ambient Haar integral factors through fibre averages when the modular characters agree. -/
private theorem homogeneousAverage_factorIntegral {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {J : Subgroup K} [LocallyCompactSpace J] (hJ : IsClosed (J : Set K))
    [MeasurableSpace J] [BorelSpace J]
    (μ : Measure K) [μ.IsHaarMeasure] (μJ : Measure J) [μJ.IsHaarMeasure]
    (P : C_c(K, ℝ) →ₗ[ℝ] C_c(K ⧸ J, ℝ))
    (hP : ∀ (f : C_c(K, ℝ)) (x : K), P f (QuotientGroup.mk x) = ∫ j : J, f (x * (j : K)) ∂μJ)
    (hmod : ∀ j : J, Measure.modularCharacter (j : K) = Measure.modularCharacter j) :
    ∀ (f g : C_c(K, ℝ)), P f = P g → (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
  let : T2Space (K ⧸ J) := homogeneousQuotient_t2 hJ
  have hker (f : C_c(K, ℝ)) (hf : P f = 0) : (∫ x, f x ∂μ) = 0 := by
    have hC : IsCompact (QuotientGroup.mk '' tsupport f : Set (K ⧸ J)) :=
      f.hasCompactSupport.image QuotientGroup.continuous_mk
    obtain ⟨b, hb, hbc, _, _⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hC isOpen_univ (subset_univ _)
    obtain ⟨g, hg, _⟩ := homogeneousAverage_lift hJ μJ P hP ⟨b, hbc⟩
    calc
      (∫ x, f x ∂μ) = ∫ x, f x * P g (QuotientGroup.mk x) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change f x = f x * P g (QuotientGroup.mk x)
        by_cases hx : x ∈ tsupport f
        · have hbx : b (QuotientGroup.mk x) = 1 := hb (mem_image_of_mem _ hx)
          rw [hg]
          change f x = f x * b (QuotientGroup.mk x)
          rw [hbx, mul_one]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      _ = ∫ x, g x * P f (QuotientGroup.mk x) ∂μ :=
        homogeneousAverage_integral_symm hJ μ μJ P hP hmod f g
      _ = 0 := by simp [hf]
  have hcongr (f g : C_c(K, ℝ)) (he : P f = P g) : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
    have h := hker (f - g) (by rw [map_sub, he, sub_self])
    change (∫ x, f x - g x ∂μ) = 0 at h
    rw [integral_sub f.integrable g.integrable] at h
    exact sub_eq_zero.mp h
  exact hcongr

open scoped CompactlySupported Pointwise in
/-- The factored Haar integral is positive and invariant, so Riesz–Markov gives an invariant
regular quotient measure. -/
private theorem homogeneous_invariantMeasure {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {J : Subgroup K} [LocallyCompactSpace J] (hJ : IsClosed (J : Set K))
    [MeasurableSpace J] [BorelSpace J]
    [MeasurableSpace (K ⧸ J)] [BorelSpace (K ⧸ J)]
    (μ : Measure K) [μ.IsHaarMeasure] (μJ : Measure J) [μJ.IsHaarMeasure]
    (P : C_c(K, ℝ) →ₗ[ℝ] C_c(K ⧸ J, ℝ))
    (hP : ∀ (f : C_c(K, ℝ)) (x : K), P f (QuotientGroup.mk x) = ∫ j : J, f (x * (j : K)) ∂μJ)
    (hleft : ∀ (x : K) (f : C_c(K, ℝ)),
      P (f.comp (Homeomorph.mulLeft x).toCocompactMap) =
        (P f).comp (Homeomorph.smul (α := K ⧸ J) x).toCocompactMap)
    (hmod : ∀ j : J, Measure.modularCharacter (j : K) = Measure.modularCharacter j) :
    ∃ η : Measure (K ⧸ J), η ≠ 0 ∧ η.Regular ∧ SMulInvariantMeasure K (K ⧸ J) η := by
  let : T2Space (K ⧸ J) := homogeneousQuotient_t2 hJ
  obtain ⟨a, hac, ha0, ha1⟩ := exists_continuous_nonneg_pos (1 : K)
  let a' : C_c(K, ℝ) := ⟨a, hac⟩
  have ha_pos : 0 < ∫ x, a' x ∂μ :=
    a.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hac ha0 ha1
  have hcongr := homogeneousAverage_factorIntegral hJ μ μJ P hP hmod
  choose lift hlift hlift0 using homogeneousAverage_lift hJ μJ P hP
  let L : C_c(K ⧸ J, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun u ↦ ∫ x, lift u x ∂μ
      map_add' := fun u v ↦ by
        have he : P (lift (u + v)) = P (lift u + lift v) := by simp only [hlift, map_add]
        exact (hcongr (lift (u + v)) (lift u + lift v) he).trans
          (integral_add (lift u).integrable (lift v).integrable)
      map_smul' := fun c u ↦ by
        have he : P (lift (c • u)) = P (c • lift u) := by simp only [hlift, map_smul]
        exact (hcongr (lift (c • u)) (c • lift u) he).trans (integral_smul c (lift u)) }
    (fun u hu ↦ integral_nonneg (hlift0 u hu))
  let η := RealRMK.rieszMeasure L
  have hη (f : C_c(K, ℝ)) : (∫ q, P f q ∂η) = ∫ x, f x ∂μ :=
    (RealRMK.integral_rieszMeasure L (P f)).trans (hcongr _ f (hlift (P f)))
  refine ⟨η, ?_, inferInstance, ?_⟩
  · intro hzero
    have h := hη a'
    rw [hzero, integral_zero_measure] at h
    exact ha_pos.ne' h.symm
  · apply ((smulInvariantMeasure_tfae K η).out 6 1).mp
    intro x
    let e := Homeomorph.smul (α := K ⧸ J) x
    change η.map e = η
    have : (η.map e).Regular := Measure.Regular.map e
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro v
    obtain ⟨f, rfl, _⟩ := homogeneousAverage_lift hJ μJ P hP v
    calc
      (∫ q, P f q ∂(η.map e)) = ∫ q, (P f).comp e.toCocompactMap q ∂η :=
        e.toMeasurableEquiv.measurableEmbedding.integral_map (P f)
      _ = ∫ q, P (f.comp (Homeomorph.mulLeft x).toCocompactMap) q ∂η := by rw [hleft]
      _ = ∫ y, f (x * y) ∂μ := hη _
      _ = ∫ y, f y ∂μ := integral_mul_left_eq_self f x
      _ = ∫ q, P f q ∂η := (hη f).symm

open scoped CompactlySupported Pointwise in
/-- Paper: Remark D.1.2.2, p. 983. A homogeneous space of a locally compact group
carries a nonzero invariant regular measure exactly when the subgroup and group modular
characters agree on the closed subgroup. -/
theorem exists_invariant_quotientMeasure_iff {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] (J : Subgroup K)
    (hJ : IsClosed (J : Set K)) :
    letI : LocallyCompactSpace J := hJ.locallyCompactSpace
    letI : MeasurableSpace (K ⧸ J) := borel _
    (∃ η : Measure (K ⧸ J), η ≠ 0 ∧ η.Regular ∧ SMulInvariantMeasure K (K ⧸ J) η) ↔
      ∀ h : J, Measure.modularCharacter (h : K) = Measure.modularCharacter h := by
  let : IsClosed (J : Set K) := hJ
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace J := borel J
  let : BorelSpace J := ⟨rfl⟩
  let : MeasurableSpace (K ⧸ J) := borel _
  let : BorelSpace (K ⧸ J) := ⟨rfl⟩
  change (∃ η : Measure (K ⧸ J), η ≠ 0 ∧ η.Regular ∧ SMulInvariantMeasure K (K ⧸ J) η) ↔
    ∀ j : J, Measure.modularCharacter (j : K) = Measure.modularCharacter j
  let μJ : Measure J := Measure.haar
  let μ : Measure K := Measure.haar
  obtain ⟨P, hP⟩ := exists_homogeneousAverage hJ μJ
  have hleft (x : K) (f : C_c(K, ℝ)) :
      P (f.comp (Homeomorph.mulLeft x).toCocompactMap) =
        (P f).comp (Homeomorph.smul (α := K ⧸ J) x).toCocompactMap := by
    ext q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    change P (f.comp (Homeomorph.mulLeft x).toCocompactMap) (QuotientGroup.mk y) =
      P f (QuotientGroup.mk (x * y))
    rw [hP, hP]
    exact integral_congr_ae (.of_forall fun j ↦ by
      change f (x * (y * (j : K))) = f (x * y * (j : K))
      rw [mul_assoc])
  constructor
  · rintro ⟨η, hη, hηreg, hηinv⟩
    let : η.Regular := hηreg
    let : SMulInvariantMeasure K (K ⧸ J) η := hηinv
    exact homogeneous_modular_restriction hJ μJ P hP hleft η hη
  · exact homogeneous_invariantMeasure hJ μ μJ P hP hleft

end HomogeneousSpace

include hH in
/-- Integrating the translated subgroup measures against the normalized quotient measure
recovers the group measure. -/
theorem weilMeasure_eq_bind [SigmaFinite μ] (ν : Measure (G ⧸ H))
    (hν : IsWeilQuotientMeasure H μ μH ν) :
    let κ : G ⧸ H → Measure G := fun q ↦ μH.map (fun h : H ↦ q.out * (h : G))
    Measurable κ ∧ ν.bind κ = μ := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let : SigmaCompactSpace G := sigmaCompactSpace_of_sigmaFinite_haar μ
  let K := CompactExhaustion.choice G
  let ses := TopologicalGroup.IsSES.ofClosedSubgroup H hH
  let tr (x : G) (h : H) : G := x * (h : G)
  have htr (x : G) : Continuous (tr x) := continuous_const.mul continuous_subtype_val
  let κ : G ⧸ H → Measure G := fun q ↦ μH.map (tr q.out)
  change Measurable κ ∧ ν.bind κ = μ

  have hgmeas (g : CompactlySupportedContinuousMap G ℝ) :
      Measurable (fun x ↦ ENNReal.ofReal (g x)) :=
    (ENNReal.continuous_ofReal.comp g.continuous).measurable
  have htest (g : CompactlySupportedContinuousMap G ℝ) (hg : ∀ x, 0 ≤ g x) (q : G ⧸ H) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂κ q) = ENNReal.ofReal (ses.pushforward μH g q) := by
    have hq : (QuotientGroup.mk' H) q.out = q := Quotient.out_eq' q
    have hpush := ses.pushforward_apply_apply μH g q.out
    rw [hq] at hpush
    rw [show κ q = μH.map (tr q.out) from rfl,
      lintegral_map (hgmeas g) (htr q.out).measurable, hpush]
    exact (ofReal_integral_eq_lintegral_ofReal (μ := μH) (ses.pullback g q.out).integrable
      (.of_forall fun h ↦ hg (tr q.out h))).symm

  -- Compactly supported functions approximate the measure of each open fibre from below.
  have hopen {U : Set G} (hU : IsOpen U) : Measurable (fun q ↦ κ q U) := by
    suffices LowerSemicontinuous (fun q ↦ κ q U) from this.measurable
    let F := {g : CompactlySupportedContinuousMap G ℝ //
      tsupport g ⊆ U ∧ ∀ x, g x ∈ Icc 0 1}
    have hsup (q : G ⧸ H) :
        κ q U = ⨆ g : F, ENNReal.ofReal (ses.pushforward μH g.1 q) := by
      rw [show κ q U = μH (tr q.out ⁻¹' U) from
        Measure.map_apply (htr q.out).measurable hU.measurableSet]
      apply le_antisymm
      · refine le_of_forall_lt fun r hr ↦ ?_
        obtain ⟨L, hLU, hL, hrL⟩ := (hU.preimage (htr q.out)).exists_lt_isCompact (μ := μH) hr
        obtain ⟨g, hgL, hgcompact, hgU, hg⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
          (hL.image (htr q.out)) hU (image_subset_iff.mpr hLU)
        let g' : CompactlySupportedContinuousMap G ℝ := ⟨g, hgcompact⟩
        refine hrL.trans_le (le_iSup_of_le (⟨g', hgU, hg⟩ : F) ?_)
        rw [← htest g' (fun x ↦ (hg x).1), show κ q = μH.map (tr q.out) from rfl,
          lintegral_map (hgmeas g') (htr q.out).measurable, ← lintegral_indicator_one hL.measurableSet]
        apply lintegral_mono
        intro h
        by_cases hh : h ∈ L
        · change L.indicator 1 h ≤ ENNReal.ofReal (g (tr q.out h))
          simp [hh, hgL (mem_image_of_mem _ hh)]
        · simp [hh]
      · refine iSup_le fun g ↦ ?_
        rw [← htest g.1 (fun x ↦ (g.2.2 x).1), show κ q = μH.map (tr q.out) from rfl,
          lintegral_map (hgmeas g.1) (htr q.out).measurable,
          ← lintegral_indicator_one (hU.preimage (htr q.out)).measurableSet]
        apply lintegral_mono
        intro h
        by_cases hh : tr q.out h ∈ U
        · simpa [hh] using ENNReal.ofReal_le_ofReal (g.2.2 (tr q.out h)).2
        · have hz : g.1 (tr q.out h) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hh (g.2.1 hm))
          simp [hz, hh]
    simp_rw [hsup]
    exact lowerSemicontinuous_iSup fun g ↦
      (ENNReal.continuous_ofReal.comp (ses.pushforward μH g.1).continuous).lowerSemicontinuous

  have hκcompact (q : G ⧸ H) {L : Set G} (hL : IsCompact L) : κ q L < ⊤ := by
    rw [show κ q L = μH (tr q.out ⁻¹' L) from
      Measure.map_apply (htr q.out).measurable hL.measurableSet]
    exact ((Homeomorph.mulLeft q.out).isClosedEmbedding.comp
      ses.isClosedEmbedding).isCompact_preimage hL |>.measure_lt_top

  -- The restrictions to relatively compact open sets are finite on each fibre.
  have hκ : Measurable κ := by
    let U (n : ℕ) := interior (K n)
    have hU : ⋃ n, U n = univ := by
      refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
      obtain ⟨n, hn⟩ := K.exists_mem x
      exact ⟨n + 1, K.subset_interior_succ n hn⟩
    have hrestrict (n : ℕ) : Measurable (fun q ↦ (κ q).restrict (U n)) := by
      let (q : G ⧸ H) : IsFiniteMeasure ((κ q).restrict (U n)) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact (measure_mono interior_subset).trans_lt (hκcompact q (K.isCompact n))⟩
      refine Measurable.measure_of_isPiSystem BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_
      · intro S hS
        change IsOpen S at hS
        simpa only [Measure.restrict_apply hS.measurableSet] using
          hopen (hS.inter (isOpen_interior : IsOpen (U n)))
      · simpa only [Measure.restrict_apply_univ] using hopen (isOpen_interior : IsOpen (U n))
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq (q : G ⧸ H) : κ q S = ⨆ n, (κ q).restrict (U n) S := by
      have hmono : Monotone (fun n ↦ S ∩ U n) :=
        monotone_const.inter (fun _ _ h ↦ interior_mono (K.subset h))
      simpa only [← inter_iUnion, hU, inter_univ, Measure.restrict_apply hS] using
        hmono.measure_iUnion (μ := κ q)
    simp_rw [heq]
    exact Measurable.iSup fun n ↦ (Measure.measurable_coe hS).comp (hrestrict n)

  let ρ := ν.bind κ
  have htests (g : CompactlySupportedContinuousMap G ℝ) (hg : ∀ x, 0 ≤ g x) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
    let gℂ : C(G, ℂ) := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hgℂ : HasCompactSupport gℂ := g.hasCompactSupport.comp_left Complex.ofReal_zero
    have hcoset (q : G ⧸ H) : lcaCosetIntegral H μH gℂ q = (ses.pushforward μH g q : ℂ) := by
      have hq : (QuotientGroup.mk' H) q.out = q := Quotient.out_eq' q
      rw [← hq, ses.pushforward_apply_apply]
      rw [hq]
      exact integral_complex_ofReal
    have hgPush : ∀ q, 0 ≤ ses.pushforward μH g q := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change 0 ≤ ses.pushforward μH g ((QuotientGroup.mk' H) x)
      rw [ses.pushforward_apply_apply]
      exact integral_nonneg fun h ↦ hg (tr x h)
    have heq : (∫ x, g x ∂μ) = ∫ q, ses.pushforward μH g q ∂ν := by
      have heq := hν.2.2 gℂ hgℂ
      simp_rw [hcoset] at heq
      change (∫ x, (g x : ℂ) ∂μ) = _ at heq
      rw [integral_complex_ofReal, integral_complex_ofReal] at heq
      exact Complex.ofReal_injective heq
    rw [Measure.lintegral_bind hκ.aemeasurable (hgmeas g).aemeasurable]
    simp_rw [htest g hg]
    rw [← ofReal_integral_eq_lintegral_ofReal (ses.pushforward μH g).integrable
      (.of_forall hgPush), ← ofReal_integral_eq_lintegral_ofReal g.integrable (.of_forall hg), heq]

  let : IsFiniteMeasureOnCompacts ρ := ⟨by
    intro L hL
    obtain ⟨g, hgL, hgcompact, -, hg⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hL isOpen_univ (subset_univ L)
    let g' : CompactlySupportedContinuousMap G ℝ := ⟨g, hgcompact⟩
    calc
      ρ L = ∫⁻ x, L.indicator 1 x ∂ρ := (lintegral_indicator_one hL.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (g' x) ∂ρ := by
        apply lintegral_mono
        intro x
        change L.indicator 1 x ≤ ENNReal.ofReal (g x)
        by_cases hx : x ∈ L
        · simp [hx, hgL hx]
        · simp [hx]
      _ = ∫⁻ x, ENNReal.ofReal (g' x) ∂μ := htests g' (fun x ↦ (hg x).1)
      _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal g'.integrable (.of_forall fun x ↦ (hg x).1)]
        exact ENNReal.ofReal_lt_top⟩

  have hrepresentative (x : G) : κ (QuotientGroup.mk x) = μH.map (tr x) := by
    let y : G := (QuotientGroup.mk x : G ⧸ H).out
    have hy : (QuotientGroup.mk y : G ⧸ H) = QuotientGroup.mk x := Quotient.out_eq' _
    let k : H := ⟨y⁻¹ * x, QuotientGroup.eq.mp hy⟩
    have htr_eq : tr x = tr y ∘ (k * ·) := by
      funext h
      simp [tr, k, ← mul_assoc]
    change μH.map (tr y) = _
    rw [htr_eq, ← Measure.map_map (htr y).measurable
      (measurePreserving_mul_left μH k).measurable, (measurePreserving_mul_left μH k).map_eq]

  let : ρ.IsMulLeftInvariant := ⟨by
    intro x
    have hx : Measurable (x * · : G → G) := (continuous_const.mul continuous_id).measurable
    have hcov (q : G ⧸ H) : (κ q).map (x * ·) = κ (QuotientGroup.mk x * q) := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      change (κ (QuotientGroup.mk y)).map (x * ·) =
        κ ((QuotientGroup.mk' H) x * (QuotientGroup.mk' H) y)
      rw [← (QuotientGroup.mk' H).map_mul x y]
      change (κ (QuotientGroup.mk y)).map (x * ·) = κ (QuotientGroup.mk (x * y))
      rw [hrepresentative, hrepresentative, Measure.map_map hx (htr y).measurable]
      simp only [tr, Function.comp_def, mul_assoc]
    change (ν.bind κ).map (x * ·) = ν.bind κ
    rw [Measure.map_bind hκ.aemeasurable hx.aemeasurable]
    simp_rw [hcov]
    have hshift := measurePreserving_mul_left ν (QuotientGroup.mk x)
    rw [← Measure.bind_map hshift.measurable.aemeasurable hκ.aemeasurable, hshift.map_eq]⟩

  -- Uniqueness on relatively compact sets extends along the exhaustion.
  let c := Measure.haarScalarFactor ρ μ
  have hscalar : ρ = c • μ := by
    ext S hS
    have hmono : Monotone (fun n ↦ S ∩ K n) :=
      monotone_const.inter (fun _ _ h ↦ K.subset h)
    have hcover : ⋃ n, S ∩ K n = S := by rw [← inter_iUnion, K.iUnion_eq, inter_univ]
    rw [← hcover, hmono.measure_iUnion, hmono.measure_iUnion]
    congr with n
    exact Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure ρ μ
      ((K.isCompact n).closure_of_subset inter_subset_right)
  obtain ⟨g, hgcompact, hg, hgpos⟩ := exists_continuous_nonneg_pos (1 : G)
  let g' : CompactlySupportedContinuousMap G ℝ := ⟨g, hgcompact⟩
  have hpos : 0 < ∫ x, g' x ∂μ :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgcompact hg hgpos
  have heq := htests g' hg
  rw [← ofReal_integral_eq_lintegral_ofReal g'.integrable (.of_forall hg),
    ← ofReal_integral_eq_lintegral_ofReal g'.integrable (.of_forall hg), hscalar,
    integral_smul_nnreal_measure] at heq
  have heq' : (c : ℝ) * (∫ x, g' x ∂μ) = ∫ x, g' x ∂μ :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) hpos.le).mp heq
  have hc : c = 1 := by
    exact_mod_cast (mul_right_cancel₀ hpos.ne' (heq'.trans (one_mul _).symm))
  exact ⟨hκ, by simpa [hc] using hscalar⟩

include hH in
/-- The Borel, globally σ-finite case of the norm criterion is used in
Ch03_IdelicZeta/Sec2 and Ch05_LocalGlobal/Sec2. -/
theorem integrable_of_weilNormIntegral_prev [SigmaFinite μ] (ν : Measure (G ⧸ H))
    (hν : IsWeilQuotientMeasure H μ μH ν) {f : G → ℂ} (hf : Measurable f)
    (hfin : (∫⁻ q, ∫⁻ h : H, ‖f (q.out * (h : G))‖₊ ∂μH ∂ν) < (⊤ : ℝ≥0∞)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ q, lcaCosetIntegral H μH f q ∂ν := by
  let tr (q : G ⧸ H) (h : H) : G := q.out * (h : G)
  have htr (q : G ⧸ H) : Measurable (tr q) :=
    (continuous_const.mul continuous_subtype_val).measurable
  let κ : G ⧸ H → Measure G := fun q ↦ μH.map (tr q)
  have hκ : Measurable κ ∧ ν.bind κ = μ := weilMeasure_eq_bind H hH μ μH ν hν
  have hfint : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← hκ.2, Measure.lintegral_bind hκ.1.aemeasurable
      hf.eNorm.aemeasurable]
    have hnorm (q : G ⧸ H) : (∫⁻ x, ‖f x‖ₑ ∂κ q) = ∫⁻ h : H, ‖f (tr q h)‖ₑ ∂μH :=
      lintegral_map hf.eNorm (htr q)
    simp_rw [hnorm, eNorm_eq_nnNorm]
    exact hfin
  refine ⟨hfint, ?_⟩
  let kernel : ProbabilityTheory.Kernel (G ⧸ H) G := ⟨κ, hκ.1⟩
  have hcomp := Measure.comp_eq_comp_const_apply (κ := kernel) (μ := ν)
  have hInt : Integrable f ((kernel.comp (ProbabilityTheory.Kernel.const Unit ν)) ()) := by
    rwa [← hcomp, show ν.bind (⇑kernel) = μ from hκ.2]
  calc
    (∫ x, f x ∂μ) = ∫ q, ∫ x, f x ∂κ q ∂ν := by
      rw [← hκ.2, show ν.bind κ = _ from hcomp]
      have heq := ProbabilityTheory.Kernel.integral_comp hInt
      rw [ProbabilityTheory.Kernel.const_apply] at heq
      exact heq
    _ = ∫ q, lcaCosetIntegral H μH f q ∂ν := by
      congr with q
      exact integral_map (htr q).aemeasurable hf.aestronglyMeasurable

include hH in
/-- Paper: Lemma D.1.2.3, p. 983. In the alternative proof, σ-finiteness on the
nonzero set suffices for the positive Weil formula, including infinite values. -/
theorem weil_lintegral_norm (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ μH ν)
    {f : G → ℂ} (hf : AEMeasurable f μ) [SigmaFinite (μ.restrict (Function.support f))] :
    (∫⁻ q, ∫⁻ h : H, ‖f (q.out * (h : G))‖ₑ ∂μH ∂ν) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[μ] g := hf.ae_eq_mk
  have hs : Function.support f =ᵐ[μ] Function.support g :=
    hfg.mono fun x hx ↦ by simp only [Function.mem_support, hx]
  let ρ := μ.restrict (Function.support g)
  have : SigmaFinite ρ := by
    change SigmaFinite (μ.restrict (Function.support g))
    rw [← Measure.restrict_congr_set hs]
    infer_instance
  suffices (∫⁻ q, ∫⁻ h : H, ‖g (q.out * (h : G))‖ₑ ∂μH ∂ν) =
      ∫⁻ x, ‖g x‖ₑ ∂μ by
    have houter : ∀ᵐ q ∂ν,
        (∫⁻ h : H, ‖f (q.out * (h : G))‖ₑ ∂μH) =
          ∫⁻ h : H, ‖g (q.out * (h : G))‖ₑ ∂μH :=
      (ae_weil_fibre H hH μ μH ν hν hfg).mono fun q hq ↦
        lintegral_congr_ae (hq.mono fun _ hh ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ) hh)
    rw [lintegral_congr_ae houter, lintegral_congr_ae (hfg.mono fun _ hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ₑ) hx)]
    exact this
  let B (n : ℕ) : Set G := spanningSets ρ n ∩ Function.support g
  have hBm n : MeasurableSet (B n) :=
    (measurableSet_spanningSets ρ n).inter (measurableSet_support hg)
  have hBfin n : μ (B n) < ⊤ := by
    rw [← Measure.restrict_apply (measurableSet_spanningSets ρ n)]
    exact measure_spanningSets_lt_top ρ n
  let u (n : ℕ) : G → ℝ := (B n).indicator (fun x ↦ min ‖g x‖ (n : ℝ))
  have hum n : Measurable (u n) := (hg.norm.min measurable_const).indicator (hBm n)
  have hu0 n x : 0 ≤ u n x :=
    indicator_nonneg (fun y _ ↦ le_min (norm_nonneg (g y)) (Nat.cast_nonneg n)) x
  have hui n : Integrable (u n) μ := by
    refine (integrable_indicator_iff (hBm n)).mpr ?_
    exact (integrableOn_const (C := (n : ℝ)) (hBfin n).ne).mono'
      (hg.norm.min measurable_const).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg (g x)) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  let b n (x : G) := ENNReal.ofReal (u n x)
  have hbm n : Measurable (b n) := (hum n).ennreal_ofReal
  have hbmono (x : G) : Monotone (fun n ↦ b n x) := by
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x ∈ B n
    · have hxm : x ∈ B m := ⟨spanningSets_mono hnm hx.1, hx.2⟩
      simp only [u, indicator_of_mem hx, indicator_of_mem hxm]
      exact min_le_min_left _ (Nat.cast_le.mpr hnm)
    · rw [show u n x = 0 from indicator_of_notMem hx _]
      exact hu0 m x
  have hsup x : (⨆ n, b n x) = ‖g x‖ₑ := by
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : x ∈ B n
      · rw [show u n x = _ from indicator_of_mem hx _]
        exact min_le_left _ _
      · rw [show u n x = 0 from indicator_of_notMem hx _]
        exact norm_nonneg _
    · by_cases hx : g x = 0
      · simp [hx]
      obtain ⟨n, hn⟩ := exists_nat_ge ‖g x‖
      let m := max (spanningSetsIndex ρ x) n
      have hxm : x ∈ B m :=
        ⟨mem_spanningSets_of_index_le ρ x (le_max_left _ _), hx⟩
      have hle : ‖g x‖ ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr (le_max_right _ _))
      have heq : b m x = ‖g x‖ₑ := by
        simp only [b, u, indicator_of_mem hxm, min_eq_left hle, ofReal_norm]
      rw [← heq]
      exact le_iSup (fun n ↦ b n x) m
  let A n (q : G ⧸ H) := ∫⁻ h : H, b n (q.out * (h : G)) ∂μH
  have hA n : AEMeasurable (A n) ν ∧ (∫⁻ q, A n q ∂ν) = ∫⁻ x, b n x ∂μ := by
    have huC : Integrable (fun x ↦ (u n x : ℂ)) μ := (hui n).ofReal
    obtain ⟨hfibre, havg, hW⟩ := weilQuotientIntegral_L1 H hH μ μH ν hν huC
    let a (q : G ⧸ H) := ∫ h : H, u n (q.out * (h : G)) ∂μH
    have heq : lcaCosetIntegral H μH (fun x ↦ (u n x : ℂ)) = fun q ↦ (a q : ℂ) :=
      funext fun _ ↦ integral_complex_ofReal
    rw [heq] at havg hW
    rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at hW
    have ha : Integrable a ν := (Integrable.iff_ofReal (𝕜 := ℂ)).mpr havg
    have hAe : A n =ᵐ[ν] fun q ↦ ENNReal.ofReal (a q) :=
      hfibre.mono fun q hq ↦
        (ofReal_integral_eq_lintegral_ofReal ((Integrable.iff_ofReal (𝕜 := ℂ)).mpr hq)
          (.of_forall fun _ ↦ hu0 n _)).symm
    refine ⟨ha.aemeasurable.ennreal_ofReal.congr hAe.symm, ?_⟩
    rw [lintegral_congr_ae hAe, ← ofReal_integral_eq_lintegral_ofReal ha
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ hu0 n _), ← hW,
      ofReal_integral_eq_lintegral_ofReal (hui n) (.of_forall (hu0 n))]
  have hpoint (q : G ⧸ H) : (∫⁻ h : H, ‖g (q.out * (h : G))‖ₑ ∂μH) = ⨆ n, A n q := by
    simp_rw [← hsup]
    exact lintegral_iSup
      (fun n ↦ (hbm n).comp (continuous_const.mul continuous_subtype_val).measurable)
      (fun n m hnm h ↦ hbmono _ hnm)
  simp_rw [hpoint, ← hsup]
  rw [lintegral_iSup' (fun n ↦ (hA n).1)
      (.of_forall fun q n m hnm ↦ lintegral_mono fun _ ↦ hbmono _ hnm),
    lintegral_iSup hbm (fun n m hnm x ↦ hbmono x hnm)]
  exact iSup_congr fun n ↦ (hA n).2

include hH in
/-- Paper: Alternative proof of Lemma D.1.2.3, p. 983. By Lemma C.4.4.4, finiteness
of the iterated norm integral suffices when the Haar measure restricted to the
nonzero set of the chosen representative is σ-finite. -/
theorem integrable_of_weilNormIntegral_of_sigmaFinite_restrict (ν : Measure (G ⧸ H))
    (hν : IsWeilQuotientMeasure H μ μH ν) {f : G → ℂ} (hf : AEMeasurable f μ)
    [SigmaFinite (μ.restrict (Function.support f))]
    (hfin : (∫⁻ q, ∫⁻ h : H, ‖f (q.out * (h : G))‖₊ ∂μH ∂ν) < (⊤ : ℝ≥0∞)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ q, lcaCosetIntegral H μH f q ∂ν := by
  have hfint : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← weil_lintegral_norm H hH μ μH ν hν hf]
    simpa only [eNorm_eq_nnNorm] using hfin
  exact ⟨hfint, (weilQuotientIntegral_L1 H hH μ μH ν hν hfint).2.2⟩

include hH in
/-- Paper: Lemma D.1.2.3, p. 983. If the Haar measure on G is σ-finite, finiteness
of the iterated norm integral gives absolute integrability and Weil's formula. -/
theorem integrable_of_weilNormIntegral [SigmaFinite μ] (ν : Measure (G ⧸ H))
    (hν : IsWeilQuotientMeasure H μ μH ν) {f : G → ℂ} (hf : AEMeasurable f μ)
    (hfin : (∫⁻ q, ∫⁻ h : H, ‖f (q.out * (h : G))‖₊ ∂μH ∂ν) < (⊤ : ℝ≥0∞)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ q, lcaCosetIntegral H μH f q ∂ν :=
  integrable_of_weilNormIntegral_of_sigmaFinite_restrict H hH μ μH ν hν hf hfin

section FundamentalDomain

variable [DiscreteTopology H] [SecondCountableTopology G]
variable {Δ Δ' : Set G} (hΔ : MeasurableSet Δ)
variable (hbij : Function.Bijective (fun x : Δ ↦ (QuotientGroup.mk x.val : G ⧸ H)))

-- Retain the existing topological and measure hypotheses in the signature.
set_option linter.unusedSectionVars false in
include hH hΔ hbij in
/-- Paper: Proposition D.1.2.4, p. 984. The integrals over the translates
of a Borel fundamental domain sum absolutely to the group integral. -/
theorem weilFundamentalDomain_hasSum {f : G → ℂ} (hf : Integrable f μ) :
    HasSum (fun h : H ↦ ∫ x in (fun y : G ↦ y * (h : G)) '' Δ, f x ∂μ)
      (∫ x, f x ∂μ) := by
  let : Countable H := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let translate (h : H) : Set G := (fun y : G ↦ y * (h : G)) '' Δ
  have hmeas (h : H) : MeasurableSet (translate h) :=
    (measurableEmbedding_mulRight (h : G)).measurableSet_image' hΔ
  have hdisj : Pairwise (fun h k ↦ Disjoint (translate h) (translate k)) := by
    intro h k hne
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    have hab : (⟨a, ha⟩ : Δ) = ⟨b, hb⟩ := hbij.1 <| calc
      QuotientGroup.mk a = QuotientGroup.mk (a * (h : G)) :=
        (QuotientGroup.mk_mul_of_mem a h.property).symm
      _ = QuotientGroup.mk (b * (k : G)) := congrArg QuotientGroup.mk (hax.trans hbx.symm)
      _ = QuotientGroup.mk b := QuotientGroup.mk_mul_of_mem b k.property
    have hab' : a = b := congrArg Subtype.val hab
    apply hne
    apply Subtype.ext
    exact mul_left_cancel (by simpa only [hab'] using hax.trans hbx.symm)
  have hcover : ⋃ h, translate h = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a, ha⟩ := hbij.2 (QuotientGroup.mk x)
    let h : H := ⟨(a : G)⁻¹ * x, QuotientGroup.eq.mp ha⟩
    exact mem_iUnion.mpr ⟨h, a, a.property, mul_inv_cancel_left _ _⟩
  simpa only [hcover, Measure.restrict_univ, translate] using
    hasSum_integral_iUnion hmeas hdisj hf.integrableOn

variable (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ Measure.count ν)

include hH hΔ hbij hν in
/-- Paper: Proposition D.1.2.4, p. 984. A function on the quotient is measurable for
completed Haar measure exactly when its pullback, extended by zero off the Borel
fundamental domain, is measurable for completed Haar measure on the group. -/
theorem weilFundamentalDomain_measurable_iff (f : G ⧸ H → ℂ) :
    AEMeasurable f ν ↔ AEMeasurable (Δ.indicator (fun x ↦ f (QuotientGroup.mk x))) μ := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : IsClosed (H : Set G) := hH
  let : (Measure.count : Measure H).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hs ↦ Measure.count_apply_lt_top.mpr hs.finite_of_discrete
      open_pos := fun _ _ hs ↦ Measure.count_ne_zero hs }
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  have hmap : (μ.restrict Δ).map π = ν := by
    ext S hS
    let T := π ⁻¹' S ∩ Δ
    have hT : MeasurableSet T := (hπ hS).inter hΔ
    let g : G → ℂ := T.indicator (fun _ ↦ 1)
    have hg : Measurable g := measurable_const.indicator hT
    have hnorm (x : G) : ‖g x‖ₑ = T.indicator 1 x := by
      by_cases hx : x ∈ T <;> simp [g, hx]
    have hW := weil_lintegral_norm H hH μ Measure.count ν hν hg.aemeasurable
    simp_rw [hnorm] at hW
    rw [lintegral_indicator_one hT] at hW
    rw [Measure.map_apply hπ hS, Measure.restrict_apply (hπ hS), ← hW,
      ← lintegral_indicator_one hS]
    congr with q
    let tr (h : H) : G := q.out * (h : G)
    have htr : Measurable tr := (continuous_const.mul continuous_subtype_val).measurable
    have hq (h : H) : π (tr h) = q :=
      (QuotientGroup.mk_mul_of_mem q.out h.property).trans (Quotient.out_eq' q)
    have hind (h : H) : T.indicator (1 : G → ℝ≥0∞) (tr h) = (tr ⁻¹' T).indicator 1 h := by
      by_cases hh : tr h ∈ T <;> simp [hh]
    change (∫⁻ h : H, T.indicator 1 (tr h) ∂Measure.count) = S.indicator 1 q
    simp_rw [hind]
    rw [lintegral_indicator_one (htr hT)]
    by_cases hqS : q ∈ S
    · obtain ⟨a, ha⟩ := hbij.surjective q
      let k : H := ⟨q.out⁻¹ * (a : G), QuotientGroup.eq.mp ((Quotient.out_eq' q).trans ha.symm)⟩
      have hk : tr k = a := mul_inv_cancel_left _ _
      have hsingle : tr ⁻¹' T = {k} := by
        ext h
        change (π (tr h) ∈ S ∧ tr h ∈ Δ) ↔ h = k
        constructor
        · rintro ⟨_, hh⟩
          have heq : (⟨tr h, hh⟩ : Δ) = a := hbij.injective ((hq h).trans ha.symm)
          exact Subtype.ext (mul_left_cancel ((congrArg Subtype.val heq).trans hk.symm))
        · rintro rfl
          exact ⟨(hq k).symm ▸ hqS, hk.symm ▸ a.property⟩
      rw [hsingle, Measure.count_singleton, indicator_of_mem hqS, Pi.one_apply]
    · have hempty : tr ⁻¹' T = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun h hh ↦ hqS ((hq h) ▸ hh.1)
      rw [hempty, measure_empty, indicator_of_notMem hqS]
  let : PolishSpace G := by
    let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    have : IsUniformGroup G := isUniformGroup_of_commGroup
    have : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
    have := IsUniformGroup.uniformity_countably_generated (α := G)
    constructor
  have hemb : MeasurableEmbedding (Δ.domRestrict π) :=
    QuotientGroup.continuous_mk.continuousOn.measurableEmbedding hΔ
      (injOn_iff_injective.mpr hbij.injective)
  have hmap' : (μ.comap ((↑) : Δ → G)).map (Δ.domRestrict π) = ν := by
    rw [show Δ.domRestrict π = π ∘ ((↑) : Δ → G) from rfl,
      ← Measure.map_map hπ measurable_subtype_coe, map_comap_subtype_coe hΔ, hmap]
  rw [aemeasurable_indicator_iff hΔ, aemeasurable_restrict_iff_comap_subtype hΔ, ← hmap',
    hemb.aemeasurable_map_iff]
  rfl

include hbij in
/-- Every point has a unique right `H`-translate in the Borel section `Δ`. -/
private lemma weilSection_existsUnique (x : G) : ∃! γ : H.op, γ • x ∈ Δ := by
  obtain ⟨d, hd⟩ := hbij.2 (QuotientGroup.mk x)
  have hmem : x⁻¹ * (d : G) ∈ H := by
    simpa [mul_inv_rev, inv_inv] using H.inv_mem ((QuotientGroup.eq).mp hd)
  let g : H.op := H.equivOp ⟨x⁻¹ * (d : G), hmem⟩
  have hgx : g • x = (d : G) := by
    have hg : (g : Gᵐᵒᵖ) = MulOpposite.op (x⁻¹ * (d : G)) := rfl
    rw [Submonoid.smul_def, hg, MulOpposite.smul_eq_mul_unop]
    simp
  refine ExistsUnique.intro g (hgx ▸ d.property) ?_
  intro g' hg'
  have hmk (γ : H.op) :
      QuotientGroup.mk (s := H) (γ • x) = QuotientGroup.mk (s := H) x := by
    rw [Submonoid.smul_def, MulOpposite.smul_eq_mul_unop, QuotientGroup.eq]
    simpa [mul_inv_rev, mul_assoc] using H.inv_mem ((Subgroup.mem_op).mp γ.property)
  let a : Δ := ⟨g • x, hgx ▸ d.property⟩
  let b : Δ := ⟨g' • x, hg'⟩
  have hab : a = b := hbij.1 ((hmk g).trans (hmk g').symm)
  have hgx' : g • x = g' • x := congrArg Subtype.val hab
  rw [Submonoid.smul_def, Submonoid.smul_def, MulOpposite.smul_eq_mul_unop,
    MulOpposite.smul_eq_mul_unop] at hgx'
  exact Subtype.ext <| MulOpposite.unop_injective <| mul_left_cancel hgx'.symm

include hΔ hbij in
/-- A Borel set meeting every coset exactly once is a strict fundamental domain for the
right action of `H`. -/
private lemma weilSection_isFundamentalDomain :
    IsFundamentalDomain H.op Δ μ :=
  IsFundamentalDomain.mk' hΔ.nullMeasurableSet (weilSection_existsUnique H hbij)

/-- Right multiplication by `H` does not change the coset. -/
private lemma weilSection_mk_smul (γ : H.op) (x : G) :
    QuotientGroup.mk (s := H) (γ • x) = QuotientGroup.mk (s := H) x := by
  rw [Submonoid.smul_def, MulOpposite.smul_eq_mul_unop, QuotientGroup.eq]
  simpa [mul_inv_rev, mul_assoc] using H.inv_mem ((Subgroup.mem_op).mp γ.property)

include hH hΔ hbij hν in
/-- Paper: Proposition D.1.2.4, p. 984. Integrability on the quotient
can be tested on the pullback restricted to a Borel fundamental domain. -/
theorem weilFundamentalDomain_integrable_iff (f : G ⧸ H → ℂ) :
    Integrable f ν ↔ Integrable (Δ.indicator (fun x ↦ f (QuotientGroup.mk x))) μ := by
  haveI : IsClosed (H : Set G) := hH
  letI : BorelSpace (G ⧸ H) := ⟨rfl⟩
  haveI : Countable H :=
    (TopologicalSpace.separableSpace_iff_countable (α := H)).1 inferInstance
  haveI : Countable H.op := Countable.of_equiv H H.equivOp
  haveI : MeasurableConstSMul H.op G :=
    ⟨fun γ ↦ by
      have heq : (fun x ↦ γ • x) = fun x ↦ x * (γ : Gᵐᵒᵖ).unop := by
        ext x
        rw [Submonoid.smul_def, MulOpposite.smul_eq_mul_unop]
      rw [heq]
      exact measurable_mul_const _⟩
  haveI : SMulInvariantMeasure H.op G μ :=
    ⟨fun γ s _hs ↦ by
      have heq : (fun x ↦ γ • x) = fun x ↦ x * (γ : Gᵐᵒᵖ).unop := by
        ext x
        rw [Submonoid.smul_def, MulOpposite.smul_eq_mul_unop]
      rw [heq]
      exact measure_preimage_mul_right μ _ s⟩
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  have hfund : IsFundamentalDomain H.op Δ μ := weilSection_isFundamentalDomain H μ hΔ hbij
  have hfundImage (g : G) : IsFundamentalDomain H.op ((fun y ↦ g * y) '' Δ) μ := by
    refine IsFundamentalDomain.mk'
      ((measurableEmbedding_mulLeft g).measurableSet_image.mpr hΔ).nullMeasurableSet fun x ↦ ?_
    obtain ⟨γ, hγ, huniq⟩ := weilSection_existsUnique H hbij (g⁻¹ * x)
    have hcomm : γ • x = g * (γ • (g⁻¹ * x)) := by
      rw [Submonoid.smul_def, Submonoid.smul_def, MulOpposite.smul_eq_mul_unop,
        MulOpposite.smul_eq_mul_unop]
      simp [mul_assoc]
    refine ExistsUnique.intro γ ?_ ?_
    · rw [hcomm]
      exact ⟨γ • (g⁻¹ * x), hγ, rfl⟩
    · intro γ' hγ'
      apply huniq
      have hcomm' : γ' • (g⁻¹ * x) = g⁻¹ * (γ' • x) := by
        rw [Submonoid.smul_def, Submonoid.smul_def, MulOpposite.smul_eq_mul_unop,
          MulOpposite.smul_eq_mul_unop]
        simp [mul_assoc]
      rw [hcomm']
      obtain ⟨y, hy, hyx⟩ := hγ'
      have hyx' : g⁻¹ * (γ' • x) = y := by
        rw [← hyx]
        simp
      simpa [hyx'] using hy
  have hpush (g : G) :
      (μ.restrict ((fun y ↦ g * y) '' Δ)).map π = (μ.restrict Δ).map π := by
    ext U hU
    have hpre : MeasurableSet (π ⁻¹' U) := hU.preimage hπ
    rw [Measure.map_apply hπ hU, Measure.restrict_apply hpre, Measure.map_apply hπ hU,
      Measure.restrict_apply hpre]
    refine (hfund.measure_set_eq (hfundImage g) hpre ?_).symm
    intro γ
    ext y
    simp only [Set.mem_preimage, π]
    rw [weilSection_mk_smul H γ y]
  let νΔ : Measure (G ⧸ H) := (μ.restrict Δ).map π
  haveI : νΔ.IsMulLeftInvariant := by
    refine ⟨fun q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let L : G → G := fun x ↦ g * x
    let LQ : G ⧸ H → G ⧸ H := fun r ↦ π g * r
    have hpres : MeasurePreserving L (μ.restrict Δ) (μ.restrict (L '' Δ)) :=
      (measurePreserving_mul_left μ g).restrict_image_emb (measurableEmbedding_mulLeft g) Δ
    have hcomp : LQ ∘ π = π ∘ L := by
      ext x
      simp [LQ, L, π, QuotientGroup.mk_mul]
    calc
      Measure.map LQ νΔ = Measure.map LQ (Measure.map π (μ.restrict Δ)) := rfl
      _ = Measure.map (LQ ∘ π) (μ.restrict Δ) :=
        Measure.map_map (measurable_const_mul (π g)) hπ
      _ = Measure.map (π ∘ L) (μ.restrict Δ) := by rw [hcomp]
      _ = Measure.map π (Measure.map L (μ.restrict Δ)) :=
        (Measure.map_map hπ (measurable_const_mul g)).symm
      _ = Measure.map π (μ.restrict (L '' Δ)) := by rw [hpres.map_eq]
      _ = νΔ := by rw [hpush g]
  have hdisc : IsDiscrete (H : Set G) :=
    (SetLike.isDiscrete_iff_discreteTopology).2 inferInstance
  obtain ⟨U, hU, -, hsep⟩ := hdisc.exists_nhds_eq_one_of_image_mulRight_inter_nonempty
  obtain ⟨K0, hK0, hK0n⟩ := exists_compact_mem_nhds (1 : G)
  have hmem : K0 ∩ U ∈ 𝓝 (1 : G) := Filter.inter_mem hK0n hU
  obtain ⟨W, hWsub, hWo, hW1⟩ := mem_nhds_iff.mp hmem
  have hWcl : IsCompact (closure W) :=
    IsCompact.of_isClosed_subset hK0 isClosed_closure
      (closure_minimal (hWsub.trans inter_subset_left) hK0.isClosed)
  have hWlt : μ W < (⊤ : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono subset_closure) hWcl.measure_lt_top
  have hWpos : 0 < μ W := hWo.measure_pos μ ⟨1, hW1⟩
  have hWU : W ⊆ U := hWsub.trans inter_subset_right
  let leftPiece (h : H) : Set G := W ∩ (fun x ↦ x * (h : G)) '' Δ
  let rightPiece (h : H) : Set G := (fun x ↦ x * (h : G)) '' W ∩ Δ
  have hleftMeas (h : H) : MeasurableSet (leftPiece h) :=
    hWo.measurableSet.inter ((measurableEmbedding_mulRight (h : G)).measurableSet_image.mpr hΔ)
  have hrightMeas (h : H) : MeasurableSet (rightPiece h) :=
    ((Homeomorph.mulRight (h : G)).isOpenMap W hWo).measurableSet.inter hΔ
  have hdisjL : Pairwise fun h₁ h₂ ↦ Disjoint (leftPiece h₁) (leftPiece h₂) := by
    intro h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases hz₁ with ⟨-, d₁, hd₁, rfl⟩
    rcases hz₂ with ⟨-, d₂, hd₂, hd₂eq⟩
    have hsame : QuotientGroup.mk (s := H) d₁ = QuotientGroup.mk (s := H) d₂ := by
      rw [QuotientGroup.eq]
      have heq : d₂ = d₁ * ((h₁ : G) * (h₂ : G)⁻¹) := by
        apply mul_right_cancel (b := (h₂ : G))
        calc
          d₂ * (h₂ : G) = d₁ * (h₁ : G) := hd₂eq
          _ = d₁ * ((h₁ : G) * (h₂ : G)⁻¹) * (h₂ : G) := by simp [mul_assoc]
      rw [heq]
      simp
      exact H.mul_mem h₁.property (H.inv_mem h₂.property)
    have heqd : d₁ = d₂ := by
      have hsub : (⟨d₁, hd₁⟩ : Δ) = ⟨d₂, hd₂⟩ := hbij.1 (by simpa using hsame)
      simpa using congrArg Subtype.val hsub
    have hh : (h₁ : G) = h₂ := by
      apply mul_left_cancel (a := d₁)
      calc d₁ * (h₁ : G) = d₂ * (h₂ : G) := hd₂eq.symm
        _ = d₁ * (h₂ : G) := by rw [heqd]
    exact hne (Subtype.ext hh)
  have hdisjR : Pairwise fun h₁ h₂ ↦ Disjoint (rightPiece h₁) (rightPiece h₂) := by
    intro h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases hz₁ with ⟨⟨w₁, hw₁, rfl⟩, -⟩
    rcases hz₂ with ⟨⟨w₂, hw₂, hw₂eq⟩, -⟩
    have hmk : QuotientGroup.mk (s := H) w₁ = QuotientGroup.mk (s := H) w₂ := by
      rw [QuotientGroup.eq]
      have heq : w₂ = w₁ * ((h₁ : G) * (h₂ : G)⁻¹) := by
        apply mul_right_cancel (b := (h₂ : G))
        calc
          w₂ * (h₂ : G) = w₁ * (h₁ : G) := hw₂eq
          _ = w₁ * ((h₁ : G) * (h₂ : G)⁻¹) * (h₂ : G) := by simp [mul_assoc]
      rw [heq]
      simp
      exact H.mul_mem h₁.property (H.inv_mem h₂.property)
    have hrel : w₁⁻¹ * w₂ ∈ H := (QuotientGroup.eq).mp hmk
    have hone : w₁⁻¹ * w₂ = 1 := by
      apply hsep _ hrel
      exact ⟨w₂, ⟨w₁, hWU hw₁, by simp⟩, hWU hw₂⟩
    have hw12 : w₁ = w₂ := by
      have : w₁ * (w₁⁻¹ * w₂) = w₁ := by simp [hone]
      exact (by simpa using this : w₂ = w₁).symm
    have hh : (h₁ : G) = h₂ := by
      apply mul_left_cancel (a := w₁)
      calc w₁ * (h₁ : G) = w₂ * (h₂ : G) := hw₂eq.symm
        _ = w₁ * (h₂ : G) := by rw [hw12]
    exact hne (Subtype.ext hh)
  have hcoverL : ⋃ h : H, leftPiece h = W := by
    ext w
    constructor
    · rintro ⟨-, ⟨h, rfl⟩, hw, -⟩
      exact hw
    · intro hw
      obtain ⟨d, hd⟩ := hbij.2 (π w)
      have hh : (d : G)⁻¹ * w ∈ H := (QuotientGroup.eq).mp hd
      refine mem_iUnion.2 ⟨⟨(d : G)⁻¹ * w, hh⟩, hw, ⟨d, d.property, ?_⟩⟩
      exact mul_inv_cancel_left (d : G) w
  have hcoverR : ⋃ h : H, rightPiece h = π ⁻¹' (π '' W) ∩ Δ := by
    ext z
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, ⟨w, hw, rfl⟩, hz⟩
      exact ⟨⟨w, hw, by simpa [π] using (QuotientGroup.mk_mul w (h : G)).symm⟩, hz⟩
    · rintro ⟨⟨w, hw, hwz⟩, hz⟩
      have hh : w⁻¹ * z ∈ H := (QuotientGroup.eq).mp (by simpa [π] using hwz)
      refine mem_iUnion.2 ⟨⟨w⁻¹ * z, hh⟩, ⟨w, hw, ?_⟩, hz⟩
      exact mul_inv_cancel_left w z
  have hμ (h : H) : μ (leftPiece h) = μ (rightPiece h⁻¹) := by
    have hpre : (fun y ↦ y * (h : G)⁻¹) ⁻¹' rightPiece h⁻¹ = leftPiece h := by
      ext y
      constructor
      · intro hy
        obtain ⟨⟨w, hw, hwz⟩, hyΔ⟩ := hy
        have hwz' : w = y := by simpa using hwz
        have hyw : y = w := hwz'.symm
        subst hyw
        exact ⟨hw, y * (h : G)⁻¹, hyΔ, by simp⟩
      · rintro ⟨hyW, d, hd, hd'⟩
        refine ⟨⟨y, hyW, rfl⟩, ?_⟩
        have hd'' : d * (h : G) = y := by simpa using hd'
        rw [← hd'']
        simpa using hd
    rw [← hpre]
    exact measure_preimage_mul_right μ ((h : G)⁻¹) (rightPiece h⁻¹)
  have hmass : νΔ (π '' W) = μ W := by
    have hopen : IsOpen (π '' W) := QuotientGroup.isOpenMap_coe W hWo
    rw [Measure.map_apply hπ hopen.measurableSet,
      Measure.restrict_apply (hopen.measurableSet.preimage hπ), ← hcoverR,
      measure_iUnion hdisjR hrightMeas]
    have hre : (∑' h : H, μ (rightPiece h)) = ∑' h : H, μ (leftPiece h) := by
      simp_rw [fun h : H ↦ (by simpa using (hμ h⁻¹).symm : μ (rightPiece h) = μ (leftPiece h⁻¹))]
      exact (Equiv.inv H).tsum_eq (fun h ↦ μ (leftPiece h))
    rw [hre, ← measure_iUnion hdisjL hleftMeas, hcoverL]
  let S (g : G) : Set (G ⧸ H) := (fun r ↦ π g * r) '' (π '' W)
  haveI : IsFiniteMeasureOnCompacts νΔ := by
    refine ⟨fun K hK ↦ ?_⟩
    have hsub : K ⊆ ⋃ g : G, S g := by
      intro q _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      refine mem_iUnion.2 ⟨x, ⟨1, ?_, by simp [π]⟩⟩
      exact ⟨1, hW1, by simp [π]⟩
    have hSopen (g : G) : IsOpen (S g) :=
      (Homeomorph.mulLeft (π g)).isOpenMap _ (QuotientGroup.isOpenMap_coe W hWo)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover S hSopen hsub
    have hpiece (g : G) : νΔ (S g) = νΔ (π '' W) := by
      have him : S g = (fun r ↦ (π g)⁻¹ * r) ⁻¹' (π '' W) := by
        ext r
        constructor
        · rintro ⟨r', hr', rfl⟩
          have : (π g)⁻¹ * (π g * r') = r' := by
            rw [← mul_assoc, inv_mul_cancel, one_mul]
          simpa [this] using hr'
        · intro hr
          refine ⟨(π g)⁻¹ * r, hr, ?_⟩
          change π g * ((π g)⁻¹ * r) = r
          rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [him, measure_preimage_mul]
    have hle : νΔ K ≤ ∑ g ∈ t, νΔ (S g) :=
      (measure_mono ht).trans (measure_biUnion_finset_le t S)
    have hsum : ∑ g ∈ t, νΔ (S g) = (t.card : ℝ≥0∞) * νΔ (π '' W) := by
      simp [hpiece, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, hmass] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)) hWlt)
  haveI : Measure.IsHaarMeasure ν := hν.1
  have hscale : νΔ = Measure.haarScalarFactor νΔ ν • ν :=
    Measure.isMulLeftInvariant_eq_smul νΔ ν
  have hc0 : Measure.haarScalarFactor νΔ ν ≠ 0 := by
    intro h0
    have hzeroμ : νΔ = (0 : Measure (G ⧸ H)) := by simpa [h0] using hscale
    have hzero : νΔ (π '' W) = 0 := by simp [hzeroμ]
    exact hWpos.ne' (hmass.symm.trans hzero)
  have hiffν : Integrable f ν ↔ Integrable f νΔ := by
    rw [hscale]
    exact (integrable_smul_measure (c := (Measure.haarScalarFactor νΔ ν : ℝ≥0∞))
      (by exact_mod_cast hc0) ENNReal.coe_ne_top).symm
  haveI : PolishSpace G := by
    letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    haveI : IsUniformGroup G := isUniformGroup_of_commGroup (G := G)
    haveI : CompleteSpace G :=
      IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace (G := G)
    haveI := IsUniformGroup.uniformity_countably_generated (α := G)
    infer_instance
  have hinj : InjOn π Δ := by
    intro a ha b hb hab
    have hsub : (⟨a, ha⟩ : Δ) = ⟨b, hb⟩ := hbij.1 (by simpa using hab)
    exact congrArg Subtype.val hsub
  have hemb : MeasurableEmbedding (Δ.domRestrict π) :=
    ContinuousOn.measurableEmbedding (f := π) hΔ QuotientGroup.continuous_mk.continuousOn hinj
  have hmap : νΔ = Measure.map (Δ.domRestrict π) (μ.comap ((↑) : Δ → G)) := by
    have hsub : (μ.comap ((↑) : Δ → G)).map ((↑) : Δ → G) = μ.restrict Δ := by
      rw [(MeasurableEmbedding.subtype_coe hΔ).map_comap, Subtype.range_coe]
    calc
      νΔ = Measure.map π (μ.restrict Δ) := rfl
      _ = Measure.map π (Measure.map ((↑) : Δ → G) (μ.comap ((↑) : Δ → G))) := by rw [← hsub]
      _ = Measure.map (π ∘ ((↑) : Δ → G)) (μ.comap ((↑) : Δ → G)) :=
        Measure.map_map hπ continuous_subtype_val.measurable
      _ = Measure.map (Δ.domRestrict π) (μ.comap ((↑) : Δ → G)) := rfl
  rw [hiffν, hmap, hemb.integrable_map_iff]
  have hfun : (fun x : Δ ↦ f (π (x : G))) = (fun x ↦ f (π x)) ∘ ((↑) : Δ → G) := rfl
  rw [show f ∘ Δ.domRestrict π = (fun x ↦ f (π x)) ∘ ((↑) : Δ → G) from hfun]
  rw [← integrableOn_iff_comap_subtypeVal (f := fun x ↦ f (π x)) hΔ,
    integrable_indicator_iff hΔ]

include hH hΔ hbij hν in
/-- Paper: Proposition D.1.2.4, p. 984. The integral on the quotient
equals the integral of its pullback over a Borel fundamental domain. -/
theorem weilFundamentalDomain_integral {f : G ⧸ H → ℂ} (hf : Integrable f ν) :
    (∫ q, f q ∂ν) = ∫ x in Δ, f (QuotientGroup.mk x) ∂μ := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : IsClosed (H : Set G) := hH
  let : (Measure.count : Measure H).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hs ↦ Measure.count_apply_lt_top.mpr hs.finite_of_discrete
      open_pos := fun _ _ hs ↦ Measure.count_ne_zero hs }
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  let tr (q : G ⧸ H) (h : H) : G := q.out * (h : G)
  let κ (q : G ⧸ H) : Measure G := Measure.count.map (tr q)
  have hκ : Measurable κ ∧ ν.bind κ = μ :=
    weilMeasure_eq_bind H hH μ Measure.count ν hν
  have hmap : (μ.restrict Δ).map π = ν := by
    ext S hS
    have hSΔ := (hπ hS).inter hΔ
    rw [Measure.map_apply hπ hS, Measure.restrict_apply (hπ hS), ← hκ.2,
      Measure.bind_apply hSΔ hκ.1.aemeasurable, ← lintegral_indicator_one hS]
    congr with q
    have htr : Measurable (tr q) := (continuous_const.mul continuous_subtype_val).measurable
    have hq (h : H) : π (tr q h) = q :=
      (QuotientGroup.mk_mul_of_mem q.out h.property).trans (Quotient.out_eq' q)
    change Measure.count.map (tr q) (π ⁻¹' S ∩ Δ) = S.indicator 1 q
    rw [Measure.map_apply htr hSΔ]
    by_cases hqS : q ∈ S
    · obtain ⟨a, ha⟩ := hbij.2 q
      let k : H := ⟨q.out⁻¹ * (a : G), QuotientGroup.eq.mp ((Quotient.out_eq' q).trans ha.symm)⟩
      have hk : tr q k = a := mul_inv_cancel_left _ _
      have hsingleton : tr q ⁻¹' (π ⁻¹' S ∩ Δ) = {k} := by
        ext h
        change (π (tr q h) ∈ S ∧ tr q h ∈ Δ) ↔ h = k
        constructor
        · rintro ⟨_, hh⟩
          have heq : (⟨tr q h, hh⟩ : Δ) = a := hbij.1 ((hq h).trans ha.symm)
          apply Subtype.ext
          exact mul_left_cancel ((congrArg Subtype.val heq).trans hk.symm)
        · rintro rfl
          exact ⟨(hq k).symm ▸ hqS, hk.symm ▸ a.property⟩
      rw [hsingleton, Measure.count_singleton, indicator_of_mem hqS, Pi.one_apply]
    · have hempty : tr q ⁻¹' (π ⁻¹' S ∩ Δ) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun h hh ↦ hqS ((hq h) ▸ hh.1)
      rw [hempty, measure_empty, indicator_of_notMem hqS]
  rw [← hmap] at hf ⊢
  exact integral_map hπ.aemeasurable hf.aestronglyMeasurable

-- Retain the existing topological and measure hypotheses in the signature.
set_option linter.unusedSectionVars false in
include hH hΔ hbij in
/-- Paper: Corollary D.1.2.5, p. 985. The integral of a subgroup-invariant function
over one Borel fundamental domain agrees with its integral over any other such domain. -/
theorem weilFundamentalDomain_integral_eq (hΔ' : MeasurableSet Δ')
    (hbij' : Function.Bijective (fun x : Δ' ↦ (QuotientGroup.mk x.val : G ⧸ H)))
    {f : G → ℂ} (hf : AEMeasurable f μ) (hinv : ∀ (x : G) (h : H), f (x * (h : G)) = f x)
    (hint : IntegrableOn f Δ μ) :
    IntegrableOn f Δ' μ ∧ (∫ x in Δ, f x ∂μ) = ∫ x in Δ', f x ∂μ := by
  let : Countable H := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hdomain {D : Set G} (hD : MeasurableSet D)
      (hDq : Function.Bijective (fun x : D ↦ (QuotientGroup.mk x.val : G ⧸ H))) :
      IsFundamentalDomain H D μ := by
    apply IsFundamentalDomain.mk' hD.nullMeasurableSet
    intro x
    obtain ⟨y, hy⟩ := hDq.surjective (QuotientGroup.mk x)
    let h : H := ⟨x⁻¹ * (y : G), QuotientGroup.eq.mp hy.symm⟩
    have hh : (h : G) * x = (y : G) := by
      change (x⁻¹ * (y : G)) * x = (y : G)
      rw [mul_comm, mul_inv_cancel_left]
    refine ⟨h, ?_, ?_⟩
    · change (h : G) * x ∈ D
      rw [hh]
      exact y.property
    · intro k hk
      have hkq : (QuotientGroup.mk ((k : G) * x) : G ⧸ H) = QuotientGroup.mk x := by
        rw [mul_comm, QuotientGroup.mk_mul_of_mem x k.property]
      have hky : (⟨(k : G) * x, hk⟩ : D) = y := hDq.injective (hkq.trans hy.symm)
      exact Subtype.ext (mul_right_cancel ((congrArg Subtype.val hky).trans hh.symm))
  have hs := hdomain hΔ hbij
  have ht := hdomain hΔ' hbij'
  have hsmul (h : H) (x : G) : f (h • x) = f x := by
    change f ((h : G) * x) = f x
    rw [mul_comm, hinv]
  exact ⟨⟨(hf.mono_measure Measure.restrict_le_self).aestronglyMeasurable, (hs.hasFiniteIntegral_on_iff ht hsmul).mp hint.2⟩,
    hs.setIntegral_eq ht hsmul⟩

end FundamentalDomain

section Poisson

local instance instDualBorelSec1aPoisson : MeasurableSpace (PontryaginDual G) := borel _
local instance instQuotientDualBorelSec1aPoisson : MeasurableSpace (PontryaginDual (G ⧸ H)) :=
  borel _

local notation "πH" => (ContinuousMonoidHom.mk (QuotientGroup.mk' H) continuous_quotient_mk')

variable (ν : Measure (G ⧸ H)) (hν : IsWeilQuotientMeasure H μ μH ν)
variable (νhat : Measure (PontryaginDual (G ⧸ H))) (hhat : IsLCAPlancherelMeasure ν νhat)

include hH hν in
/-- Paper: Situation D.1.2.6, p. 985. There is a unique measure on the annihilator
whose inclusion in the dual of G has the same pushforward as the quotient Plancherel
measure under pullback of characters. -/
theorem existsUnique_poissonAnnihilatorMeasure (νhat : Measure (PontryaginDual (G ⧸ H)))
    (hhat : IsLCAPlancherelMeasure ν νhat) :
    let A := (PontryaginDual.map (ContinuousMonoidHom.mk H.subtype continuous_subtype_val)).toMonoidHom.ker
    ∃! η : Measure A, η.IsHaarMeasure ∧ η.Regular ∧
      η.map ((↑) : A → PontryaginDual G) = νhat.map (PontryaginDual.map πH) := by
  let r := PontryaginDual.map (ContinuousMonoidHom.mk H.subtype continuous_subtype_val)
  let A := r.toMonoidHom.ker
  change ∃! η : Measure A, η.IsHaarMeasure ∧ η.Regular ∧
    η.map ((↑) : A → PontryaginDual G) = νhat.map (PontryaginDual.map πH)
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : BorelSpace (PontryaginDual (G ⧸ H)) := ⟨rfl⟩
  have hA : IsClosed (A : Set (PontryaginDual G)) :=
    isClosed_singleton.preimage r.continuous
  have hker (ψ : A) : H ≤ ψ.val.toMonoidHom.ker :=
    fun x hx ↦ congrArg (fun χ : PontryaginDual H ↦ χ ⟨x, hx⟩) ψ.property
  let desc (ψ : A) : PontryaginDual (G ⧸ H) :=
    ⟨QuotientGroup.lift H ψ.val.toMonoidHom (hker ψ),
      (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr ψ.val.continuous⟩
  have hdesc (ψ : A) (x : G) : desc ψ (QuotientGroup.mk x) = ψ.val x :=
    QuotientGroup.lift_mk' H (hker ψ) x
  have hcont : Continuous desc := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    rw [← ((IsOpenQuotientMap.id (X := A)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := H))).continuous_comp_iff]
    change Continuous (fun z : A × G ↦ desc z.1 (QuotientGroup.mk z.2))
    simp_rw [hdesc]
    have hval : Continuous ((↑) : A → PontryaginDual G) := continuous_subtype_val
    have hpair : Continuous (fun z : A × G ↦ (z.1.val.toContinuousMap, z.2)) :=
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        hval).comp continuous_fst).prodMk continuous_snd
    exact (continuous_eval (F := C(G, Circle))).comp hpair
  let pull (χ : PontryaginDual (G ⧸ H)) : A := ⟨PontryaginDual.map πH χ, by
    apply PontryaginDual.ext
    intro j
    change χ (QuotientGroup.mk (j : G)) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr j.property, map_one]⟩
  let e : PontryaginDual (G ⧸ H) ≃ₜ* A :=
    { toFun := pull
      invFun := desc
      left_inv := fun χ ↦ PontryaginDual.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact hdesc (pull χ) x
      right_inv := fun ψ ↦ Subtype.ext (PontryaginDual.ext (hdesc ψ))
      map_mul' := fun χ ψ ↦ Subtype.ext ((PontryaginDual.map πH).map_mul χ ψ)
      continuous_toFun :=
        IsInducing.subtypeVal.continuous_iff.mpr (PontryaginDual.map πH).continuous
      continuous_invFun := hcont }
  have : νhat.IsHaarMeasure := hhat.1
  have : νhat.Regular := hhat.2.1
  let η := νhat.map e
  have hcoe : MeasurableEmbedding ((↑) : A → PontryaginDual G) :=
    MeasurableEmbedding.subtype_coe hA.measurableSet
  have hmap : η.map ((↑) : A → PontryaginDual G) = νhat.map (PontryaginDual.map πH) :=
    Measure.map_map hcoe.measurable e.continuous.measurable
  exact ⟨η, ⟨e.isHaarMeasure_map νhat, Measure.Regular.map e.toHomeomorph, hmap⟩,
    fun ξ hξ ↦ hcoe.map_injective (hξ.2.2.trans hmap.symm)⟩

variable {f : G → ℂ} (hf : Integrable f μ)
local notation "Fres" => (fun χ : PontryaginDual (G ⧸ H) ↦ lcaFourier μ f (PontryaginDual.map πH χ))

include hH hν hf in
/-- Paper: Theorem D.1.2.7(1), p. 986. Fourier transformation of the fibre integral
restricts the Fourier transform on G to the characters coming from the quotient. -/
theorem lcaFourier_cosetIntegral (χ : PontryaginDual (G ⧸ H)) :
    lcaFourier ν (lcaCosetIntegral H μH f) χ = lcaFourier μ f (PontryaginDual.map πH χ) := by
  let φ := PontryaginDual.map πH χ
  have hφ (q : G ⧸ H) (h : H) : φ (q.out * (h : G)) = χ q := by
    change χ (QuotientGroup.mk (q.out * (h : G))) = χ q
    exact congrArg χ ((QuotientGroup.mk_mul_of_mem q.out h.property).trans (Quotient.out_eq' q))
  have hW := (weilQuotientIntegral_L1 H hH μ μH ν hν
    (integrable_fourierIntegrand μ hf φ)).2.2
  change (∫ q, lcaCosetIntegral H μH f q * star (χ q : ℂ) ∂ν) =
    ∫ x, f x * star (φ x : ℂ) ∂μ
  rw [hW]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  change (∫ h : H, f (q.out * (h : G)) ∂μH) * star (χ q : ℂ) =
    ∫ h : H, f (q.out * (h : G)) * star (φ (q.out * (h : G)) : ℂ) ∂μH
  simp_rw [hφ, integral_mul_const]

/-- The positive-character inverse integral is the Fourier transform evaluated at inverse points. -/
private theorem lcaPoisson_inverseIntegral_eq
    (F : PontryaginDual (G ⧸ H) → ℂ) (q : G ⧸ H) :
    (∫ χ, F χ * (χ q : ℂ) ∂νhat) =
      lcaFourier νhat F (pontryaginDual_eval q⁻¹) := by
  change (∫ χ, F χ * (χ q : ℂ) ∂νhat) =
    ∫ χ, F χ * star (χ q⁻¹ : ℂ) ∂νhat
  simp_rw [map_inv, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]

include hH in
/-- Translate the chosen fibre to the given lift and substitute inversion in the subgroup integral. -/
private theorem lcaPoisson_fibre_at_lift (x : G)
    (hint : Integrable (fun h : H ↦ f ((QuotientGroup.mk x : G ⧸ H).out * (h : G))) μH) :
    Integrable (fun h : H ↦ f ((h : G)⁻¹ * x)) μH ∧
      (∫ h : H, f ((h : G)⁻¹ * x) ∂μH) = lcaCosetIntegral H μH f (QuotientGroup.mk x) := by
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let a : G := (QuotientGroup.mk x : G ⧸ H).out
  let k : H := ⟨a⁻¹ * x, QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk x : G ⧸ H))⟩
  have hak : a * (k : G) = x := mul_inv_cancel_left a x
  have he (h : H) : a * ((k * h : H) : G) = x * (h : G) := by
    rw [Subgroup.coe_mul, ← mul_assoc, hak]
  have htrans := (measurePreserving_mul_left μH k).integrable_comp_of_integrable hint
  have hlift : Integrable (fun h : H ↦ f (x * (h : G))) μH := by
    change Integrable (fun h : H ↦ f (a * ((k * h : H) : G))) μH at htrans
    simpa only [he] using htrans
  have hinv (h : H) : x * ((h⁻¹ : H) : G) = (h : G)⁻¹ * x := by
    rw [Subgroup.coe_inv, mul_comm]
  refine ⟨?_, ?_⟩
  · have h := (Measure.measurePreserving_inv μH).integrable_comp_of_integrable hlift
    change Integrable (fun h : H ↦ f (x * ((h⁻¹ : H) : G))) μH at h
    simpa only [hinv] using h
  · rw [lcaCosetIntegral_mk H μH f x hlift]
    simpa only [hinv] using integral_inv_eq_self (fun h : H ↦ f (x * (h : G))) μH

include hH hν hhat hf in
/-- Fourier inversion on the quotient identifies the inverse integral with the fibre average almost
everywhere. -/
private theorem lcaPoisson_inverseIntegral_ae (hF : Integrable Fres νhat) :
    (fun q : G ⧸ H ↦ ∫ χ, Fres χ * (χ q : ℂ) ∂νhat) =ᵐ[ν]
      lcaCosetIntegral H μH f := by
  let : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  let : ν.Regular := hν.2.1
  have he : lcaFourier ν (lcaCosetIntegral H μH f) = Fres :=
    funext (lcaFourier_cosetIntegral H hH μ μH ν hν hf)
  have hF' : Integrable (lcaFourier ν (lcaCosetIntegral H μH f)) νhat := he.symm ▸ hF
  obtain ⟨u, hu, _, huInv⟩ := lcaFourier_inversion ν
    (weilQuotientIntegral_L1 H hH μ μH ν hν hf).2.1 νhat hhat hF'
  filter_upwards [hu] with q hq
  rw [lcaPoisson_inverseIntegral_eq H νhat, ← he, ← huInv, inv_inv]
  exact hq

include hH hν hhat hf in
/-- Paper: Theorem D.1.2.7(2), p. 986. Outside one quotient-null set, Poisson summation
holds at every lift, with an integrable fibre. The pullback of that set is null on each
compact set and is null globally when G is σ-compact.
Deviation: Integration on the annihilator uses its quotient-dual coordinates. -/
theorem lcaPoisson_ae (hF : Integrable Fres νhat) :
    ∃ N : Set (G ⧸ H), MeasurableSet N ∧ ν N = 0 ∧
      (∀ K : Set G, IsCompact K → μ (K ∩ πH ⁻¹' N) = 0) ∧
      (SigmaCompactSpace G → μ (πH ⁻¹' N) = 0) ∧
      ∀ x : G, πH x ∉ N →
        Integrable (fun h : H ↦ f ((h : G)⁻¹ * x)) μH ∧
        (∫ h : H, f ((h : G)⁻¹ * x) ∂μH) = ∫ χ, Fres χ * (χ (πH x) : ℂ) ∂νhat := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  obtain ⟨hfibre, _, _⟩ := weilQuotientIntegral_L1 H hH μ μH ν hν hf
  let good (q : G ⧸ H) := Integrable (fun h : H ↦ f (q.out * (h : G))) μH ∧
    lcaCosetIntegral H μH f q = ∫ χ, Fres χ * (χ q : ℂ) ∂νhat
  have hgood : ∀ᵐ q ∂ν, good q :=
    (hfibre.and (lcaPoisson_inverseIntegral_ae H hH μ μH ν hν νhat hhat hf hF)).mono
      fun _ hq ↦ ⟨hq.1, hq.2.symm⟩
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hlocal (K : Set G) (hK : IsCompact K) : μ (K ∩ πH ⁻¹' N) = 0 := by
    let S := K ∩ πH ⁻¹' N
    have hS : MeasurableSet S := hK.isClosed.measurableSet.inter (QuotientGroup.continuous_mk.measurable hNm)
    have hSf : μ S < ⊤ := (measure_mono inter_subset_left).trans_lt hK.measure_lt_top
    let g : G → ℂ := S.indicator (fun _ ↦ 1)
    have hg : Measurable g := measurable_const.indicator hS
    have hsupp : Function.support g = S := by
      ext x
      by_cases hx : x ∈ S <;> simp [Function.mem_support, g, hx]
    have : IsFiniteMeasure (μ.restrict (Function.support g)) := by
      exact ⟨by rw [Measure.restrict_apply_univ, hsupp]; exact hSf⟩
    have hnorm (x : G) : ‖g x‖ₑ = S.indicator (1 : G → ℝ≥0∞) x := by
      by_cases hx : x ∈ S <;> simp [g, hx]
    have hW := weil_lintegral_norm H hH μ μH ν hν hg.aemeasurable
    simp_rw [hnorm] at hW
    rw [lintegral_indicator_one hS] at hW
    have hNae : ∀ᵐ q ∂ν, q ∉ N := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hN0
    change μ S = 0
    rw [← hW]
    trans ∫⁻ _ : G ⧸ H, (0 : ℝ≥0∞) ∂ν
    · refine lintegral_congr_ae (hNae.mono fun q hq ↦ ?_)
      have hq' (h : H) : πH (q.out * (h : G)) = q :=
        (QuotientGroup.mk_mul_of_mem q.out h.property).trans (Quotient.out_eq' q)
      have hout (h : H) : q.out * (h : G) ∉ S :=
        fun hh ↦ hq ((hq' h) ▸ hh.2)
      have hz (h : H) : S.indicator (1 : G → ℝ≥0∞) (q.out * (h : G)) = 0 :=
        indicator_of_notMem (hout h) _
      simp_rw [hz, lintegral_zero]
    · simp
  refine ⟨N, hNm, hN0, hlocal, ?_, ?_⟩
  · intro hG
    let K := CompactExhaustion.choice G
    rw [← univ_inter (πH ⁻¹' N), ← K.iUnion_eq, iUnion_inter]
    exact measure_iUnion_null (fun n ↦ hlocal (K n) (K.isCompact n))
  · intro x hx
    have hq : good (πH x) := not_not.mp fun hn ↦ hx (hNsub hn)
    obtain ⟨hi, he⟩ := lcaPoisson_fibre_at_lift H hH μH x hq.1
    exact ⟨hi, he.trans hq.2⟩

/-- The inverse integral is continuous when the restricted Fourier transform is integrable. -/
private theorem lcaPoisson_inverseIntegral_continuous (hF : Integrable Fres νhat)
    (hreg : νhat.Regular) :
    Continuous (fun q : G ⧸ H ↦ ∫ χ, Fres χ * (χ q : ℂ) ∂νhat) := by
  let : BorelSpace (PontryaginDual (G ⧸ H)) := ⟨rfl⟩
  let : νhat.Regular := hreg
  simp_rw [lcaPoisson_inverseIntegral_eq H νhat]
  exact (continuous_lcaFourier νhat hF).comp
    ((pontryaginDual_eval (G := G ⧸ H)).continuous.comp continuous_inv)

include hH hν hhat hf in
/-- Paper: Theorem D.1.2.7(3), p. 986. If the actual fibre integral exists everywhere
and is continuous on the quotient, Poisson summation holds at every point.
Deviation: The inverse integral uses the identified quotient dual. -/
theorem lcaPoisson_of_continuous (hF : Integrable Fres νhat)
    (hsec : ∀ x : G, Integrable (fun h : H ↦ f (x * (h : G))) μH)
    (hc : Continuous (lcaCosetIntegral H μH f)) (x : G) :
    (∫ h : H, f ((h : G)⁻¹ * x) ∂μH) = ∫ χ, Fres χ * (χ (πH x) : ℂ) ∂νhat := by
  let : IsClosed (H : Set G) := hH
  let : ν.IsHaarMeasure := hν.1
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hEq := Measure.eq_of_ae_eq
    (lcaPoisson_inverseIntegral_ae H hH μ μH ν hν νhat hhat hf hF)
    (lcaPoisson_inverseIntegral_continuous H μ νhat hF hhat.2.1) hc
  have hx := (lcaPoisson_fibre_at_lift H hH μH x (hsec (πH x).out)).2
  exact hx.trans (congrFun hEq (πH x)).symm

include hH hν hhat hf in
/-- Paper: Remark D.1.2.8, p. 986. Pointwise Poisson summation with integrable
restricted transform requires continuity of the everywhere-defined fibre integral. -/
theorem continuous_cosetIntegral_of_lcaPoisson (hF : Integrable Fres νhat)
    (hsec : ∀ x : G, Integrable (fun h : H ↦ f (x * (h : G))) μH)
    (heq : ∀ x : G, (∫ h : H, f ((h : G)⁻¹ * x) ∂μH) =
      ∫ χ, Fres χ * (χ (πH x) : ℂ) ∂νhat) :
    Continuous (lcaCosetIntegral H μH f) := by
  have hEq : lcaCosetIntegral H μH f = fun q : G ⧸ H ↦ ∫ χ, Fres χ * (χ q : ℂ) ∂νhat := by
    funext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (lcaPoisson_fibre_at_lift H hH μH x (hsec (πH x).out)).2.symm.trans (heq x)
  rw [hEq]
  exact lcaPoisson_inverseIntegral_continuous H μ νhat hF hhat.2.1

include hH hν hf in
/-- Paper: Remark D.1.2.8, p. 986. The fibre integral vanishes almost everywhere
exactly when the Fourier transform vanishes at every character trivial on H. -/
theorem lcaCosetIntegral_ae_zero_iff :
    lcaCosetIntegral H μH f =ᵐ[ν] 0 ↔
      ∀ χ : PontryaginDual G, (∀ h : H, χ (h : G) = 1) → lcaFourier μ f χ = 0 := by
  let : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : ν.Regular := hν.2.1
  constructor
  · intro hz χ hχ
    have hker : H ≤ χ.toMonoidHom.ker := fun x hx ↦ hχ ⟨x, hx⟩
    let ψ : PontryaginDual (G ⧸ H) :=
      ⟨QuotientGroup.lift H χ.toMonoidHom hker,
        (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr χ.continuous⟩
    have hp : PontryaginDual.map πH ψ = χ :=
      PontryaginDual.ext fun x ↦ QuotientGroup.lift_mk' H hker x
    rw [← hp, ← lcaFourier_cosetIntegral H hH μ μH ν hν hf]
    rw [lcaFourier, ← integral_zero (α := G ⧸ H) (G := ℂ) (μ := ν)]
    exact integral_congr_ae (hz.mono fun x hx ↦ by simp only [hx, Pi.zero_apply, zero_mul])
  · intro hz
    apply ae_eq_zero_of_lcaFourier_eq_zero ν (weilQuotientIntegral_L1 H hH μ μH ν hν hf).2.1
    intro ψ
    rw [lcaFourier_cosetIntegral H hH μ μH ν hν hf]
    apply hz
    intro x
    change ψ (QuotientGroup.mk (x : G)) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr x.property, map_one]

/-- Paper: Remark D.1.2.8, p. 986. For D uncountable discrete, the indicator of the
identity in D × ℝ has zero transform. Averaging along D gives the indicator of the
identity coset, whose pullback is locally null and has infinite Haar measure. -/
theorem lcaPoisson_exceptional_fibre_example (D : Type*) [CommGroup D] [Uncountable D]
    [TopologicalSpace D] [DiscreteTopology D] :
    let G₀ := D × Multiplicative ℝ
    let H₀ : Subgroup G₀ := (⊤ : Subgroup D).prod (⊥ : Subgroup (Multiplicative ℝ))
    letI : MeasurableSpace G₀ := borel _
    letI : MeasurableSpace (G₀ ⧸ H₀) := borel _
    let f : G₀ → ℂ := ({1} : Set G₀).indicator (fun _ ↦ 1)
    ∀ (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
      (ν₀ : Measure (G₀ ⧸ H₀)), IsWeilQuotientMeasure H₀ μ₀ Measure.count ν₀ →
      (f =ᵐ[μ₀] 0) ∧ (∀ χ, lcaFourier μ₀ f χ = 0) ∧
      lcaCosetIntegral H₀ Measure.count f =
        ({1} : Set (G₀ ⧸ H₀)).indicator (fun _ ↦ 1) ∧
      ν₀ {1} = 0 ∧ (∀ K : Set G₀, IsCompact K → μ₀ (K ∩ H₀) = 0) ∧
      μ₀ H₀ = ⊤ := by
  classical
  let R := Multiplicative ℝ
  let G₀ := D × R
  let H₀ : Subgroup G₀ := (⊤ : Subgroup D).prod (⊥ : Subgroup R)
  let Q := G₀ ⧸ H₀
  let : MeasurableSpace G₀ := borel _
  let : MeasurableSpace Q := borel _
  let : BorelSpace G₀ := ⟨rfl⟩
  let : BorelSpace Q := ⟨rfl⟩
  let f : G₀ → ℂ := ({1} : Set G₀).indicator (fun _ ↦ 1)
  change ∀ (μ₀ : Measure G₀) [μ₀.IsHaarMeasure] [μ₀.Regular]
    (ν₀ : Measure Q), IsWeilQuotientMeasure H₀ μ₀ Measure.count ν₀ → _
  intro μ₀ _ _ ν₀ hν₀
  have hmem (x : G₀) : x ∈ H₀ ↔ x.2 = 1 := by
    change x.1 ∈ (⊤ : Subgroup D) ∧ x.2 ∈ (⊥ : Subgroup R) ↔ x.2 = 1
    simp
  let : IsClosed (H₀ : Set G₀) := by
    rw [show (H₀ : Set G₀) = Prod.snd ⁻¹' {(1 : R)} from Set.ext hmem]
    exact isClosed_singleton.preimage continuous_snd
  let : ν₀.IsHaarMeasure := hν₀.1
  let lift (t : R) : G₀ := (1, t)
  have hl : Continuous lift := continuous_const.prodMk continuous_id
  let π : G₀ → Q := QuotientGroup.mk
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hne (X : Type _) [TopologicalSpace X] (g : R → X) (hg : Continuous g)
      (h : ∀ t, g t = g 1 → t = 1) : (𝓝[≠] g 1).NeBot := by
    have : (𝓝[≠] (1 : R)).NeBot :=
      inferInstanceAs ((𝓝[≠] (0 : ℝ)).NeBot)
    have ht : Tendsto g (𝓝[≠] (1 : R)) (𝓝[≠] g 1) :=
      hg.continuousWithinAt.tendsto_nhdsWithin fun t ht he ↦ ht (h t he)
    exact ht.neBot
  let : (𝓝[≠] (1 : G₀)).NeBot :=
    hne G₀ lift hl (fun _ h ↦ congrArg Prod.snd h)
  let : (𝓝[≠] (1 : Q)).NeBot :=
    hne Q (π ∘ lift) (hπ.comp hl) (fun t h ↦
      (hmem (lift t)).mp ((QuotientGroup.eq_one_iff (lift t)).mp h))
  have hf : f =ᵐ[μ₀] 0 := by
    filter_upwards [μ₀.ae_ne (1 : G₀)] with x hx
    exact indicator_of_notMem hx _
  refine ⟨hf, ?_, ?_, measure_singleton _, ?_, ?_⟩
  · intro χ
    rw [lcaFourier, ← integral_zero (α := G₀) (G := ℂ) (μ := μ₀)]
    refine integral_congr_ae (hf.mono fun x hx ↦ ?_)
    change f x * star (χ x : ℂ) = 0
    rw [show f x = 0 from hx, zero_mul]
  · funext q
    let x : G₀ := q.out
    have hx : π x = q := Quotient.out_eq' q
    by_cases hq : q = 1
    · have hxH : x ∈ H₀ := (QuotientGroup.eq_one_iff x).mp (hx.trans hq)
      let k : H₀ := ⟨x⁻¹, H₀.inv_mem hxH⟩
      have he (h : H₀) : f (x * (h : G₀)) = ({k} : Set H₀).indicator (fun _ ↦ 1) h := by
        have ht : x * (h : G₀) = 1 ↔ h = k := by
          rw [mul_eq_one_iff_eq_inv']
          change (h : G₀) = (k : G₀) ↔ h = k
          exact Subtype.val_inj
        simp only [f, Set.indicator, Set.mem_singleton_iff, ht]
      change (∫ h : H₀, f (x * (h : G₀)) ∂Measure.count) = _
      simp_rw [he]
      rw [integral_indicator_const 1 (measurableSet_singleton k)]
      simp [hq, measureReal_def]
    · have he (h : H₀) : f (x * (h : G₀)) = 0 := by
        apply indicator_of_notMem
        intro ht
        have hxy : π (x * (h : G₀)) = q :=
          (QuotientGroup.mk_mul_of_mem x h.property).trans hx
        exact hq (hxy.symm.trans (congrArg π ht))
      change (∫ h : H₀, f (x * (h : G₀)) ∂Measure.count) = _
      simp [he, hq]
  · intro K hK
    let S := (fun d : D ↦ (d, (1 : R))) '' (Prod.fst '' K)
    have hS : S.Finite := (hK.image continuous_fst).finite_of_discrete.image _
    refine measure_mono_null (t := S) ?_ (hS.measure_zero μ₀)
    intro x hx
    exact ⟨x.1, mem_image_of_mem _ hx.1, Prod.ext rfl ((hmem x).mp hx.2).symm⟩
  · rw [(H₀ : Set G₀).measure_eq_iInf_isOpen μ₀]
    refine iInf_eq_top.2 fun U ↦ iInf_eq_top.2 fun hHU ↦ iInf_eq_top.2 fun hU ↦ ?_
    let slice (d : D) := U ∩ Prod.fst ⁻¹' {d}
    have hopen (d : D) : IsOpen (slice d) :=
      hU.inter ((isOpen_discrete _).preimage continuous_fst)
    have hpos (d : D) : μ₀ (slice d) ≠ 0 :=
      (hopen d).measure_ne_zero (μ := μ₀) ⟨(d, 1), hHU ((hmem _).mpr rfl), rfl⟩
    have hd : Pairwise (fun d e ↦ Disjoint (slice d) (slice e)) := by
      intro d e hde
      exact disjoint_left.2 fun x hx hy ↦ hde (hx.2.symm.trans hy.2)
    by_contra hfin
    have ht : (∑' d, μ₀ (slice d)) ≠ ⊤ := ne_top_of_le_ne_top hfin
      ((tsum_meas_le_meas_iUnion_of_disjoint μ₀ (fun d ↦ (hopen d).measurableSet) hd).trans
        (measure_mono (iUnion_subset fun _ ↦ inter_subset_left)))
    have hsupport : Function.support (fun d ↦ μ₀ (slice d)) = univ :=
      eq_univ_of_forall hpos
    exact not_countable_univ (α := D) (hsupport ▸ Summable.countable_support_ennreal ht)

end Poisson

end Weil

section Elementary

/-- Paper: (D.1.3.1), p. 987. The elementary group has real, torus, integer
and finite factors.
Deviation: The whole group is written additively, with `AddCircle 1` for ℝ/ℤ. -/
abbrev ElementaryLieGroup (m n r : ℕ) (F : Type*) :=
  EuclideanSpace ℝ (Fin m) × (Fin n → AddCircle (1 : ℝ)) × (Fin r → ℤ) × F

variable {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
  [Finite F]

/-- Paper: (D.1.3.2), p. 987. The covering map reduces each real torus coordinate
modulo the integer lattice and leaves the other coordinates fixed. -/
def elementaryCover (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (a : Fin r → ℤ) (b : F) : ElementaryLieGroup m n r F :=
  (xt.1, fun i ↦ (xt.2 i : AddCircle (1 : ℝ)), a, b)

/-- Paper: (D.1.3.1)–(D.1.3.2), p. 987. Every group element has a lift
for its real and torus coordinates. -/
theorem elementaryCover_surjective (a : Fin r → ℤ) (b : F)
    (x : EuclideanSpace ℝ (Fin m)) (z : Fin n → AddCircle (1 : ℝ)) :
    ∃ t : EuclideanSpace ℝ (Fin n), elementaryCover (x, t) a b = (x, z, a, b) := by
  choose s hs using fun i ↦ QuotientAddGroup.mk_surjective (z i)
  refine ⟨WithLp.toLp 2 s, ?_⟩
  simp only [elementaryCover, Prod.mk.injEq, true_and, and_true]
  funext i
  exact hs i

/-- Paper: (D.1.3.3), p. 987. The mixed partial is evaluated on the cover by
repeating differentiation along each coordinate vector according to its exponent. -/
def elementaryPartial (f : ElementaryLieGroup m n r F → ℂ)
    (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) : ℂ :=
  let realDirections : List (List (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :=
    List.ofFn (fun i : Fin m ↦ List.replicate (β i) (EuclideanSpace.single i 1, 0))
  let torusDirections : List (List (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :=
    List.ofFn (fun i : Fin n ↦ List.replicate (γ i) (0, EuclideanSpace.single i 1))
  let directions : List (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    realDirections.flatten ++ torusDirections.flatten
  iteratedFDeriv ℝ directions.length (fun v ↦ f (elementaryCover v a b)) xt directions.get

/-- Paper: (D.1.3.3), p. 987. With both multi-indices zero, the partial is just the
pullback of the function to the cover. -/
theorem elementaryPartial_zero (f : ElementaryLieGroup m n r F → ℂ)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    elementaryPartial f 0 0 xt a b = f (elementaryCover xt a b) := by
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let directions : List X :=
    ((List.ofFn (fun _ : Fin m ↦ ([] : List X))).flatten ++
      (List.ofFn (fun _ : Fin n ↦ ([] : List X))).flatten)
  have hnil (k : ℕ) : (List.replicate k ([] : List X)).flatten = [] := by
    induction k with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl
  have hdir : directions = [] := by
    dsimp [directions]
    rw [List.ofFn_const, List.ofFn_const]
    rw [hnil m, hnil n]
    rfl
  have hlen : directions.length = 0 := by rw [hdir]; rfl
  simp only [elementaryPartial]
  change (iteratedFDeriv ℝ directions.length (fun v ↦ f (elementaryCover v a b)) xt)
      directions.get = f (elementaryCover xt a b)
  have hiter (k : ℕ) (hk : k = 0) (d : Fin k → X) :
      (iteratedFDeriv ℝ k (fun v ↦ f (elementaryCover v a b)) xt) d =
        f (elementaryCover xt a b) := by
    subst k
    exact iteratedFDeriv_zero_apply d
  exact hiter directions.length hlen directions.get

/-- Paper: (D.1.3.4), p. 987. The lifted partials of a smooth fibre are smooth
and have the same value at any two lifts of a given group point. -/
theorem elementaryPartial_descends (f : ElementaryLieGroup m n r F → ℂ)
    (β : Fin m → ℕ) (γ : Fin n → ℕ) (a : Fin r → ℤ) (b : F)
    (hf : ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b))) :
    ContDiff ℝ ∞ (fun xt ↦ elementaryPartial f β γ xt a b) ∧
      ∀ u v, elementaryCover u a b = elementaryCover v a b →
        elementaryPartial f β γ u a b = elementaryPartial f β γ v a b := by
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let p : X → ℂ := fun w ↦ f (elementaryCover w a b)
  have hs {k : ℕ} (d : Fin k → X) :
      ContDiff ℝ ∞ (fun w ↦ (iteratedFDeriv ℝ k p w) d) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ X) ℂ d).contDiff.comp
      (hf.iteratedFDeriv_right (by simp))
  refine ⟨hs _, fun u v huv ↦ ?_⟩
  have hre : u.1 = v.1 := congrArg (fun y : ElementaryLieGroup m n r F ↦ y.1) huv
  have htor (i : Fin n) : (u.2 i : AddCircle (1 : ℝ)) = (v.2 i : AddCircle (1 : ℝ)) :=
    congrArg (fun y : ElementaryLieGroup m n r F ↦ y.2.1 i) huv
  have hshift : (fun w : X ↦ p (w + (v - u))) = p := by
    funext w
    apply congrArg f
    apply Prod.ext
    · change w.1 + (v.1 - u.1) = w.1
      simp [hre]
    · refine Prod.ext (funext fun i ↦ ?_) rfl
      change ((w.2 i + (v.2 i - u.2 i) : ℝ) : AddCircle (1 : ℝ)) = (w.2 i : AddCircle (1 : ℝ))
      simp only [AddCircle.coe_add, AddCircle.coe_sub, htor, sub_self, add_zero]
  have hderiv (k : ℕ) : iteratedFDeriv ℝ k p u = iteratedFDeriv ℝ k p v := by
    simpa only [hshift, add_sub_cancel] using
      (iteratedFDeriv_comp_add_right (f := p) k (v - u) u)
  dsimp only [elementaryPartial]
  dsimp only [p] at hderiv
  rw [hderiv]

/-- Paper: (D.1.3.7), p. 988. These are the two monomial multi-indices and the
two derivative multi-indices in the paper's order. -/
abbrev ElementarySchwartzIndex (m n r : ℕ) :=
  (Fin m → ℕ) × (Fin m → ℕ) × (Fin n → ℕ) × (Fin r → ℕ)

/-- Paper: (D.1.3.6)–(D.1.3.7), p. 988. Take the supremum of the absolute value
of a mixed partial multiplied by the real and integer monomials.
Deviation: The supremum ranges over all lifts of the torus coordinates. -/
def elementarySchwartzBound (f : ElementaryLieGroup m n r F → ℂ)
    (i : ElementarySchwartzIndex m n r) : ℝ≥0∞ :=
  ⨆ (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F),
    ((‖((∏ k, (xt.1 k : ℂ) ^ i.1 k) * (∏ k, (a k : ℂ) ^ i.2.2.2 k)) *
      elementaryPartial f i.2.1 i.2.2.1 xt a b‖₊ : ℝ≥0∞))

/-- Paper: (D.1.3.7), p. 988. With every index zero the bound is the supremum
of the absolute value of the original function. -/
theorem elementarySchwartzBound_zero (f : ElementaryLieGroup m n r F → ℂ) :
    elementarySchwartzBound f (0, 0, 0, 0) =
      ⨆ g, (‖f g‖₊ : ℝ≥0∞) := by
  simp only [elementarySchwartzBound, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul,
    elementaryPartial_zero]
  apply le_antisymm
  · exact iSup_le fun xt ↦ iSup_le fun a ↦ iSup_le fun b ↦ le_iSup (fun g ↦ (‖f g‖₊ : ℝ≥0∞)) (elementaryCover xt a b)
  · refine iSup_le fun ⟨x, z, a, b⟩ ↦ ?_
    obtain ⟨t, ht⟩ := elementaryCover_surjective a b x z
    rw [← ht]
    exact le_iSup_of_le (x, t) (le_iSup_of_le a (le_iSup_of_le b le_rfl))

section

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]

/-- Paper: Definition D.1.3.1, p. 987. The zero function is smooth on each
discrete fibre and has finite weighted bounds. -/
theorem elementarySchwartzSubmodule_zero_mem :
    (0 : ElementaryLieGroup m n r F → ℂ) ∈
      {f | (∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b))) ∧
        ∀ i, elementarySchwartzBound f i < (⊤ : ℝ≥0∞)} := by
  refine ⟨fun _ _ ↦ contDiff_const, fun i ↦ ?_⟩
  simp [elementarySchwartzBound, elementaryPartial]

/-- Each weighted mixed-derivative bound is subadditive on fibrewise smooth functions. -/
theorem elementarySchwartzBound_add_le {f g : ElementaryLieGroup m n r F → ℂ}
    (hf : ∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b)))
    (hg : ∀ a b, ContDiff ℝ ∞ (fun xt ↦ g (elementaryCover xt a b)))
    (i : ElementarySchwartzIndex m n r) :
    elementarySchwartzBound (f + g) i ≤ elementarySchwartzBound f i + elementarySchwartzBound g i := by
  refine iSup_le fun xt ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  have hpartial : elementaryPartial (f + g) i.2.1 i.2.2.1 xt a b =
      elementaryPartial f i.2.1 i.2.2.1 xt a b + elementaryPartial g i.2.1 i.2.2.1 xt a b := by
    have hadd (n : ℕ) :
        iteratedFDeriv ℝ n (fun v ↦ (f + g) (elementaryCover v a b)) xt =
          iteratedFDeriv ℝ n (fun v ↦ f (elementaryCover v a b)) xt +
          iteratedFDeriv ℝ n (fun v ↦ g (elementaryCover v a b)) xt :=
      iteratedFDeriv_add_apply ((hf a b).of_le (by simp)).contDiffAt
        ((hg a b).of_le (by simp)).contDiffAt
    dsimp only [elementaryPartial]
    rw [hadd]
    rfl
  rw [hpartial, mul_add]
  refine le_trans (ENNReal.coe_le_coe.mpr (nnNorm_add_le _ _)) ?_
  rw [ENNReal.coe_add]
  apply add_le_add <;> exact le_iSup_of_le xt (le_iSup_of_le a (le_iSup_of_le b le_rfl))

/-- Paper: Definition D.1.3.1, p. 987. The Schwartz condition is closed under addition. -/
theorem elementarySchwartzSubmodule_add_mem {f g : ElementaryLieGroup m n r F → ℂ}
    (hf : (∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b))) ∧
      ∀ i, elementarySchwartzBound f i < (⊤ : ℝ≥0∞))
    (hg : (∀ a b, ContDiff ℝ ∞ (fun xt ↦ g (elementaryCover xt a b))) ∧
      ∀ i, elementarySchwartzBound g i < (⊤ : ℝ≥0∞)) :
    f + g ∈ {h | (∀ a b, ContDiff ℝ ∞ (fun xt ↦ h (elementaryCover xt a b))) ∧
      ∀ i, elementarySchwartzBound h i < (⊤ : ℝ≥0∞)} := by
  refine ⟨fun a b ↦ (hf.1 a b).add (hg.1 a b), fun i ↦ ?_⟩
  exact (elementarySchwartzBound_add_le hf.1 hg.1 i).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2 i, hg.2 i⟩)

/-- Complex scalar multiplication scales each weighted mixed-derivative bound by its norm. -/
theorem elementarySchwartzBound_smul (c : ℂ) {f : ElementaryLieGroup m n r F → ℂ}
    (hf : ∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b)))
    (i : ElementarySchwartzIndex m n r) :
    elementarySchwartzBound (c • f) i = (‖c‖₊ : ℝ≥0∞) * elementarySchwartzBound f i := by
  simp only [elementarySchwartzBound, ENNReal.mul_iSup]
  apply iSup_congr
  intro xt
  apply iSup_congr
  intro a
  apply iSup_congr
  intro b
  have hpartial : elementaryPartial (c • f) i.2.1 i.2.2.1 xt a b =
      c • elementaryPartial f i.2.1 i.2.2.1 xt a b := by
    have hsmul (n : ℕ) :
        iteratedFDeriv ℝ n (fun v ↦ (c • f) (elementaryCover v a b)) xt =
          c • iteratedFDeriv ℝ n (fun v ↦ f (elementaryCover v a b)) xt :=
      iteratedFDeriv_const_smul_apply ((hf a b).of_le (by simp)).contDiffAt
    dsimp only [elementaryPartial]
    rw [hsmul]
    rfl
  rw [hpartial, smul_eq_mul, mul_left_comm, nnNorm_mul, ENNReal.coe_mul]

/-- Paper: Definition D.1.3.1, p. 987. The Schwartz condition is closed under
complex scalar multiplication. -/
theorem elementarySchwartzSubmodule_smul_mem (c : ℂ) {f : ElementaryLieGroup m n r F → ℂ}
    (hf : (∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b))) ∧
      ∀ i, elementarySchwartzBound f i < (⊤ : ℝ≥0∞)) :
    c • f ∈ {h | (∀ a b, ContDiff ℝ ∞ (fun xt ↦ h (elementaryCover xt a b))) ∧
      ∀ i, elementarySchwartzBound h i < (⊤ : ℝ≥0∞)} := by
  refine ⟨fun a b ↦ (hf.1 a b).const_smul c, fun i ↦ ?_⟩
  rw [elementarySchwartzBound_smul c hf.1 i]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hf.2 i)

/-- Paper: Definition D.1.3.1, p. 987. A Schwartz function is smooth in the real
and torus variables on each discrete fibre and has finite bounds for all four multi-indices. -/
def elementarySchwartzSubmodule (m n r : ℕ) (F : Type*) :
    Submodule ℂ (ElementaryLieGroup m n r F → ℂ) where
  carrier := {f | (∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b))) ∧
    ∀ i, elementarySchwartzBound f i < (⊤ : ℝ≥0∞)}
  zero_mem' := elementarySchwartzSubmodule_zero_mem
  add_mem' := elementarySchwartzSubmodule_add_mem
  smul_mem' := elementarySchwartzSubmodule_smul_mem

end

/-- Paper: Definition D.1.3.1, p. 987. On the purely real factor the paper's
membership condition agrees with Mathlib's Schwartz class. -/
theorem elementarySchwartzSubmodule_real_iff
    (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    (fun g : ElementaryLieGroup m 0 0 PUnit ↦ f g.1) ∈
        elementarySchwartzSubmodule m 0 0 PUnit ↔
      ∃ s : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ, (s : _ → ℂ) = f := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let X := E × EuclideanSpace ℝ (Fin 0)
  let g : ElementaryLieGroup m 0 0 PUnit → ℂ := fun p ↦ f p.1
  let P : X →L[ℝ] E := ContinuousLinearMap.fst ℝ E _
  let J : E →L[ℝ] X := ContinuousLinearMap.inl ℝ E _
  let coord (j : Fin m) : E := EuclideanSpace.single j 1
  let liftedCoord (j : Fin m) : X := (coord j, 0)
  let directions (β : Fin m → ℕ) := (List.ofFn fun j ↦ List.replicate (β j) (liftedCoord j)).flatten
  let mixedPartial (β : Fin m → ℕ) (x : E) : ℂ :=
    iteratedFDeriv ℝ (directions β).length f x (fun j ↦ ((directions β).get j).1)
  let weight (α : Fin m → ℕ) (x : E) : ℝ := ∏ j, ‖x j‖ ^ α j
  -- The torus and lattice indices are empty, so only the real coordinates contribute.
  have hBound (hf : ContDiff ℝ ∞ f) (i : ElementarySchwartzIndex m 0 0) :
      elementarySchwartzBound g i =
        ⨆ x : E, ENNReal.ofReal (weight i.1 x * ‖mixedPartial i.2.1 x‖) := by
    have hPartial (xt : X) (a : Fin 0 → ℤ) (b : PUnit) :
        elementaryPartial g i.2.1 i.2.2.1 xt a b = mixedPartial i.2.1 xt.1 := by
      let l : List X := directions i.2.1 ++
        (List.ofFn fun j ↦ List.replicate (i.2.2.1 j) (0, EuclideanSpace.single j 1)).flatten
      have hl : l = directions i.2.1 := by simp [l]
      change (fun v : List X ↦ iteratedFDeriv ℝ v.length (f ∘ P) xt v.get) l = _
      rw [hl]
      change iteratedFDeriv ℝ (directions i.2.1).length (f ∘ P) xt (directions i.2.1).get = _
      rw [P.iteratedFDeriv_comp_right hf xt (by simp),
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      rfl
    simp only [elementarySchwartzBound, hPartial, Finset.univ_eq_empty (α := Fin 0),
      Finset.prod_empty, mul_one, ENNReal.coe_nnreal_eq, coe_nnNorm, norm_mul, norm_prod,
      norm_pow, Complex.norm_real, iSup_const]
    exact (show Function.Surjective (Prod.fst : X → E) from fun x ↦ ⟨(x, 0), rfl⟩).iSup_comp
      (fun x ↦ ENNReal.ofReal (weight i.1 x * ‖mixedPartial i.2.1 x‖))
  -- Group any tuple of coordinate directions by its multiplicities.
  have hCoord (hf : ContDiff ℝ ∞ f) {n : ℕ} (t : Fin n → Fin m) (x : E) :
      iteratedFDeriv ℝ n f x (fun j ↦ coord (t j)) = mixedPartial (fun j ↦ (List.ofFn t).count j) x := by
    let β (j : Fin m) := (List.ofFn t).count j
    let l := (List.finRange m).flatMap fun j ↦ List.replicate (β j) j
    have hPerm : (List.ofFn t).Perm l := by
      apply List.perm_iff_count.mpr
      intro j
      rw [List.count_flatMap, ← Fin.sum_univ_def]
      simp [List.count_replicate, β]
    have hDirs : l.map liftedCoord = directions β := by
      simp [l, directions, List.ofFn_eq_map, List.flatMap, Function.comp_def]
    have h := iteratedFDeriv_apply_list_perm hf (Prod.fst : X → E) (hPerm.map liftedCoord) x
    rw [hDirs, List.map_ofFn] at h
    let eval (s : Σ k, Fin k → X) := iteratedFDeriv ℝ s.1 f x (fun j ↦ (s.2 j).1)
    exact (congrArg eval (List.equivSigmaTuple.apply_symm_apply ⟨n, liftedCoord ∘ t⟩)).symm.trans h
  change ((∀ (a : Fin 0 → ℤ) (b : PUnit), ContDiff ℝ ∞ (f ∘ P)) ∧
    ∀ i, elementarySchwartzBound g i < (⊤ : ℝ≥0∞)) ↔ _
  constructor
  · rintro ⟨hs, hb⟩
    have hf : ContDiff ℝ ∞ f := (hs 0 PUnit.unit).comp J.contDiff
    refine ⟨⟨f, hf, ?_⟩, rfl⟩
    intro k n
    let α (i : Option (Fin m)) : Fin m → ℕ := i.elim 0 (fun j ↦ Pi.single j k)
    let β (t : Fin n → Fin m) (j : Fin m) := (List.ofFn t).count j
    let idx (i : Option (Fin m)) (t : Fin n → Fin m) :
        ElementarySchwartzIndex m 0 0 := (α i, β t, 0, 0)
    obtain ⟨C, hC⟩ := Finite.bddAbove_range (fun p : Option (Fin m) × (Fin n → Fin m) ↦
      (elementarySchwartzBound g (idx p.1 p.2)).toReal)
    refine ⟨((m : ℝ) + 1) ^ k * (Fintype.card (Fin n → Fin m) * C), fun x ↦ ?_⟩
    -- Include the constant weight so the maximum exists even when m = 0.
    let c (i : Option (Fin m)) : ℝ := i.elim 1 (fun j ↦ ‖x j‖)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
    have hsum : ‖x‖ ≤ ∑ j, ‖x j‖ := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x]
      refine (norm_sum_le _ _).trans_eq ?_
      simp only [norm_smul, OrthonormalBasis.norm_eq_one, EuclideanSpace.basisFun_repr, mul_one]
    have hsize : ‖x‖ ≤ ((m : ℝ) + 1) * c i := calc
      _ ≤ ∑ _j : Fin m, c i :=
        hsum.trans (Finset.sum_le_sum fun j _ ↦ hi (some j) (Finset.mem_univ _))
      _ ≤ _ := by
        have hnonneg : 0 ≤ c i := zero_le_one.trans (hi none (Finset.mem_univ _))
        simp [add_mul, hnonneg]
    have hw : weight (α i) x = c i ^ k := by
      cases i <;> simp [weight, α, c, Pi.single, Function.update, apply_ite]
    have hpow : ‖x‖ ^ k ≤ ((m : ℝ) + 1) ^ k * weight (α i) x := by
      rw [hw, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hsize k
    let T := iteratedFDeriv ℝ n f x
    have hpoint (t : Fin n → Fin m) : weight (α i) x * ‖T (fun j ↦ coord (t j))‖ ≤ C := by
      rw [show T (fun j ↦ coord (t j)) = mixedPartial (β t) x from hCoord hf t x]
      have hle : ENNReal.ofReal (weight (α i) x * ‖mixedPartial (β t) x‖) ≤
          elementarySchwartzBound g (idx i t) := by
        rw [hBound hf]
        exact le_iSup (fun y ↦ ENNReal.ofReal (weight (α i) y * ‖mixedPartial (β t) y‖)) x
      have h := ENNReal.toReal_mono (hb (idx i t)).ne hle
      rw [ENNReal.toReal_ofReal (by dsimp [weight]; positivity)] at h
      exact h.trans (hC (mem_range_self (i, t)))
    calc
      ‖x‖ ^ k * ‖T‖ ≤ (((m : ℝ) + 1) ^ k * weight (α i) x) *
          ∑ t : Fin n → Fin m, ‖T (fun j ↦ coord (t j))‖ :=
        mul_le_mul hpow (norm_multilinear_le_sum_euclidean_basis T) (norm_nonneg _) (by positivity)
      _ = ((m : ℝ) + 1) ^ k * ∑ t : Fin n → Fin m, weight (α i) x * ‖T (fun j ↦ coord (t j))‖ := by
        rw [mul_assoc, Finset.mul_sum]
      _ ≤ ((m : ℝ) + 1) ^ k * ∑ _t : Fin n → Fin m, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hpoint t) (by positivity)
      _ = _ := by simp
  · rintro ⟨s, rfl⟩
    refine ⟨fun _ _ ↦ s.smooth'.comp P.contDiff, fun i ↦ ?_⟩
    rw [hBound s.smooth']
    obtain ⟨C, -, hC⟩ := s.decay (∑ j, i.1 j) (directions i.2.1).length
    refine lt_of_le_of_lt (b := ENNReal.ofReal C)
      (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
    have hw : weight i.1 x ≤ ‖x‖ ^ (∑ j, i.1 j) := calc
      _ ≤ ∏ j, ‖x‖ ^ i.1 j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x j) _
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
    have he (j : Fin (directions i.2.1).length) : ‖((directions i.2.1).get j).1‖ = 1 := by
      have hmem := List.get_mem (directions i.2.1) j
      simp only [directions, List.mem_flatten, List.mem_ofFn] at hmem
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hmem
      rw [List.eq_of_mem_replicate hq]
      change ‖EuclideanSpace.single q (1 : ℝ)‖ = 1
      simpa only [EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one q
    have hD : ‖mixedPartial i.2.1 x‖ ≤ ‖iteratedFDeriv ℝ (directions i.2.1).length s x‖ := by
      simpa only [mixedPartial, he, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ (directions i.2.1).length s x).le_opNorm
          (fun j ↦ ((directions i.2.1).get j).1)
    exact (mul_le_mul hw hD (norm_nonneg _) (by positivity)).trans (hC x)

section

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]

/-- Paper: Definition D.1.3.1, p. 987. Every weighted bound vanishes on the zero function. -/
theorem elementarySchwartzSeminorm_map_zero (i : ElementarySchwartzIndex m n r) :
    (elementarySchwartzBound (0 : elementarySchwartzSubmodule m n r F).val i).toReal = 0 := by
  change (elementarySchwartzBound (0 : ElementaryLieGroup m n r F → ℂ) i).toReal = 0
  simp [elementarySchwartzBound, elementaryPartial]

/-- Paper: Definition D.1.3.1, p. 987. Each real-valued weighted bound is subadditive
on the Schwartz submodule. -/
theorem elementarySchwartzSeminorm_add_le (i : ElementarySchwartzIndex m n r)
    (f g : elementarySchwartzSubmodule m n r F) :
    (elementarySchwartzBound (f + g).val i).toReal ≤
      (elementarySchwartzBound f.val i).toReal + (elementarySchwartzBound g.val i).toReal := by
  change (elementarySchwartzBound (f.val + g.val) i).toReal ≤ _
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(f.property.2 i).ne, (g.property.2 i).ne⟩)
    (elementarySchwartzBound_add_le f.property.1 g.property.1 i)).trans_eq
    (ENNReal.toReal_add (f.property.2 i).ne (g.property.2 i).ne)

/-- Paper: Definition D.1.3.1, p. 987. Scaling a Schwartz function multiplies its
real-valued weighted bound by the norm of the scalar. -/
theorem elementarySchwartzSeminorm_smul (i : ElementarySchwartzIndex m n r)
    (c : ℂ) (f : elementarySchwartzSubmodule m n r F) :
    (elementarySchwartzBound (c • f).val i).toReal =
      ‖c‖ * (elementarySchwartzBound f.val i).toReal := by
  change (elementarySchwartzBound (c • f.val) i).toReal = _
  rw [elementarySchwartzBound_smul c f.property.1, ENNReal.toReal_mul]
  rfl

/-- Paper: Definition D.1.3.1, p. 987. Each real-valued weighted bound is invariant
under negation on the Schwartz submodule. -/
theorem elementarySchwartzSeminorm_neg (i : ElementarySchwartzIndex m n r)
    (f : elementarySchwartzSubmodule m n r F) :
    (elementarySchwartzBound (-f).val i).toReal =
      (elementarySchwartzBound f.val i).toReal := by
  change (elementarySchwartzBound (-f.val) i).toReal = _
  rw [← neg_one_smul ℂ f.val, elementarySchwartzBound_smul (-1 : ℂ) f.property.1]
  simp

/-- Paper: Definition D.1.3.1, p. 987. On the Schwartz submodule each finite
weighted bound gives a real-valued seminorm. -/
def elementarySchwartzSeminorm (i : ElementarySchwartzIndex m n r) :
    Seminorm ℂ (elementarySchwartzSubmodule m n r F) where
  toFun f := (elementarySchwartzBound f.val i).toReal
  map_zero' := elementarySchwartzSeminorm_map_zero i
  add_le' := elementarySchwartzSeminorm_add_le i
  smul' := elementarySchwartzSeminorm_smul i
  neg' := elementarySchwartzSeminorm_neg i

end

/-- Paper: Definition D.1.3.1, p. 987. The locally convex topology on
the Schwartz space is generated by the weighted derivative seminorms. -/
abbrev ElementarySchwartz (m n r : ℕ) (F : Type*) :=
  WithGeneratingSeminorms (elementarySchwartzSubmodule m n r F) elementarySchwartzSeminorm

instance : CoeFun (ElementarySchwartz m n r F) (fun _ ↦ ElementaryLieGroup m n r F → ℂ) where
  coe f := (show elementarySchwartzSubmodule m n r F from f).val

/-- A linear family of elementary Schwartz functions on a barrelled space is continuous
if its point evaluations are continuous linear functionals. -/
theorem continuous_toElementarySchwartz_of_eval
    {U F : Type*} [AddCommGroup U] [Module ℂ U] [UniformSpace U]
    [IsUniformAddGroup U] [ContinuousSMul ℂ U] [BarrelledSpace ℂ U]
    {m n r : ℕ} (A : U →ₗ[ℂ] ElementarySchwartz m n r F)
    (he : ∀ g, ∃ L : U →L[ℂ] ℂ, ∀ u, L u = A u g) : Continuous A := by
  choose ev hev using he
  refine (withGeneratingSeminorms_spec _ _).continuous_of_continuous_comp A fun i ↦ ?_
  let p := (elementarySchwartzSeminorm i).comp A
  apply p.continuous_of_lowerSemicontinuous
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro R
  by_cases hR : 0 ≤ R
  · let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
    let D (xt : X) (a : Fin r → ℤ) (b : F) (u : U) :=
      elementaryPartial (A u).val i.2.1 i.2.2.1 xt a b
    have hD (xt : X) (a : Fin r → ℤ) (b : F) : Continuous (D xt a b) := by
      let V (x : X) := ev (elementaryCover x a b)
      have hV (u : U) : ContDiff ℝ ∞ (fun x ↦ V x u) := by
        simpa only [V, hev] using ((A u).property.1 a b)
      have hdiff (k : ℕ) (v : Fin k → X) :
          Continuous (fun u ↦ iteratedFDeriv ℝ k (fun x ↦ A u (elementaryCover x a b)) xt v) := by
        obtain ⟨L, hL⟩ := exists_clm_iteratedFDeriv_apply V hV k xt v
        simpa only [funext hL, V, hev] using L.continuous
      exact hdiff _ _
    let w (xt : X) (a : Fin r → ℤ) : ℂ :=
      (∏ k, (xt.1 k : ℂ) ^ i.1 k) * (∏ k, (a k : ℂ) ^ i.2.2.2 k)
    have hset : p ⁻¹' Iic R = ⋂ xt, ⋂ a, ⋂ b, {u | ‖w xt a * D xt a b u‖ ≤ R} := by
      ext u
      change (elementarySchwartzBound (A u).val i).toReal ≤ R ↔ _
      rw [← ENNReal.ofReal_le_ofReal_iff hR, ENNReal.ofReal_toReal ((A u).property.2 i).ne]
      simp only [elementarySchwartzBound, iSup_le_iff, mem_iInter, mem_ofPred_eq, X, w, D,
        ENNReal.coe_nnreal_eq, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hR]
    rw [hset]
    exact isClosed_iInter fun xt ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_le (continuous_const.mul (hD xt a b)).norm continuous_const
  · have hset : p ⁻¹' Iic R = ∅ := by
      ext u
      exact ⟨fun h ↦ (hR ((apply_nonneg p u).trans h)).elim, False.elim⟩
    rw [hset]
    exact isClosed_empty

/-- Paper: Definition D.1.3.1, p. 987. At zero multi-indices the seminorm is the
uniform norm of the underlying function. -/
theorem elementarySchwartzSeminorm_zero (f : ElementarySchwartz m n r F) :
    elementarySchwartzSeminorm (0, 0, 0, 0) f = ⨆ g, ‖f g‖ := by
  change (elementarySchwartzBound f.val (0, 0, 0, 0)).toReal = _
  rw [elementarySchwartzBound_zero, ENNReal.toReal_iSup (fun _ ↦ ENNReal.coe_ne_top)]
  rfl

/-- Paper: Definition D.1.3.1, p. 987. The canonical seminorm family generates
the topology of the space. -/
theorem elementarySchwartz_withSeminorms :
    WithSeminorms (E := ElementarySchwartz m n r F) elementarySchwartzSeminorm := by
  exact withGeneratingSeminorms_spec _ _

/-- Paper: Remark D.1.3.2, p. 988. The Schwartz topology is Hausdorff. -/
theorem elementarySchwartz_t2 : T2Space (ElementarySchwartz m n r F) := by
  let hp := withGeneratingSeminorms_spec (elementarySchwartzSubmodule m n r F) elementarySchwartzSeminorm
  have : T1Space (ElementarySchwartz m n r F) := hp.T1_of_separating fun f hf ↦ by
    let i : ElementarySchwartzIndex m n r := (0, 0, 0, 0)
    refine ⟨i, fun hzero ↦ hf ?_⟩
    apply Subtype.ext
    funext g
    have h : ‖f g‖ ≤ elementarySchwartzSeminorm i f := by
      change (‖f.val g‖₊ : ENNReal).toReal ≤ (elementarySchwartzBound f.val i).toReal
      apply ENNReal.toReal_mono (f.property.2 i).ne
      rw [show i = (0, 0, 0, 0) from rfl, elementarySchwartzBound_zero]
      exact le_iSup (fun x ↦ (‖f.val x‖₊ : ENNReal)) g
    change f.val g = 0
    exact norm_eq_zero.mp (le_antisymm (h.trans_eq hzero) (norm_nonneg _))
  infer_instance

/-- A group automorphism lifts on each discrete fibre to an affine map with
the same real-linear part on every fibre. -/
private theorem elementaryCover_pullback_affine
    (φ : ElementaryLieGroup m n r F ≃ₜ+ ElementaryLieGroup m n r F) :
    let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
    ∃ L : X →L[ℝ] X, ∀ (a : Fin r → ℤ) (b : F),
      ∃ (y : X) (a' : Fin r → ℤ) (b' : F), ∀ xt : X,
        φ (elementaryCover xt a b) = elementaryCover (L xt + y) a' b' := by
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let G := ElementaryLieGroup m n r F
  let q : X →+ G :=
    { toFun := fun xt ↦ elementaryCover xt 0 0
      map_zero' := Prod.ext rfl (Prod.ext (funext fun _ ↦ AddCircle.coe_zero (1 : ℝ)) rfl)
      map_add' := fun x y ↦ Prod.ext rfl
        (Prod.ext (funext fun i ↦ AddCircle.coe_add 1 (x.2 i) (y.2 i)) (zero_add _).symm) }
  have hq : Continuous q :=
    continuous_fst.prodMk
      ((continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd)).prodMk
          (continuous_const.prodMk continuous_const))
  let a₀ := φ.toAddEquiv.toAddMonoidHom.comp q
  have ha₀ : Continuous a₀ := φ.continuous.comp hq
  let aR := (AddMonoidHom.fst _ _).comp a₀
  let aT := (AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp a₀)
  choose l hl hlift using fun i : Fin n ↦ exists_addCircle_addMonoidHom_lift
    ((Pi.evalAddMonoidHom _ i).comp aT) ((continuous_apply i).comp ha₀.snd.fst)
  let A : X →+ X := aR.prod ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap.toAddMonoidHom.comp
    (AddMonoidHom.pi l))
  have hA : Continuous A :=
    ha₀.fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi hl))
  have hDiscrete (x : X) : (a₀ x).2.2 = 0 := by
    have h := ha₀.snd.snd.isConst_of_preconnectedSpace x 0
    rw [map_zero a₀] at h
    exact h
  refine ⟨A.toRealLinearMap hA, fun a b ↦ ?_⟩
  let c := φ (elementaryCover (0 : X) a b)
  obtain ⟨u, hu⟩ := elementaryCover_surjective c.2.2.1 c.2.2.2 c.1 c.2.1
  refine ⟨(c.1, u), c.2.2.1, c.2.2.2, fun x ↦ ?_⟩
  have hShift : q x + elementaryCover 0 a b = elementaryCover x a b := by
    refine Prod.ext (add_zero _) (Prod.ext ?_ (zero_add _))
    funext i
    change (x.2 i : AddCircle (1 : ℝ)) + ((0 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_zero, add_zero]
    rfl
  rw [← hShift, map_add]
  change a₀ x + c = elementaryCover (A x + (c.1, u)) c.2.2.1 c.2.2.2
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    have hui := congrArg (fun y : G ↦ y.2.1 i) hu
    change (a₀ x).2.1 i + c.2.1 i = ((l i x + u i : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, hlift i x]
    exact congrArg ((a₀ x).2.1 i + ·) hui.symm
  · change (a₀ x).2.2 + c.2.2 = c.2.2
    rw [hDiscrete, zero_add]

/-- Paper: (D.1.3.7), p. 988. The monomial weight in the real and integer coordinates. -/
def elementarySchwartzMonomial (α : Fin m → ℕ) (δ : Fin r → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) (a : Fin r → ℤ) : ℂ :=
  (∏ k, (x k : ℂ) ^ α k) * (∏ k, (a k : ℂ) ^ δ k)

omit [DiscreteTopology F] in
/-- A weighted coordinate monomial composed with an elementary group automorphism
is a finite linear combination of coordinate monomials on the same group.
The projection onto the real and lattice factors kills the compact torus and finite
factors, and additivity gives linear coordinate forms on the remaining two factors. -/
private theorem elementarySchwartz_monomial_comp
    (φ : ElementaryLieGroup m n r F ≃ₜ+ ElementaryLieGroup m n r F)
    (α : Fin m → ℕ) (δ : Fin r → ℕ) :
    ∃ (s : Finset ((Fin m → ℕ) × (Fin r → ℕ)))
      (c : ((Fin m → ℕ) × (Fin r → ℕ)) → ℂ), ∀ g,
        elementarySchwartzMonomial α δ (φ g).1 (φ g).2.2.1 =
          ∑ p ∈ s, c p * elementarySchwartzMonomial p.1 p.2 g.1 g.2.2.1 := by
  classical
  let V := EuclideanSpace ℝ (Fin m)
  let Z := Fin r → ℤ
  let K := (Fin n → AddCircle (1 : ℝ)) × F
  let G := ElementaryLieGroup m n r F
  let J := Fin m ⊕ Fin r
  let eR : V →+ G :=
    ⟨⟨fun x ↦ (x, 0, 0, 0), rfl⟩, fun _ _ ↦
      Prod.ext rfl (Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (zero_add _).symm))⟩
  let eZ : Z →+ G :=
    ⟨⟨fun a ↦ (0, 0, a, 0), rfl⟩, fun _ _ ↦
      Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm (Prod.ext rfl (zero_add _).symm))⟩
  let eK : K →+ G :=
    ⟨⟨fun z ↦ (0, z.1, 0, z.2), rfl⟩, fun _ _ ↦
      Prod.ext (zero_add _).symm (Prod.ext rfl (Prod.ext (zero_add _).symm rfl))⟩
  let e (j : J) : G := Sum.elim
    (fun i ↦ eR (EuclideanSpace.single i 1)) (fun i ↦ eZ (Pi.single i 1)) j
  let coord (j : J) : G →+ ℝ := Sum.elim
    (fun i : Fin m ↦
      ⟨⟨fun g : G ↦ g.1 i, rfl⟩, fun _ _ ↦ rfl⟩)
    (fun i : Fin r ↦
      (Int.castAddHom ℝ).comp ⟨⟨fun g : G ↦ g.2.2.1 i, rfl⟩, fun _ _ ↦ rfl⟩) j
  have hcoord (j : J) : Continuous (coord j) := by
    cases j with
    | inl i => exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    | inr i =>
      exact (continuous_of_discreteTopology (f := fun z : ℤ ↦ (z : ℝ))).comp
        ((continuous_apply i).comp continuous_snd.snd.fst)
  have hlinear (h : G →+ ℝ) (hh : Continuous h) (g : G) :
      h g = ∑ j, coord j g * h (e j) := by
    let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let hK := h.comp eK
    have hKcont : Continuous hK :=
      hh.comp (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd)))
    have hvanish (z : K) : hK z = 0 := by
      obtain ⟨M, hM⟩ := (isCompact_range hKcont.norm).bddAbove
      by_contra hz
      obtain ⟨N, hN⟩ := exists_nat_gt (M / ‖hK z‖)
      have hle := hM (Set.mem_range_self (N • z))
      change ‖hK (N • z)‖ ≤ M at hle
      rw [map_nsmul, nsmul_eq_mul, norm_mul, Real.norm_natCast] at hle
      exact (not_lt_of_ge hle) ((div_lt_iff₀ (norm_pos_iff.mpr hz)).mp hN)
    let hR := (h.comp eR).toRealLinearMap (hh.comp (continuous_id.prodMk continuous_const))
    let basisR := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let basisZ := Pi.basisFun ℤ (Fin r)
    have hr (x : V) : h (eR x) = ∑ i, x i * h (eR (EuclideanSpace.single i 1)) := by
      have he := congrArg hR (basisR.sum_repr x)
      simpa [hR, basisR, smul_eq_mul] using he.symm
    have hz (a : Z) : h (eZ a) = ∑ i, (a i : ℝ) * h (eZ (Pi.single i 1)) := by
      have he := congrArg (h.comp eZ) (basisZ.sum_repr a)
      rw [map_sum] at he
      simp_rw [map_zsmul, zsmul_eq_mul] at he
      simpa [basisZ] using he.symm
    rcases g with ⟨x, z, a, b⟩
    have hdecomp : (x, z, a, b) = eR x + eZ a + eK (z, b) := by
      change (x, z, a, b) = ((x + 0) + 0, (0 + 0) + z, (0 + a) + 0, (0 + 0) + b)
      simp
    have hKzero : h (eK (z, b)) = 0 := hvanish (z, b)
    rw [Fintype.sum_sum_type]
    change h (x, z, a, b) =
      (∑ i, x i * h (eR (EuclideanSpace.single i 1))) +
        ∑ i, (a i : ℝ) * h (eZ (Pi.single i 1))
    rw [hdecomp, map_add, map_add, hKzero, add_zero, hr, hz]
  let v (g : G) (j : J) : ℂ := Complex.ofRealHom (coord j g)
  have hvR (g : G) (i : Fin m) : v g (.inl i) = (g.1 i : ℂ) := rfl
  have hvZ (g : G) (i : Fin r) : v g (.inr i) = (g.2.2.1 i : ℂ) :=
    Complex.ofReal_intCast _
  let P (j : J) : MvPolynomial J ℂ :=
    ∑ k : J, MvPolynomial.C (v (φ (e k)) j) * MvPolynomial.X k
  have hP (g : G) (j : J) : MvPolynomial.eval (v g) (P j) = v (φ g) j := by
    have he : coord j (φ g) = ∑ k, coord k g * coord j (φ (e k)) :=
      hlinear ((coord j).comp φ.toAddEquiv.toAddMonoidHom)
        ((hcoord j).comp φ.continuous) g
    calc
      MvPolynomial.eval (v g) (P j) = ∑ k, v g k * v (φ (e k)) j := by
        simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = v (φ g) j := by
        simpa only [v, map_sum, map_mul] using congrArg Complex.ofRealHom he.symm
  let Q := (∏ i, P (.inl i) ^ α i) * (∏ i, P (.inr i) ^ δ i)
  have hQ (g : G) :
      MvPolynomial.eval (v g) Q = elementarySchwartzMonomial α δ (φ g).1 (φ g).2.2.1 := by
    simp only [Q, map_mul, map_prod, map_pow, hP, hvR, hvZ, elementarySchwartzMonomial]
  let orders : (J →₀ ℕ) ≃ ((Fin m → ℕ) × (Fin r → ℕ)) :=
    Finsupp.equivFunOnFinite.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  refine ⟨Q.support.map orders.toEmbedding, fun p ↦ Q.coeff (orders.symm p), fun g ↦ ?_⟩
  rw [← hQ, MvPolynomial.eval_eq', Finset.sum_map]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fintype.prod_sum_type]
  have hOrdersR (i : Fin m) : (orders d).1 i = d (.inl i) := rfl
  have hOrdersZ (i : Fin r) : (orders d).2 i = d (.inr i) := rfl
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, hvR, hvZ,
    elementarySchwartzMonomial, hOrdersR, hOrdersZ]

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] in
/-- The chain rule on a lifted fibre expresses each mixed partial after an affine
change of variables as a finite linear combination of mixed partials before the
change. Its coefficients depend only on the linear part and the derivative orders. -/
private theorem elementaryPartial_comp_affine
    (L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))
    (β : Fin m → ℕ) (γ : Fin n → ℕ) :
    ∃ (s : Finset ((Fin m → ℕ) × (Fin n → ℕ)))
      (c : ((Fin m → ℕ) × (Fin n → ℕ)) → ℝ),
      ∀ (f h : ElementaryLieGroup m n r F → ℂ) y a b a' b',
        ContDiff ℝ ∞ (fun x ↦ f (elementaryCover x a' b')) →
        (∀ x, h (elementaryCover x a b) = f (elementaryCover (L x + y) a' b')) →
        ∀ x, elementaryPartial h β γ x a b =
          ∑ p ∈ s, c p • elementaryPartial f p.1 p.2 (L x + y) a' b' := by
  classical
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := Fin m ⊕ Fin n
  let B : Module.Basis J ℝ X :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let dirs (b : Fin m → ℕ) (g : Fin n → ℕ) : List J :=
    (List.ofFn fun i ↦ List.replicate (b i) (Sum.inl i)).flatten ++
      (List.ofFn fun i ↦ List.replicate (g i) (Sum.inr i)).flatten
  have hdirs (b : Fin m → ℕ) (g : Fin n → ℕ) :
      (dirs b g).map B =
        (List.ofFn fun i ↦ List.replicate (b i) (EuclideanSpace.single i 1, 0)).flatten ++
        (List.ofFn fun i ↦ List.replicate (g i) (0, EuclideanSpace.single i 1)).flatten := by
    have hInl (i : Fin m) : B (.inl i) = (EuclideanSpace.single i 1, 0) := by
      dsimp only [B]
      rw [Module.Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, LinearMap.inl_apply]
    have hInr (i : Fin n) : B (.inr i) = (0, EuclideanSpace.single i 1) := by
      dsimp only [B]
      rw [Module.Basis.prod_apply]
      simp only [Sum.elim_inr, Function.comp_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, LinearMap.inr_apply]
    simp only [dirs, List.map_append, List.map_flatten, List.map_ofFn, Function.comp_def,
      List.map_replicate, hInl, hInr]
  have hpartial (f : ElementaryLieGroup m n r F → ℂ) (a : Fin r → ℤ) (b : F)
      (d : Fin m → ℕ) (e : Fin n → ℕ) (x : X) :
      elementaryPartial f d e x a b =
        iteratedFDeriv ℝ (dirs d e).length (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ B ((dirs d e).get i)) := by
    dsimp only [elementaryPartial]
    rw [← hdirs d e]
    have hlength (k : ℕ) (hk : k = (dirs d e).length) :
        iteratedFDeriv ℝ k (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ B ((dirs d e).get (Fin.cast hk i))) =
          iteratedFDeriv ℝ (dirs d e).length (fun z ↦ f (elementaryCover z a b)) x
            (fun i ↦ B ((dirs d e).get i)) := by
      subst k
      rfl
    have hlen : ((dirs d e).map B).length = (dirs d e).length := List.length_map B
    have hget : ((dirs d e).map B).get =
        fun i ↦ B ((dirs d e).get (Fin.cast hlen i)) := by
      funext i
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [hget]
    exact hlength _ hlen
  let l := dirs β γ
  let T := Fin l.length → J
  let indices (t : T) : (Fin m → ℕ) × (Fin n → ℕ) :=
    (fun i ↦ (List.ofFn t).count (.inl i), fun j ↦ (List.ofFn t).count (.inr j))
  let coeff (t : T) := ∏ i, B.repr (L (B (l.get i))) (t i)
  let s := Finset.univ.image indices
  refine ⟨s, fun p ↦ ∑ t ∈ Finset.univ.filter (fun t ↦ indices t = p), coeff t, ?_⟩
  intro f h y a b a' b' hf hEq x
  let f₀ : X → ℂ := fun z ↦ f (elementaryCover z a' b')
  let D := iteratedFDeriv ℝ l.length f₀ (L x + y)
  have hPerm (t : T) : (List.ofFn t).Perm (dirs (indices t).1 (indices t).2) := by
    apply List.perm_iff_count.mpr
    intro j
    cases j with
    | inl i =>
      simp [dirs, indices, List.count_flatten, List.map_ofFn, List.count_replicate, List.sum_ofFn]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact ite_eq_right (fun h ↦ hj (Sum.inl.inj h))
      · simp
    | inr i =>
      simp [dirs, indices, List.count_flatten, List.map_ofFn, List.count_replicate, List.sum_ofFn]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact ite_eq_right (fun h ↦ hj (Sum.inr.inj h))
      · simp
  have hterm (t : T) : D (fun i ↦ B (t i)) =
      elementaryPartial f (indices t).1 (indices t).2 (L x + y) a' b' := by
    rw [hpartial]
    have hlength (k : ℕ) (hk : k = l.length) :
        iteratedFDeriv ℝ k f₀ (L x + y) (fun i ↦ B (t (Fin.cast hk i))) =
          D (fun i ↦ B (t i)) := by
      subst k
      rfl
    rw [← hlength _ List.length_ofFn]
    simpa only [f₀, List.get_ofFn] using
      iteratedFDeriv_apply_list_perm hf B (hPerm t) (L x + y)
  have hchain :
      elementaryPartial h β γ x a b = D (fun i ↦ L (B (l.get i))) := by
    rw [hpartial, show (fun z ↦ h (elementaryCover z a b)) =
      (fun z ↦ f₀ (z + y)) ∘ L from funext hEq,
      L.iteratedFDeriv_comp_right
        (show ContDiff ℝ ∞ (fun z : X ↦ f₀ (z + y)) from hf.comp
          (contDiff_id.add contDiff_const)) x (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
  rw [hchain]
  let v (i : Fin l.length) := L (B (l.get i))
  change D.toMultilinearMap v = _
  conv_lhs => rw [show v = (fun i ↦ ∑ j, B.repr (v i) j • B j) from
    funext fun i ↦ (B.sum_repr (v i)).symm]
  rw [D.toMultilinearMap.map_sum]
  simp_rw [D.toMultilinearMap.map_smul_univ, ContinuousMultilinearMap.coe_coe,
    hterm, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (t := s)
    (fun t _ ↦ Finset.mem_image_of_mem indices (Finset.mem_univ t))]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  rw [(Finset.mem_filter.mp ht).2]
  rfl

/-- Each weighted bound of the pullback is controlled by a continuous seminorm
of the original Schwartz function. -/
private theorem elementarySchwartzBound_pullback_le
    (φ : ElementaryLieGroup m n r F ≃ₜ+ ElementaryLieGroup m n r F)
    (i : ElementarySchwartzIndex m n r) :
    ∃ q : Seminorm ℂ (ElementarySchwartz m n r F), Continuous q ∧
      ∀ f : ElementarySchwartz m n r F,
        elementarySchwartzBound (fun g ↦ f (φ g)) i ≤ ENNReal.ofReal (q f) := by
  obtain ⟨L, hL⟩ := elementaryCover_pullback_affine φ
  obtain ⟨s, c, hw⟩ := elementarySchwartz_monomial_comp φ.symm i.1 i.2.2.2
  obtain ⟨t, d, hd⟩ := elementaryPartial_comp_affine (r := r) (F := F) L i.2.1 i.2.2.1
  let p (u : (Fin m → ℕ) × (Fin r → ℕ)) (v : (Fin m → ℕ) × (Fin n → ℕ)) :
      Seminorm ℂ (ElementarySchwartz m n r F) :=
    (‖c u * (d v : ℂ)‖₊ : ℝ≥0) • elementarySchwartzSeminorm (u.1, v.1, v.2, u.2)
  let q : Seminorm ℂ (ElementarySchwartz m n r F) := ∑ u ∈ s, ∑ v ∈ t, p u v
  have hq : ∀ f : ElementarySchwartz m n r F, q f = ∑ u ∈ s, ∑ v ∈ t, p u v f := by
    intro f
    change FunLike.coeAddMonoidHom _ _ _ (∑ u ∈ s, ∑ v ∈ t, p u v) f = _
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change FunLike.coeAddMonoidHom _ _ _ (∑ v ∈ t, p u v) f = _
    simp [map_sum, Finset.sum_apply]
  refine ⟨q, ?_, fun f ↦ ?_⟩
  · exact Seminorm.continuous_finsetSum fun u _ ↦ Seminorm.continuous_finsetSum fun v _ ↦ by
      change Continuous fun f : ElementarySchwartz m n r F ↦
        ‖c u * (d v : ℂ)‖ * elementarySchwartzSeminorm (u.1, v.1, v.2, u.2) f
      exact continuous_const.mul (elementarySchwartz_withSeminorms.continuous_seminorm _)
  · refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
    obtain ⟨y, a', b', hφ⟩ := hL a b
    have hw' := hw (φ (elementaryCover x a b))
    rw [φ.symm_apply_apply, hφ x] at hw'
    change elementarySchwartzMonomial i.1 i.2.2.2 x.1 a =
      ∑ u ∈ s, c u * elementarySchwartzMonomial u.1 u.2 (L x + y).1 a' at hw'
    have hd' := hd f (fun g ↦ f (φ g)) y a b a' b' (f.property.1 a' b')
      (fun z ↦ congrArg (fun g ↦ f g) (hφ z)) x
    change (‖elementarySchwartzMonomial i.1 i.2.2.2 x.1 a *
      elementaryPartial (fun g ↦ f (φ g)) i.2.1 i.2.2.1 x a b‖₊ : ℝ≥0∞) ≤ _
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [coe_nnNorm, hw', hd', Finset.sum_mul, hq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [Complex.real_smul]
    rw [show c u * elementarySchwartzMonomial u.1 u.2 (L x + y).1 a' *
        ((d v : ℂ) * elementaryPartial f.val v.1 v.2 (L x + y) a' b') =
        (c u * (d v : ℂ)) * (elementarySchwartzMonomial u.1 u.2 (L x + y).1 a' *
          elementaryPartial f.val v.1 v.2 (L x + y) a' b') by ring]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let j : ElementarySchwartzIndex m n r := (u.1, v.1, v.2, u.2)
    change (‖elementarySchwartzMonomial u.1 u.2 (L x + y).1 a' *
      elementaryPartial f.val v.1 v.2 (L x + y) a' b'‖₊ : ℝ≥0∞).toReal ≤
      (elementarySchwartzBound f.val j).toReal
    exact ENNReal.toReal_mono (f.property.2 j).ne
      (le_iSup_of_le (L x + y) (le_iSup_of_le a' (le_iSup_of_le b' le_rfl)))

/-- Paper: Lemma D.1.3.3, p. 988. Pullback by a topological group automorphism
gives a linear topological automorphism of the elementary Schwartz space. -/
theorem elementarySchwartz_pullback (φ : ElementaryLieGroup m n r F ≃ₜ+ ElementaryLieGroup m n r F) :
    ∃ e : ElementarySchwartz m n r F ≃L[ℂ] ElementarySchwartz m n r F,
      ∀ f g, e f g = f (φ g) := by
  have hmem (ψ : ElementaryLieGroup m n r F ≃ₜ+ ElementaryLieGroup m n r F)
      (f : ElementarySchwartz m n r F) :
      (fun g ↦ f (ψ g)) ∈ elementarySchwartzSubmodule m n r F := by
    obtain ⟨L, hL⟩ := elementaryCover_pullback_affine ψ
    refine ⟨fun a b ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨y, a', b', hψ⟩ := hL a b
      simp_rw [hψ]
      exact (f.property.1 a' b').comp (L.contDiff.add contDiff_const)
    · obtain ⟨q, _, hq⟩ := elementarySchwartzBound_pullback_le ψ i
      exact (hq f).trans_lt ENNReal.ofReal_lt_top
  let pull (ψ : ElementaryLieGroup m n r F ≃ₜ+ ElementaryLieGroup m n r F) :
      ElementarySchwartz m n r F →ₗ[ℂ] ElementarySchwartz m n r F :=
    { toFun := fun f ↦ ⟨fun g ↦ f (ψ g), hmem ψ f⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hcont (ψ : ElementaryLieGroup m n r F ≃ₜ+ ElementaryLieGroup m n r F) :
      Continuous (pull ψ) := by
    apply elementarySchwartz_withSeminorms.continuous_of_continuous_comp
    intro i
    obtain ⟨q, hq, hq'⟩ := elementarySchwartzBound_pullback_le ψ i
    refine Seminorm.continuous_of_le hq (fun f ↦ ?_)
    change (elementarySchwartzBound (fun g ↦ f (ψ g)) i).toReal ≤ q f
    simpa only [ENNReal.toReal_ofReal (apply_nonneg q f)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hq' f)
  exact ⟨ContinuousLinearEquiv.equivOfInverse ⟨pull φ, hcont φ⟩ ⟨pull φ.symm, hcont φ.symm⟩
    (fun f ↦ Subtype.ext (funext fun g ↦ congrArg (fun x ↦ f x) (φ.apply_symm_apply g)))
    (fun f ↦ Subtype.ext (funext fun g ↦ congrArg (fun x ↦ f x) (φ.symm_apply_apply g))),
    fun _ _ ↦ rfl⟩

/-- `1 + ‖x‖ ^ j` is controlled by the constant term and the pure powers of the coordinates. -/
lemma one_add_euclidean_pow_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    1 + ‖x‖ ^ j ≤
      (1 + (Real.sqrt (d : ℝ)) ^ j) * (1 + ∑ i : Fin d, |x i| ^ j) := by
  cases j with
  | zero =>
    simp only [pow_zero]
    have hsum : (0 : ℝ) ≤ ∑ i : Fin d, (1 : ℝ) :=
      Finset.sum_nonneg fun _ _ => zero_le_one
    linarith
  | succ j =>
    cases d with
    | zero =>
      have : IsEmpty (Fin 0) := ⟨Fin.elim0⟩
      have hx0 : ‖x‖ = 0 := by
        rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]
        simp [Finset.univ_eq_empty]
      simp [hx0, Real.sqrt_zero, zero_pow (Nat.succ_ne_zero _), Finset.univ_eq_empty]
    | succ d =>
      have : Nonempty (Fin (Nat.succ d)) := ⟨0⟩
      obtain ⟨i0, hi0, hmax⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin (Nat.succ d)))
          (fun i => |x i|) Finset.univ_nonempty
      have hsq : ‖x‖ ^ 2 ≤ (Nat.succ d : ℝ) * |x i0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc
          ∑ i, (x i) ^ 2 = ∑ i, |x i| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← sq_abs]
          _ ≤ ∑ i, |x i0| ^ 2 :=
            Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) 2
          _ = (Nat.succ d : ℝ) * |x i0| ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnorm : ‖x‖ ≤ Real.sqrt (Nat.succ d : ℝ) * |x i0| := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hsq
      set t : ℝ := (Real.sqrt (Nat.succ d : ℝ)) ^ Nat.succ j
      have ht : 0 ≤ t := pow_nonneg (Real.sqrt_nonneg _) _
      have hpow : ‖x‖ ^ Nat.succ j ≤ t * |x i0| ^ Nat.succ j := by
        calc
          ‖x‖ ^ Nat.succ j ≤ (Real.sqrt (Nat.succ d : ℝ) * |x i0|) ^ Nat.succ j :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm _
          _ = t * |x i0| ^ Nat.succ j := by rw [mul_pow]
      have hi0le : |x i0| ^ Nat.succ j ≤ ∑ i, |x i| ^ Nat.succ j :=
        Finset.single_le_sum (fun i _ => pow_nonneg (abs_nonneg (x i)) (Nat.succ j)) hi0
      have hnormsum : ‖x‖ ^ Nat.succ j ≤ t * ∑ i, |x i| ^ Nat.succ j :=
        hpow.trans (mul_le_mul_of_nonneg_left hi0le ht)
      have hS : 0 ≤ ∑ i : Fin (Nat.succ d), |x i| ^ Nat.succ j :=
        Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
      calc
        1 + ‖x‖ ^ Nat.succ j ≤ 1 + t * ∑ i, |x i| ^ Nat.succ j :=
          add_le_add_right hnormsum 1
        _ ≤ (1 + t) * (1 + ∑ i, |x i| ^ Nat.succ j) := by nlinarith

/-- A monomial in the coordinates is at most the corresponding power of the Euclidean norm. -/
lemma prod_abs_pow_le_norm_pow {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) :
    ∏ k, |x k| ^ α k ≤ ‖x‖ ^ ∑ k, α k := by
  calc
    ∏ k, |x k| ^ α k ≤ ∏ k, ‖x‖ ^ α k := by
      refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (abs_nonneg _) _) fun k _ => ?_
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k) (α k)
    _ = ‖x‖ ^ ∑ k, α k := Finset.prod_pow_eq_pow_sum _ _ _

/-- Mixed partials are additive on fibrewise smooth functions. -/
lemma elementaryPartial_add {f g : ElementaryLieGroup m n r F → ℂ}
    (hf : ∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b)))
    (hg : ∀ a b, ContDiff ℝ ∞ (fun xt ↦ g (elementaryCover xt a b)))
    (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    elementaryPartial (f + g) β γ xt a b =
      elementaryPartial f β γ xt a b + elementaryPartial g β γ xt a b := by
  have hadd (n : ℕ) :
      iteratedFDeriv ℝ n (fun v ↦ (f + g) (elementaryCover v a b)) xt =
        iteratedFDeriv ℝ n (fun v ↦ f (elementaryCover v a b)) xt +
        iteratedFDeriv ℝ n (fun v ↦ g (elementaryCover v a b)) xt :=
    iteratedFDeriv_add_apply ((hf a b).of_le (by simp)).contDiffAt
      ((hg a b).of_le (by simp)).contDiffAt
  dsimp only [elementaryPartial]
  rw [hadd]
  rfl

/-- Mixed partials are homogeneous on fibrewise smooth functions. -/
lemma elementaryPartial_smul (c : ℂ) {f : ElementaryLieGroup m n r F → ℂ}
    (hf : ∀ a b, ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b)))
    (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    elementaryPartial (c • f) β γ xt a b = c • elementaryPartial f β γ xt a b := by
  have hsmul (n : ℕ) :
      iteratedFDeriv ℝ n (fun v ↦ (c • f) (elementaryCover v a b)) xt =
        c • iteratedFDeriv ℝ n (fun v ↦ f (elementaryCover v a b)) xt :=
    iteratedFDeriv_const_smul_apply ((hf a b).of_le (by simp)).contDiffAt
  dsimp only [elementaryPartial]
  rw [hsmul]
  rfl

/-- A coordinate monomial times a partial is bounded by the corresponding Euclidean weight. -/
lemma monomial_norm_le_p1 (f : ElementaryLieGroup m n r F → ℂ)
    (α : Fin m → ℕ) (β : Fin m → ℕ) (γ : Fin n → ℕ) (δ : Fin r → ℕ)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    ‖((∏ k, (xt.1 k : ℂ) ^ α k) * (∏ k, (a k : ℂ) ^ δ k)) *
        elementaryPartial f β γ xt a b‖ ≤
      (1 + ‖xt.1‖ ^ ∑ k, α k) *
        (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ ∑ k, δ k) *
        ‖elementaryPartial f β γ xt a b‖ := by
  let aVec : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun k ↦ (a k : ℝ))
  have hX : ‖∏ k, (xt.1 k : ℂ) ^ α k‖ = ∏ k, |xt.1 k| ^ α k := by
    simp [norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hA : ‖∏ k, (a k : ℂ) ^ δ k‖ = ∏ k, |aVec k| ^ δ k := by
    simp [aVec, norm_prod, norm_pow, Complex.norm_intCast]
  rw [norm_mul, norm_mul, hX, hA]
  have hx : ∏ k, |xt.1 k| ^ α k ≤ 1 + ‖xt.1‖ ^ ∑ k, α k :=
    (prod_abs_pow_le_norm_pow xt.1 α).trans (le_add_of_nonneg_left zero_le_one)
  have ha : ∏ k, |aVec k| ^ δ k ≤ 1 + ‖aVec‖ ^ ∑ k, δ k :=
    (prod_abs_pow_le_norm_pow aVec δ).trans (le_add_of_nonneg_left zero_le_one)
  have hprod :
      (∏ k, |xt.1 k| ^ α k) * (∏ k, |aVec k| ^ δ k) ≤
        (1 + ‖xt.1‖ ^ ∑ k, α k) * (1 + ‖aVec‖ ^ ∑ k, δ k) :=
    mul_le_mul hx ha (Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
      (add_nonneg zero_le_one (pow_nonneg (norm_nonneg _) _))
  simpa [aVec, mul_assoc] using
    mul_le_mul_of_nonneg_right hprod (norm_nonneg (elementaryPartial f β γ xt a b))

/-- A monomial times a partial is bounded by the corresponding Schwartz seminorm. -/
lemma monomial_partial_le_seminorm (α : Fin m → ℕ) (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (δ : Fin r → ℕ) (f : ElementarySchwartz m n r F)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    ‖((∏ k, (xt.1 k : ℂ) ^ α k) * (∏ k, (a k : ℂ) ^ δ k)) *
        elementaryPartial f β γ xt a b‖ ≤
      elementarySchwartzSeminorm (α, β, γ, δ) f := by
  let z : ℂ := ((∏ k, (xt.1 k : ℂ) ^ α k) * (∏ k, (a k : ℂ) ^ δ k)) *
      elementaryPartial f β γ xt a b
  have hcoe : (‖z‖₊ : ℝ≥0∞) ≤ elementarySchwartzBound f.val (α, β, γ, δ) :=
    le_iSup_of_le xt (le_iSup_of_le a (le_iSup_of_le b le_rfl))
  change ‖z‖ ≤ (elementarySchwartzBound f.val (α, β, γ, δ)).toReal
  rw [← toReal_coe_nnNorm z]
  exact ENNReal.toReal_mono (f.property.2 (α, β, γ, δ)).ne hcoe

lemma prod_abs_pow_single {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (j : ℕ) :
    ∏ k, |x k| ^ (Pi.single i j k) = |x i| ^ j := by
  rw [Finset.prod_eq_single i]
  · simp [Pi.single_eq_same]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk, pow_zero]
  · intro hk
    exact (hk (Finset.mem_univ i)).elim

lemma zero_monomial_partial_le (β : Fin m → ℕ) (γ : Fin n → ℕ) (f : ElementarySchwartz m n r F)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    ‖elementaryPartial f β γ xt a b‖ ≤ elementarySchwartzSeminorm (0, β, γ, 0) f := by
  have h := monomial_partial_le_seminorm (0 : Fin m → ℕ) β γ (0 : Fin r → ℕ) f xt a b
  simpa only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul] using h

lemma single_real_partial_le (i : Fin m) (j : ℕ) (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (f : ElementarySchwartz m n r F)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    |xt.1 i| ^ j * ‖elementaryPartial f β γ xt a b‖ ≤
      elementarySchwartzSeminorm (Pi.single i j, β, γ, 0) f := by
  have h := monomial_partial_le_seminorm (Pi.single i j) β γ (0 : Fin r → ℕ) f xt a b
  have hnorm : ‖((∏ k, (xt.1 k : ℂ) ^ (Pi.single i j k)) * (∏ k, (a k : ℂ) ^ (0 : ℕ))) *
        elementaryPartial f β γ xt a b‖ =
      |xt.1 i| ^ j * ‖elementaryPartial f β γ xt a b‖ := by
    rw [norm_mul, norm_mul]
    simp only [norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
      Pi.zero_apply, pow_zero, Finset.prod_const_one, norm_one, mul_one]
    rw [prod_abs_pow_single (fun k => xt.1 k) i j]
  rw [← hnorm]
  exact h

lemma single_int_partial_le (k0 : Fin r) (j' : ℕ) (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (f : ElementarySchwartz m n r F)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    |(a k0 : ℝ)| ^ j' * ‖elementaryPartial f β γ xt a b‖ ≤
      elementarySchwartzSeminorm ((0 : Fin m → ℕ), β, γ, Pi.single k0 j') f := by
  have h := monomial_partial_le_seminorm (0 : Fin m → ℕ) β γ (Pi.single k0 j') f xt a b
  have hnorm : ‖((∏ k, (xt.1 k : ℂ) ^ (0 : ℕ)) * (∏ k, (a k : ℂ) ^ (Pi.single k0 j' k))) *
        elementaryPartial f β γ xt a b‖ =
      |(a k0 : ℝ)| ^ j' * ‖elementaryPartial f β γ xt a b‖ := by
    rw [norm_mul, norm_mul]
    simp only [norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
      Pi.zero_apply, pow_zero, Finset.prod_const_one, norm_one, one_mul]
    rw [prod_abs_pow_single (fun k => (a k : ℝ)) k0 j']
  rw [← hnorm]
  exact h

lemma single_both_partial_le (i : Fin m) (k0 : Fin r) (j j' : ℕ) (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (f : ElementarySchwartz m n r F)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    |xt.1 i| ^ j * |(a k0 : ℝ)| ^ j' * ‖elementaryPartial f β γ xt a b‖ ≤
      elementarySchwartzSeminorm (Pi.single i j, β, γ, Pi.single k0 j') f := by
  have h := monomial_partial_le_seminorm (Pi.single i j) β γ (Pi.single k0 j') f xt a b
  have hnorm : ‖((∏ k, (xt.1 k : ℂ) ^ (Pi.single i j k)) *
        (∏ k, (a k : ℂ) ^ (Pi.single k0 j' k))) * elementaryPartial f β γ xt a b‖ =
      |xt.1 i| ^ j * |(a k0 : ℝ)| ^ j' * ‖elementaryPartial f β γ xt a b‖ := by
    rw [norm_mul, norm_mul]
    simp only [norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast]
    rw [prod_abs_pow_single (fun k => xt.1 k) i j,
      prod_abs_pow_single (fun k => (a k : ℝ)) k0 j']
  rw [← hnorm]
  exact h

/-- Paper: Lemma D.1.3.4, p. 990. Polynomial weights in the two Euclidean lengths,
with a fixed mixed partial for each seminorm, generate the Schwartz topology. -/
theorem elementarySchwartz_withSeminorms_P1 :
    ∃ p : SeminormFamily ℂ (ElementarySchwartz m n r F)
        (ℕ × ℕ × (Fin m → ℕ) × (Fin n → ℕ)),
      WithSeminorms p ∧ ∀ i f, ENNReal.ofReal (p i f) =
        ⨆ (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F),
          ENNReal.ofReal ((1 + ‖xt.1‖ ^ i.1) *
            (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) *
            ‖elementaryPartial f i.2.2.1 i.2.2.2 xt a b‖) := by
  let bound (i : ℕ × ℕ × (Fin m → ℕ) × (Fin n → ℕ)) (f : ElementarySchwartz m n r F) : ℝ≥0∞ :=
    ⨆ (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F),
      ENNReal.ofReal ((1 + ‖xt.1‖ ^ i.1) *
        (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) *
        ‖elementaryPartial f i.2.2.1 i.2.2.2 xt a b‖)
  letI : DecidableEq (ElementarySchwartzIndex m n r) := Classical.decEq _
  have hest (i : ℕ × ℕ × (Fin m → ℕ) × (Fin n → ℕ)) :
      ∃ (s : Finset (ElementarySchwartzIndex m n r)) (C : ℝ), 0 ≤ C ∧
        ∀ f, bound i f ≤ ENNReal.ofReal (C * ((s.sup elementarySchwartzSeminorm) f)) := by
    let j := i.1
    let j' := i.2.1
    let β := i.2.2.1
    let γ := i.2.2.2
    let Cx : ℝ := 1 + (Real.sqrt (m : ℝ)) ^ j
    let Ca : ℝ := 1 + (Real.sqrt (r : ℝ)) ^ j'
    let s0 : Finset (ElementarySchwartzIndex m n r) := {(0, β, γ, (0 : Fin r → ℕ))}
    let sx : Finset (ElementarySchwartzIndex m n r) :=
      Finset.univ.image fun t : Fin m => (Pi.single t j, β, γ, (0 : Fin r → ℕ))
    let sy : Finset (ElementarySchwartzIndex m n r) :=
      Finset.univ.image fun t : Fin r => ((0 : Fin m → ℕ), β, γ, Pi.single t j')
    let sz : Finset (ElementarySchwartzIndex m n r) :=
      Finset.univ.image fun q : Fin m × Fin r => (Pi.single q.1 j, β, γ, Pi.single q.2 j')
    let s := ((s0 ∪ sx) ∪ sy) ∪ sz
    let C : ℝ := Cx * Ca * ((m + 1) * (r + 1) : ℝ)
    refine ⟨s, C, by positivity, fun f => ?_⟩
    refine iSup_le fun xt => iSup_le fun a => iSup_le fun b => ?_
    let aVec := (WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))
    let N : ℝ := ‖elementaryPartial f β γ xt a b‖
    let Sx : ℝ := ∑ t : Fin m, |xt.1 t| ^ j
    let Sa : ℝ := ∑ t : Fin r, |aVec t| ^ j'
    let supS : ℝ := (s.sup elementarySchwartzSeminorm) f
    have hx : 1 + ‖xt.1‖ ^ j ≤ Cx * (1 + Sx) := by
      simpa only [Cx, Sx] using one_add_euclidean_pow_le xt.1 j
    have ha : 1 + ‖aVec‖ ^ j' ≤ Ca * (1 + Sa) := by
      simpa only [Ca, Sa] using one_add_euclidean_pow_le aVec j'
    have hcoord (t : Fin r) : aVec t = (a t : ℝ) := by
      simp [aVec]
    have hmem0 : ((0 : Fin m → ℕ), β, γ, (0 : Fin r → ℕ)) ∈ s :=
      Finset.mem_union_left sz (Finset.mem_union_left sy (Finset.mem_union_left sx
        (Finset.mem_singleton_self _)))
    have hmemx (t : Fin m) : (Pi.single t j, β, γ, (0 : Fin r → ℕ)) ∈ s :=
      Finset.mem_union_left sz (Finset.mem_union_left sy (Finset.mem_union_right s0
        (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
    have hmemy (t : Fin r) : ((0 : Fin m → ℕ), β, γ, Pi.single t j') ∈ s :=
      Finset.mem_union_left sz (Finset.mem_union_right (s0 ∪ sx)
        (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    have hmemz (t : Fin m) (u : Fin r) : (Pi.single t j, β, γ, Pi.single u j') ∈ s :=
      Finset.mem_union_right ((s0 ∪ sx) ∪ sy)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (t, u)))
    have hN : N ≤ supS :=
      (zero_monomial_partial_le β γ f xt a b).trans (Seminorm.le_finset_sup_apply hmem0)
    have hxle (t : Fin m) : |xt.1 t| ^ j * N ≤ supS :=
      (single_real_partial_le t j β γ f xt a b).trans (Seminorm.le_finset_sup_apply (hmemx t))
    have hale (t : Fin r) : |aVec t| ^ j' * N ≤ supS := by
      rw [hcoord t]
      exact (single_int_partial_le t j' β γ f xt a b).trans (Seminorm.le_finset_sup_apply (hmemy t))
    have hboth (t : Fin m) (u : Fin r) : |xt.1 t| ^ j * |aVec u| ^ j' * N ≤ supS := by
      rw [hcoord u]
      exact (single_both_partial_le t u j j' β γ f xt a b).trans
        (Seminorm.le_finset_sup_apply (hmemz t u))
    have hweights : (1 + ‖xt.1‖ ^ j) * (1 + ‖aVec‖ ^ j') * N ≤
        Cx * Ca * ((1 + Sx) * (1 + Sa) * N) := by
      have hmul : (1 + ‖xt.1‖ ^ j) * (1 + ‖aVec‖ ^ j') ≤ (Cx * (1 + Sx)) * (Ca * (1 + Sa)) :=
        mul_le_mul hx ha (by positivity) (by positivity)
      calc
        (1 + ‖xt.1‖ ^ j) * (1 + ‖aVec‖ ^ j') * N ≤
            ((Cx * (1 + Sx)) * (Ca * (1 + Sa))) * N :=
          mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ = Cx * Ca * ((1 + Sx) * (1 + Sa) * N) := by ring
    have hexpand : (1 + Sx) * (1 + Sa) * N =
        N + ∑ t : Fin m, |xt.1 t| ^ j * N + ∑ t : Fin r, |aVec t| ^ j' * N +
          ∑ t : Fin m, ∑ u : Fin r, |xt.1 t| ^ j * |aVec u| ^ j' * N := by
      have hSx : Sx * N = ∑ t : Fin m, |xt.1 t| ^ j * N := by simp only [Sx, Finset.sum_mul]
      have hSa : Sa * N = ∑ t : Fin r, |aVec t| ^ j' * N := by simp only [Sa, Finset.sum_mul]
      have hSS : Sx * Sa * N =
          ∑ t : Fin m, ∑ u : Fin r, |xt.1 t| ^ j * |aVec u| ^ j' * N := by
        simp only [Sx, Sa]
        rw [mul_assoc, Finset.sum_mul, Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← mul_assoc]
      calc
        (1 + Sx) * (1 + Sa) * N = N + Sx * N + Sa * N + Sx * Sa * N := by ring
        _ = N + ∑ t : Fin m, |xt.1 t| ^ j * N + ∑ t : Fin r, |aVec t| ^ j' * N +
            ∑ t : Fin m, ∑ u : Fin r, |xt.1 t| ^ j * |aVec u| ^ j' * N := by rw [hSx, hSa, hSS]
    have hconst : supS + ∑ _t : Fin m, supS + ∑ _t : Fin r, supS +
        ∑ _t : Fin m, ∑ _u : Fin r, supS = ((m + 1) * (r + 1) : ℝ) * supS := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsumle : (1 + Sx) * (1 + Sa) * N ≤ ((m + 1) * (r + 1) : ℝ) * supS := by
      rw [hexpand]
      refine (add_le_add (add_le_add (add_le_add hN ?_) ?_) ?_).trans_eq hconst
      · exact Finset.sum_le_sum fun t _ => hxle t
      · exact Finset.sum_le_sum fun t _ => hale t
      · exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => hboth t u
    have hfinal : (1 + ‖xt.1‖ ^ j) * (1 + ‖aVec‖ ^ j') * N ≤ C * supS := by
      calc
        (1 + ‖xt.1‖ ^ j) * (1 + ‖aVec‖ ^ j') * N ≤
            Cx * Ca * ((1 + Sx) * (1 + Sa) * N) := hweights
        _ ≤ Cx * Ca * (((m + 1) * (r + 1) : ℝ) * supS) :=
          mul_le_mul_of_nonneg_left hsumle (by positivity)
        _ = C * supS := by ring
    have hEnn := ENNReal.ofReal_le_ofReal hfinal
    simpa only [j, j', β, γ, aVec, N, supS] using hEnn
  have hfin (i) (f : ElementarySchwartz m n r F) : bound i f ≠ ⊤ := by
    obtain ⟨_, _, _, hle⟩ := hest i
    exact ((hle f).trans_lt ENNReal.ofReal_lt_top).ne
  have hadd (i) (f g : ElementarySchwartz m n r F) :
      bound i (f + g) ≤ bound i f + bound i g := by
    refine iSup_le fun xt => iSup_le fun a => iSup_le fun b => ?_
    have hp := elementaryPartial_add f.property.1 g.property.1 i.2.2.1 i.2.2.2 xt a b
    set w : ℝ := (1 + ‖xt.1‖ ^ i.1) *
      (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ i.2.1)
    have hw : 0 ≤ w := by positivity
    have hsum : w * ‖elementaryPartial (↑(f + g)) i.2.2.1 i.2.2.2 xt a b‖ ≤
        w * ‖elementaryPartial (↑f) i.2.2.1 i.2.2.2 xt a b‖ +
          w * ‖elementaryPartial (↑g) i.2.2.1 i.2.2.2 xt a b‖ := by
      calc
        w * ‖elementaryPartial (↑(f + g)) i.2.2.1 i.2.2.2 xt a b‖ =
            w * ‖elementaryPartial (↑f) i.2.2.1 i.2.2.2 xt a b +
              elementaryPartial (↑g) i.2.2.1 i.2.2.2 xt a b‖ := by
          rw [show elementaryPartial (↑(f + g)) i.2.2.1 i.2.2.2 xt a b =
            elementaryPartial (f.val + g.val) i.2.2.1 i.2.2.2 xt a b by rfl, hp]
        _ ≤ w * (‖elementaryPartial (↑f) i.2.2.1 i.2.2.2 xt a b‖ +
            ‖elementaryPartial (↑g) i.2.2.1 i.2.2.2 xt a b‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
        _ = w * ‖elementaryPartial (↑f) i.2.2.1 i.2.2.2 xt a b‖ +
            w * ‖elementaryPartial (↑g) i.2.2.1 i.2.2.2 xt a b‖ := by ring
    refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _))]
    exact add_le_add
      (le_iSup_of_le xt (le_iSup_of_le a (le_iSup_of_le b le_rfl)))
      (le_iSup_of_le xt (le_iSup_of_le a (le_iSup_of_le b le_rfl)))
  have hsmul (i) (c : ℂ) (f : ElementarySchwartz m n r F) :
      bound i (c • f) = ENNReal.ofReal ‖c‖ * bound i f := by
    have hbody : ∀ (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ)
        (b : F),
        ENNReal.ofReal ((1 + ‖xt.1‖ ^ i.1) *
          (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) *
          ‖elementaryPartial (↑(c • f)) i.2.2.1 i.2.2.2 xt a b‖) =
          ENNReal.ofReal ‖c‖ * ENNReal.ofReal ((1 + ‖xt.1‖ ^ i.1) *
            (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) *
            ‖elementaryPartial (↑f) i.2.2.1 i.2.2.2 xt a b‖) := by
      intro xt a b
      have hp := elementaryPartial_smul c f.property.1 i.2.2.1 i.2.2.2 xt a b
      have hfun : elementaryPartial (↑(c • f)) i.2.2.1 i.2.2.2 xt a b =
          elementaryPartial (c • f.val) i.2.2.1 i.2.2.2 xt a b := rfl
      rw [hfun, hp, norm_smul]
      have hcomm : (1 + ‖xt.1‖ ^ i.1) *
          (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) *
            (‖c‖ * ‖elementaryPartial f.val i.2.2.1 i.2.2.2 xt a b‖) =
          ‖c‖ * ((1 + ‖xt.1‖ ^ i.1) *
            (1 + ‖(WithLp.toLp 2 (fun k ↦ (a k : ℝ)) : EuclideanSpace ℝ (Fin r))‖ ^ i.2.1) *
              ‖elementaryPartial f.val i.2.2.1 i.2.2.2 xt a b‖) := by ring
      rw [hcomm, ENNReal.ofReal_mul (norm_nonneg _)]
    simp_rw [bound, hbody, ENNReal.mul_iSup]
  let p : SeminormFamily ℂ (ElementarySchwartz m n r F)
      (ℕ × ℕ × (Fin m → ℕ) × (Fin n → ℕ)) :=
    fun i => Seminorm.of (fun f => (bound i f).toReal)
      (fun f g => by
        calc
          (bound i (f + g)).toReal ≤ (bound i f + bound i g).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin i f, hfin i g⟩) (hadd i f g)
          _ = (bound i f).toReal + (bound i g).toReal :=
            ENNReal.toReal_add (hfin i f) (hfin i g))
      (fun c f => by
        rw [hsmul i c f]
        exact ENNReal.toReal_ofReal_mul ‖c‖ (bound i f) (norm_nonneg c))
  refine ⟨p, ?_, ?_⟩
  · refine elementarySchwartz_withSeminorms.congr
      (Seminorm.IsBounded.of_real (f := LinearMap.id) ?_)
      (Seminorm.IsBounded.of_real (f := LinearMap.id) ?_)
    · intro i
      obtain ⟨s, C, hC, hle⟩ := hest i
      refine ⟨s, C, fun f => ?_⟩
      have hreal : (bound i f).toReal ≤ C * ((s.sup elementarySchwartzSeminorm) f) := by
        refine (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hle f)).trans_eq ?_
        exact ENNReal.toReal_ofReal (mul_nonneg hC (apply_nonneg _ _))
      change (bound i f).toReal ≤ C * ((s.sup elementarySchwartzSeminorm) f)
      exact hreal
    · intro idx
      let iP : ℕ × ℕ × (Fin m → ℕ) × (Fin n → ℕ) :=
        (∑ k, idx.1 k, ∑ k, idx.2.2.2 k, idx.2.1, idx.2.2.1)
      refine ⟨{iP}, 1, fun f => ?_⟩
      rw [Finset.sup_singleton, one_mul]
      change elementarySchwartzSeminorm idx f ≤ (bound iP f).toReal
      have hpt : elementarySchwartzBound f.val idx ≤ bound iP f := by
        refine iSup_le fun xt => iSup_le fun a => iSup_le fun b => ?_
        have hle := monomial_norm_le_p1 f.val idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 xt a b
        have hcoe : (‖((∏ k, (xt.1 k : ℂ) ^ idx.1 k) * (∏ k, (a k : ℂ) ^ idx.2.2.2 k)) *
            elementaryPartial f.val idx.2.1 idx.2.2.1 xt a b‖₊ : ℝ≥0∞) =
            ENNReal.ofReal ‖((∏ k, (xt.1 k : ℂ) ^ idx.1 k) * (∏ k, (a k : ℂ) ^ idx.2.2.2 k)) *
              elementaryPartial f.val idx.2.1 idx.2.2.1 xt a b‖ := by
          rw [show ‖((∏ k, (xt.1 k : ℂ) ^ idx.1 k) * (∏ k, (a k : ℂ) ^ idx.2.2.2 k)) *
              elementaryPartial f.val idx.2.1 idx.2.2.1 xt a b‖ =
              (‖((∏ k, (xt.1 k : ℂ) ^ idx.1 k) * (∏ k, (a k : ℂ) ^ idx.2.2.2 k)) *
                elementaryPartial f.val idx.2.1 idx.2.2.1 xt a b‖₊ : ℝ) from rfl,
            ENNReal.ofReal_coe_nnreal]
        rw [hcoe]
        exact (ENNReal.ofReal_le_ofReal hle).trans
          (le_iSup_of_le xt (le_iSup_of_le a (le_iSup_of_le b le_rfl)))
      exact ENNReal.toReal_mono (hfin iP f) hpt
  · intro i f
    change ENNReal.ofReal (bound i f).toReal = bound i f
    exact ENNReal.ofReal_toReal (hfin i f)

/-- Evaluating a fixed mixed partial derivative at a fixed point is a continuous linear functional
on the elementary Schwartz space: it is dominated by one defining seminorm. -/
theorem elementaryPartial_evaluation_continuousLinear
    (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    ∃ L : ElementarySchwartz m n r F →L[ℂ] ℂ,
      ∀ f, L f = elementaryPartial f β γ x a b := by
  classical
  let E := ElementarySchwartz m n r F
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let dirs : List X :=
    (List.ofFn (fun k : Fin m ↦ List.replicate (β k) (EuclideanSpace.single k 1, 0))).flatten ++
    (List.ofFn (fun k : Fin n ↦ List.replicate (γ k) (0, EuclideanSpace.single k 1))).flatten
  have hdiff (f : E) := (((f.property.1 a b).of_le
    (show (dirs.length : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
      exact_mod_cast (le_top : (dirs.length : ℕ∞) ≤ ⊤))).contDiffAt (x := x))
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ elementaryPartial f β γ x a b
      map_add' := fun f g ↦ by
        change iteratedFDeriv ℝ dirs.length
          ((fun v ↦ f (elementaryCover v a b)) + (fun v ↦ g (elementaryCover v a b))) x
            dirs.get = _
        rw [iteratedFDeriv_add_apply (hdiff f) (hdiff g), add_apply]
        rfl
      map_smul' := fun c f ↦ by
        change iteratedFDeriv ℝ dirs.length (c • (fun v ↦ f (elementaryCover v a b))) x
          dirs.get = _
        rw [iteratedFDeriv_const_smul_apply (a := c) (hdiff f), smul_apply]
        rfl }
  let i : ElementarySchwartzIndex m n r := (0, β, γ, 0)
  have hdom (f : E) : ‖L f‖ ≤ elementarySchwartzSeminorm i f := by
    have h : (‖L f‖₊ : ℝ≥0∞) ≤ elementarySchwartzBound f.val i := by
      unfold elementarySchwartzBound
      apply le_iSup_of_le x
      apply le_iSup_of_le a
      apply le_iSup_of_le b
      simp [i, L]
    exact ENNReal.toReal_mono (f.property.2 i).ne h
  have hc : Continuous L := by
    apply WithSeminorms.continuous_normedSpace_rng _ elementarySchwartz_withSeminorms L
    refine ⟨{i}, 1, ?_⟩
    intro f
    simp [Seminorm.comp_apply]
    exact (hdom f).trans
      (Finset.le_sup (f := elementarySchwartzSeminorm) (Finset.mem_singleton_self i) f)
  exact ⟨⟨L, hc⟩, fun _ ↦ rfl⟩


omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] in
/-- A polynomial weight times a mixed partial is bounded by the sum, over the monomials of the
polynomial, of the coefficient norms times the corresponding defining seminorms. -/
theorem elementarySchwartz_polynomial_weight_le_monomial_sum
    (p : MvPolynomial (Fin m ⊕ Fin r) ℂ) (f : ElementarySchwartz m n r F)
    (β : Fin m → ℕ) (γ : Fin n → ℕ)
    (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) :
    ‖MvPolynomial.eval (Sum.elim (fun k ↦ (xt.1 k : ℂ)) (fun k ↦ (a k : ℂ))) p‖ *
      ‖elementaryPartial f β γ xt a b‖ ≤
    ∑ d ∈ p.support, ‖p.coeff d‖ * elementarySchwartzSeminorm
      (fun k ↦ d (Sum.inl k), β, γ, fun k ↦ d (Sum.inr k)) f := by
  classical
  let e := Sum.elim (fun k ↦ (xt.1 k : ℂ)) (fun k ↦ (a k : ℂ))
  let h := elementaryPartial f β γ xt a b
  let idx (d : (Fin m ⊕ Fin r) →₀ ℕ) : ElementarySchwartzIndex m n r :=
    (fun k ↦ d (Sum.inl k), β, γ, fun k ↦ d (Sum.inr k))
  let weight (d : (Fin m ⊕ Fin r) →₀ ℕ) :=
    (∏ k, (xt.1 k:ℂ)^d (Sum.inl k)) * ∏ k, (a k:ℂ)^d (Sum.inr k)
  have hbound (d) : ‖weight d * h‖ ≤ elementarySchwartzSeminorm (idx d) f := by
    have hb : (‖weight d*h‖₊ : ℝ≥0∞) ≤ elementarySchwartzBound f.val (idx d) :=
      le_iSup_of_le xt (le_iSup_of_le a (le_iSup_of_le b le_rfl))
    exact ENNReal.toReal_mono (f.property.2 (idx d)).ne hb
  have hmono (d : (Fin m ⊕ Fin r) →₀ ℕ) (c : ℂ) :
      MvPolynomial.eval e (MvPolynomial.monomial d c) = c * weight d := by
    rw [MvPolynomial.eval_monomial, d.prod_fintype _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
    rfl
  have he : MvPolynomial.eval e p * h = ∑ d ∈ p.support, p.coeff d * (weight d*h) := by
    conv_lhs => rw [p.as_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [hmono, mul_assoc]
  change ‖MvPolynomial.eval e p‖ * ‖h‖ ≤ _
  rw [← norm_mul, he]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun d _ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound d) (norm_nonneg _))


/-- For a polynomial weight and a fixed mixed partial, the supremum of the weighted partial is a
continuous seminorm on the elementary Schwartz space. -/
theorem elementarySchwartz_polynomial_weight_continuous_seminorm
    (p : MvPolynomial (Fin m ⊕ Fin r) ℂ) (β : Fin m → ℕ) (γ : Fin n → ℕ) :
    ∃ q : Seminorm ℂ (ElementarySchwartz m n r F), Continuous q ∧
      ∀ f, ENNReal.ofReal (q f) =
      ⨆ (x : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ)
        (b : F),
        ENNReal.ofReal
          (‖MvPolynomial.eval (Sum.elim (fun k ↦ (x.1 k : ℂ)) (fun k ↦ (a k : ℂ))) p‖ *
          ‖elementaryPartial f β γ x a b‖) := by
  classical
  let E := ElementarySchwartz m n r F
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := X × (Fin r → ℤ) × F
  choose L hL using (elementaryPartial_evaluation_continuousLinear (F := F) β γ)
  let c (u : J) :=
    MvPolynomial.eval (Sum.elim (fun k ↦ (u.1.1 k : ℂ)) (fun k ↦ (u.2.1 k : ℂ))) p
  let t (u : J) : Seminorm ℂ E :=
    ‖c u‖₊ • (normSeminorm ℂ ℂ).comp (L u.1 u.2.1 u.2.2).toLinearMap
  let d (v : (Fin m ⊕ Fin r) →₀ ℕ) : ElementarySchwartzIndex m n r :=
    (fun k ↦ v (Sum.inl k), β, γ, fun k ↦ v (Sum.inr k))
  let s (v : (Fin m ⊕ Fin r) →₀ ℕ) : Seminorm ℂ E :=
    ‖p.coeff v‖₊ • elementarySchwartzSeminorm (d v)
  let Q : Seminorm ℂ E := ∑ v ∈ p.support, s v
  have hQ : Continuous Q := Seminorm.continuous_finsetSum (fun v _ ↦
    (elementarySchwartz_withSeminorms.continuous_seminorm (d v)).const_smul ‖p.coeff v‖₊)
  have htv (u : J) (f : E) : t u f = ‖c u‖*‖elementaryPartial f β γ u.1 u.2.1 u.2.2‖ := by
    change ‖c u‖ * ‖L u.1 u.2.1 u.2.2 f‖ = _
    rw [hL]
  have hdom (u : J) : t u ≤ Q := by
    intro f
    rw [htv]
    have he : Q f = ∑ v ∈ p.support, s v f := by
      change FunLike.coeAddMonoidHom _ _ _ (∑ v ∈ p.support, s v) f = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [he]
    exact elementarySchwartz_polynomial_weight_le_monomial_sum p f β γ u.1 u.2.1 u.2.2
  have hbd : BddAbove (Set.range t) := ⟨Q, by rintro _ ⟨u, rfl⟩; exact hdom u⟩
  let q := ⨆ u : J, t u
  refine ⟨q, Seminorm.continuous_of_le hQ (ciSup_le hdom), ?_⟩
  intro f
  let U := ⨆ (x : X) (a : Fin r → ℤ) (b : F), ENNReal.ofReal (t (x, a, b) f)
  have hU : U < ⊤ := by
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := Q f))
    exact iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦
      ENNReal.ofReal_le_ofReal (hdom (x, a, b) f)
  have eq : ENNReal.ofReal (q f) = U := by
    apply le_antisymm
    · rw [← ENNReal.ofReal_toReal hU.ne]
      apply ENNReal.ofReal_le_ofReal
      rw [show q f = ⨆ u : J, t u f from Seminorm.iSup_apply hbd]
      apply ciSup_le
      rintro ⟨x, a, b⟩
      have h : ENNReal.ofReal (t (x, a, b) f) ≤ U :=
        le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le b le_rfl))
      simpa only [ENNReal.toReal_ofReal (apply_nonneg _ _)] using ENNReal.toReal_mono hU.ne h
    · apply iSup_le
      intro x; apply iSup_le; intro a; apply iSup_le; intro b
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbd (x, a, b) f)
  rw [eq]
  simp only [U, htv, c]
  rfl


/-- Paper: Lemma D.1.3.4, p. 990. Complex polynomial weights in the real and integer
coordinates, with a fixed mixed partial for each seminorm, generate the Schwartz topology. -/
theorem elementarySchwartz_withSeminorms_P2 :
    ∃ p : SeminormFamily ℂ (ElementarySchwartz m n r F)
        ((Fin m → ℕ) × (Fin n → ℕ) × MvPolynomial (Fin m ⊕ Fin r) ℂ),
      WithSeminorms p ∧ ∀ i f, ENNReal.ofReal (p i f) =
        ⨆ (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F),
          ENNReal.ofReal
            (‖MvPolynomial.eval (Sum.elim (fun k ↦ (xt.1 k : ℂ)) (fun k ↦ (a k : ℂ))) i.2.2‖ *
              ‖elementaryPartial f i.1 i.2.1 xt a b‖) := by
  classical
  let I := (Fin m → ℕ) × (Fin n → ℕ) × MvPolynomial (Fin m ⊕ Fin r) ℂ
  choose Q hc hv using (fun i : I ↦
    elementarySchwartz_polynomial_weight_continuous_seminorm (F := F) i.2.2 i.1 i.2.1)
  refine ⟨Q, ?_, hv⟩
  let P : SeminormFamily ℂ (ElementarySchwartz m n r F) _ := elementarySchwartzSeminorm
  have hp : WithSeminorms P := elementarySchwartz_withSeminorms
  have cover (i : ElementarySchwartzIndex m n r) : ∃ j : I, P i = Q j := by
    let d : (Fin m ⊕ Fin r) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim i.1 i.2.2.2)
    let j : I := (i.2.1, i.2.2.1, MvPolynomial.monomial d 1)
    refine ⟨j, ?_⟩
    ext f
    have he : ENNReal.ofReal (Q j f) = elementarySchwartzBound f.val i := by
      rw [hv]
      unfold elementarySchwartzBound
      apply iSup_congr
      intro x
      apply iSup_congr
      intro a
      apply iSup_congr
      intro b
      dsimp only [j]
      rw [MvPolynomial.eval_monomial, d.prod_fintype _ (fun _ ↦ pow_zero _),
        Fintype.prod_sum_type, one_mul, ← norm_mul, ofReal_norm]
      rfl
    change (elementarySchwartzBound f.val i).toReal = Q j f
    rw [← he, ENNReal.toReal_ofReal (apply_nonneg _ _)]
  apply (SeminormFamily.withSeminorms_iff_nhds_eq_iInf Q).mpr
  apply le_antisymm
  · apply le_iInf
    intro j
    apply Filter.tendsto_iff_comap.mp
    exact (hc j).tendsto' 0 0 (map_zero _)
  · rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf P).mp hp]
    apply le_iInf
    intro i
    obtain ⟨j, hij⟩ := cover i
    rw [hij]
    exact iInf_le _ j


/-- For a polynomial weight and a constant-coefficient polynomial differential operator, the
supremum of the weighted operator is a continuous seminorm on the elementary Schwartz space. -/
private theorem elementarySchwartz_polynomial_operator_continuous_seminorm
    (p : MvPolynomial (Fin m ⊕ Fin r) ℂ) (D : MvPolynomial (Fin m ⊕ Fin n) ℂ) :
    ∃ q : Seminorm ℂ (ElementarySchwartz m n r F), Continuous q ∧
      ∀ f, ENNReal.ofReal (q f) =
      ⨆ (x : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ)
        (b : F),
        (‖MvPolynomial.eval (Sum.elim (fun k ↦ (x.1 k : ℂ)) (fun k ↦ (a k : ℂ))) p *
          (∑ d ∈ D.support, D.coeff d *
            elementaryPartial f (fun k ↦ d (.inl k)) (fun k ↦ d (.inr k)) x a b)‖₊ : ℝ≥0∞) := by
  classical
  let E := ElementarySchwartz m n r F
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := X × (Fin r → ℤ) × F
  let V := (Fin m ⊕ Fin n) →₀ ℕ
  let β (v : V) := fun k : Fin m ↦ v (.inl k)
  let γ (v : V) := fun k : Fin n ↦ v (.inr k)
  choose L hL using (fun v : V ↦
    elementaryPartial_evaluation_continuousLinear (F := F) (β v) (γ v))
  choose P hP hval using (fun v : V ↦
    elementarySchwartz_polynomial_weight_continuous_seminorm (F := F) p (β v) (γ v))
  let c (u : J) :=
    MvPolynomial.eval (Sum.elim (fun k ↦ (u.1.1 k : ℂ)) (fun k ↦ (u.2.1 k : ℂ))) p
  let A (u : J) : E →ₗ[ℂ] ℂ :=
    ∑ v ∈ D.support, D.coeff v • (L v u.1 u.2.1 u.2.2).toLinearMap
  let t (u : J) : Seminorm ℂ E := ‖c u‖₊ • (normSeminorm ℂ ℂ).comp (A u)
  let s (v : V) : Seminorm ℂ E := ‖D.coeff v‖₊ • P v
  let Q : Seminorm ℂ E := ∑ v ∈ D.support, s v
  have hQ : Continuous Q :=
    Seminorm.continuous_finsetSum (fun v _ ↦ (hP v).const_smul ‖D.coeff v‖₊)
  have htv (u : J) (f : E) : t u f = ‖c u * (∑ v ∈ D.support, D.coeff v *
      elementaryPartial f (β v) (γ v) u.1 u.2.1 u.2.2)‖ := by
    change ‖c u‖ * ‖A u f‖ = _
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul, hL, norm_mul]
  have hdom (u : J) : t u ≤ Q := by
    intro f
    have he : Q f = ∑ v ∈ D.support, s v f := by
      change FunLike.coeAddMonoidHom _ _ _ (∑ v ∈ D.support, s v) f = _
      rw [map_sum, Finset.sum_apply]; rfl
    rw [he, htv, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro v _
    have h : ENNReal.ofReal (‖c u‖ * ‖elementaryPartial f (β v) (γ v) u.1 u.2.1 u.2.2‖) ≤
        ENNReal.ofReal (P v f) := by
      rw [hval]
      exact le_iSup_of_le u.1 (le_iSup_of_le u.2.1 (le_iSup_of_le u.2.2 le_rfl))
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (apply_nonneg _ _)] at h'
    change _ ≤ ‖D.coeff v‖ * P v f
    simp only [norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h' (norm_nonneg (D.coeff v))]
  have hbd : BddAbove (Set.range t) := ⟨Q, by rintro _ ⟨u, rfl⟩; exact hdom u⟩
  let q := ⨆ u : J, t u
  refine ⟨q, Seminorm.continuous_of_le hQ (ciSup_le hdom), ?_⟩
  intro f
  let U := ⨆ (x : X) (a : Fin r → ℤ) (b : F), ENNReal.ofReal (t (x, a, b) f)
  have hU : U < ⊤ := by
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := Q f))
    exact iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦
      ENNReal.ofReal_le_ofReal (hdom (x, a, b) f)
  have eq : ENNReal.ofReal (q f) = U := by
    apply le_antisymm
    · rw [← ENNReal.ofReal_toReal hU.ne]
      apply ENNReal.ofReal_le_ofReal
      rw [show q f = ⨆ u : J, t u f from Seminorm.iSup_apply hbd]
      apply ciSup_le
      rintro ⟨x, a, b⟩
      have h : ENNReal.ofReal (t (x, a, b) f) ≤ U :=
        le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le b le_rfl))
      simpa only [ENNReal.toReal_ofReal (apply_nonneg _ _)] using ENNReal.toReal_mono hU.ne h
    · apply iSup_le
      intro x; apply iSup_le; intro a; apply iSup_le; intro b
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbd (x, a, b) f)
  rw [eq]
  simp only [U, htv, c, ofReal_norm]
  rfl


/-- Paper: Lemma D.1.3.4, p. 990. Polynomial weights applied to
constant-coefficient polynomial differential operators generate the Schwartz topology. -/
theorem elementarySchwartz_withSeminorms_P3 :
    ∃ p : SeminormFamily ℂ (ElementarySchwartz m n r F)
        (MvPolynomial (Fin m ⊕ Fin r) ℂ × MvPolynomial (Fin m ⊕ Fin n) ℂ),
      WithSeminorms p ∧ ∀ i f, ENNReal.ofReal (p i f) =
        ⨆ (xt : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F),
          (‖MvPolynomial.eval (Sum.elim (fun k ↦ (xt.1 k : ℂ)) (fun k ↦ (a k : ℂ))) i.1 *
            i.2.coeff.sum (fun d c ↦ c * elementaryPartial f
              (fun k ↦ d (.inl k)) (fun k ↦ d (.inr k)) xt a b)‖₊ : ℝ≥0∞) := by
  classical
  let I := MvPolynomial (Fin m ⊕ Fin r) ℂ × MvPolynomial (Fin m ⊕ Fin n) ℂ
  choose Q hc hv using (fun i : I ↦
    elementarySchwartz_polynomial_operator_continuous_seminorm (F := F) i.1 i.2)
  refine ⟨Q, ?_, hv⟩
  obtain ⟨P, hp, hP⟩ := elementarySchwartz_withSeminorms_P2 (m := m) (n := n) (r := r) (F := F)
  have cover (i : (Fin m → ℕ) × (Fin n → ℕ) × MvPolynomial (Fin m ⊕ Fin r) ℂ) :
      ∃ j : I, P i = Q j := by
    let d : (Fin m ⊕ Fin n) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Sum.elim i.1 i.2.1)
    let j : I := (i.2.2, MvPolynomial.monomial d 1)
    refine ⟨j, ?_⟩
    ext f
    have he : ENNReal.ofReal (P i f) = ENNReal.ofReal (Q j f) := by
      rw [hP, hv]
      apply iSup_congr
      intro x
      apply iSup_congr
      intro a
      apply iSup_congr
      intro b
      dsimp only [j]
      simp only [MvPolynomial.support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        MvPolynomial.coeff_monomial, ← norm_mul, ofReal_norm]
      simp only [ite_true, one_mul]
      rfl
    simpa only [ENNReal.toReal_ofReal (apply_nonneg _ _)] using congrArg ENNReal.toReal he
  apply (SeminormFamily.withSeminorms_iff_nhds_eq_iInf Q).mpr
  apply le_antisymm
  · apply le_iInf
    intro j
    apply Filter.tendsto_iff_comap.mp
    exact (hc j).tendsto' 0 0 (map_zero _)
  · rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf P).mp hp]
    apply le_iInf
    intro i
    obtain ⟨j, hij⟩ := cover i
    rw [hij]
    exact iInf_le _ j


/-- Paper: Lemma D.1.3.5(1), p. 991. Summing the monomial seminorms with each
multi-index of total degree at most N gives a family of norms generating the topology. -/
theorem elementarySchwartz_withSeminorms_sum :
    ∃ p : SeminormFamily ℂ (ElementarySchwartz m n r F) ℕ,
      WithSeminorms p ∧ (∀ N f, p N f = 0 ↔ f = 0) ∧
        ∀ N f, p N f =
          ∑ i : (Fin m → Fin (N + 1)) × (Fin m → Fin (N + 1)) ×
                (Fin n → Fin (N + 1)) × (Fin r → Fin (N + 1)),
            if (∑ k, (i.1 k).val) ≤ N ∧ (∑ k, (i.2.1 k).val) ≤ N ∧
                (∑ k, (i.2.2.1 k).val) ≤ N ∧ (∑ k, (i.2.2.2 k).val) ≤ N then
              elementarySchwartzSeminorm
                (fun k ↦ (i.1 k).val, fun k ↦ (i.2.1 k).val,
                  fun k ↦ (i.2.2.1 k).val, fun k ↦ (i.2.2.2 k).val) f
            else 0 := by
  classical
  let E := ElementarySchwartz m n r F
  let I := (Fin m → ℕ) × (Fin m → ℕ) × (Fin n → ℕ) × (Fin r → ℕ)
  let J (N : ℕ) := (Fin m → Fin (N+1)) × (Fin m → Fin (N+1)) ×
    (Fin n → Fin (N+1)) × (Fin r → Fin (N+1))
  let P : I → Seminorm ℂ E := elementarySchwartzSeminorm
  let idx (N : ℕ) (i : J N) : I :=
    (fun k ↦ (i.1 k).val, fun k ↦ (i.2.1 k).val, fun k ↦ (i.2.2.1 k).val,
      fun k ↦ (i.2.2.2 k).val)
  let good (N : ℕ) (i : I) : Prop := (∑ k, i.1 k) ≤ N ∧ (∑ k, i.2.1 k) ≤ N ∧
    (∑ k, i.2.2.1 k) ≤ N ∧ (∑ k, i.2.2.2 k) ≤ N
  let term (N : ℕ) (i : J N) : Seminorm ℂ E := if good N (idx N i) then P (idx N i) else 0
  let Q (N : ℕ) : Seminorm ℂ E := ∑ i : J N, term N i
  have hp : WithSeminorms P := elementarySchwartz_withSeminorms
  have hm (N : ℕ) (i : J N) (hg : good N (idx N i)) : P (idx N i) ≤ Q N := by
    have h := (Finset.le_sup (f := term N) (Finset.mem_univ i)).trans
      (Seminorm.finset_sup_le_sum (term N) Finset.univ)
    simpa only [Q, term, ite_eq_left hg] using h
  have hdom (i : I) : ∃ N, P i ≤ Q N := by
    let N := (∑ k, i.1 k)+(∑ k, i.2.1 k)+(∑ k, i.2.2.1 k)+(∑ k, i.2.2.2 k)
    have hsum {d : ℕ} (a : Fin d → ℕ) (k : Fin d) : a k ≤ ∑ l, a l :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    let t : J N := (fun k ↦ ⟨i.1 k, by have := hsum i.1 k; dsimp [N]; omega⟩,
      fun k ↦ ⟨i.2.1 k, by have := hsum i.2.1 k; dsimp [N]; omega⟩,
      fun k ↦ ⟨i.2.2.1 k, by have := hsum i.2.2.1 k; dsimp [N]; omega⟩,
      fun k ↦ ⟨i.2.2.2 k, by have := hsum i.2.2.2 k; dsimp [N]; omega⟩)
    have hi : idx N t = i := rfl
    refine ⟨N, hi ▸ hm N t ?_⟩
    rw [hi]; dsimp [good, N]; omega
  refine ⟨Q, ?_, ?_, ?_⟩
  · apply (SeminormFamily.withSeminorms_iff_nhds_eq_iInf Q).mpr
    apply le_antisymm
    · apply le_iInf
      intro N
      apply Filter.tendsto_iff_comap.mp
      have hcont : Continuous (Q N) := by
        apply Seminorm.continuous_finsetSum
        intro i _
        dsimp only [term]
        split_ifs
        · exact hp.continuous_seminorm _
        · exact continuous_const
      exact hcont.tendsto' 0 0 (map_zero _)
    · rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf P).mp hp]
      apply le_iInf
      intro i
      obtain ⟨N, hN⟩ := hdom i
      apply le_trans (iInf_le _ N)
      apply Filter.tendsto_iff_comap.mp
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Filter.tendsto_comap : Filter.Tendsto (Q N) (Filter.comap (Q N) (𝓝 0)) (𝓝 0))
        (fun f ↦ apply_nonneg (P i) f) hN
  · intro N f
    refine ⟨fun hz ↦ ?_, fun h ↦ by simp [h]⟩
    let t : J N := (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0)
    have ht : good N (idx N t) := by simp [good, idx, t]
    have hq := hm N t ht f
    rw [hz] at hq
    have hzero := le_antisymm hq (apply_nonneg (P (idx N t)) f)
    change (elementarySchwartzBound f.val (0, 0, 0, 0)).toReal = 0 at hzero
    have hfin := (f.property.2 (0, 0, 0, 0)).ne
    have hz' := ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hfin
    rw [elementarySchwartzBound_zero] at hz'
    apply Subtype.ext
    funext g
    change f.val g = 0
    have hb := le_iSup (fun x ↦ (‖f.val x‖₊ : ℝ≥0∞)) g
    rw [hz'] at hb
    simpa using (le_antisymm hb (by positivity))
  · intro N f
    change FunLike.coeAddMonoidHom _ _ _ (∑ i : J N, term N i) f = _
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (term N i) f = if good N (idx N i) then (P (idx N i)) f else 0
    by_cases h : good N (idx N i) <;> simp [term, h]


/-- A multilinear map is bounded by its values on tuples from a finite spanning family whose
coefficient functions are bounded by the norm. -/
theorem norm_multilinear_le_sum_of_repr {ι κ X G : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : κ → X) (c : X → κ → ℝ) (hrepr : ∀ v, ∑ j, c v j • e j = v)
    (hc : ∀ v j, ‖c v j‖ ≤ ‖v‖)
    (T : ContinuousMultilinearMap ℝ (fun _ : ι ↦ X) G) :
    ‖T‖ ≤ ∑ t : ι → κ, ‖T (fun i ↦ e (t i))‖ := by
  classical
  apply T.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  intro v
  have hT : T v = ∑ t : ι → κ, (∏ i, c (v i) (t i)) • T (fun i ↦ e (t i)) := by
    calc
      T v = T.toMultilinearMap (fun i ↦ ∑ j, c (v i) j • e j) := by simp only [hrepr]; rfl
      _ = _ := by
        rw [T.toMultilinearMap.map_sum (fun i j ↦ c (v i) j • e j)]
        exact Finset.sum_congr rfl fun t _ ↦ T.toMultilinearMap.map_smul_univ _ _
  rw [hT, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hc _ _))
    (norm_nonneg _)

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] in
/-- An iterated derivative of a fibre along a tuple of coordinate vectors is the mixed partial
whose exponents count how often each coordinate vector occurs. -/
theorem elementary_iteratedFDeriv_coord_eq (k : ℕ) (t : Fin k → Fin m ⊕ Fin n) :
    ∃ (β : Fin m → ℕ) (γ : Fin n → ℕ), ∀ (f : ElementaryLieGroup m n r F → ℂ) a b,
      ContDiff ℝ ∞ (fun x ↦ f (elementaryCover x a b)) → ∀ x,
      iteratedFDeriv ℝ k (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ Sum.elim
            (fun j ↦ ((EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin m)),
              (0 : EuclideanSpace ℝ (Fin n))))
            (fun j ↦ ((0 : EuclideanSpace ℝ (Fin m)),
              (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)))) (t i)) =
        elementaryPartial f β γ x a b := by
  classical
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := Fin m ⊕ Fin n
  let e : J → X := Sum.elim
    (fun j ↦ ((EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin m)), 0))
    (fun j ↦ (0, (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))))
  let dirs (b : Fin m → ℕ) (g : Fin n → ℕ) : List J :=
    (List.ofFn fun i ↦ List.replicate (b i) (Sum.inl i)).flatten ++
      (List.ofFn fun i ↦ List.replicate (g i) (Sum.inr i)).flatten
  have hdirs (b : Fin m → ℕ) (g : Fin n → ℕ) :
      (dirs b g).map e =
        (List.ofFn fun i ↦ List.replicate (b i) (EuclideanSpace.single i 1, 0)).flatten ++
        (List.ofFn fun i ↦ List.replicate (g i) (0, EuclideanSpace.single i 1)).flatten := by
    simp only [dirs, List.map_append, List.map_flatten, List.map_ofFn, Function.comp_def,
      List.map_replicate, e, Sum.elim_inl, Sum.elim_inr]
  have hpartial (f : ElementaryLieGroup m n r F → ℂ) (a : Fin r → ℤ) (b : F)
      (d : Fin m → ℕ) (g : Fin n → ℕ) (x : X) :
      elementaryPartial f d g x a b =
        iteratedFDeriv ℝ (dirs d g).length (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ e ((dirs d g).get i)) := by
    dsimp only [elementaryPartial]
    rw [← hdirs d g]
    have hlength (k : ℕ) (hk : k = (dirs d g).length) :
        iteratedFDeriv ℝ k (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ e ((dirs d g).get (Fin.cast hk i))) =
          iteratedFDeriv ℝ (dirs d g).length (fun z ↦ f (elementaryCover z a b)) x
            (fun i ↦ e ((dirs d g).get i)) := by
      subst k
      rfl
    have hlen : ((dirs d g).map e).length = (dirs d g).length := List.length_map e
    have hget : ((dirs d g).map e).get =
        fun i ↦ e ((dirs d g).get (Fin.cast hlen i)) := by
      funext i
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [hget]
    exact hlength _ hlen
  let β (i : Fin m) := (List.ofFn t).count (.inl i)
  let γ (j : Fin n) := (List.ofFn t).count (.inr j)
  have hPerm : (List.ofFn t).Perm (dirs β γ) := by
    apply List.perm_iff_count.mpr
    intro j
    cases j with
    | inl i =>
      simp [dirs, β, γ, List.count_flatten, List.map_ofFn, List.count_replicate, List.sum_ofFn]
    | inr i =>
      simp [dirs, β, γ, List.count_flatten, List.map_ofFn, List.count_replicate, List.sum_ofFn]
  refine ⟨β, γ, fun f a b hf x ↦ ?_⟩
  rw [hpartial]
  have hlength (k' : ℕ) (hk : k' = k) :
      iteratedFDeriv ℝ k' (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ e (t (Fin.cast hk i))) =
        iteratedFDeriv ℝ k (fun z ↦ f (elementaryCover z a b)) x (fun i ↦ e (t i)) := by
    subst hk
    rfl
  change _ = iteratedFDeriv ℝ (dirs β γ).length (fun z ↦ f (elementaryCover z a b)) x
    (fun i ↦ e ((dirs β γ).get i))
  rw [← hlength _ List.length_ofFn]
  simpa only [List.get_ofFn] using iteratedFDeriv_apply_list_perm hf e hPerm x

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] in
/-- A point of the cover is the sum of its coordinates times the coordinate vectors. -/
theorem elementary_coord_repr (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin m ⊕ Fin n, Sum.elim (fun j ↦ v.1 j) (fun j ↦ v.2 j) j •
      Sum.elim (fun j ↦ ((EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin m)),
        (0 : EuclideanSpace ℝ (Fin n))))
        (fun j ↦ ((0 : EuclideanSpace ℝ (Fin m)),
          (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n)))) j = v := by
  have h1 := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v.1
  have h2 := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v.2
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h1 h2
  rw [Fintype.sum_sum_type]
  refine Prod.ext ?_ ?_
  · simpa [Prod.fst_sum] using h1
  · simpa [Prod.snd_sum] using h2

/-- The elementary Schwartz space is complete. -/
private theorem elementarySchwartz_complete : CompleteSpace (ElementarySchwartz m n r F) := by
  classical
  let E := ElementarySchwartz m n r F
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := Fin m ⊕ Fin n
  let e : J → X := Sum.elim
    (fun j ↦ ((EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin m)), 0))
    (fun j ↦ (0, (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))))
  let c (v : X) : J → ℝ := Sum.elim (fun j ↦ v.1 j) (fun j ↦ v.2 j)
  have hrepr (v : X) : ∑ j, c v j • e j = v := elementary_coord_repr v
  have hc (v : X) (j : J) : ‖c v j‖ ≤ ‖v‖ := by
    cases j with
    | inl j => exact (PiLp.norm_apply_le v.1 j).trans (norm_fst_le v)
    | inr j => exact (PiLp.norm_apply_le v.2 j).trans (norm_snd_le v)
  have hp : WithSeminorms (E := E) elementarySchwartzSeminorm := elementarySchwartz_withSeminorms
  have : FirstCountableTopology E := hp.firstCountableTopology
  have : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  -- Every continuous seminorm has uniformly small differences along the tail.
  have htail (q : Seminorm ℂ E) (hq : Continuous q) {ε : ℝ} (hε : 0 < ε) :
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, q (u i - u j) < ε := by
    have hU : {z : E × E | q (z.1 - z.2) < ε} ∈ uniformity E := by
      rw [uniformity_eq_comap_nhds_zero_swapped]
      have hV : {f | q f < ε} ∈ 𝓝 (0 : E) :=
        hq.continuousAt (x := 0) (Iio_mem_nhds (by simpa using hε))
      exact preimage_mem_comap hV
    obtain ⟨N, hN⟩ := cauchySeq_iff.mp hu _ hU
    exact ⟨N, fun i hi j hj ↦ hN i hi j hj⟩
  have hDsub (f g : E) (k : ℕ) (a : Fin r → ℤ) (b : F) (x : X) :
      iteratedFDeriv ℝ k (fun v ↦ (f - g).val (elementaryCover v a b)) x =
        iteratedFDeriv ℝ k (fun v ↦ f.val (elementaryCover v a b)) x -
        iteratedFDeriv ℝ k (fun v ↦ g.val (elementaryCover v a b)) x :=
    iteratedFDeriv_sub_apply ((f.property.1 a b).of_le (by simp)).contDiffAt
      ((g.property.1 a b).of_le (by simp)).contDiffAt
  have hsub (f g : E) β γ (x : X) a b :
      elementaryPartial (f - g).val β γ x a b =
        elementaryPartial f.val β γ x a b - elementaryPartial g.val β γ x a b := by
    dsimp only [elementaryPartial]
    rw [hDsub]
    rfl
  choose βs γs hcoord using fun (k : ℕ) (t : Fin k → J) ↦
    elementary_iteratedFDeriv_coord_eq (r := r) (F := F) k t
  let q (k : ℕ) : Seminorm ℂ E :=
    ∑ t : Fin k → J, elementarySchwartzSeminorm (0, βs k t, γs k t, 0)
  have hq (k : ℕ) : Continuous (q k) :=
    Seminorm.continuous_finsetSum fun t _ ↦ hp.continuous_seminorm _
  have hqapply (k : ℕ) (f : E) :
      q k f = ∑ t : Fin k → J, elementarySchwartzSeminorm (0, βs k t, γs k t, 0) f := by
    change FunLike.coeAddMonoidHom _ _ _
      (∑ t : Fin k → J, elementarySchwartzSeminorm (0, βs k t, γs k t, 0)) f = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hbound (f : E) (k : ℕ) (x : X) (a : Fin r → ℤ) (b : F) :
      ‖iteratedFDeriv ℝ k (fun z ↦ f.val (elementaryCover z a b)) x‖ ≤ q k f := by
    refine (norm_multilinear_le_sum_of_repr e c hrepr hc _).trans ?_
    rw [hqapply]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hcoord k t f.val a b (f.property.1 a b) x]
    simpa using monomial_partial_le_seminorm 0 (βs k t) (γs k t) 0 f x a b
  -- The iterated derivatives of each fibre converge uniformly.
  let d (j k : ℕ) (a : Fin r → ℤ) (b : F) (x : X) :=
    iteratedFDeriv ℝ k (fun z ↦ (u j).val (elementaryCover z a b)) x
  have hcauchy (k : ℕ) (a : Fin r → ℤ) (b : F) :
      UniformCauchySeqOn (fun j ↦ d j k a b) atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := htail (q k) (hq k) hε
    refine ⟨N, fun i hi j hj x _ ↦ ?_⟩
    rw [dist_eq_norm]
    exact ((hDsub (u i) (u j) k a b x).symm ▸ hbound (u i - u j) k x a b).trans_lt
      (hN i hi j hj)
  have _ (k : ℕ) : CompleteSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ X) ℂ) :=
    ContinuousMultilinearMap.instCompleteSpace
  choose p hpt using fun (k : ℕ) (a : Fin r → ℤ) (b : F) (x : X) ↦
    cauchySeq_tendsto_of_complete ((hcauchy k a b).cauchySeq (mem_univ x))
  have huni (k : ℕ) (a : Fin r → ℤ) (b : F) :
      TendstoUniformly (fun j ↦ d j k a b) (p k a b) atTop :=
    tendstoUniformlyOn_univ.mp ((hcauchy k a b).tendstoUniformlyOn_of_tendsto
      fun x _ ↦ hpt k a b x)
  -- The limits form the Taylor series of their zeroth term.
  let G (a : Fin r → ℤ) (b : F) (x : X) : ℂ := (p 0 a b x).curry0
  have hseries (a : Fin r → ℤ) (b : F) :
      HasFTaylorSeriesUpTo ∞ (G a b) (fun x k ↦ p k a b x) := by
    refine ⟨fun _ ↦ rfl, ?_, ?_⟩
    · intro k hk x
      refine hasFDerivAt_of_tendstoUniformly
        (f' := fun j x ↦ (d j (k + 1) a b x).curryLeft)
        (g' := fun x ↦ (p (k + 1) a b x).curryLeft) ?_ ?_ (fun y ↦ hpt k a b y) x
      · let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ X) ℂ
        exact curry.isometry.uniformContinuous.comp_tendstoUniformly (huni (k + 1) a b)
      · intro j y
        exact ((u j).property.1 a b).ftaylorSeries.fderiv k hk y
    · intro k hk
      exact (huni k a b).continuous (Eventually.of_forall fun j ↦
        ((u j).property.1 a b).ftaylorSeries.cont k hk).frequently
  -- The pointwise limit on the group.
  let lim (y : ElementaryLieGroup m n r F) : ℂ := limUnder atTop (fun j ↦ (u j).val y)
  have hG (x : X) (a : Fin r → ℤ) (b : F) : lim (elementaryCover x a b) = G a b x := by
    have h : Tendsto (fun j ↦ (u j).val (elementaryCover x a b)) atTop (𝓝 (G a b x)) := by
      have hc := ((continuousMultilinearCurryFin0 ℝ X ℂ).continuous.tendsto _).comp
        (hpt 0 a b x)
      refine hc.congr fun j ↦ ?_
      exact ((u j).property.1 a b).ftaylorSeries.zero_eq x
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, h⟩) h
  have hGfun (a : Fin r → ℤ) (b : F) : (fun x ↦ lim (elementaryCover x a b)) = G a b :=
    funext fun x ↦ hG x a b
  have heq (k : ℕ) (a : Fin r → ℤ) (b : F) (x : X) :
      p k a b x = iteratedFDeriv ℝ k (fun z ↦ lim (elementaryCover z a b)) x := by
    rw [hGfun]
    exact (hseries a b).eq_iteratedFDeriv (by simp) x
  have hconv (β : Fin m → ℕ) (γ : Fin n → ℕ) (x : X) (a : Fin r → ℤ) (b : F) :
      Tendsto (fun j ↦ elementaryPartial (u j).val β γ x a b) atTop
        (𝓝 (elementaryPartial lim β γ x a b)) := by
    dsimp only [elementaryPartial]
    rw [← heq]
    exact ((ContinuousMultilinearMap.apply ℝ _ ℂ _).continuous.tendsto _).comp (hpt _ a b x)
  let w (i : ElementarySchwartzIndex m n r) (x : X) (a : Fin r → ℤ) : ℂ :=
    (∏ k, (x.1 k : ℂ) ^ i.1 k) * (∏ k, (a k : ℂ) ^ i.2.2.2 k)
  have hclose (i : ElementarySchwartzIndex m n r) {ε : ℝ} (hε : 0 < ε) :
      ∃ N, ∀ j ≥ N, ∀ x a b, ‖w i x a * (elementaryPartial (u j).val i.2.1 i.2.2.1 x a b -
        elementaryPartial lim i.2.1 i.2.2.1 x a b)‖ ≤ ε := by
    obtain ⟨N, hN⟩ := htail (elementarySchwartzSeminorm i) (hp.continuous_seminorm i) hε
    refine ⟨N, fun j hj x a b ↦ le_of_tendsto
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (hconv _ _ x a b))).norm) ?_⟩
    filter_upwards [eventually_ge_atTop N] with l hl
    rw [← hsub]
    exact (monomial_partial_le_seminorm i.1 i.2.1 i.2.2.1 i.2.2.2 (u j - u l) x a b).trans
      (hN j hj l hl).le
  have hmem : lim ∈ elementarySchwartzSubmodule m n r F := by
    refine ⟨fun a b ↦ (hGfun a b).symm ▸ (hseries a b).contDiff, fun i ↦ ?_⟩
    obtain ⟨N, hN⟩ := hclose i one_pos
    refine lt_of_le_of_lt (b := ENNReal.ofReal (elementarySchwartzSeminorm i (u N) + 1)) ?_
      ENNReal.ofReal_lt_top
    refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    apply ENNReal.ofReal_le_ofReal
    have hsplit : w i x a * elementaryPartial lim i.2.1 i.2.2.1 x a b =
        w i x a * elementaryPartial (u N).val i.2.1 i.2.2.1 x a b -
          w i x a * (elementaryPartial (u N).val i.2.1 i.2.2.1 x a b -
            elementaryPartial lim i.2.1 i.2.2.1 x a b) := by ring
    change ‖w i x a * elementaryPartial lim i.2.1 i.2.2.1 x a b‖ ≤ _
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add
      (monomial_partial_le_seminorm i.1 i.2.1 i.2.2.1 i.2.2.2 (u N) x a b) (hN N le_rfl x a b))
  let fE : E := (⟨lim, hmem⟩ : elementarySchwartzSubmodule m n r F)
  refine ⟨fE, (hp.tendsto_nhds_atTop u fE).mpr fun i ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hclose i (half_pos hε)
  refine ⟨N, fun j hj ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  change (elementarySchwartzBound (u j - fE).val i).toReal ≤ ε / 2
  apply ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
  refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
  apply ENNReal.ofReal_le_ofReal
  rw [hsub]
  exact hN j hj x a b

/-- Paper: Lemma D.1.3.5(2), p. 991. The elementary Schwartz space is Fréchet. -/
theorem elementarySchwartz_isFrechet : IsFrechetTVS (ElementarySchwartz m n r F) := by
  have hp : WithSeminorms (E := ElementarySchwartz m n r F) elementarySchwartzSeminorm :=
    elementarySchwartz_withSeminorms
  have : FirstCountableTopology (ElementarySchwartz m n r F) := hp.firstCountableTopology
  have : (uniformity (ElementarySchwartz m n r F)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have : T2Space (ElementarySchwartz m n r F) := elementarySchwartz_t2
  exact ⟨inferInstance, inferInstance, UniformSpace.metrizableSpace, elementarySchwartz_complete⟩

end Elementary

section ElementarySchwartzNuclearity

universe v

/-- The product of the one-dimensional summable lattice weights is summable
over every finite product of integer lattices. -/
theorem summable_lattice_product {J : Type*} [Fintype J] :
    Summable (fun k : J → ℤ ↦ ∏ j, (1 + (k j : ℝ)^2)⁻¹) := by
  classical
  have h₁ : Summable (fun k : ℤ ↦ (1 + (k : ℝ)^2)⁻¹) := by
    have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by norm_num)
    apply (summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) (f := fun k : ℤ ↦ if k = 0 then (1:ℝ) else 0)
      (by simp)).add h |>.of_nonneg_of_le (fun _ ↦ by positivity)
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · simp only [ite_eq_right hk, zero_add, one_div]
      exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)) (by linarith)
  have hFin (n : ℕ) : Summable (fun k : Fin n → ℤ ↦ ∏ i, (1 + (k i : ℝ)^2)⁻¹) := by
    induction n with
    | zero => exact .of_finite
    | succ n ih =>
      have h := h₁.mul_of_nonneg ih (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      apply (Fin.consEquiv (fun _ : Fin (n+1) ↦ ℤ)).summable_iff.mp
      simpa [Function.comp_def, Fin.prod_univ_succ, mul_comm] using h
  let e := Fintype.equivFin J
  let t := Equiv.arrowCongr e (Equiv.refl ℤ)
  apply (t.summable_iff.mpr (hFin (Fintype.card J))).congr
  intro k
  change (∏ i, (1 + (k (e.symm i) : ℝ)^2)⁻¹) = _
  exact e.symm.prod_comp (fun i ↦ (1 + (k i : ℝ)^2)⁻¹)

private def schwartzCubeWeight {J : Type*} [Fintype J] (d : J → ℕ) (k : J → ℤ) : ℝ :=
  ∏ j, ((2 * (1 + (k j : ℝ)^2))^(d j) * (1 + (k j : ℝ)^2))

private def schwartzCubePolynomial {J : Type*} [Fintype J] (d : J → ℕ) : MvPolynomial J ℂ :=
  ∏ j, (8 * (1 + MvPolynomial.X j ^ 2))^(d j + 1)

/-- A single positive polynomial controls the lattice weight throughout the unit cube. -/
private theorem schwartzCubeWeight_le {J : Type*} [Fintype J] (d : J → ℕ) (k : J → ℤ)
    (x : J → ℝ) (hx : ∀ j, (k j : ℝ) ≤ x j ∧ x j ≤ k j + 1) :
    schwartzCubeWeight d k ≤ ‖MvPolynomial.eval (fun j ↦ (x j : ℂ)) (schwartzCubePolynomial d)‖ := by
  unfold schwartzCubeWeight schwartzCubePolynomial
  rw [map_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun j _ ↦ by positivity) (fun j _ ↦ ?_)
  have hpos : 0 ≤ 8 * (1 + x j ^ 2) := by positivity
  have he : MvPolynomial.eval (fun j ↦ (x j : ℂ)) (8 * (1 + MvPolynomial.X j ^ 2)) =
      ((8 * (1 + x j ^ 2) : ℝ) : ℂ) := by simp
  rw [map_pow, he, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos, pow_succ]
  have hsmall : (k j : ℝ)^2 ≤ 2*x j^2 + 2 := by
    have hl := mul_nonneg (sub_nonneg.mpr (hx j).1) (sub_nonneg.mpr (hx j).2)
    nlinarith [sq_nonneg (x j - ((k j : ℝ) - x j))]
  have h₁ : 0 ≤ 2 * (1 + (k j : ℝ)^2) := by positivity
  have h₂ : 2 * (1+(k j : ℝ)^2) ≤ 8*(1+x j^2) := by linarith [sq_nonneg (x j)]
  exact mul_le_mul (pow_le_pow_left₀ h₁ h₂ (d j)) (by linarith [sq_nonneg (k j : ℝ)]) (by exact add_nonneg zero_le_one (sq_nonneg (k j : ℝ))) (pow_nonneg hpos _)

/-- Multiplying by a coordinate monomial spends only the polynomial part of the
weight, leaving a summable factor on the cube labels. -/
private theorem schwartzCube_monomial_weight {J : Type*} [Fintype J] (d : J → ℕ) (k : J → ℤ)
    (x : J → ℝ) (hx : ∀ j, (k j : ℝ) ≤ x j ∧ x j ≤ k j + 1) :
    (∏ j, |x j|^d j) ≤ (∏ j, (1 + (k j : ℝ)^2)⁻¹) * schwartzCubeWeight d k := by
  rw [schwartzCubeWeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ ?_)
  rw [mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
  apply pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
  · linarith [(hx j).1, sq_nonneg ((k j : ℝ)+1), sq_nonneg (k j : ℝ)]
  · linarith [(hx j).2, sq_nonneg ((k j : ℝ)-1), sq_nonneg (k j : ℝ)]

/-- Evaluation of a higher derivative on fixed vectors is a fixed finite
linear combination of coordinate partials. -/
theorem elementary_iterated_expansion {m n r k : ℕ} {F : Type*}
    (v : Fin k → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ∃ (s : Finset ((Fin m → ℕ) × (Fin n → ℕ))) (c : ((Fin m → ℕ) × (Fin n → ℕ)) → ℝ),
      ∀ (f : ElementaryLieGroup m n r F → ℂ) a b,
      ContDiff ℝ ∞ (fun x ↦ f (elementaryCover x a b)) → ∀ x,
        iteratedFDeriv ℝ k (fun z ↦ f (elementaryCover z a b)) x v =
          ∑ p ∈ s, c p • elementaryPartial f p.1 p.2 x a b := by
  classical
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let J := Fin m ⊕ Fin n
  let B : Module.Basis J ℝ X :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let dirs (b : Fin m → ℕ) (g : Fin n → ℕ) : List J :=
    (List.ofFn fun i ↦ List.replicate (b i) (Sum.inl i)).flatten ++
      (List.ofFn fun i ↦ List.replicate (g i) (Sum.inr i)).flatten
  have hdirs (b : Fin m → ℕ) (g : Fin n → ℕ) :
      (dirs b g).map B =
        (List.ofFn fun i ↦ List.replicate (b i) (EuclideanSpace.single i 1, 0)).flatten ++
        (List.ofFn fun i ↦ List.replicate (g i) (0, EuclideanSpace.single i 1)).flatten := by
    have hInl (i : Fin m) : B (.inl i) = (EuclideanSpace.single i 1, 0) := by
      dsimp only [B]
      rw [Module.Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, LinearMap.inl_apply]
    have hInr (i : Fin n) : B (.inr i) = (0, EuclideanSpace.single i 1) := by
      dsimp only [B]
      rw [Module.Basis.prod_apply]
      simp only [Sum.elim_inr, Function.comp_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, LinearMap.inr_apply]
    simp only [dirs, List.map_append, List.map_flatten, List.map_ofFn, Function.comp_def,
      List.map_replicate, hInl, hInr]
  have hpartial (f : ElementaryLieGroup m n r F → ℂ) (a : Fin r → ℤ) (b : F)
      (d : Fin m → ℕ) (e : Fin n → ℕ) (x : X) :
      elementaryPartial f d e x a b =
        iteratedFDeriv ℝ (dirs d e).length (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ B ((dirs d e).get i)) := by
    dsimp only [elementaryPartial]
    rw [← hdirs d e]
    have hlength (k : ℕ) (hk : k = (dirs d e).length) :
        iteratedFDeriv ℝ k (fun z ↦ f (elementaryCover z a b)) x
          (fun i ↦ B ((dirs d e).get (Fin.cast hk i))) =
          iteratedFDeriv ℝ (dirs d e).length (fun z ↦ f (elementaryCover z a b)) x
            (fun i ↦ B ((dirs d e).get i)) := by
      subst k
      rfl
    have hlen : ((dirs d e).map B).length = (dirs d e).length := List.length_map B
    have hget : ((dirs d e).map B).get =
        fun i ↦ B ((dirs d e).get (Fin.cast hlen i)) := by
      funext i
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    rw [hget]
    exact hlength _ hlen
  let T := Fin k → J
  let indices (t : T) : (Fin m → ℕ) × (Fin n → ℕ) :=
    (fun i ↦ (List.ofFn t).count (.inl i), fun j ↦ (List.ofFn t).count (.inr j))
  let coeff (t : T) := ∏ i, B.repr (v i) (t i)
  let s := Finset.univ.image indices
  refine ⟨s, fun p ↦ ∑ t ∈ Finset.univ.filter (fun t ↦ indices t = p), coeff t, ?_⟩
  intro f a' b' hf x
  let f₀ : X → ℂ := fun z ↦ f (elementaryCover z a' b')
  let D := iteratedFDeriv ℝ k f₀ x
  have hPerm (t : T) : (List.ofFn t).Perm (dirs (indices t).1 (indices t).2) := by
    apply List.perm_iff_count.mpr
    intro j
    cases j with
    | inl i =>
      simp [dirs, indices, List.count_flatten, List.map_ofFn, List.count_replicate, List.sum_ofFn]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact ite_eq_right (fun h ↦ hj (Sum.inl.inj h))
      · simp
    | inr i =>
      simp [dirs, indices, List.count_flatten, List.map_ofFn, List.count_replicate, List.sum_ofFn]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        exact ite_eq_right (fun h ↦ hj (Sum.inr.inj h))
      · simp
  have hterm (t : T) : D (fun i ↦ B (t i)) =
      elementaryPartial f (indices t).1 (indices t).2 x a' b' := by
    rw [hpartial]
    have hlength (n : ℕ) (hk : n = k) :
        iteratedFDeriv ℝ n f₀ x (fun i ↦ B (t (Fin.cast hk i))) =
          D (fun i ↦ B (t i)) := by
      subst n
      rfl
    rw [← hlength _ List.length_ofFn]
    simpa only [f₀, List.get_ofFn] using
      iteratedFDeriv_apply_list_perm hf B (hPerm t) x
  change D.toMultilinearMap v = _
  conv_lhs => rw [show v = (fun i ↦ ∑ j, B.repr (v i) j • B j) from
    funext fun i ↦ (B.sum_repr (v i)).symm]
  rw [D.toMultilinearMap.map_sum]
  simp_rw [D.toMultilinearMap.map_smul_univ, ContinuousMultilinearMap.coe_coe,
    hterm, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (t := s)
    (fun t _ ↦ Finset.mem_image_of_mem indices (Finset.mem_univ t))]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  rw [(Finset.mem_filter.mp ht).2]
  rfl

/-- Choosing the opposite phase at each value of a functional realizes the sum
of their norms as the norm of one signed sum. -/
private theorem sum_norm_linear_signed {E : Type*} [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] ℂ) {n : ℕ} (f : Fin n → E) :
    ∃ c : Fin n → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ ∑ i, ‖L (f i)‖ = ‖L (∑ i, c i • f i)‖ := by
  let c (i) : ℂ := (‖L (f i)‖ : ℂ) / L (f i)
  have hc (i) : ‖c i‖ ≤ 1 := by
    change ‖(‖L (f i)‖ : ℂ) / L (f i)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have he (i) : c i * L (f i) = (‖L (f i)‖ : ℂ) := by
    by_cases h : L (f i) = 0
    · simp [c,h]
    · exact div_mul_cancel₀ _ h
  refine ⟨c,hc,?_⟩
  simp only [map_sum, map_smul, smul_eq_mul, he, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]

/-- Each polynomially weighted directional derivative admits a neighborhood
bound for the sum of absolute evaluations at a common point. -/
private theorem elementary_signed_point_bound {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (p : MvPolynomial (Fin m ⊕ Fin r) ℂ)
    (v : List (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    ∃ U ∈ 𝓝 (0 : ElementarySchwartz m n r F), ∀ (N : ℕ) (f : Fin N → ElementarySchwartz m n r F),
      (∀ c : Fin N → ℂ, (∀ i, ‖c i‖ ≤ 1) → ∑ i, c i • f i ∈ U) →
      ∀ x a b, ‖MvPolynomial.eval (Sum.elim (fun i ↦ (x.1 i : ℂ)) (fun j ↦ (a j : ℂ))) p‖ *
        ∑ i, ‖listDerivative (fun y ↦ f i (elementaryCover y a b)) v x‖ ≤ 1 := by
  classical
  let E := ElementarySchwartz m n r F
  obtain ⟨T, c, hT⟩ := elementary_iterated_expansion (r := r) (F := F) v.get
  choose q hq hqp using fun t : (Fin m → ℕ) × (Fin n → ℕ) ↦
    elementarySchwartz_polynomial_weight_continuous_seminorm (F := F) p t.1 t.2
  let Q : Seminorm ℂ E := ∑ t ∈ T, ‖c t‖₊ • q t
  have hQ : Continuous Q := Seminorm.continuous_finsetSum fun t _ ↦ (hq t).const_smul _
  refine ⟨Q.ball 0 1, Q.ball_mem_nhds hQ zero_lt_one, fun N f hcomb x a b ↦ ?_⟩
  let w := MvPolynomial.eval (Sum.elim (fun i ↦ (x.1 i : ℂ)) (fun j ↦ (a j : ℂ))) p
  choose L hL using fun t : (Fin m → ℕ) × (Fin n → ℕ) ↦
    elementaryPartial_evaluation_continuousLinear (F := F) t.1 t.2 x a b
  let D : E →ₗ[ℂ] ℂ := ∑ t ∈ T, (c t : ℂ) • (L t).toLinearMap
  have hD (s : E) : D s = listDerivative (fun y ↦ s (elementaryCover y a b)) v x := by
    rw [listDerivative, hT s.val a b (s.property.1 a b) x]
    simp [D, hL, Complex.real_smul]
  have hle (s : E) : ‖w‖ * ‖D s‖ ≤ Q s := by
    have hqv (t) : ‖w‖ * ‖L t s‖ ≤ q t s := by
      rw [hL]
      apply (ENNReal.ofReal_le_ofReal_iff (apply_nonneg _ _)).mp
      rw [hqp]
      exact le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le b le_rfl))
    change _ ≤ FunLike.coeAddMonoidHom _ _ _ (∑ t ∈ T, ‖c t‖₊ • q t) s
    rw [map_sum, Finset.sum_apply]
    simp only [D, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg w)).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [norm_smul, Complex.norm_real, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hqv t) (norm_nonneg _)
  obtain ⟨c', hc', hsum⟩ := sum_norm_linear_signed D f
  change ‖w‖ * _ ≤ _
  simp_rw [← hD, hsum]
  exact (hle _).trans (Q.mem_ball_zero.mp (hcomb c' hc')).le

/-- Assemble the real and torus coordinates of one unit cube. -/
private def schwartzCubeMap (m n : ℕ) : ((Fin m ⊕ Fin n) → ℝ) →L[ℝ]
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  let getR := ContinuousLinearMap.pi (fun i : Fin m ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin n ↦ ℝ) (.inl i))
  let getT := ContinuousLinearMap.pi (fun j : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ⊕ Fin n ↦ ℝ) (.inr j))
  (((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap).comp getR).prod
    (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).comp getT)

private def schwartzCubeOrigin {m n r : ℕ} (k : (Fin m ⊕ Fin r) → ℤ) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (WithLp.toLp 2 (fun i ↦ (k (.inl i) : ℝ)),0)

/-- On each real cube and lattice fibre a fixed extra polynomial weight
controls the sum of mixed partials even at independently chosen points. -/
private theorem elementary_signed_cube_bound {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (d : (Fin m ⊕ Fin r) → ℕ) (v : List (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    ∃ U ∈ 𝓝 (0 : ElementarySchwartz m n r F), ∀ (N : ℕ) (f : Fin N → ElementarySchwartz m n r F),
      (∀ c : Fin N → ℂ, (∀ i, ‖c i‖ ≤ 1) → ∑ i, c i • f i ∈ U) →
      ∀ (k : (Fin m ⊕ Fin r) → ℤ) b (u : Fin N → (Fin m ⊕ Fin n) → ℝ), (∀ i j, u i j ∈ Icc 0 1) →
      ∑ i, ‖listDerivative (fun x ↦ f i (elementaryCover x (fun j ↦ k (.inr j)) b)) v
        (schwartzCubeOrigin k + schwartzCubeMap m n (u i))‖ ≤ 2^Fintype.card (Fin m ⊕ Fin n) / schwartzCubeWeight d k := by
  classical
  let J := Fin m ⊕ Fin n
  let A := schwartzCubeMap m n
  let p := schwartzCubePolynomial d
  choose U hU he using fun l : List J ↦ elementary_signed_point_bound (F := F) p (l.map (fun j ↦ A (Pi.single j 1)) ++ v)
  let T := {l : List J | l.length ≤ Fintype.card J}
  refine ⟨⋂ l ∈ T, U l, (Filter.biInter_mem (List.finite_length_le J _)).mpr fun l _ ↦ hU l, fun N f hc k b u hu ↦ ?_⟩
  let origin := schwartzCubeOrigin (n := n) k
  let z (j : Fin r) := k (.inr j)
  have hW : 0 < schwartzCubeWeight d k := Finset.prod_pos fun _ _ ↦ by positivity
  rw [div_eq_mul_inv]
  apply sum_norm_of_cube_bounds A origin _ (fun i ↦ (f i).property.1 z b) v _ _ u hu
  intro l hl x hx
  let y := origin + A x
  let coord := Sum.elim (fun i : Fin m ↦ y.1 i) (fun j : Fin r ↦ (z j : ℝ))
  have hcoord (j) : (k j : ℝ) ≤ coord j ∧ coord j ≤ k j + 1 := by
    cases j with
    | inl i =>
      change (k (.inl i) : ℝ) ≤ (k (.inl i) : ℝ) + x (.inl i) ∧ (k (.inl i) : ℝ) + x (.inl i) ≤ k (.inl i) + 1
      constructor <;> linarith [(hx (.inl i)).1,(hx (.inl i)).2]
    | inr j => change (k (.inr j) : ℝ) ≤ k (.inr j) ∧ (k (.inr j) : ℝ) ≤ k (.inr j) + 1; exact ⟨le_rfl, by linarith⟩
  have hC := he l N f (fun c hc' ↦ mem_iInter₂.mp (hc c hc') l hl) y z b
  have hw := schwartzCubeWeight_le d k coord hcoord
  have hz : (fun j ↦ (coord j : ℂ)) = Sum.elim (fun i ↦ (y.1 i : ℂ)) (fun j ↦ (z j : ℂ)) := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact Complex.ofReal_intCast _
  rw [hz] at hw
  rw [← mul_one (schwartzCubeWeight d k)⁻¹]
  apply (le_inv_mul_iff₀ hW).mpr
  exact (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans hC

/-- Each elementary seminorm can be estimated at one lifted point up to a
factor of two. The zero seminorm value permits any point. -/
private theorem elementary_some_weighted_value {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (i : ElementarySchwartzIndex m n r) (f : ElementarySchwartz m n r F) :
    ∃ x a b, elementarySchwartzSeminorm i f ≤ 2 * ‖((∏ j, (x.1 j : ℂ)^i.1 j) *
      (∏ j, (a j : ℂ)^i.2.2.2 j)) * elementaryPartial f i.2.1 i.2.2.1 x a b‖ := by
  let q := elementarySchwartzSeminorm i f
  by_cases h : q = 0
  · refine ⟨0,0,0,?_⟩
    change q ≤ _
    rw [h]
    positivity
  by_contra! hu
  have hle : elementarySchwartzBound f.val i ≤ ENNReal.ofReal (q/2) := by
    refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), mul_comm]
    exact (hu x a b).le
  have hq := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hqpos : 0 ≤ q / 2 := div_nonneg (apply_nonneg _ _) (by norm_num)
  rw [ENNReal.toReal_ofReal hqpos] at hq
  change q ≤ q / 2 at hq
  exact h (le_antisymm (by linarith) (apply_nonneg _ _))

/-- Regroup a finite sum by labels and dominate it by a summable majorant. -/
private theorem sum_le_tsum_of_label {N : ℕ} {T : Type*} [DecidableEq T] (label : Fin N → T) (f : Fin N → ℝ)
    (g : T → ℝ) (hg : Summable g) (hpos : ∀ t, 0 ≤ g t)
    (h : ∀ t, ∑ i ∈ Finset.univ.filter (fun i ↦ label i = t), f i ≤ g t) :
    ∑ i, f i ≤ ∑' t, g t := by
  classical
  let S := Finset.univ.image label
  rw [← Finset.sum_fiberwise_of_maps_to (t := S) (fun i hi ↦ Finset.mem_image_of_mem label hi)]
  exact (Finset.sum_le_sum fun t _ ↦ h t).trans (hg.sum_le_tsum S (fun t _ ↦ hpos t))

/-- Each seminorm of an elementary Schwartz space satisfies the absolute
summability estimate on a suitable neighborhood of signed sums. -/
private theorem elementary_seminorm_signed_bound {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (idx : ElementarySchwartzIndex m n r) :
    ∃ U ∈ 𝓝 (0 : ElementarySchwartz m n r F), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (f : Fin N → ElementarySchwartz m n r F),
        (∀ c : Fin N → ℂ, (∀ i, ‖c i‖ ≤ 1) → ∑ i, c i • f i ∈ U) →
          ∑ i, elementarySchwartzSeminorm idx (f i) ≤ C := by
  classical
  let J := Fin m ⊕ Fin n
  let K := Fin m ⊕ Fin r
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let d : K → ℕ := Sum.elim idx.1 idx.2.2.2
  let v : List X := (List.ofFn fun j ↦ List.replicate (idx.2.1 j) (EuclideanSpace.single j 1,0)).flatten ++
    (List.ofFn fun j ↦ List.replicate (idx.2.2.1 j) (0,EuclideanSpace.single j 1)).flatten
  let dec (k : K → ℤ) := ∏ j, (1 + (k j : ℝ)^2)⁻¹
  have hdec : Summable dec := summable_lattice_product
  have hdec0 (k) : 0 ≤ dec k := Finset.prod_nonneg fun _ _ ↦ by positivity
  let B : ℝ := 2^Fintype.card J
  let g (w : (K → ℤ) × F) := (2*B) * dec w.1
  have hg : Summable g := by
    have hs := hdec.mul_of_nonneg (show Summable (fun _ : F ↦ (1:ℝ)) from .of_finite) hdec0 (fun _ ↦ zero_le_one)
    simpa only [g,mul_one] using hs.mul_left (2*B)
  have hpos (w) : 0 ≤ g w := mul_nonneg (by positivity) (hdec0 w.1)
  obtain ⟨U,hU,hC⟩ := elementary_signed_cube_bound (F := F) d v
  refine ⟨U,hU,∑' w, g w, tsum_nonneg hpos, fun N f hc ↦ ?_⟩
  choose x a b hv using fun i ↦ elementary_some_weighted_value idx (f i)
  let k (i : Fin N) : K → ℤ := Sum.elim (fun j ↦ ⌊(x i).1 j⌋) (a i)
  let u (i : Fin N) : J → ℝ := Sum.elim (fun j ↦ Int.fract ((x i).1 j)) (fun j ↦ Int.fract ((x i).2 j))
  have hu (i j) : u i j ∈ Icc 0 1 := by
    cases j <;> exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  let y (i : Fin N) := schwartzCubeOrigin (n := n) (k i) + schwartzCubeMap m n (u i)
  have hyR (i j) : (y i).1 j = (x i).1 j := by
    change (⌊(x i).1 j⌋ : ℝ) + Int.fract ((x i).1 j) = _
    exact Int.floor_add_fract _
  have hycover (i) : elementaryCover (x i) (a i) (b i) = elementaryCover (y i) (a i) (b i) := by
    refine Prod.ext (by ext j; exact (hyR i j).symm) (Prod.ext (funext fun j ↦ ?_) rfl)
    change (((x i).2 j : ℝ) : AddCircle (1:ℝ)) = ((0 + Int.fract ((x i).2 j) : ℝ) : AddCircle (1:ℝ))
    simp
  let D (w : (K → ℤ) × F) (i : Fin N) := ‖listDerivative
    (fun t ↦ f i (elementaryCover t (fun j ↦ w.1 (.inr j)) w.2)) v
    (schwartzCubeOrigin w.1 + schwartzCubeMap m n (u i))‖
  let label (i : Fin N) := (k i,b i)
  have htest (i) : elementarySchwartzSeminorm idx (f i) ≤ 2 * (dec (k i) * schwartzCubeWeight d (k i)) * D (label i) i := by
    have hpartial := (elementaryPartial_descends (f i).val idx.2.1 idx.2.2.1 (a i) (b i)
      ((f i).property.1 (a i) (b i))).2 _ _ (hycover i)
    have hmul : ‖(∏ j, ((x i).1 j : ℂ)^idx.1 j) * (∏ j, (a i j : ℂ)^idx.2.2.2 j)‖ ≤
        dec (k i) * schwartzCubeWeight d (k i) := by
      let z : K → ℝ := Sum.elim (fun j ↦ (x i).1 j) (fun j ↦ (a i j : ℝ))
      have hz (j) : (k i j : ℝ) ≤ z j ∧ z j ≤ k i j + 1 := by
        cases j with
        | inl j => exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
        | inr j => exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
      have h := schwartzCube_monomial_weight d (k i) z hz
      rw [Fintype.prod_sum_type] at h
      simpa [norm_mul, norm_prod, norm_pow, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, d,z,dec] using h
    have hv' := hv i
    change elementarySchwartzSeminorm idx (f i) ≤ 2 * ‖_ * elementaryPartial (f i).val idx.2.1 idx.2.2.1 (x i) (a i) (b i)‖ at hv'
    rw [norm_mul, hpartial, ← mul_assoc] at hv'
    exact hv'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (norm_nonneg _))
  refine sum_le_tsum_of_label label _ g hg hpos (fun w ↦ ?_)
  let S := Finset.univ.filter (fun i ↦ label i = w)
  have hW : 0 < schwartzCubeWeight d w.1 := Finset.prod_pos fun _ _ ↦ by positivity
  have hle : ∑ i ∈ S, elementarySchwartzSeminorm idx (f i) ≤ ∑ i ∈ S, (2*(dec w.1 * schwartzCubeWeight d w.1)) * D w i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have he := (Finset.mem_filter.mp hi).2
    have hk : k i = w.1 := congrArg Prod.fst he
    calc
      _ ≤ 2 * (dec (k i) * schwartzCubeWeight d (k i)) * D (label i) i := htest i
      _ = _ := congrArg₂ (· * ·) (congrArg (fun k ↦ 2 * (dec k * schwartzCubeWeight d k)) hk) (congrArg (fun w ↦ D w i) he)
  rw [← Finset.mul_sum] at hle
  have hnn : 0 ≤ 2 * (dec w.1 * schwartzCubeWeight d w.1) := mul_nonneg (by norm_num) (mul_nonneg (hdec0 _) hW.le)
  have hsub : ∑ i ∈ S, D w i ≤ ∑ i, D w i := Finset.sum_le_univ_sum_of_nonneg fun i ↦ norm_nonneg _
  refine hle.trans ((mul_le_mul_of_nonneg_left hsub hnn).trans ?_)
  have hs : ∑ i, D w i ≤ B / schwartzCubeWeight d w.1 := hC N f hc w.1 w.2 u hu
  refine (mul_le_mul_of_nonneg_left hs hnn).trans_eq ?_
  change _ = 2 * B * dec w.1
  field_simp

/-- It suffices to check the signed-sum criterion on a generating family of
seminorms: the bounds are stable under sums, nonnegative multiples and domination. -/
private theorem nuclear_of_generating_signed_bounds {E I : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] [PolynormableSpace ℂ E] (p : I → Seminorm ℂ E)
    (hp : WithSeminorms p) (h : ∀ i, ∃ U ∈ 𝓝 (0 : E), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (f : Fin N → E), (∀ c : Fin N → ℂ, (∀ i, ‖c i‖ ≤ 1) → ∑ i, c i • f i ∈ U) →
        ∑ j, p i (f j) ≤ C) : IsNuclearTVS.{v} E := by
  let P (q : Seminorm ℂ E) := ∃ U ∈ 𝓝 (0 : E), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (f : Fin N → E), (∀ c : Fin N → ℂ, (∀ i, ‖c i‖ ≤ 1) → ∑ i, c i • f i ∈ U) →
        ∑ j, q (f j) ≤ C
  apply isNuclearTVS_of_signedSum_bound
  intro q hq
  apply hp.induction_add_of_continuous (motive := P) h _ _ _ _ hq
  · exact ⟨univ,univ_mem,0,le_rfl,by simp⟩
  · intro p q hp hq
    obtain ⟨U,hU,C,hC,hu⟩ := hp
    obtain ⟨V,hV,D,hD,hv⟩ := hq
    refine ⟨U ∩ V,inter_mem hU hV,C+D,add_nonneg hC hD,fun N f h ↦ ?_⟩
    simpa only [add_apply, Finset.sum_add_distrib] using add_le_add
      (hu N f fun c hc ↦ (h c hc).1) (hv N f fun c hc ↦ (h c hc).2)
  · rintro p q hp ⟨U,hU,C,hC,h⟩
    exact ⟨U,hU,C,hC,fun N f hc ↦ (Finset.sum_le_sum (fun i _ ↦ hp (f i))).trans (h N f hc)⟩
  · rintro p t ⟨U,hU,C,hC,h⟩
    refine ⟨U,hU,t*C,mul_nonneg t.property hC,fun N f hc ↦ ?_⟩
    change (∑ j, (t : ℝ) * p (f j)) ≤ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h N f hc) t.property

/-- Paper: Lemma D.1.3.7(3), p. 992. The Schwartz space of an elementary abelian
Lie group is nuclear. -/
theorem elementarySchwartz_nuclear_of_finite {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] [Finite F] :
    IsNuclearTVS.{v} (ElementarySchwartz m n r F) := by
  let : T2Space (ElementarySchwartz m n r F) := elementarySchwartz_t2
  exact nuclear_of_generating_signed_bounds elementarySchwartzSeminorm elementarySchwartz_withSeminorms
    elementary_seminorm_signed_bound

end ElementarySchwartzNuclearity

section ElementaryTensor

variable {m n r : ℕ} {F : Type*}

/-- Paper: (D.1.3.17), p. 992. The j-th bound on a sequence is its absolute sum
with weight `(1 + |a|)^j`, where the integer lattice inherits the Euclidean length. -/
def rapidDecaySequenceBound (j : ℕ) (s : (Fin r → ℤ) → ℂ) : ℝ≥0∞ :=
  ∑' a : Fin r → ℤ,
    (1 + (‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : EuclideanSpace ℝ (Fin r))‖₊ : ℝ≥0∞)) ^ j *
      (‖s a‖₊ : ℝ≥0∞)

/-- Paper: (D.1.3.17), p. 992. On a point mass at the origin the weighted sum
is the norm of the mass, for every weight. -/
theorem rapidDecaySequenceBound_singleton_zero (j : ℕ) (c : ℂ) :
    rapidDecaySequenceBound (r := r) j (({0} : Set (Fin r → ℤ)).indicator (fun _ ↦ c)) =
      (‖c‖₊ : ℝ≥0∞) := by
  rw [rapidDecaySequenceBound, tsum_eq_single 0]
  · have h0 : (WithLp.toLp 2 (fun i : Fin r ↦ (((0 : Fin r → ℤ) i : ℤ) : ℝ)) :
        EuclideanSpace ℝ (Fin r)) = 0 := by
      ext i; simp
    rw [h0]
    simp
  · intro a ha
    simp [Set.indicator_of_notMem (show a ∉ ({0} : Set (Fin r → ℤ)) from ha)]

/-- Paper: Remark D.1.3.6, p. 992. The zero lattice sequence has finite weighted
absolute sums of all orders. -/
theorem rapidDecaySequenceSubmodule_zero_mem :
    ∀ j, rapidDecaySequenceBound j (0 : (Fin r → ℤ) → ℂ) < ⊤ := by
  intro j
  simp [rapidDecaySequenceBound]

/-- The weighted absolute sum of a sum of sequences is at most the sum of the
weighted absolute sums. -/
theorem rapidDecaySequenceBound_add_le (j : ℕ) (s t : (Fin r → ℤ) → ℂ) :
    rapidDecaySequenceBound j (s + t) ≤
      rapidDecaySequenceBound j s + rapidDecaySequenceBound j t := by
  unfold rapidDecaySequenceBound
  rw [← tsum_add]
  refine tsum_le_tsum fun a ↦ ?_
  rw [← mul_add]
  gcongr
  simp only [Pi.add_apply]
  exact_mod_cast nnNorm_add_le _ _

/-- Paper: Remark D.1.3.6, p. 992. Rapidly decreasing lattice sequences are closed
under addition. -/
theorem rapidDecaySequenceSubmodule_add_mem {s t : (Fin r → ℤ) → ℂ}
    (hs : ∀ j, rapidDecaySequenceBound j s < ⊤)
    (ht : ∀ j, rapidDecaySequenceBound j t < ⊤) :
    ∀ j, rapidDecaySequenceBound j (s + t) < ⊤ := fun j ↦
  (rapidDecaySequenceBound_add_le j s t).trans_lt (ENNReal.add_lt_top.2 ⟨hs j, ht j⟩)

/-- Scaling a sequence multiplies its weighted absolute sum by the norm of the scalar. -/
theorem rapidDecaySequenceBound_smul (j : ℕ) (c : ℂ) (s : (Fin r → ℤ) → ℂ) :
    rapidDecaySequenceBound j (c • s) = (‖c‖₊ : ℝ≥0∞) * rapidDecaySequenceBound j s := by
  unfold rapidDecaySequenceBound
  rw [← ENNReal.tsum_mul_left]
  congr 1
  ext a
  simp only [Pi.smul_apply, smul_eq_mul, nnNorm_mul, ENNReal.coe_mul]
  ring

/-- Paper: Remark D.1.3.6, p. 992. Rapidly decreasing lattice sequences are closed
under complex scalar multiplication. -/
theorem rapidDecaySequenceSubmodule_smul_mem (c : ℂ) {s : (Fin r → ℤ) → ℂ}
    (hs : ∀ j, rapidDecaySequenceBound j s < ⊤) :
    ∀ j, rapidDecaySequenceBound j (c • s) < ⊤ := fun j ↦ by
  rw [rapidDecaySequenceBound_smul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hs j)

/-- Paper: Remark D.1.3.6, p. 992. A rapidly decreasing lattice sequence
has finite weighted absolute sums of all orders. -/
def rapidDecaySequenceSubmodule (r : ℕ) : Submodule ℂ ((Fin r → ℤ) → ℂ) where
  carrier := {s | ∀ j, rapidDecaySequenceBound j s < ⊤}
  zero_mem' := rapidDecaySequenceSubmodule_zero_mem
  add_mem' := rapidDecaySequenceSubmodule_add_mem
  smul_mem' := rapidDecaySequenceSubmodule_smul_mem

/-- Paper: Remark D.1.3.6, p. 992. Every finitely supported lattice sequence
belongs to the rapidly decreasing sequence space. -/
theorem mem_rapidDecaySequenceSubmodule_of_finiteSupport (s : (Fin r → ℤ) → ℂ)
    (hs : (Function.support s).Finite) :
    s ∈ rapidDecaySequenceSubmodule r := by
  intro j
  rw [rapidDecaySequenceBound, tsum_eq_sum (s := hs.toFinset)]
  · exact ENNReal.sum_lt_top.2 fun a _ ↦
      ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) ENNReal.coe_lt_top
  · intro a ha
    simp [Function.notMem_support.1 (fun h ↦ ha (hs.mem_toFinset.2 h))]

/-- Paper: (D.1.3.17), p. 992. Each weighted absolute sum vanishes on the zero sequence. -/
theorem rapidDecaySequenceSeminorm_map_zero (j : ℕ) :
    (rapidDecaySequenceBound j (0 : rapidDecaySequenceSubmodule r).val).toReal = 0 := by
  simp [rapidDecaySequenceBound]

/-- Paper: (D.1.3.17), p. 992. Each real-valued weighted absolute sum is subadditive
on rapidly decreasing lattice sequences. -/
theorem rapidDecaySequenceSeminorm_add_le (j : ℕ) (s t : rapidDecaySequenceSubmodule r) :
    (rapidDecaySequenceBound j (s + t).val).toReal ≤
      (rapidDecaySequenceBound j s.val).toReal + (rapidDecaySequenceBound j t.val).toReal := by
  have hs : rapidDecaySequenceBound j s.val < ⊤ := s.2 j
  have ht : rapidDecaySequenceBound j t.val < ⊤ := t.2 j
  rw [← ENNReal.toReal_add hs.ne ht.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hs, ht⟩).ne
    (rapidDecaySequenceBound_add_le j s.val t.val)

/-- Paper: (D.1.3.17), p. 992. Scaling a rapidly decreasing lattice sequence
multiplies its real-valued weighted absolute sum by the norm of the scalar. -/
theorem rapidDecaySequenceSeminorm_smul (j : ℕ) (c : ℂ) (s : rapidDecaySequenceSubmodule r) :
    (rapidDecaySequenceBound j (c • s).val).toReal =
      ‖c‖ * (rapidDecaySequenceBound j s.val).toReal := by
  rw [Submodule.coe_smul, rapidDecaySequenceBound_smul, ENNReal.toReal_mul]
  simp

/-- Paper: (D.1.3.17), p. 992. Each real-valued weighted absolute sum is invariant
under negation on rapidly decreasing lattice sequences. -/
theorem rapidDecaySequenceSeminorm_neg (j : ℕ) (s : rapidDecaySequenceSubmodule r) :
    (rapidDecaySequenceBound j (-s).val).toReal = (rapidDecaySequenceBound j s.val).toReal := by
  simp [rapidDecaySequenceBound]

/-- Paper: (D.1.3.17), p. 992. The finite weighted sums are seminorms on the
space of rapidly decreasing sequences. -/
def rapidDecaySequenceSeminorm (j : ℕ) : Seminorm ℂ (rapidDecaySequenceSubmodule r) where
  toFun s := (rapidDecaySequenceBound j s.val).toReal
  map_zero' := rapidDecaySequenceSeminorm_map_zero j
  add_le' := rapidDecaySequenceSeminorm_add_le j
  smul' := rapidDecaySequenceSeminorm_smul j
  neg' := rapidDecaySequenceSeminorm_neg j

/-- Paper: Remark D.1.3.6, p. 992. The weighted absolute-sum seminorms generate
the locally convex topology on the rapidly decreasing lattice sequences. -/
abbrev RapidDecaySequence (r : ℕ) :=
  WithGeneratingSeminorms (rapidDecaySequenceSubmodule r) rapidDecaySequenceSeminorm

instance : CoeFun (RapidDecaySequence r) (fun _ ↦ (Fin r → ℤ) → ℂ) where
  coe s := (show rapidDecaySequenceSubmodule r from s).val

/-- Paper: (D.1.3.17), p. 992. On a rapidly decreasing sequence the seminorm
of order zero is the unweighted absolute sum. -/
theorem rapidDecaySequenceSeminorm_zero (s : RapidDecaySequence r) :
    rapidDecaySequenceSeminorm 0 s = ∑' a, ‖s a‖ := by
  change (rapidDecaySequenceBound 0 _).toReal = _
  rw [rapidDecaySequenceBound, ENNReal.tsum_toReal_eq (fun a ↦ by simp)]
  simp

/-- Paper: Remark D.1.3.6, p. 992. The weighted sum seminorms
generate the topology of the rapidly decaying sequence space. Its Fréchet property is stated
separately in `rapidDecaySequence_isFrechet`. -/
theorem rapidDecaySequence_withSeminorms :
    WithSeminorms (E := RapidDecaySequence r) rapidDecaySequenceSeminorm :=
  withGeneratingSeminorms_spec _ _

/-- Multiplication by the `j`th weight is a continuous linear map from the rapidly decreasing
sequences to `ℓ¹` whose norm is the `j`th defining seminorm. -/
private theorem rapidDecaySequence_weighted_l1_map (r j : ℕ) :
    let W := fun a : Fin r → ℤ ↦
      (1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : EuclideanSpace ℝ (Fin r))‖)^j
    ∃ L : RapidDecaySequence r →L[ℂ] lp (fun _ : Fin r → ℤ ↦ ℂ) 1,
      (∀ s a, L s a = (W a : ℂ)*s a) ∧ ∀ s, ‖L s‖ = rapidDecaySequenceSeminorm j s := by
  classical
  dsimp only
  let W (a : Fin r → ℤ) : ℝ≥0 :=
    (1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : EuclideanSpace ℝ (Fin r))‖₊)^j
  let v (s : RapidDecaySequence r) (a : Fin r → ℤ) : ℂ := (W a : ℝ)*s a
  have hn (s : RapidDecaySequence r) (a : Fin r → ℤ) :
      ‖v s a‖₊ = W a * ‖s a‖₊ := by
    simp [v, nnNorm_mul]
  have he (s : RapidDecaySequence r) :
      (∑' a, (‖v s a‖₊ : ℝ≥0∞)) = rapidDecaySequenceBound j s.val := by
    unfold rapidDecaySequenceBound
    apply tsum_congr
    intro a
    simp [hn, W, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add]
  have hmem (s : RapidDecaySequence r) : Memℓp (v s) 1 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mpr
    have hh := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ((he s).trans_lt (s.property j)).ne
    simpa using hh
  let T : RapidDecaySequence r →ₗ[ℂ] lp (fun _ : Fin r → ℤ ↦ ℂ) 1 :=
    { toFun := fun s ↦ ⟨v s, hmem s⟩
      map_add' := fun s t ↦ by
        ext a
        change (_:ℂ) * (s a+t a) = _ * s a + _ * t a
        exact mul_add _ _ _
      map_smul' := fun c s ↦ by
        ext a
        change (_:ℂ) * (c * s a) = c * (_ * s a)
        exact mul_left_comm _ _ _ }
  have hnorm (s : RapidDecaySequence r) : ‖T s‖ = rapidDecaySequenceSeminorm j s := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ℝ≥0∞).toReal)]
    change _ = (rapidDecaySequenceBound j s.val).toReal
    rw [← he s, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.coe_ne_top)]
    simp [T]
  have hc : Continuous T := by
    apply WithSeminorms.continuous_normedSpace_rng _ rapidDecaySequence_withSeminorms T
    refine ⟨{j}, 1, ?_⟩
    intro s
    simp [hnorm, Seminorm.comp_apply]
    exact Finset.le_sup (f := rapidDecaySequenceSeminorm (r := r)) (Finset.mem_singleton_self j) s
  refine ⟨⟨T, hc⟩, ?_, hnorm⟩
  intro s a
  change ((W a:ℝ):ℂ)*s a = _
  simp [W]


/-- Paper: Remark D.1.3.6, p. 992. The rapidly decreasing sequence space is Fréchet. -/
theorem rapidDecaySequence_isFrechet : IsFrechetTVS (RapidDecaySequence r) := by
  classical
  let W (j : ℕ) (a : Fin r → ℤ) : ℝ≥0 :=
    (1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : EuclideanSpace ℝ (Fin r))‖₊)^j
  choose L hL hn using (rapidDecaySequence_weighted_l1_map r)
  have hcoord (j) (s : RapidDecaySequence r) (a) :
      L j s a = ((W j a:ℝ):ℂ) * s a := by simpa [W] using hL j s a
  have hzero (s : RapidDecaySequence r) (a) : L 0 s a = s a := by simp [hcoord, W]
  have hp := rapidDecaySequence_withSeminorms (r := r)
  let : FirstCountableTopology (RapidDecaySequence r) := hp.firstCountableTopology
  let : (uniformity (RapidDecaySequence r)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  let : T1Space (RapidDecaySequence r) := hp.T1_of_separating (by
    intro s hs
    refine ⟨0, ?_⟩
    intro h
    have hh : L 0 s = 0 := norm_eq_zero.mp ((hn 0 s).trans h)
    apply hs
    apply Subtype.ext
    funext a
    change s a = 0
    rw [← hzero s a, hh]
    rfl)
  refine ⟨inferInstance, hp.toPolynormableSpace, inferInstance, ?_⟩
  change CompleteSpace (RapidDecaySequence r)
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  have hex (j : ℕ) := cauchySeq_tendsto_of_complete ((L j).uniformContinuous.comp_cauchySeq hu)
  choose v hv using hex
  have heval (j : ℕ) (a : Fin r → ℤ) :
      Tendsto (fun n ↦ L j (u n) a) atTop (𝓝 (v j a)) :=
    ((lp.evalCLM ℂ (fun _ : Fin r → ℤ ↦ ℂ) 1 a).continuous.tendsto _).comp (hv j)
  have hcompat (j : ℕ) (a : Fin r → ℤ) : v j a = ((W j a:ℝ):ℂ)*v 0 a := by
    apply tendsto_nhds_unique (heval j a)
    have h := (tendsto_const_nhds (x := ((W j a:ℝ):ℂ)) (f := atTop (α := ℕ))).mul (heval 0 a)
    simp only [hzero] at h
    simpa only [hcoord] using h
  have hmem : (fun a ↦ v 0 a) ∈ rapidDecaySequenceSubmodule r := by
    intro j
    have hseq := (memℓp_gen_iff (by norm_num : 0 < (1:ℝ≥0∞).toReal)).mp (v j).property
    have hs : Summable (fun a ↦ ((‖v j a‖₊ : ℝ≥0):ℝ)) := by simpa using hseq
    have hfin := ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hs
    apply lt_top_iff_ne_top.mpr
    have heq : rapidDecaySequenceBound j (fun a ↦ v 0 a) =
        ∑' a, (‖v j a‖₊ : ℝ≥0∞) := by
      unfold rapidDecaySequenceBound
      apply tsum_congr
      intro a
      have hw : ‖((W j a:ℝ):ℂ)‖₊ = W j a := by simp
      rw [hcompat j a, nnNorm_mul, hw, ENNReal.coe_mul]
      simp [W, ENNReal.coe_pow, ENNReal.coe_add]
    rwa [heq]
  let s : RapidDecaySequence r :=
    (⟨fun a ↦ v 0 a, hmem⟩ : rapidDecaySequenceSubmodule r)
  have hvj (j : ℕ) : L j s = v j := by
    ext a
    exact (hcoord j s a).trans (hcompat j a).symm
  refine ⟨s, (hp.tendsto_nhds u s).mpr ?_⟩
  intro j ε hε
  have hb := (Metric.tendsto_nhds.mp (hv j)) ε hε
  filter_upwards [hb] with n h
  apply (hn j (u n - s)).symm.trans_lt
  rw [map_sub, hvj]
  simpa only [Function.comp_apply, dist_eq_norm] using h


/-- On the pure lattice group `ℤ^r` (no real, torus or finite part), each weighted
derivative bound is the supremum over the lattice of the monomial times the function. -/
private theorem elementarySchwartzBound_lattice (f : ElementaryLieGroup 0 0 r PUnit → ℂ)
    (i : ElementarySchwartzIndex 0 0 r) :
    elementarySchwartzBound f i =
      ⨆ a : Fin r → ℤ, (‖(∏ k, (a k : ℂ) ^ i.2.2.2 k) * f (0, 0, a, PUnit.unit)‖₊ : ℝ≥0∞) := by
  obtain ⟨α, β, γ, δ⟩ := i
  obtain rfl : β = 0 := Subsingleton.elim _ _
  obtain rfl : γ = 0 := Subsingleton.elim _ _
  simp only [elementarySchwartzBound, elementaryPartial_zero, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul]
  have hcov (xt : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) (a : Fin r → ℤ)
      (b : PUnit) : elementaryCover (F := PUnit) xt a b = (0, 0, a, b) :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)
  refine le_antisymm (iSup_le fun xt ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_)
    (iSup_le fun a ↦ le_iSup_of_le 0 (le_iSup_of_le a (le_iSup_of_le PUnit.unit ?_)))
  · rw [hcov]
    exact le_iSup (fun a : Fin r → ℤ ↦ (‖(∏ k, (a k : ℂ) ^ δ k) * f (0, 0, a, b)‖₊ : ℝ≥0∞)) a
  · rw [hcov]

/-- The supremum of a monomial times a sequence is at most the weighted absolute sum
whose order is the total degree of the monomial. -/
private theorem lattice_sup_le_rapidDecaySequenceBound (s : (Fin r → ℤ) → ℂ) (δ : Fin r → ℕ) :
    (⨆ a : Fin r → ℤ, (‖(∏ k, (a k : ℂ) ^ δ k) * s a‖₊ : ℝ≥0∞)) ≤
      rapidDecaySequenceBound (∑ k, δ k) s := by
  refine iSup_le fun a ↦ le_trans ?_ (le_tsum _ a)
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i ↦ (a i : ℝ))
  have h : ‖∏ k, (a k : ℂ) ^ δ k‖ ≤ (1 + ‖x‖) ^ ∑ k, δ k := by
    have hx : ∏ k, |x k| ^ δ k = ‖∏ k, (a k : ℂ) ^ δ k‖ := by
      simp [x, norm_prod, Complex.norm_intCast]
    rw [← hx]
    exact (prod_abs_pow_le_norm_pow x δ).trans
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
  rw [nnNorm_mul, ENNReal.coe_mul]
  gcongr
  have h' : ‖∏ k, (a k : ℂ) ^ δ k‖₊ ≤ (1 + ‖x‖₊) ^ ∑ k, δ k := by
    rw [← NNReal.coe_le_coe]; push_cast; exact h
  calc ((‖∏ k, (a k : ℂ) ^ δ k‖₊ : ℝ≥0) : ℝ≥0∞) ≤ (((1 + ‖x‖₊) ^ ∑ k, δ k : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.2 h'
    _ = _ := by push_cast; rfl

/-- Pointwise lattice estimate: `(1 + |a|)^j` is at most the summable product weight
`∏ 1 / (a_k + 1/2)^2` times a constant times a finite sum of monomials of degree `2r + j`. -/
private theorem lattice_weight_le (a : Fin r → ℤ) (j : ℕ) :
    (1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : EuclideanSpace ℝ (Fin r))‖) ^ j ≤
      (∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2) * (((r : ℝ) + 1) ^ (2 * r + j) *
        ∑ i : Option (Fin r),
          ∏ k, |(a k : ℝ)| ^ (i.elim (0 : Fin r → ℕ) (fun l ↦ Pi.single l (2 * r + j)) k)) := by
  set N := 2 * r + j
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i ↦ (a i : ℝ))
  set M : ℝ := 1 + ∑ k, |(a k : ℝ)| with hM
  have hS : 0 ≤ ∑ k, |(a k : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnorm : ‖x‖ ≤ ∑ k, |(a k : ℝ)| := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr x]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_smul, x]
  have hu (k : Fin r) : 0 < ((a k : ℝ) + 1 / 2) ^ 2 := by
    have hne : (a k : ℝ) + 1 / 2 ≠ 0 := by
      intro h
      have : (2 * a k + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (a k : ℝ) + 1) = 0)
      omega
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
  have huM (k : Fin r) : ((a k : ℝ) + 1 / 2) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have : |(a k : ℝ)| ≤ ∑ k, |(a k : ℝ)| :=
      Finset.single_le_sum (f := fun k ↦ |(a k : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    calc |(a k : ℝ) + 1 / 2| ≤ |(a k : ℝ)| + |1 / 2| := abs_add_le _ _
      _ ≤ M := by rw [hM]; norm_num; linarith
  set P := ∏ k, ((a k : ℝ) + 1 / 2) ^ 2
  have hP : 0 < P := Finset.prod_pos fun k _ ↦ hu k
  have hPM : P ≤ M ^ (2 * r) := by
    calc P ≤ ∏ _k : Fin r, M ^ 2 := Finset.prod_le_prod₀ (fun k _ ↦ (hu k).le) fun k _ ↦ huM k
      _ = M ^ (2 * r) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hxM : (1 + ‖x‖) ^ j ≤ M ^ j :=
    pow_le_pow_left₀ (by positivity) (by rw [hM]; linarith) _
  have hprod : (∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2) = P⁻¹ := by
    simp only [P, one_div, Finset.prod_inv_distrib]
  rw [hprod, le_inv_mul_iff₀ hP]
  let c (i : Option (Fin r)) : ℝ := i.elim 1 (fun l ↦ |(a l : ℝ)|)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have hc1 : 1 ≤ c i0 := hi0 none (Finset.mem_univ _)
  have hMc : M ≤ ((r : ℝ) + 1) * c i0 := by
    calc M ≤ c i0 + ∑ _k : Fin r, c i0 := by
          rw [hM]; gcongr with k
          · exact hi0 (some k) (Finset.mem_univ _)
      _ = _ := by simp; ring
  have hterm (i : Option (Fin r)) :
      ∏ k, |(a k : ℝ)| ^ (i.elim (0 : Fin r → ℕ) (fun l ↦ Pi.single l N) k) = c i ^ N := by
    cases i with
    | none => simp [c]
    | some l => exact prod_abs_pow_single (fun k ↦ (a k : ℝ)) l N
  simp only [hterm]
  have hcnn (i : Option (Fin r)) : 0 ≤ c i ^ N :=
    pow_nonneg (by cases i <;> simp [c]) _
  calc P * (1 + ‖x‖) ^ j ≤ M ^ (2 * r) * M ^ j :=
        mul_le_mul hPM hxM (by positivity) (by positivity)
    _ = M ^ N := by rw [← pow_add]
    _ ≤ (((r : ℝ) + 1) * c i0) ^ N := pow_le_pow_left₀ (by positivity) hMc _
    _ = ((r : ℝ) + 1) ^ N * c i0 ^ N := mul_pow _ _ _
    _ ≤ _ := by
      gcongr
      exact Finset.single_le_sum (fun i _ ↦ hcnn i) (Finset.mem_univ i0)

/-- The sum over `ℤ^r` of a product of one-variable weights is the `r`-th power of the
one-variable sum. -/
private theorem tsum_pi_prod_eq_pow (w : ℤ → ℝ≥0∞) :
    ∀ r : ℕ, ∑' a : Fin r → ℤ, ∏ k, w (a k) = (∑' n, w n) ^ r
  | 0 => by simp
  | r + 1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod (f := fun x (y : Fin r → ℤ) ↦ w x * ∏ k, w (y k)), pow_succ']
    simp only [ENNReal.tsum_mul_left, tsum_pi_prod_eq_pow w r, ENNReal.tsum_mul_right]

/-- The product weight `∏ 1 / (a_k + 1/2)^2` has finite sum over `ℤ^r`. -/
private theorem lattice_weight_tsum_ne_top :
    ∑' a : Fin r → ℤ, ENNReal.ofReal (∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2) ≠ ⊤ := by
  have hsum : Summable fun n : ℤ ↦ 1 / ((n : ℝ) + 1 / 2) ^ 2 := by
    refine ((Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)).congr fun n ↦ ?_
    rw [Real.rpow_two, sq_abs]
  have hprod (a : Fin r → ℤ) : ENNReal.ofReal (∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2) =
      ∏ k, ENNReal.ofReal (1 / ((a k : ℝ) + 1 / 2) ^ 2) :=
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity
  simp_rw [hprod]
  rw [tsum_pi_prod_eq_pow (fun n : ℤ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1 / 2) ^ 2)) r,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- Each weighted absolute sum of a lattice sequence is bounded by a constant times
finitely many suprema of monomials times the sequence. -/
private theorem rapidDecaySequenceBound_le_lattice_sup (j : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : (Fin r → ℤ) → ℂ, rapidDecaySequenceBound j s ≤
      C * ∑ i : Option (Fin r), ⨆ a : Fin r → ℤ,
        (‖(∏ k, (a k : ℂ) ^ (i.elim (0 : Fin r → ℕ) (fun l ↦ Pi.single l (2 * r + j)) k)) *
          s a‖₊ : ℝ≥0∞) := by
  set N := 2 * r + j
  let δ (i : Option (Fin r)) : Fin r → ℕ := i.elim (0 : Fin r → ℕ) (fun l ↦ Pi.single l N)
  let v (a : Fin r → ℤ) : ℝ≥0∞ := ENNReal.ofReal (∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2)
  let K : ℝ := ((r : ℝ) + 1) ^ N
  refine ⟨(∑' a, v a) * ENNReal.ofReal K,
    ENNReal.mul_ne_top lattice_weight_tsum_ne_top ENNReal.ofReal_ne_top, fun s ↦ ?_⟩
  let B (i : Option (Fin r)) : ℝ≥0∞ :=
    ⨆ a : Fin r → ℤ, (‖(∏ k, (a k : ℂ) ^ δ i k) * s a‖₊ : ℝ≥0∞)
  change _ ≤ _ * ∑ i, B i
  unfold rapidDecaySequenceBound
  calc _ ≤ ∑' a, v a * (ENNReal.ofReal K * ∑ i, B i) := tsum_le_tsum fun a ↦ ?_
    _ = _ := by rw [ENNReal.tsum_mul_right, mul_assoc]
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i ↦ (a i : ℝ))
  have hW : 0 ≤ ∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2 := by positivity
  have hreal : (1 + ‖x‖) ^ j * ‖s a‖ ≤
      (∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2) * (K * ∑ i, ‖(∏ k, (a k : ℂ) ^ δ i k) * s a‖) := by
    have hnorm (i : Option (Fin r)) :
        ‖(∏ k, (a k : ℂ) ^ δ i k) * s a‖ = (∏ k, |(a k : ℝ)| ^ δ i k) * ‖s a‖ := by
      simp [norm_prod, Complex.norm_intCast]
    simp only [hnorm, ← Finset.sum_mul]
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((lattice_weight_le a j).trans_eq (by rw [mul_assoc])) (norm_nonneg _)
  have hL : ((1 : ℝ≥0∞) + (‖x‖₊ : ℝ≥0∞)) ^ j * (‖s a‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ((1 + ‖x‖) ^ j * ‖s a‖) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one, ofReal_norm, ofReal_norm]
    rfl
  have hR : ENNReal.ofReal ((∏ k, 1 / ((a k : ℝ) + 1 / 2) ^ 2) *
      (K * ∑ i, ‖(∏ k, (a k : ℂ) ^ δ i k) * s a‖)) =
      v a * (ENNReal.ofReal K * ∑ i, (‖(∏ k, (a k : ℂ) ^ δ i k) * s a‖₊ : ℝ≥0∞)) := by
    rw [ENNReal.ofReal_mul hW, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
    simp only [v, ofReal_norm]
    rfl
  change ((1 : ℝ≥0∞) + (‖x‖₊ : ℝ≥0∞)) ^ j * (‖s a‖₊ : ℝ≥0∞) ≤ _
  rw [hL]
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [hR]
  gcongr with i
  exact le_iSup (fun a : Fin r → ℤ ↦ (‖(∏ k, (a k : ℂ) ^ δ i k) * s a‖₊ : ℝ≥0∞)) a

/-- The identification of rapidly decreasing sequences with Schwartz functions on `ℤ^r`,
stated with an explicit universe for the trivial finite factor. -/
private theorem rapidDecaySequence_equiv_elementarySchwartz_aux.{u} :
    ∃ e : RapidDecaySequence r ≃L[ℂ] ElementarySchwartz 0 0 r PUnit.{u + 1},
      ∀ s (g : ElementaryLieGroup 0 0 r PUnit.{u + 1}), e s g = s g.2.2.1 := by
  classical
  let G := ElementaryLieGroup 0 0 r PUnit.{u + 1}
  have hsmooth (f : G → ℂ) (a : Fin r → ℤ) (b : PUnit.{u + 1}) :
      ContDiff ℝ ∞ (fun xt ↦ f (elementaryCover xt a b)) := by
    have : (fun xt ↦ f (elementaryCover xt a b)) = fun _ ↦ f (elementaryCover 0 a b) :=
      funext fun _ ↦ congrArg _ (congrArg (elementaryCover · a b) (Subsingleton.elim _ _))
    rw [this]
    exact contDiff_const
  have hΦ (s : rapidDecaySequenceSubmodule r) :
      (fun g : G ↦ s.val g.2.2.1) ∈ elementarySchwartzSubmodule 0 0 r PUnit.{u + 1} := by
    refine ⟨hsmooth (fun g : G ↦ s.val g.2.2.1), fun i ↦ ?_⟩
    rw [elementarySchwartzBound_lattice]
    exact (lattice_sup_le_rapidDecaySequenceBound s.val i.2.2.2).trans_lt (s.property _)
  have hΨ (f : elementarySchwartzSubmodule 0 0 r PUnit.{u + 1}) :
      (fun a ↦ f.val (0, 0, a, PUnit.unit)) ∈ rapidDecaySequenceSubmodule r := by
    intro j
    obtain ⟨C, hC, h⟩ := rapidDecaySequenceBound_le_lattice_sup (r := r) j
    refine (h _).trans_lt (ENNReal.mul_lt_top hC.lt_top (ENNReal.sum_lt_top.2 fun i _ ↦ ?_))
    have := f.property.2 (0, 0, 0, i.elim (0 : Fin r → ℕ) (fun l ↦ Pi.single l (2 * r + j)))
    rwa [elementarySchwartzBound_lattice] at this
  let e₀ : RapidDecaySequence r ≃ₗ[ℂ] ElementarySchwartz 0 0 r PUnit.{u + 1} :=
    { toFun := fun s ↦ (⟨_, hΦ s⟩ : elementarySchwartzSubmodule 0 0 r PUnit.{u + 1})
      invFun := fun f ↦ (⟨_, hΨ f⟩ : rapidDecaySequenceSubmodule r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        apply Subtype.ext
        funext g
        exact congrArg (f.val) (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)))) }
  have hto : Continuous e₀ := by
    refine rapidDecaySequence_withSeminorms.continuous_of_isBounded
      elementarySchwartz_withSeminorms e₀.toLinearMap
      (Seminorm.IsBounded.of_real fun i ↦ ⟨{∑ k, i.2.2.2 k}, 1, fun s ↦ ?_⟩)
    refine le_trans ?_ (le_of_eq (show rapidDecaySequenceSeminorm (∑ k, i.2.2.2 k) s = _ by
      rw [one_mul]
      exact (DFunLike.congr_fun (Finset.sup_singleton (f := rapidDecaySequenceSeminorm)
        (b := ∑ k, i.2.2.2 k)) s).symm))
    change (elementarySchwartzBound _ i).toReal ≤ (rapidDecaySequenceBound _ s.val).toReal
    refine ENNReal.toReal_mono (s.property _).ne ?_
    rw [elementarySchwartzBound_lattice]
    exact lattice_sup_le_rapidDecaySequenceBound s.val i.2.2.2
  have hinv : Continuous e₀.symm := by
    refine elementarySchwartz_withSeminorms.continuous_of_isBounded
      rapidDecaySequence_withSeminorms e₀.symm.toLinearMap
      (Seminorm.IsBounded.of_real fun j ↦ ?_)
    obtain ⟨C, hC, h⟩ := rapidDecaySequenceBound_le_lattice_sup (r := r) j
    let idx (i : Option (Fin r)) : ElementarySchwartzIndex 0 0 r :=
      (0, 0, 0, i.elim (0 : Fin r → ℕ) (fun l ↦ Pi.single l (2 * r + j)))
    let S := Finset.univ.image idx
    refine ⟨S, C.toReal * Fintype.card (Option (Fin r)), fun f ↦ ?_⟩
    have hfin (i : Option (Fin r)) : elementarySchwartzBound f.val (idx i) ≠ ⊤ :=
      (f.property.2 _).ne
    change (rapidDecaySequenceBound j (fun a ↦ f.val (0, 0, a, PUnit.unit))).toReal ≤ _
    calc _ ≤ (C * ∑ i, elementarySchwartzBound f.val (idx i)).toReal := by
          refine ENNReal.toReal_mono
            (ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.2 fun i _ ↦ hfin i)) ?_
          refine (h _).trans_eq ?_
          simp only [idx, elementarySchwartzBound_lattice]
      _ = C.toReal * ∑ i, elementarySchwartzSeminorm (idx i) f := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun i _ ↦ hfin i]
          rfl
      _ ≤ C.toReal * ∑ _i : Option (Fin r), (S.sup elementarySchwartzSeminorm) f := by
          gcongr with i
          exact Seminorm.le_finset_sup_apply (Finset.mem_image_of_mem idx (Finset.mem_univ i))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
          rfl
  exact ⟨{ e₀ with continuous_toFun := hto, continuous_invFun := hinv }, fun _ _ ↦ rfl⟩

/-- Paper: Remark D.1.3.6, p. 992. Reading a sequence as a function on the
integer lattice identifies it with the elementary Schwartz space of that lattice. -/
theorem rapidDecaySequence_equiv_elementarySchwartz :
    ∃ e : RapidDecaySequence r ≃L[ℂ] ElementarySchwartz 0 0 r PUnit,
      ∀ s (g : ElementaryLieGroup 0 0 r PUnit), e s g = s g.2.2.1 :=
  rapidDecaySequence_equiv_elementarySchwartz_aux

/-- Paper: Remark D.1.3.6, p. 992. The rapidly decreasing sequences on ℤʳ form a
nuclear space for the weighted absolute-sum topology. -/
theorem rapidDecaySequence_nuclear (r : ℕ) : IsNuclearTVS (RapidDecaySequence r) := by
  obtain ⟨e, _⟩ := rapidDecaySequence_equiv_elementarySchwartz.{0} (r := r)
  let : PolynormableSpace ℂ (RapidDecaySequence r) := rapidDecaySequence_withSeminorms.toPolynormableSpace
  exact nuclear_of_equiv e.symm elementarySchwartz_nuclear_of_finite

section

/-- Iterated square-shell pairing gives a lattice enumeration with polynomial bounds. -/
private theorem lattice_nat_code (r : ℕ) (hr : 0 < r) :
    ∃ (e : (Fin r → ℤ) ≃ ℕ) (k : ℕ), 1 ≤ k ∧
      (∀ a i, Equiv.intEquivNat (a i) ≤ e a) ∧
      ∀ a (M : ℝ), 1 ≤ M → (∀ i, 1 + (Equiv.intEquivNat (a i) : ℝ) ≤ M) →
        1 + (e a : ℝ) ≤ M ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  induction d with
  | zero =>
    let e := (Equiv.funUnique (Fin 1) ℤ).trans Equiv.intEquivNat
    refine ⟨e, 1, le_rfl, ?_, ?_⟩
    · intro a i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact le_rfl
    · intro a M _ h
      change 1 + (Equiv.intEquivNat (a 0) : ℝ) ≤ M ^ 1
      rw [pow_one]
      exact h 0
  | succ d ih =>
    obtain ⟨e, k, hk, hlo, hhi⟩ := ih (Nat.succ_pos d)
    let f := (Fin.consEquiv (fun _ : Fin (d + 2) ↦ ℤ)).symm.trans
      ((Equiv.prodCongr Equiv.intEquivNat e).trans Nat.pairEquiv)
    have hf (a : Fin (d + 2) → ℤ) :
        f a = Nat.pair (Equiv.intEquivNat (a 0)) (e (Fin.tail a)) := rfl
    refine ⟨f, k * 2, by omega, ?_, ?_⟩
    · intro a i
      rw [hf]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact Nat.left_le_pair _ _
      · exact (hlo (Fin.tail a) j).trans (Nat.right_le_pair _ _)
    · intro a M hM h
      let x := Equiv.intEquivNat (a 0)
      let y := e (Fin.tail a)
      have hp : 1 + (Nat.pair x y : ℝ) ≤ (1 + (max x y : ℝ)) ^ 2 := by
        have hxy := Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq x y)
        have hxy' : 1 + Nat.pair x y ≤ (1 + max x y) ^ 2 := by simpa [Nat.add_comm] using hxy
        exact_mod_cast hxy'
      have hx : 1 + (x : ℝ) ≤ M ^ k :=
        (h 0).trans (by simpa using pow_le_pow_right₀ hM hk)
      have hy : 1 + (y : ℝ) ≤ M ^ k :=
        hhi _ M hM (fun j ↦ h j.succ)
      rw [hf, pow_mul]
      refine hp.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [add_max]
      exact max_le hx hy

/-- The integer code grows linearly in the absolute value, in both directions. -/
private theorem int_nat_code_bounds (z : ℤ) :
    |(z : ℝ)| ≤ (Equiv.intEquivNat z : ℝ) ∧
      1 + (Equiv.intEquivNat z : ℝ) ≤ 2 * (1 + |(z : ℝ)|) := by
  cases z with
  | ofNat n =>
    simp only [Equiv.intEquivNat, Equiv.trans_apply, Equiv.intEquivNatSumNat,
      Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply, Sum.elim_inl]
    change |((n : ℤ) : ℝ)| ≤ ((2 * n : ℕ) : ℝ) ∧
      1 + ((2 * n : ℕ) : ℝ) ≤ 2 * (1 + |((n : ℤ) : ℝ)|)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    constructor <;> linarith
  | negSucc n =>
    simp only [Equiv.intEquivNat, Equiv.trans_apply, Equiv.intEquivNatSumNat,
      Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply, Sum.elim_inr]
    rw [Int.cast_negSucc]
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    constructor <;> linarith

/-- The two weight functions of the enumeration dominate powers of one another. -/
private theorem lattice_nat_weight_comparison (r : ℕ) (hr : 0 < r) :
    let w (a : Fin r → ℤ) := 1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) :
      EuclideanSpace ℝ (Fin r))‖
    ∃ (e : ℕ ≃ (Fin r → ℤ)) (k : ℕ),
      ∀ n : ℕ, 1 + (n : ℝ) ≤ (2 * w (e n)) ^ k ∧ w (e n) ≤ r * (1 + (n : ℝ)) := by
  dsimp only
  obtain ⟨e, k, _, hlo, hhi⟩ := lattice_nat_code r hr
  refine ⟨e.symm, k, fun n ↦ ?_⟩
  let a := e.symm n
  let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun i ↦ (a i : ℝ))
  change 1 + (n : ℝ) ≤ (2 * (1 + ‖x‖)) ^ k ∧ 1 + ‖x‖ ≤ r * (1 + (n : ℝ))
  have he : e a = n := e.apply_symm_apply n
  constructor
  · rw [← he]
    refine hhi a _ (by linarith [norm_nonneg x]) fun i ↦ ?_
    exact (int_nat_code_bounds (a i)).2.trans (by
      gcongr
      exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le x i))
  · have hx : ‖x‖ ≤ ∑ i, |(a i : ℝ)| := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr x]
      refine (norm_sum_le _ _).trans_eq ?_
      simp [norm_smul, x]
    have hn : (∑ i, |(a i : ℝ)|) ≤ (r : ℝ) * n := by
      calc
        _ ≤ ∑ _i : Fin r, (n : ℝ) := Finset.sum_le_sum fun i _ ↦
          (int_nat_code_bounds (a i)).1.trans (by exact_mod_cast (hlo a i).trans_eq he)
        _ = _ := by simp [nsmul_eq_mul]
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [hx.trans hn]

/-- Real weighted sums agree with the defining extended lattice sums. -/
private theorem lattice_weighted_sum (r : ℕ) (j : ℕ) (s : (Fin r → ℤ) → ℂ) :
    let w (a : Fin r → ℤ) := (1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) :
      EuclideanSpace ℝ (Fin r))‖) ^ j * ‖s a‖
    (rapidDecaySequenceBound j s < ⊤ ↔ Summable w) ∧
      (rapidDecaySequenceBound j s).toReal = ∑' a, w a := by
  dsimp only
  let w (a : Fin r → ℤ) : ℝ≥0 :=
    (1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) : EuclideanSpace ℝ (Fin r))‖₊) ^ j * ‖s a‖₊
  have h : rapidDecaySequenceBound j s = ∑' a, (w a : ℝ≥0∞) := by
    simp only [rapidDecaySequenceBound, w, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_add, ENNReal.coe_one]
  rw [h]
  change ((∑' a, (w a : ℝ≥0∞)) < ⊤ ↔ Summable fun a ↦ (w a : ℝ)) ∧
    (∑' a, (w a : ℝ≥0∞)).toReal = ∑' a, (w a : ℝ)
  exact ⟨lt_top_iff_ne_top.trans ENNReal.tsum_coe_ne_top_iff_summable_coe,
    ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.coe_ne_top)⟩

end

/-- Paper: Remark D.1.3.6, p. 992. In positive rank an enumeration identifies the
lattice sequences with all rapidly decreasing sequences on ℕ, and the reindexed
weighted absolute sums generate the original topology. -/
theorem rapidDecaySequence_reindex_nat (r : ℕ) (hr : 0 < r) :
    ∃ e : ℕ ≃ (Fin r → ℤ),
      (Set.range (fun s : RapidDecaySequence r ↦ fun n ↦ s (e n)) =
        {a : ℕ → ℂ | ∀ j : ℕ, Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ j * ‖a n‖)}) ∧
      ∃ P : ℕ → Seminorm ℂ (RapidDecaySequence r), WithSeminorms P ∧
        ∀ j s, P j s = ∑' n : ℕ, (1 + (n : ℝ)) ^ j * ‖s (e n)‖ := by
  classical
  let w (a : Fin r → ℤ) := 1 + ‖(WithLp.toLp 2 (fun i ↦ (a i : ℝ)) :
    EuclideanSpace ℝ (Fin r))‖
  obtain ⟨e, k, he⟩ := lattice_nat_weight_comparison r hr
  let N (j : ℕ) (s : ℕ → ℂ) (n : ℕ) := (1 + (n : ℝ)) ^ j * ‖s n‖
  let Z (j : ℕ) (s : ℕ → ℂ) (n : ℕ) := w (e n) ^ j * ‖s n‖
  have hNZ (s : ℕ → ℂ) (j n : ℕ) : N j s n ≤ 2 ^ (k * j) * Z (k * j) s n := by
    change (1 + (n : ℝ)) ^ j * ‖s n‖ ≤ 2 ^ (k * j) * (w (e n) ^ (k * j) * ‖s n‖)
    rw [← mul_assoc, ← mul_pow, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (he n).1 j) (norm_nonneg _)
  have hZN (s : ℕ → ℂ) (j n : ℕ) : Z j s n ≤ (r : ℝ) ^ j * N j s n := by
    change w (e n) ^ j * ‖s n‖ ≤ (r : ℝ) ^ j * ((1 + (n : ℝ)) ^ j * ‖s n‖)
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (he n).2 j) (norm_nonneg _)
  have hsZ (s : RapidDecaySequence r) (j : ℕ) : Summable (Z j (s ∘ e)) := by
    have h := (lattice_weighted_sum r j s.val).1.mp (s.property j)
    exact e.summable_iff.mpr h
  have hsN (s : RapidDecaySequence r) (j : ℕ) : Summable (N j (s ∘ e)) :=
    (hsZ s (k * j)).mul_left (2 ^ (k * j)) |>.of_nonneg_of_le
      (fun n ↦ by dsimp [N]; positivity) (hNZ (s ∘ e) j)
  refine ⟨e, ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨s, rfl⟩
      exact hsN s
    · intro ha
      have hZ (j : ℕ) : Summable (Z j a) :=
        (show Summable (N j a) from ha j).mul_left ((r : ℝ) ^ j) |>.of_nonneg_of_le
          (fun n ↦ by dsimp [Z, w]; positivity) (hZN a j)
      let s : RapidDecaySequence r := (⟨a ∘ e.symm, fun j ↦
        (lattice_weighted_sum r j (a ∘ e.symm)).1.mpr (e.summable_iff.mp (by
          refine (hZ j).congr fun n ↦ ?_
          change w (e n) ^ j * ‖a n‖ = w (e n) ^ j * ‖a (e.symm (e n))‖
          rw [e.symm_apply_apply]))⟩ :
        rapidDecaySequenceSubmodule r)
      exact ⟨s, funext fun n ↦ congrArg a (e.symm_apply_apply n)⟩
  let P (j : ℕ) : Seminorm ℂ (RapidDecaySequence r) :=
    Seminorm.of (fun s ↦ ∑' n, N j (s ∘ e) n)
      (fun s t ↦ by
        rw [← (hsN s j).tsum_add (hsN t j)]
        refine (hsN (s + t) j).tsum_le_tsum (fun n ↦ ?_) ((hsN s j).add (hsN t j))
        change (1 + (n : ℝ)) ^ j * ‖s (e n) + t (e n)‖ ≤
          (1 + (n : ℝ)) ^ j * ‖s (e n)‖ + (1 + (n : ℝ)) ^ j * ‖t (e n)‖
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
      (fun c s ↦ by
        change (∑' n : ℕ, (1 + (n : ℝ)) ^ j * ‖c • s (e n)‖) =
          ‖c‖ * ∑' n, N j (s ∘ e) n
        simp only [← tsum_mul_left, norm_smul, N, Function.comp_apply, mul_left_comm])
  let Q (j : ℕ) : Seminorm ℂ (RapidDecaySequence r) := rapidDecaySequenceSeminorm j
  have hZ (j : ℕ) (s : RapidDecaySequence r) :
      Q j s = ∑' n, Z j (s ∘ e) n :=
    (lattice_weighted_sum r j s.val).2.trans (e.tsum_eq _).symm
  refine ⟨P, (show WithSeminorms Q from rapidDecaySequence_withSeminorms).congr
    (Seminorm.IsBounded.of_real (f := LinearMap.id) ?_)
    (Seminorm.IsBounded.of_real (f := LinearMap.id) ?_), fun _ _ ↦ rfl⟩
  · intro j
    refine ⟨{k * j}, 2 ^ (k * j), fun s ↦ ?_⟩
    rw [LinearMap.id_apply, Finset.sup_singleton, hZ]
    change (∑' n, N j (s ∘ e) n) ≤ 2 ^ (k * j) * ∑' n, Z (k * j) (s ∘ e) n
    rw [← tsum_mul_left]
    exact (hsN s j).tsum_le_tsum (hNZ (s ∘ e) j) ((hsZ s _).mul_left _)
  · intro j
    refine ⟨{j}, (r : ℝ) ^ j, fun s ↦ ?_⟩
    rw [LinearMap.id_apply, Finset.sup_singleton, hZ]
    change (∑' n, Z j (s ∘ e) n) ≤ (r : ℝ) ^ j * ∑' n, N j (s ∘ e) n
    rw [← tsum_mul_left]
    exact (hsZ s j).tsum_le_tsum (hZN (s ∘ e) j) ((hsN s j).mul_left _)

/-- Paper: (D.1.3.18), p. 992. Bracket the projective tensor product into two pairs. -/
abbrev elementaryProjectiveTensor (m n r : ℕ) (F : Type*) :=
  ProjectiveTensor
    (ProjectiveTensor (SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ)
      (ElementarySchwartz 0 n 0 PUnit))
    (ProjectiveTensor (RapidDecaySequence r) (F → ℂ))

/-- Paper: (D.1.3.18), p. 992. The four factors carry the projective tensor topology.
The real factor uses Mathlib's Schwartz space, and the torus factor is the
elementary Schwartz space with its other factors trivial. -/
def ElementarySchwartzTensor (m n r : ℕ) (F : Type*) : Type _ :=
  elementaryProjectiveTensor m n r F

section TensorInstances


instance : AddCommGroup (ElementarySchwartzTensor m n r F) :=
  inferInstanceAs (AddCommGroup (elementaryProjectiveTensor m n r F))

instance : Module ℂ (ElementarySchwartzTensor m n r F) :=
  inferInstanceAs (Module ℂ (elementaryProjectiveTensor m n r F))

instance : UniformSpace (ElementarySchwartzTensor m n r F) :=
  inferInstanceAs (UniformSpace (elementaryProjectiveTensor m n r F))

instance : IsUniformAddGroup (ElementarySchwartzTensor m n r F) :=
  inferInstanceAs (IsUniformAddGroup (elementaryProjectiveTensor m n r F))

instance : ContinuousSMul ℂ (ElementarySchwartzTensor m n r F) :=
  WithSeminorms.continuousSMul (E := ElementarySchwartzTensor m n r F)
    (withGeneratingSeminorms_spec _ _)

instance : UniformContinuousConstSMul ℂ (ElementarySchwartzTensor m n r F) :=
  uniformContinuousConstSMul_of_continuousConstSMul ℂ _

end TensorInstances

/-- Paper: (D.1.3.19), p. 992. Form the pure tensor in the projective product
of the four Schwartz factors. -/
def elementarySchwartzTmul (u : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ)
    (v : ElementarySchwartz 0 n 0 PUnit) (s : RapidDecaySequence r) (c : F → ℂ) :
    ElementarySchwartzTensor m n r F :=
  (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] (s ⊗ₜ[ℂ] c)

section ElementarySchwartzTensorProof

open TensorProduct

/-- Reading a Euclidean Schwartz function in the real coordinate gives a
continuous linear equivalence with the corresponding elementary Schwartz space. -/
private theorem elementarySchwartz_tensorRealFactor_equiv (m : ℕ) :
    ∃ e : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ ≃L[ℂ] ElementarySchwartz m 0 0 PUnit.{1},
      ∀ f g, e f g = f g.1 := by
  let X := EuclideanSpace ℝ (Fin m)
  let S := SchwartzMap X ℂ
  let E := ElementarySchwartz m 0 0 PUnit.{1}
  let A : S →ₗ[ℂ] E :=
    { toFun := fun f ↦ ⟨fun g ↦ f g.1, (elementarySchwartzSubmodule_real_iff f).mpr ⟨f, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hA (f : S) (g : ElementaryLieGroup m 0 0 PUnit.{1}) : A f g = f g.1 := rfl
  have hbij : Function.Bijective A := by
    refine ⟨fun f g h ↦ SchwartzMap.ext fun x ↦
      congrArg (fun u : E ↦ u (x, 0, 0, PUnit.unit)) h, fun f ↦ ?_⟩
    let u (x : X) := f (x, 0, 0, PUnit.unit)
    have h (g : ElementaryLieGroup m 0 0 PUnit.{1}) : u g.1 = f g :=
      congrArg f.val (Prod.ext rfl (Subsingleton.elim _ _))
    obtain ⟨s, hs⟩ := (elementarySchwartzSubmodule_real_iff u).mp
      ((funext h).symm ▸ f.property)
    exact ⟨s, Subtype.ext (funext fun g ↦ (congrFun hs g.1).trans (h g))⟩
  let : CompleteSpace S := completeSpace_schwartzMap
  have : (uniformity S).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero S]
    infer_instance
  have hS : IsFrechetTVS S := by
    refine ⟨inferInstance, (schwartz_withSeminorms ℂ X ℂ).toPolynormableSpace,
      UniformSpace.metrizableSpace, ?_⟩
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  let : BarrelledSpace ℂ S := isFrechetTVS_barrelled hS
  let : T2Space E := elementarySchwartz_t2
  have hcont : Continuous A := by
    apply continuous_toElementarySchwartz_of_eval
    intro g
    let L : S →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f g.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hL : Continuous L :=
      (continuous_eval_const (F := BoundedContinuousFunction X ℂ) g.1).comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ X ℂ).continuous
    exact ⟨⟨L, hL⟩, fun _ ↦ rfl⟩
  let A' : S →L[ℂ] E := ⟨A, hcont⟩
  have hE : IsFrechetTVS E := elementarySchwartz_isFrechet
  obtain ⟨k, B, hBA⟩ := frechet_factorization (fun _ ↦ hS) (fun _ ↦ A')
    (fun _ ↦ hbij.1) (fun _ ↦ le_rfl) (fun x ↦ ⟨0, hbij.2 x⟩) hE (ContinuousLinearMap.id ℂ E)
  let e := LinearEquiv.ofBijective A hbij
  have hB (x : E) : e.symm x = B x :=
    hbij.1 ((e.apply_symm_apply x).trans (DFunLike.congr_fun hBA x).symm)
  exact ⟨{ e with continuous_toFun := hcont, continuous_invFun := B.continuous.congr (fun x ↦ (hB x).symm) }, hA⟩

/-- Separating the finite coordinate identifies its elementary Schwartz space
with a finite product of elementary Schwartz spaces. -/
private theorem elementarySchwartz_finiteFamily (m n r : ℕ) (F : Type*) [Finite F] :
    ∃ e : (F → ElementarySchwartz m n r PUnit.{1}) ≃L[ℂ] ElementarySchwartz m n r F,
      ∀ u x, e u x = u x.2.2.2 (x.1, x.2.1, x.2.2.1, PUnit.unit) := by
  classical
  let := Fintype.ofFinite F
  let G := ElementaryLieGroup m n r F
  let G₁ := ElementaryLieGroup m n r PUnit.{1}
  let E := ElementarySchwartz m n r F
  let E₁ := ElementarySchwartz m n r PUnit.{1}
  let mk (u : F → G₁ → ℂ) (x : G) := u x.2.2.2 (x.1,x.2.1,x.2.2.1,PUnit.unit)
  let sl (f : G → ℂ) (b : F) (x : G₁) := f (x.1,x.2.1,x.2.2.1,b)
  have hmk (u : F → G₁ → ℂ) (i : ElementarySchwartzIndex m n r) :
      elementarySchwartzBound (mk u) i ≤ ∑ b, elementarySchwartzBound (u b) i := by
    apply iSup_le; intro x; apply iSup_le; intro a; apply iSup_le; intro b
    apply le_trans _ (Finset.single_le_sum (f := fun b ↦ elementarySchwartzBound (u b) i)
      (fun _ _ ↦ zero_le) (Finset.mem_univ b))
    exact le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le PUnit.unit le_rfl))
  have hsl (f : G → ℂ) (b : F) (i : ElementarySchwartzIndex m n r) :
      elementarySchwartzBound (sl f b) i ≤ elementarySchwartzBound f i := by
    apply iSup_le; intro x; apply iSup_le; intro a; apply iSup_le; intro _
    exact le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le b le_rfl))
  let forward (u : F → E₁) : E := by
    refine (⟨mk (fun b ↦ (u b).val), ?_, ?_⟩ : elementarySchwartzSubmodule m n r F)
    · intro a b
      exact (u b).property.1 a PUnit.unit
    · intro i
      exact (hmk (fun b ↦ (u b).val) i).trans_lt
        (ENNReal.sum_lt_top.mpr fun b _ ↦ (u b).property.2 i)
  let back (f : E) (b : F) : E₁ := by
    refine (⟨sl f.val b, ?_, ?_⟩ : elementarySchwartzSubmodule m n r PUnit.{1})
    · intro a _
      exact f.property.1 a b
    · intro i
      exact (hsl f.val b i).trans_lt (f.property.2 i)
  let e : (F → E₁) ≃ₗ[ℂ] E :=
    { toFun := forward
      invFun := back
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ funext fun b ↦ Subtype.ext (funext fun ⟨x,t,a,b'⟩ ↦
        congrArg (fun z ↦ (u b).val (x,t,a,z)) (Subsingleton.elim _ b'))
      right_inv := fun _ ↦ rfl }
  have hE : WithSeminorms (E := E) elementarySchwartzSeminorm := withGeneratingSeminorms_spec _ _
  have hE₁ : WithSeminorms (E := E₁) elementarySchwartzSeminorm := withGeneratingSeminorms_spec _ _
  have hfor : Continuous e := by
    apply hE.continuous_of_continuous_comp e.toLinearMap
    intro i
    let p (b : F) : Seminorm ℂ (F → E₁) := (elementarySchwartzSeminorm i).comp (LinearMap.proj b)
    apply Seminorm.continuous_of_le (q := ∑ b, p b)
    · exact Seminorm.continuous_finsetSum fun b _ ↦
        (hE₁.continuous_seminorm i).comp (continuous_apply b)
    · intro u
      have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun b _ ↦ ((u b).property.2 i).ne)
        (hmk (fun b ↦ (u b).val) i)
      rw [ENNReal.toReal_sum (fun b _ ↦ ((u b).property.2 i).ne)] at h
      change _ ≤ FunLike.coeAddMonoidHom (Seminorm ℂ (F → E₁)) (F → E₁) ℝ (∑ b, p b) u
      rw [map_sum, Finset.sum_apply]
      exact h
  have hback : Continuous e.symm := by
    apply continuous_pi
    intro b
    let L : E →ₗ[ℂ] E₁ := (LinearMap.proj b).comp e.symm.toLinearMap
    apply hE₁.continuous_of_continuous_comp L
    intro i
    apply Seminorm.continuous_of_le (hE.continuous_seminorm i)
    intro f
    exact ENNReal.toReal_mono (f.property.2 i).ne (hsl f.val b i)
  exact ⟨⟨e, hfor, hback⟩, fun _ _ ↦ rfl⟩

private theorem projectiveTensor_finiteFamily {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [PolynormableSpace ℂ E] [T2Space E] (F : Type*) [Finite F] :
    ∃ e : ProjectiveTensor E (F → ℂ) ≃L[ℂ] (F → E),
      ∀ u c b, e (u ⊗ₜ[ℂ] c) b = c b • u := by
  classical
  let := Fintype.ofFinite F
  let := PolynormableSpace.isTopologicalAddGroup ℂ E
  let := PolynormableSpace.continuousSMul ℂ E
  let : PolynormableSpace ℂ (F → ℂ) := (norm_withSeminorms ℂ _).toPolynormableSpace
  let e : ProjectiveTensor E (F → ℂ) ≃ₗ[ℂ] (F → E) := TensorProduct.piScalarRight ℂ ℂ E F
  have hfor : Continuous e := by
    apply (continuous_projectiveTensor_iff (E := E) (F := F → ℂ) (G := F → E) e.toLinearMap).mpr
    apply continuous_pi
    intro b
    exact ((continuous_apply b).comp continuous_snd).smul continuous_fst
  let P := ProjectiveTensor E (F → ℂ)
  let : IsTopologicalAddGroup P := inferInstanceAs (IsTopologicalAddGroup (ProjectiveTensor E (F → ℂ)))
  let : PolynormableSpace ℂ P := inferInstanceAs (PolynormableSpace ℂ (ProjectiveTensor E (F → ℂ)))
  have htm : @Continuous (E × (F → ℂ)) P _ _ (fun p ↦ p.1 ⊗ₜ[ℂ] p.2) :=
    (continuous_projectiveTensor_iff (E := E) (F := F → ℂ) (G := ProjectiveTensor E (F → ℂ))
      LinearMap.id).mp continuous_id
  have hback : Continuous e.symm := by
    have hs (u : F → E) : e.symm u = ∑ b, (u b ⊗ₜ[ℂ] Pi.single b (1 : ℂ)) := by
      conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
      exact Finset.sum_congr rfl fun b _ ↦ TensorProduct.piScalarRight_symm_single ℂ ℂ E F (u b) b
    have hs' (b : F) : @Continuous (F → E) P _ _ (fun u ↦ u b ⊗ₜ[ℂ] Pi.single b (1 : ℂ)) :=
      htm.comp (Continuous.prodMk (continuous_apply b)
        (continuous_const (y := (Pi.single b 1 : F → ℂ))))
    exact (continuous_finsetSum _ fun b _ ↦ hs' b).congr fun u ↦ (hs u).symm
  exact ⟨⟨e,hfor,hback⟩, fun _ _ _ ↦ rfl⟩

private theorem elementarySchwartz_latticeFinite_equiv (r : ℕ) (F : Type*) [Finite F] :
    ∃ e : ProjectiveTensor (RapidDecaySequence r) (F → ℂ) ≃L[ℂ] ElementarySchwartz 0 0 r F,
      ∀ s c (g : ElementaryLieGroup 0 0 r F), e (s ⊗ₜ[ℂ] c) g = s g.2.2.1 * c g.2.2.2 := by
  obtain ⟨A, hA⟩ := rapidDecaySequence_equiv_elementarySchwartz.{0} (r := r)
  let : T2Space (ElementarySchwartz 0 0 r PUnit.{1}) := elementarySchwartz_t2
  let : T2Space (RapidDecaySequence r) := A.toHomeomorph.isEmbedding.t2Space
  obtain ⟨B, hB⟩ := projectiveTensor_finiteFamily (E := RapidDecaySequence r) F
  obtain ⟨D, hD⟩ := elementarySchwartz_finiteFamily 0 0 r F
  let C := ContinuousLinearEquiv.piCongrRight (fun _ : F ↦ A)
  refine ⟨(B.trans C).trans D, fun s c g ↦ ?_⟩
  calc
    _ = _ := hD (C (B (s ⊗ₜ[ℂ] c))) g
    _ = _ := hA (B (s ⊗ₜ[ℂ] c) g.2.2.2) (g.1, g.2.1, g.2.2.1, PUnit.unit)
    _ = _ := congrArg (fun v : RapidDecaySequence r ↦ v g.2.2.1) (hB s c g.2.2.2)
    _ = _ := mul_comm _ _

/-- A point on the cover together with its discrete fibre. -/
private abbrev ElementaryCoverPoint (m n r : ℕ) (F : Type*) :=
  (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) × (Fin r → ℤ) × F

/-- The weighted derivative defining each elementary Schwartz seminorm. -/
private def elementaryWeightedJet {m n r : ℕ} {F : Type*}
    (f : ElementaryLieGroup m n r F → ℂ) (i : ElementarySchwartzIndex m n r)
    (p : ElementaryCoverPoint m n r F) : ℂ :=
  elementarySchwartzMonomial i.1 i.2.2.2 p.1.1 p.2.1 *
    elementaryPartial f i.2.1 i.2.2.1 p.1 p.2.1 p.2.2

/-- Each weighted derivative evaluation is a continuous linear functional. -/
private theorem exists_elementaryWeightedJetCLM {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (i : ElementarySchwartzIndex m n r) (p : ElementaryCoverPoint m n r F) :
    ∃ L : StrongDual ℂ (ElementarySchwartz m n r F), ∀ f, L f = elementaryWeightedJet f i p := by
  obtain ⟨L, hL⟩ := elementaryPartial_evaluation_continuousLinear i.2.1 i.2.2.1 p.1 p.2.1 p.2.2
  exact ⟨elementarySchwartzMonomial i.1 i.2.2.2 p.1.1 p.2.1 • L,
    fun f ↦ congrArg (_ * ·) (hL f)⟩

/-- A bound on all weighted derivative evaluations bounds the defining seminorm. -/
private theorem elementarySchwartzSeminorm_le_of_weightedJet {m n r : ℕ} {F : Type*}
    (f : ElementarySchwartz m n r F) (i : ElementarySchwartzIndex m n r)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ p, ‖elementaryWeightedJet f i p‖ ≤ M) :
    elementarySchwartzSeminorm i f ≤ M := by
  change (elementarySchwartzBound f.val i).toReal ≤ M
  rw [← ENNReal.ofReal_le_ofReal_iff hM, ENNReal.ofReal_toReal (f.property.2 i).ne]
  refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  change (‖elementaryWeightedJet f i (x, a, b)‖₊ : ℝ≥0∞) ≤ _
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (h (x, a, b))

/-- Each weighted derivative evaluation is bounded by its defining seminorm. -/
private theorem norm_elementaryWeightedJet_le {m n r : ℕ} {F : Type*}
    (f : ElementarySchwartz m n r F) (i : ElementarySchwartzIndex m n r)
    (p : ElementaryCoverPoint m n r F) :
    ‖elementaryWeightedJet f i p‖ ≤ elementarySchwartzSeminorm i f := by
  change (‖elementaryWeightedJet f i p‖₊ : ℝ≥0∞).toReal ≤ _
  exact ENNReal.toReal_mono (f.property.2 i).ne
    (le_iSup_of_le p.1 (le_iSup_of_le p.2.1 (le_iSup_of_le p.2.2 le_rfl)))

/-- If derivatives and weights separate into two factors, pointwise multiplication
induces an embedding from the injective tensor of the factor spaces. -/
private theorem elementary_product_tensor {m₁ n₁ r₁ m₂ n₂ r₂ m n r : ℕ}
    {F₁ F₂ F : Type*} [AddCommGroup F₁] [TopologicalSpace F₁] [DiscreteTopology F₁] [Finite F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [DiscreteTopology F₂] [Finite F₂]
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (pr : ElementaryLieGroup m n r F → ElementaryLieGroup m₁ n₁ r₁ F₁ × ElementaryLieGroup m₂ n₂ r₂ F₂)
    (π : ElementaryCoverPoint m n r F → ElementaryCoverPoint m₁ n₁ r₁ F₁ × ElementaryCoverPoint m₂ n₂ r₂ F₂)
    (idx : ElementarySchwartzIndex m n r → ElementarySchwartzIndex m₁ n₁ r₁ × ElementarySchwartzIndex m₂ n₂ r₂)
    (hπ : Function.Surjective π) (hi : Function.Surjective idx)
    (hsmooth : ∀ (f : ElementarySchwartz m₁ n₁ r₁ F₁) (g : ElementarySchwartz m₂ n₂ r₂ F₂) a b,
      ContDiff ℝ ∞ (fun x ↦ f (pr (elementaryCover x a b)).1 * g (pr (elementaryCover x a b)).2))
    (hjet : ∀ (f : ElementarySchwartz m₁ n₁ r₁ F₁) (g : ElementarySchwartz m₂ n₂ r₂ F₂) i p,
      elementaryWeightedJet (fun v ↦ f (pr v).1 * g (pr v).2) i p =
        elementaryWeightedJet f (idx i).1 (π p).1 * elementaryWeightedJet g (idx i).2 (π p).2)
    (hcomp : @IsHomeomorph (ProjectiveTensor (ElementarySchwartz m₁ n₁ r₁ F₁)
      (ElementarySchwartz m₂ n₂ r₂ F₂))
      (InjectiveTensor (ElementarySchwartz m₁ n₁ r₁ F₁) (ElementarySchwartz m₂ n₂ r₂ F₂)) _ _ id) :
    ∃ φ : ProjectiveTensor (ElementarySchwartz m₁ n₁ r₁ F₁) (ElementarySchwartz m₂ n₂ r₂ F₂)
        →ₗ[ℂ] ElementarySchwartz m n r F,
      IsEmbedding φ ∧ ∀ f g x, φ (f ⊗ₜ[ℂ] g) x = f (pr x).1 * g (pr x).2 := by
  classical
  let E := ElementarySchwartz m₁ n₁ r₁ F₁
  let D := ElementarySchwartz m₂ n₂ r₂ F₂
  let H := ElementarySchwartz m n r F
  let : PolynormableSpace ℂ E := elementarySchwartz_withSeminorms.toPolynormableSpace
  let : PolynormableSpace ℂ D := elementarySchwartz_withSeminorms.toPolynormableSpace
  let : T2Space E := elementarySchwartz_t2
  let : T2Space D := elementarySchwartz_t2
  let : IsTopologicalAddGroup H := elementarySchwartz_withSeminorms.isTopologicalAddGroup
  let p : SeminormFamily ℂ E _ := elementarySchwartzSeminorm
  let q : SeminormFamily ℂ D _ := elementarySchwartzSeminorm
  let r : SeminormFamily ℂ H _ := elementarySchwartzSeminorm
  let hp : WithSeminorms p := elementarySchwartz_withSeminorms
  let hq : WithSeminorms q := elementarySchwartz_withSeminorms
  let hr : WithSeminorms r := elementarySchwartz_withSeminorms
  have hpt (f : E) (g : D) (i : ElementarySchwartzIndex m n _) (x : ElementaryCoverPoint m n _ F) :
      ‖elementaryWeightedJet (fun v ↦ f (pr v).1 * g (pr v).2) i x‖ ≤
        p (idx i).1 f * q (idx i).2 g := by
    rw [hjet, norm_mul]
    exact mul_le_mul (norm_elementaryWeightedJet_le _ _ _)
      (norm_elementaryWeightedJet_le _ _ _) (norm_nonneg _) (apply_nonneg _ _)
  have hfin (f : E) (g : D) :
      (fun v ↦ f (pr v).1 * g (pr v).2) ∈ elementarySchwartzSubmodule m n _ F := by
    refine ⟨hsmooth f g, fun i ↦ lt_of_le_of_lt (b := ENNReal.ofReal (p (idx i).1 f * q (idx i).2 g))
      ?_ ENNReal.ofReal_lt_top⟩
    refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
    change (‖elementaryWeightedJet (fun v ↦ f (pr v).1 * g (pr v).2) i (x, a, b)‖₊ : ℝ≥0∞) ≤ _
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hpt f g i (x, a, b))
  let mul : E →ₗ[ℂ] D →ₗ[ℂ] H :=
    LinearMap.mk₂ ℂ (fun f g ↦ ⟨fun v ↦ f (pr v).1 * g (pr v).2, hfin f g⟩)
      (fun f g h ↦ Subtype.ext (funext fun x ↦ add_mul (f (pr x).1) (g (pr x).1) (h (pr x).2)))
      (fun c f g ↦ Subtype.ext (funext fun x ↦ mul_assoc c (f (pr x).1) (g (pr x).2)))
      (fun f g h ↦ Subtype.ext (funext fun x ↦ mul_add (f (pr x).1) (g (pr x).2) (h (pr x).2)))
      (fun c f g ↦ Subtype.ext (funext fun x ↦ mul_left_comm (f (pr x).1) c (g (pr x).2)))
  let φ : ProjectiveTensor E D →ₗ[ℂ] H := TensorProduct.lift mul
  have hφ' (f : E) (g : D) : φ (f ⊗ₜ[ℂ] g) = mul f g := TensorProduct.lift.tmul _ _
  have hφ : Continuous φ := by
    apply hr.continuous_of_continuous_comp
    intro i
    let R : Seminorm ℂ (E ⊗[ℂ] D) := (r i).comp φ
    have hR : ContinuousAt (fun v : E × D ↦ R (v.1 ⊗ₜ[ℂ] v.2)) 0 := by
      change Tendsto _ (𝓝 0) (𝓝 (R (0 ⊗ₜ[ℂ] 0)))
      rw [zero_tmul, map_zero]
      have hLeft : Tendsto (fun v : E × D ↦ p (idx i).1 v.1) (𝓝 0) (𝓝 0) := by
        have h := ((hp.continuous_seminorm (idx i).1).comp continuous_fst).tendsto (0 : E × D)
        change Tendsto (fun v : E × D ↦ p (idx i).1 v.1) _ (𝓝 (p (idx i).1 (0 : E × D).1)) at h
        simpa only [Prod.fst_zero, map_zero] using h
      have hRight : Tendsto (fun v : E × D ↦ q (idx i).2 v.2) (𝓝 0) (𝓝 0) := by
        have h := ((hq.continuous_seminorm (idx i).2).comp continuous_snd).tendsto (0 : E × D)
        change Tendsto (fun v : E × D ↦ q (idx i).2 v.2) _ (𝓝 (q (idx i).2 (0 : E × D).2)) at h
        simpa only [Prod.snd_zero, map_zero] using h
      have hUpper :
          Tendsto (fun v : E × D ↦ p (idx i).1 v.1 * q (idx i).2 v.2) (𝓝 0) (𝓝 0) := by
        simpa only [zero_mul] using hLeft.mul hRight
      refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun v ↦ ?_) hUpper
      change r i (φ (v.1 ⊗ₜ[ℂ] v.2)) ≤ _
      rw [hφ']
      exact elementarySchwartzSeminorm_le_of_weightedJet _ _ (by positivity) (hpt v.1 v.2 i)
    let P := fun s : {s : Seminorm ℂ (E ⊗[ℂ] D) //
      ContinuousAt (fun v : E × D ↦ s (v.1 ⊗ₜ[ℂ] v.2)) 0} ↦ s.val
    exact (withGeneratingSeminorms_spec _ P).continuous_seminorm ⟨R, hR⟩
  let φ₀ : InjectiveTensor E D →ₗ[ℂ] H := φ
  have hback : @Continuous (InjectiveTensor E D) (ProjectiveTensor E D) _ _ id :=
    hcomp.isInducing.continuous_iff.mpr (@continuous_id (InjectiveTensor E D) _)
  have hφ₀ : Continuous φ₀ := hφ.comp hback
  choose u hu using fun i (x : ElementaryCoverPoint m₁ n₁ r₁ F₁) ↦ exists_elementaryWeightedJetCLM i x
  choose v hv using fun j (y : ElementaryCoverPoint m₂ n₂ r₂ F₂) ↦ exists_elementaryWeightedJetCLM j y
  choose w hw using fun i (x : ElementaryCoverPoint m n _ F) ↦ exists_elementaryWeightedJetCLM i x
  have hemb : IsEmbedding φ₀ := by
    apply injectiveTensor_isEmbedding_of_generating_evaluations hp hq u v
      (fun i x _ hM ha ↦ elementarySchwartzSeminorm_le_of_weightedJet x i hM (fun a ↦ by rw [← hu i a x]; exact ha a))
      (fun j y _ hM hb ↦ elementarySchwartzSeminorm_le_of_weightedJet y j hM (fun b ↦ by rw [← hv j b y]; exact hb b))
      φ₀ hφ₀
    intro i j
    obtain ⟨k, hk⟩ := hi (i, j)
    refine ⟨r k, hr.continuous_seminorm _, fun x y z ↦ ?_⟩
    obtain ⟨c, hc⟩ := hπ (x, y)
    have he : tensorDualForm (u i x) (v j y) z = w k c (φ₀ z) := by
      suffices tensorDualForm (u i x) (v j y) = (w k c).toLinearMap.comp φ₀ from
        DFunLike.congr_fun this z
      apply TensorProduct.ext'
      intro f g
      rw [tensorDualForm_tmul, hu, hv]
      change _ = w k c (φ₀ (f ⊗ₜ[ℂ] g))
      rw [show φ₀ (f ⊗ₜ[ℂ] g) = mul f g from hφ' f g, hw]
      change _ = elementaryWeightedJet (fun z ↦ f (pr z).1 * g (pr z).2) k c
      rw [hjet, hk, hc]
    rw [he, hw]
    exact norm_elementaryWeightedJet_le _ _ _
  exact ⟨φ, hemb.comp hcomp.isEmbedding, fun f g x ↦ congrArg (fun h : H ↦ h x) (hφ' f g)⟩

universe ut

/-- Multiplying a Euclidean slice and a torus slice multiplies their independent
derivatives and the real weight. -/
private theorem elementary_real_torus_product {m n : ℕ}
    (hcomp : @IsHomeomorph (ProjectiveTensor (ElementarySchwartz m 0 0 PUnit.{1})
      (ElementarySchwartz 0 n 0 PUnit.{ut+1})) (InjectiveTensor (ElementarySchwartz m 0 0 PUnit.{1})
      (ElementarySchwartz 0 n 0 PUnit.{ut+1})) _ _ id) :
    ∃ φ : ProjectiveTensor (ElementarySchwartz m 0 0 PUnit.{1}) (ElementarySchwartz 0 n 0 PUnit.{ut+1})
        →ₗ[ℂ] ElementarySchwartz m n 0 PUnit.{1},
      IsEmbedding φ ∧ ∀ f g (h : ElementaryLieGroup m n 0 PUnit.{1}),
        φ (f ⊗ₜ[ℂ] g) h = f (h.1, 0, 0, PUnit.unit) * g (0, h.2.1, 0, PUnit.unit) := by
  let X := EuclideanSpace ℝ (Fin m)
  let Y := EuclideanSpace ℝ (Fin n)
  let O := EuclideanSpace ℝ (Fin 0)
  let pr (h : ElementaryLieGroup m n 0 PUnit.{1}) :
      ElementaryLieGroup m 0 0 PUnit.{1} × ElementaryLieGroup 0 n 0 PUnit.{ut+1} :=
    ((h.1, 0, 0, PUnit.unit), (0, h.2.1, 0, PUnit.unit))
  let π (p : ElementaryCoverPoint m n 0 PUnit.{1}) :
      ElementaryCoverPoint m 0 0 PUnit.{1} × ElementaryCoverPoint 0 n 0 PUnit.{ut+1} :=
    (((p.1.1, 0), 0, PUnit.unit), ((0, p.1.2), 0, PUnit.unit))
  let idx (i : ElementarySchwartzIndex m n 0) :
      ElementarySchwartzIndex m 0 0 × ElementarySchwartzIndex 0 n 0 :=
    ((i.1, i.2.1, 0, 0), (0, 0, i.2.2.1, 0))
  have hπ : Function.Surjective π := by
    rintro ⟨⟨⟨x, t₀⟩, a₀, b₀⟩, ⟨⟨x₀, t⟩, a₁, b₁⟩⟩
    refine ⟨((x,t), 0, PUnit.unit), ?_⟩
    exact Prod.ext (Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) (Subsingleton.elim _ _))
      (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Subsingleton.elim _ _))
  have hi : Function.Surjective idx := by
    rintro ⟨⟨α, β, γ₀, δ₀⟩, ⟨α₁, β₁, γ, δ₁⟩⟩
    refine ⟨(α, β, γ, 0), ?_⟩
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))))
  let L : X →L[ℝ] X × O := ContinuousLinearMap.inl ℝ X O
  let R : Y →L[ℝ] O × Y := ContinuousLinearMap.inr ℝ O Y
  let f₀ (f : ElementarySchwartz m 0 0 PUnit.{1}) (x : X) := f (elementaryCover (L x) 0 PUnit.unit)
  let g₀ (g : ElementarySchwartz 0 n 0 PUnit.{ut+1}) (y : Y) := g (elementaryCover (R y) 0 PUnit.unit)
  have hf₀ (f : ElementarySchwartz m 0 0 PUnit.{1}) : ContDiff ℝ ∞ (f₀ f) :=
    (f.property.1 0 PUnit.unit).comp L.contDiff
  have hg₀ (g : ElementarySchwartz 0 n 0 PUnit.{ut+1}) : ContDiff ℝ ∞ (g₀ g) :=
    (g.property.1 0 PUnit.unit).comp R.contDiff
  have he (f : ElementarySchwartz m 0 0 PUnit.{1}) (g : ElementarySchwartz 0 n 0 PUnit.{ut+1})
      (a : Fin 0 → ℤ) (b : PUnit.{1}) (x : X × Y) :
      f (pr (elementaryCover x a b)).1 * g (pr (elementaryCover x a b)).2 = f₀ f x.1 * g₀ g x.2 := by
    change f (x.1, _, 0, PUnit.unit) * g (0, _, 0, PUnit.unit) =
      f (elementaryCover (L x.1) 0 PUnit.unit) * g (elementaryCover (R x.2) 0 PUnit.unit)
    congr 1
  refine elementary_product_tensor pr π idx hπ hi (fun f g a b ↦ ?_) (fun f g i p ↦ ?_) hcomp
  · simpa only [he, Function.comp_apply] using ((hf₀ f).comp contDiff_fst).mul ((hg₀ g).comp contDiff_snd)
  rcases p with ⟨⟨x, t⟩, a, b⟩
  let l : List X := (List.ofFn fun j ↦ List.replicate (i.2.1 j) (EuclideanSpace.single j 1)).flatten
  let d : List Y := (List.ofFn fun j ↦ List.replicate (i.2.2.1 j) (EuclideanSpace.single j 1)).flatten
  have hm (f : ElementarySchwartz m 0 0 PUnit.{1}) :
      elementaryPartial f i.2.1 0 (x, 0) 0 PUnit.unit = listDerivative (f₀ f) l x := by
    rw [show f₀ f = (fun q ↦ f (elementaryCover q 0 PUnit.unit)) ∘ L from rfl,
      listDerivative_comp_linear L (f.property.1 _ _)]
    have hL (j : Fin m) : L (EuclideanSpace.single j 1) = (EuclideanSpace.single j 1, 0) := rfl
    have hmap : l.map L =
        (List.ofFn fun j ↦ List.replicate (i.2.1 j) (EuclideanSpace.single j 1, 0)).flatten := by
      simp only [l, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate, hL]
    rw [hmap]
    let eval (v : List (X × O)) := listDerivative (fun u ↦ f (elementaryCover u 0 PUnit.unit)) v (x, 0)
    change eval (_ ++ _) = eval _
    rw [List.ofFn_zero, List.flatten_nil, List.append_nil]
  have hn (g : ElementarySchwartz 0 n 0 PUnit.{ut+1}) :
      elementaryPartial g 0 i.2.2.1 (0, t) 0 PUnit.unit = listDerivative (g₀ g) d t := by
    rw [show g₀ g = (fun q ↦ g (elementaryCover q 0 PUnit.unit)) ∘ R from rfl,
      listDerivative_comp_linear R (g.property.1 _ _)]
    have hR (j : Fin n) : R (EuclideanSpace.single j 1) = (0, EuclideanSpace.single j 1) := rfl
    have hmap : d.map R =
        (List.ofFn fun j ↦ List.replicate (i.2.2.1 j) (0, EuclideanSpace.single j 1)).flatten := by
      simp only [d, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate, hR]
    rw [hmap]
    let eval (v : List (O × Y)) := listDerivative (fun u ↦ g (elementaryCover u 0 PUnit.unit)) v (0, t)
    change eval (_ ++ _) = eval _
    rw [List.ofFn_zero, List.flatten_nil, List.nil_append]
  have hmul :
      elementaryPartial (fun v ↦ f (pr v).1 * g (pr v).2) i.2.1 i.2.2.1 (x, t) a b =
        elementaryPartial f i.2.1 0 (x, 0) 0 PUnit.unit *
          elementaryPartial g 0 i.2.2.1 (0, t) 0 PUnit.unit := by
    rw [hm f, hn g]
    have h := listDerivative_prod (hf₀ f) (hg₀ g) l d x t
    have hl : l.map (fun q ↦ (q, (0 : Y))) =
        (List.ofFn fun j ↦ List.replicate (i.2.1 j) (EuclideanSpace.single j 1, 0)).flatten := by
      simp only [l, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate]
    have hd : d.map (fun q ↦ ((0 : X), q)) =
        (List.ofFn fun j ↦ List.replicate (i.2.2.1 j) (0, EuclideanSpace.single j 1)).flatten := by
      simp only [d, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate]
    rw [hl, hd] at h
    simpa only [elementaryPartial, listDerivative, he] using h
  dsimp only [elementaryWeightedJet, idx, π, Prod.fst, Prod.snd]
  rw [hmul]
  simp [elementarySchwartzMonomial, mul_assoc]

/-- Multiplication by a discrete slice scales every real and torus derivative
by that slice's value. -/
private theorem elementary_cont_discrete_product {m n r : ℕ} {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    (hcomp : @IsHomeomorph (ProjectiveTensor (ElementarySchwartz m n 0 PUnit.{1})
      (ElementarySchwartz 0 0 r F)) (InjectiveTensor (ElementarySchwartz m n 0 PUnit.{1})
      (ElementarySchwartz 0 0 r F)) _ _ id) :
    ∃ φ : ProjectiveTensor (ElementarySchwartz m n 0 PUnit.{1}) (ElementarySchwartz 0 0 r F)
        →ₗ[ℂ] ElementarySchwartz m n r F,
      IsEmbedding φ ∧ ∀ f g (h : ElementaryLieGroup m n r F),
        φ (f ⊗ₜ[ℂ] g) h = f (h.1, h.2.1, 0, PUnit.unit) * g (0, 0, h.2.2) := by
  let pr (h : ElementaryLieGroup m n r F) :
      ElementaryLieGroup m n 0 PUnit.{1} × ElementaryLieGroup 0 0 r F :=
    ((h.1, h.2.1, 0, PUnit.unit), (0, 0, h.2.2))
  let π (p : ElementaryCoverPoint m n r F) :
      ElementaryCoverPoint m n 0 PUnit.{1} × ElementaryCoverPoint 0 0 r F :=
    ((p.1, 0, PUnit.unit), ((0, 0), p.2))
  let idx (i : ElementarySchwartzIndex m n r) :
      ElementarySchwartzIndex m n 0 × ElementarySchwartzIndex 0 0 r :=
    ((i.1, i.2.1, i.2.2.1, 0), (0, 0, 0, i.2.2.2))
  have hπ : Function.Surjective π := by
    rintro ⟨⟨x, a₀, b₀⟩, ⟨t, a, b⟩⟩
    exact ⟨(x, a, b), Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
      (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  have hi : Function.Surjective idx := by
    rintro ⟨⟨α, β, γ, δ₀⟩, ⟨α₁, β₁, γ₁, δ⟩⟩
    exact ⟨(α, β, γ, δ), Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))))
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)))⟩
  refine elementary_product_tensor pr π idx hπ hi (fun f g a b ↦ ?_) (fun f g i p ↦ ?_) hcomp
  · exact (f.property.1 0 PUnit.unit).mul (contDiff_const (c := g (0, 0, a, b)))
  rcases p with ⟨x, a, b⟩
  dsimp only [elementaryWeightedJet, idx, π, Prod.fst, Prod.snd]
  rw [elementaryPartial_zero]
  have hd : g (elementaryCover (0, 0) a b) = g (0, 0, a, b) :=
    congrArg g.val (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))
  rw [hd]
  have hf :
      elementaryPartial (fun v ↦ f (pr v).1 * g (pr v).2) i.2.1 i.2.2.1 x a b =
        elementaryPartial f i.2.1 i.2.2.1 x 0 PUnit.unit * g (0, 0, a, b) := by
    let v : List (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
      (List.ofFn fun j ↦ List.replicate (i.2.1 j) (EuclideanSpace.single j 1, 0)).flatten ++
        (List.ofFn fun j ↦ List.replicate (i.2.2.1 j) (0, EuclideanSpace.single j 1)).flatten
    change iteratedFDeriv ℝ v.length (fun u ↦ f (elementaryCover u 0 PUnit.unit) • g (0, 0, a, b)) x v.get = _
    have hs : ContDiffAt ℝ (v.length : ℕ∞ω) (fun u ↦ f (elementaryCover u 0 PUnit.unit)) x :=
      (f.property.1 0 PUnit.unit).contDiffAt.of_le (by
        exact_mod_cast (le_top : (v.length : ℕ∞) ≤ ⊤))
    rw [iteratedFDeriv_smul_const_apply hs]
    rfl
  rw [hf]
  simp only [elementarySchwartzMonomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, one_mul]
  ring

end ElementarySchwartzTensorProof

variable [hF : Finite F]

include hF in
/-- Paper: Lemma D.1.3.7(1), p. 992. Multiplying the four factors pointwise on
pure tensors gives a linear embedding that induces the projective tensor product topology. -/
theorem elementarySchwartzTensor_isEmbedding :
    ∃ φ : ElementarySchwartzTensor m n r F →ₗ[ℂ] ElementarySchwartz m n r F,
      IsEmbedding φ ∧
        ∀ (u : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) (v : ElementarySchwartz 0 n 0 PUnit)
          (s : RapidDecaySequence r) (c : F → ℂ) (g : ElementaryLieGroup m n r F),
          φ (elementarySchwartzTmul u v s c) g =
            u g.1 * v (0, g.2.1, 0, PUnit.unit) * s g.2.2.1 * c g.2.2.2 := by
  classical
  cases isEmpty_or_nonempty F with
  | inl h =>
    let : IsEmpty F := h
    have : Subsingleton (ElementarySchwartzTensor m n r F) := by
      change Subsingleton ((_ ⊗[ℂ] _) ⊗[ℂ] (RapidDecaySequence r ⊗[ℂ] (F → ℂ)))
      infer_instance
    exact ⟨0, IsEmbedding.of_subsingleton _, fun _ _ _ _ g ↦ isEmptyElim g.2.2.2⟩
  | inr h =>
    let := Fintype.ofFinite F
    let : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩
    let : AddCommGroup F := (Fintype.equivFin F).addCommGroup
    let : TopologicalSpace F := ⊥
    let : DiscreteTopology F := discreteTopology_bot F
    let R := ElementarySchwartz m 0 0 PUnit.{1}
    let T := ElementarySchwartz 0 n 0 PUnit
    let RT := ElementarySchwartz m n 0 PUnit.{1}
    let D := ElementarySchwartz 0 0 r F
    let S := SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ
    let S₁ := ProjectiveTensor S T
    let S₂ := ProjectiveTensor (RapidDecaySequence r) (F → ℂ)
    let : PolynormableSpace ℂ R := elementarySchwartz_withSeminorms.toPolynormableSpace
    let : PolynormableSpace ℂ T := elementarySchwartz_withSeminorms.toPolynormableSpace
    let : PolynormableSpace ℂ RT := elementarySchwartz_withSeminorms.toPolynormableSpace
    let : PolynormableSpace ℂ D := elementarySchwartz_withSeminorms.toPolynormableSpace
    let : PolynormableSpace ℂ S := (schwartz_withSeminorms ℂ _ _).toPolynormableSpace
    let : PolynormableSpace ℂ S₂ := (withGeneratingSeminorms_spec _ _).toPolynormableSpace
    let : T2Space R := elementarySchwartz_t2
    let : T2Space T := elementarySchwartz_t2
    let : T2Space RT := elementarySchwartz_t2
    let : T2Space D := elementarySchwartz_t2
    obtain ⟨eR, heR⟩ := elementarySchwartz_tensorRealFactor_equiv m
    obtain ⟨eD, heD⟩ := elementarySchwartz_latticeFinite_equiv r F
    let : T2Space S₂ := eD.toHomeomorph.symm.t2Space
    have hRT : @IsHomeomorph (ProjectiveTensor R T) (InjectiveTensor R T) _ _ id :=
      (elementarySchwartz_nuclear_of_finite : IsNuclearTVS T).tensorComparison_right
    obtain ⟨L, hL, hLt⟩ := elementary_real_torus_product hRT
    let iT := ContinuousLinearMap.id ℂ T
    let A : S₁ →ₗ[ℂ] RT := L.comp (projectiveTensorMap eR.toLinearMap iT.toLinearMap)
    have hA : IsEmbedding A :=
      hL.comp (projectiveTensorMap_isEmbedding_of_comparisons eR.toContinuousLinearMap iT
        eR.toHomeomorph.isEmbedding IsEmbedding.id
        (elementarySchwartz_nuclear_of_finite : IsNuclearTVS T).tensorComparison_right hRT)
    have hRD : @IsHomeomorph (ProjectiveTensor RT D) (InjectiveTensor RT D) _ _ id :=
      (elementarySchwartz_nuclear_of_finite : IsNuclearTVS D).tensorComparison_right
    obtain ⟨M, hM, hMt⟩ := elementary_cont_discrete_product hRD
    have hS₂ : IsNuclearTVS S₂ :=
      nuclear_of_equiv eD.symm (elementarySchwartz_nuclear_of_finite : IsNuclearTVS D)
    let C : S₁ →L[ℂ] RT := ⟨A, hA.continuous⟩
    have hCD :=
      projectiveTensorMap_isEmbedding_of_comparisons C eD.toContinuousLinearMap hA
        eD.toHomeomorph.isEmbedding hS₂.tensorComparison_right hRD
    let φ : ElementarySchwartzTensor m n r F →ₗ[ℂ] ElementarySchwartz m n r F :=
      M.comp (projectiveTensorMap C.toLinearMap eD.toLinearMap)
    refine ⟨φ, hM.comp hCD, fun u v s c g ↦ ?_⟩
    change M (A (u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] eD (s ⊗ₜ[ℂ] c)) g = _
    rw [hMt, heD]
    change L (eR u ⊗ₜ[ℂ] v) (g.1, g.2.1, 0, PUnit.unit) * _ = _
    rw [hLt, heR]
    exact (mul_assoc _ _ _).symm

section ElementaryMontel

open Metric
open scoped BoundedContinuousFunction

/-- Increasing a coordinate multiplicity inserts one copy of that direction. -/
private theorem replicateDirs_perm {d : ℕ} {V : Type*} (v : Fin d → V)
    (β : Fin d → ℕ) (j : Fin d) :
    (v j :: (List.ofFn fun i ↦ List.replicate (β i) (v i)).flatten).Perm
      (List.ofFn fun i ↦ List.replicate ((β + Pi.single j 1 : Fin d → ℕ) i) (v i)).flatten := by
  let indices (γ : Fin d → ℕ) := (List.finRange d).flatMap fun i ↦ List.replicate (γ i) i
  have hmap (γ : Fin d → ℕ) : (indices γ).map v =
      (List.ofFn fun i ↦ List.replicate (γ i) (v i)).flatten := by
    simp [indices, List.ofFn_eq_map, List.flatMap, Function.comp_def]
  have hcount (γ : Fin d → ℕ) (i : Fin d) : (indices γ).count i = γ i := by
    dsimp only [indices]
    rw [List.count_flatMap, ← Fin.sum_univ_def]
    simp [List.count_replicate]
  have hperm : (j :: indices β).Perm (indices (β + Pi.single j 1)) := by
    rw [List.perm_iff_count]
    intro i
    simp only [List.count_cons, hcount, beq_iff_eq, Pi.add_apply, Pi.single_apply, eq_comm (a := j)]
  simpa only [List.map_cons, hmap] using hperm.map v

/-- The next-order seminorms give a common Lipschitz constant for each mixed partial. -/
private theorem elementaryPartial_lipschitz_bounded [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] {S : Set (ElementarySchwartz m n r F)} (hS : IsVonNBounded ℂ S)
    (β : Fin m → ℕ) (γ : Fin n → ℕ) :
    ∃ C : ℝ≥0, ∀ f ∈ S, ∀ a b, LipschitzWith C (fun x ↦ elementaryPartial f β γ x a b) := by
  classical
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let B := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let v (j : Fin m) : X := (EuclideanSpace.single j 1, 0)
  let w (j : Fin n) : X := (0, EuclideanSpace.single j 1)
  let u (α : Fin m → ℕ) := (List.ofFn fun i ↦ List.replicate (α i) (v i)).flatten
  let t (δ : Fin n → ℕ) := (List.ofFn fun i ↦ List.replicate (δ i) (w i)).flatten
  let idx : Fin m ⊕ Fin n → ElementarySchwartzIndex m n r := Sum.elim
    (fun i ↦ (0, β + Pi.single i 1, γ, 0)) (fun j ↦ (0, β, γ + Pi.single j 1, 0))
  choose M hM hBound using elementarySchwartz_withSeminorms.isVonNBounded_iff_seminorm_bounded.mp hS
  obtain ⟨C, hC, hnorm⟩ := B.exists_opNorm_le (F := ℂ)
  let A := ∑ j, M (idx j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ (hM _).le
  refine ⟨⟨C * A, mul_nonneg hC.le hA⟩, fun f hf a b ↦ ?_⟩
  let g : X → ℂ := fun x ↦ f (elementaryCover x a b)
  let l := u β ++ t γ
  let D (l : List X) (x : X) := iteratedFDeriv ℝ l.length g x l.get
  have hs := f.property.1 a b
  have hdiff : Differentiable ℝ (D l) :=
    ((ContinuousMultilinearMap.apply ℝ _ ℂ l.get).contDiff.comp
      (hs.iteratedFDeriv_right (m := ∞) (by simp))).differentiable (by simp)
  apply lipschitzWith_of_nnNorm_fderiv_le hdiff
  intro x
  change ‖fderiv ℝ (D l) x‖ ≤ C * A
  apply hnorm hA
  intro j
  have hcons (z : X) : fderiv ℝ (D l) x z = D (z :: l) x :=
    ((hs.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top l.length) x
      ).iteratedFDeriv_succ_apply_left' (m := (z :: l).get)).symm
  have heq : D (B j :: l) x = elementaryPartial f (idx j).2.1 (idx j).2.2.1 x a b := by
    cases j with
    | inl i =>
      have hB : B (.inl i) = v i := by simp [B, Module.Basis.prod_apply, v]
      rw [hB]
      exact iteratedFDeriv_apply_list_perm hs id ((replicateDirs_perm v β i).append_right (t γ)) x
    | inr i =>
      have hB : B (.inr i) = w i := by simp [B, Module.Basis.prod_apply, w]
      rw [hB]
      have hp : (w i :: l).Perm (u β ++ t (γ + Pi.single i 1)) :=
        (List.perm_middle ..).symm.trans ((replicateDirs_perm w γ i).append_left _)
      exact iteratedFDeriv_apply_list_perm hs id hp x
  rw [hcons, heq]
  have hz : (0, (idx j).2.1, (idx j).2.2.1, 0) = idx j := by cases j <;> rfl
  apply (zero_monomial_partial_le _ _ f x a b).trans
  rw [hz]
  exact (hBound _ f hf).le.trans (Finset.single_le_sum (fun k _ ↦ (hM (idx k)).le) (Finset.mem_univ j))

/-- A mixed partial multiplied by its real and lattice monomials. -/
private def weightedPartial (i : ElementarySchwartzIndex m n r) (f : ElementarySchwartz m n r F)
    (x : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (a : Fin r → ℤ) (b : F) : ℂ :=
  elementarySchwartzMonomial i.1 i.2.2.2 x.1 a * elementaryPartial f i.2.1 i.2.2.1 x a b

/-- On each coordinate box the partials of a bounded sequence have a uniformly Cauchy
subsequence. A countable product gives the same subsequence for all boxes and orders. -/
private theorem elementarySchwartz_box_subsequence [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] {S : Set (ElementarySchwartz m n r F)} (hS : IsVonNBounded ℂ S)
    (f : ℕ → ElementarySchwartz m n r F) (hf : ∀ k, f k ∈ S) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ (i : ElementarySchwartzIndex m n r) (N : ℕ) (ε : ℝ), 0 < ε →
      ∀ᶠ jk : ℕ × ℕ in atTop, ∀ x a b, (∀ j, |x.1 j| ≤ (N : ℝ)) → (∀ j, |a j| ≤ (N : ℤ)) →
        ‖weightedPartial i (f (s jk.1)) x a b - weightedPartial i (f (s jk.2)) x a b‖ < ε := by
  classical
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let K (N : ℕ) := (Fin m → Icc (-(N : ℝ)) N) × (Fin n → Icc (0 : ℝ) 1) ×
    (Fin r → Icc (-(N : ℤ)) N) × F
  let xt (N : ℕ) (z : K N) : X :=
    (WithLp.toLp 2 (fun j ↦ (z.1 j : ℝ)), WithLp.toLp 2 (fun j ↦ (z.2.1 j : ℝ)))
  let a (N : ℕ) (z : K N) (j : Fin r) : ℤ := z.2.2.1 j
  have hxt (N) : Continuous (xt N) := by
    dsimp [xt, K]
    exact ((PiLp.continuous_toLp ..).comp (continuous_pi fun _ ↦ by fun_prop)).prodMk
      ((PiLp.continuous_toLp ..).comp (continuous_pi fun _ ↦ by fun_prop))
  have ha (N) : Continuous (fun z : K N ↦ (a N z, z.2.2.2)) := by dsimp [a]; fun_prop
  let I := ElementarySchwartzIndex m n r × ℕ
  let J (p : I) (k : ℕ) : K p.2 →ᵇ ℂ := .mkOfCompact
    ⟨fun z ↦ elementaryPartial (f k) p.1.2.1 p.1.2.2.1 (xt p.2 z) (a p.2 z) z.2.2.2, by
      apply Continuous.comp (g := fun z : X × ((Fin r → ℤ) × F) ↦
        elementaryPartial (f k) p.1.2.1 p.1.2.2.1 z.1 z.2.1 z.2.2) _ ((hxt _).prodMk (ha _))
      exact continuous_prod_of_discrete_right.mpr fun ab ↦
        (elementaryPartial_descends _ _ _ _ _ ((f k).property.1 ab.1 ab.2)).1.continuous⟩
  have hcompact (p : I) : IsCompact (closure (range (J p))) := by
    obtain ⟨C, _, hC⟩ := elementarySchwartz_withSeminorms.isVonNBounded_iff_seminorm_bounded.mp
      hS (0, p.1.2.1, p.1.2.2.1, 0)
    obtain ⟨L, hL⟩ := elementaryPartial_lipschitz_bounded hS p.1.2.1 p.1.2.2.1
    apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 C) (isCompact_closedBall _ _)
    · rintro _ z ⟨k, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((zero_monomial_partial_le _ _ (f k) _ _ _).trans (hC _ (hf k)).le)
    · intro z
      apply Metric.equicontinuousAt_of_continuity_modulus
        (fun y ↦ (L : ℝ) * dist (xt _ z) (xt _ y))
      · have hcont : Continuous (fun y : K p.2 ↦ (L : ℝ) * dist (xt _ z) (xt _ y)) := by fun_prop
        simpa only [dist_self, mul_zero] using hcont.tendsto z
      · have he := (ha p.2).continuousAt (x := z)
          |>.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds (mem_singleton (a p.2 z, z.2.2.2)))
        filter_upwards [he] with y hy
        rintro ⟨_, k, rfl⟩
        change (a p.2 y, y.2.2.2) = (a p.2 z, z.2.2.2) at hy
        change dist (elementaryPartial _ _ _ _ _ _) (elementaryPartial _ _ _ _ _ _) ≤ _
        rw [(Prod.mk.inj hy).1, (Prod.mk.inj hy).2]
        exact (hL (f k) (hf k) _ _).dist_le_mul _ _
  obtain ⟨g, -, s, hs, hlim⟩ := (isCompact_univ_pi hcompact).tendsto_subseq
    (x := fun k p ↦ J p k) (fun k p _ ↦ subset_closure (mem_range_self k))
  refine ⟨s, hs, fun i N ε hε ↦ ?_⟩
  let W : K N →ᵇ ℂ := .mkOfCompact ⟨fun z ↦ elementarySchwartzMonomial i.1 i.2.2.2 (xt N z).1 (a N z), by
    dsimp [elementarySchwartzMonomial, xt, a, K]; fun_prop⟩
  have hlim' := (tendsto_pi_nhds.mp hlim (i, N)).const_mul W
  have hc := Metric.cauchySeq_iff.mp hlim'.cauchySeq ε hε
  obtain ⟨k₀, hk⟩ := hc
  filter_upwards [eventually_ge_atTop (k₀,k₀)] with jk hj
  intro x v b hx hv
  choose t ht he using fun j ↦ AddCircle.eq_coe_Ico (x.2 j : AddCircle (1 : ℝ))
  let z : K N := (fun j ↦ ⟨x.1 j, abs_le.mp (hx j)⟩, fun j ↦ ⟨t j, (ht j).1, (ht j).2.le⟩,
    fun j ↦ ⟨v j, abs_le.mp (hv j)⟩, b)
  have hcover : elementaryCover (xt N z) v b = elementaryCover x v b :=
    Prod.ext rfl (Prod.ext (funext he) rfl)
  have hval (k) : (W * J (i,N) k) z = weightedPartial i (f k) x v b :=
    congrArg (_ * ·) ((elementaryPartial_descends _ _ _ _ _ ((f k).property.1 v b)).2 _ _ hcover)
  rw [← hval, ← hval, ← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (hk _ hj.1 _ hj.2)

/-- One additional coordinate weight gives uniform decay of a bounded family's
weighted partials outside a sufficiently large real and lattice box. -/
private theorem elementarySchwartz_uniform_tail [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] {S : Set (ElementarySchwartz m n r F)} (hS : IsVonNBounded ℂ S)
    (i : ElementarySchwartzIndex m n r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x a b, ¬ ((∀ j, |x.1 j| ≤ (N : ℝ)) ∧ (∀ j, |a j| ≤ (N : ℤ))) →
      ∀ f ∈ S, ‖weightedPartial i f x a b‖ < ε := by
  classical
  let step : Fin m ⊕ Fin r → ElementarySchwartzIndex m n r := Sum.elim
    (fun j ↦ (i.1 + Pi.single j 1, i.2)) (fun j ↦ (i.1, i.2.1, i.2.2.1, i.2.2.2 + Pi.single j 1))
  choose M hM hBound using elementarySchwartz_withSeminorms.isVonNBounded_iff_seminorm_bounded.mp hS
  let A := ∑ j, M (step j)
  obtain ⟨N, hN⟩ := exists_nat_gt (A / ε)
  refine ⟨N, fun x a b hout f hf ↦ ?_⟩
  let z : Fin m ⊕ Fin r → ℂ := Sum.elim (fun j ↦ (x.1 j : ℝ)) (fun j ↦ (a j : ℤ))
  have hprod {d : ℕ} (v : Fin d → ℂ) (α : Fin d → ℕ) (j : Fin d) :
      (∏ k, v k ^ (α k + (Pi.single j 1 : Fin d → ℕ) k)) = (∏ k, v k ^ α k) * v j := by
    simp_rw [pow_add, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j] <;> simp_all [Pi.single_eq_of_ne]
  have hstep (j) : weightedPartial (step j) f x a b = z j * weightedPartial i f x a b := by
    cases j <;> simp only [step, z, Sum.elim_inl, Sum.elim_inr, weightedPartial, elementarySchwartzMonomial,
      Pi.add_apply, hprod] <;> ring
  obtain ⟨j, hj⟩ : ∃ j, (N : ℝ) < ‖z j‖ := by
    by_contra! hn
    exact hout ⟨fun k ↦ by simpa [z, Real.norm_eq_abs] using hn (.inl k),
      fun k ↦ by exact_mod_cast (show |(a k : ℝ)| ≤ N by simpa [z] using hn (.inr k))⟩
  have hle := monomial_partial_le_seminorm (step j).1 (step j).2.1 (step j).2.2.1
    (step j).2.2.2 f x a b
  change ‖weightedPartial (step j) f x a b‖ ≤ elementarySchwartzSeminorm (step j) f at hle
  rw [hstep, norm_mul] at hle
  have hhi := (hle.trans_lt (hBound _ f hf)).trans_le
    (Finset.single_le_sum (fun k _ ↦ (hM (step k)).le) (Finset.mem_univ j))
  exact lt_of_mul_lt_mul_left (hhi.trans (((div_lt_iff₀ hε).mp hN).trans
    (mul_lt_mul_of_pos_right hj hε))) (norm_nonneg _)

/-- A bounded sequence has a subsequence Cauchy in every defining seminorm. -/
private theorem elementarySchwartz_montel_group [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] : MontelSpace ℂ (ElementarySchwartz m n r F) := by
  let E := ElementarySchwartz m n r F
  obtain ⟨_, _, hmet, hc⟩ := elementarySchwartz_isFrechet (m := m) (n := n) (r := r) (F := F)
  have : CompleteSpace E := by rwa [IsUniformAddGroup.rightUniformSpace_eq] at hc
  constructor
  intro S hclosed hS
  apply IsSeqCompact.isCompact
  intro f hf
  obtain ⟨s, hs, hbox⟩ := elementarySchwartz_box_subsequence hS f hf
  have hcauchy : CauchySeq (f ∘ s) := by
    rw [CauchySeq, IsUniformAddGroup.cauchy_map_iff_tendsto, and_iff_right atTop_neBot,
      prod_atTop_atTop_eq, elementarySchwartz_withSeminorms.tendsto_nhds]
    intro i ε hε
    obtain ⟨N, hN⟩ := elementarySchwartz_uniform_tail hS i (show 0 < ε / 4 by positivity)
    filter_upwards [hbox i N (ε/2) (half_pos hε)] with jk hjk
    simp only [sub_zero, Function.comp_apply]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    change (elementarySchwartzBound _ i).toReal ≤ ε / 2
    rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le,
      ENNReal.ofReal_toReal ((f (s jk.1) - f (s jk.2)).property.2 _).ne]
    refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    apply ENNReal.ofReal_le_ofReal
    have hsub (u v : E) : weightedPartial i (u - v) x a b =
        weightedPartial i u x a b - weightedPartial i v x a b := by
      obtain ⟨L, hL⟩ := elementaryPartial_evaluation_continuousLinear i.2.1 i.2.2.1 x a b
      simp only [weightedPartial, ← hL, map_sub, mul_sub]
    change ‖weightedPartial i _ x a b‖ ≤ ε / 2
    rw [hsub]
    by_cases h : (∀ j, |x.1 j| ≤ (N : ℝ)) ∧ (∀ j, |a j| ≤ (N : ℤ))
    · exact (hjk x a b h.1 h.2).le
    · have hb := hN x a b h
      linarith [norm_sub_le (weightedPartial i (f (s jk.1)) x a b)
        (weightedPartial i (f (s jk.2)) x a b), hb _ (hf (s jk.1)), hb _ (hf (s jk.2))]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨g, hclosed.mem_of_tendsto hg (.of_forall fun k ↦ hf (s k)), s, hs, hg⟩

/-- The smoothness and decay conditions only use the finite factor as an index.
Realize a nonempty finite index as a cyclic group to apply the Fréchet theorem. -/
private theorem elementarySchwartz_frechet_montel :
    IsFrechetTVS (ElementarySchwartz m n r F) ∧ MontelSpace ℂ (ElementarySchwartz m n r F) := by
  classical
  let E := ElementarySchwartz m n r F
  cases isEmpty_or_nonempty F with
  | inl h =>
    have : Subsingleton E := ⟨fun x y ↦ Subtype.ext (funext fun g ↦ isEmptyElim g.2.2.2)⟩
    exact ⟨⟨inferInstance, (withGeneratingSeminorms_spec _ _).toPolynormableSpace,
      inferInstance, inferInstance⟩, ⟨fun S _ _ ↦ S.toFinite.isCompact⟩⟩
  | inr h =>
    let := Fintype.ofFinite F
    let : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩
    let : AddCommGroup F := (Fintype.equivFin F).addCommGroup
    let : TopologicalSpace F := ⊥
    let : DiscreteTopology F := discreteTopology_bot F
    exact ⟨elementarySchwartz_isFrechet, elementarySchwartz_montel_group⟩

end ElementaryMontel

section TensorDensity

open Function

variable [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]

/-- Evaluation at any point of the elementary group is continuous. -/
theorem elementarySchwartz_eval (g : ElementaryLieGroup m n r F) :
    ∃ L : StrongDual ℂ (ElementarySchwartz m n r F), ∀ f, L f = f g := by
  obtain ⟨t, ht⟩ := elementaryCover_surjective g.2.2.1 g.2.2.2 g.1 g.2.1
  simpa only [elementaryPartial_zero, ht] using
    elementaryPartial_evaluation_continuousLinear (0 : Fin m → ℕ) (0 : Fin n → ℕ)
      (g.1, t) g.2.2.1 g.2.2.2

private abbrev ElementaryDisk (f : ElementarySchwartz m n r F) :=
  {h : ElementarySchwartz m n r F // ∀ i, elementarySchwartzSeminorm i h ≤ elementarySchwartzSeminorm i f}

/-- A seminorm-bounded closed disk carries the pointwise topology by compactness. -/
private theorem elementaryDisk_isEmbedding (f : ElementarySchwartz m n r F) :
    IsEmbedding (fun h : ElementaryDisk f ↦ h.val.val) := by
  let S := {h : ElementarySchwartz m n r F | ∀ i, elementarySchwartzSeminorm i h ≤ elementarySchwartzSeminorm i f}
  have hs : IsClosed S := by
    rw [show S = ⋂ i, {h : ElementarySchwartz m n r F | elementarySchwartzSeminorm i h ≤
      elementarySchwartzSeminorm i f} from by ext; simp [S]]
    exact isClosed_iInter fun i ↦ isClosed_le (elementarySchwartz_withSeminorms.continuous_seminorm i)
      continuous_const
  have hb : IsVonNBounded ℂ S := elementarySchwartz_withSeminorms.isVonNBounded_iff_seminorm_bounded.mpr
    fun i ↦ ⟨elementarySchwartzSeminorm i f + 1, by positivity, fun h hh ↦ (hh i).trans_lt (lt_add_one _)⟩
  let : CompactSpace (ElementaryDisk f) := isCompact_iff_compactSpace.mp
    ((elementarySchwartz_frechet_montel (m := m) (n := n) (r := r) (F := F)).2.1 S hs hb)
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · apply continuous_pi
    intro g
    obtain ⟨L, hL⟩ := elementarySchwartz_eval g
    exact (show (fun h : ElementaryDisk f ↦ h.val.val g) = fun h ↦ L h.val from
      funext fun h ↦ (hL h.val).symm) ▸ (L.continuous.comp continuous_subtype_val)
  · intro h j eq
    exact Subtype.ext (Subtype.ext eq)

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] hF in
/-- Cutting off discrete fibres and translating the torus preserves all the seminorm bounds. -/
private theorem exists_elementary_cutoff_translate (f : ElementarySchwartz m n r F)
    (B : Set ((Fin r → ℤ) × F)) [DecidablePred (· ∈ B)]
    (z : UnitAddTorus (Fin n)) : ∃ h : ElementaryDisk f, ∀ g : ElementaryLieGroup m n r F,
      h.val g = if g.2.2 ∈ B then f (g.1, g.2.1 + z, g.2.2) else 0 := by
  let X := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let h (g : ElementaryLieGroup m n r F) := if g.2.2 ∈ B then f (g.1, g.2.1 + z, g.2.2) else 0
  choose v hv using fun j ↦ QuotientAddGroup.mk_surjective (z j)
  let shift : X := (0, WithLp.toLp 2 v)
  have heq (a b) (hab : (a,b) ∈ B) : (fun x ↦ h (elementaryCover x a b)) =
      fun x : X ↦ f (elementaryCover (x + shift) a b) := by
    funext x
    change (if (a,b) ∈ B then _ else 0) = _
    simp only [hab, ↓reduceIte]
    apply congrArg f.val
    exact Prod.ext (add_zero x.1).symm (Prod.ext (funext fun j ↦ by
      change (x.2 j : AddCircle (1 : ℝ)) + z j = ((x.2 j + v j : ℝ) : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add, hv]) rfl)
  have hzero (a b) (hab : (a,b) ∉ B) : (fun x ↦ h (elementaryCover x a b)) = 0 := by
    funext x; simp [h, elementaryCover, hab]
  have hs (a b) : ContDiff ℝ ∞ (fun x ↦ h (elementaryCover x a b)) := by
    by_cases hab : (a,b) ∈ B
    · rw [heq a b hab]; exact (f.property.1 a b).comp (contDiff_id.add contDiff_const)
    · rw [hzero a b hab]; exact contDiff_const
  have hb (i : ElementarySchwartzIndex m n r) : elementarySchwartzBound h i ≤ elementarySchwartzBound f.val i := by
    unfold elementarySchwartzBound
    refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
    by_cases hab : (a,b) ∈ B
    · apply le_iSup_of_le (x + shift)
      apply le_iSup_of_le a
      apply le_iSup_of_le b
      have hder (k : ℕ) : iteratedFDeriv ℝ k (fun y ↦ h (elementaryCover y a b)) x =
          iteratedFDeriv ℝ k (fun y ↦ f (elementaryCover y a b)) (x + shift) := by
        rw [heq a b hab]
        exact iteratedFDeriv_comp_add_right (f := fun y ↦ f (elementaryCover y a b)) k shift x
      have hx : (x + shift).1 = x.1 := add_zero _
      simp only [elementaryPartial, hder, hx, le_refl]
    · simp [elementaryPartial, hzero a b hab]
  let h' : ElementarySchwartz m n r F := (⟨h, hs, fun i ↦ (hb i).trans_lt (f.property.2 i)⟩ :
    elementarySchwartzSubmodule m n r F)
  exact ⟨⟨h', fun i ↦ ENNReal.toReal_mono (f.property.2 i).ne (hb i)⟩, fun _ ↦ rfl⟩

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] hF in
/-- Restricting to one lattice and finite fibre and the identity of the torus gives an
ordinary Euclidean Schwartz function. -/
private theorem exists_schwartzMap_real_slice (f : ElementarySchwartz m n r F) (a : Fin r → ℤ) (b : F) :
    ∃ u : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ,
      ∀ x, u x = f (x, 0, a, b) := by
  let X := EuclideanSpace ℝ (Fin m)
  let X₀ := X × EuclideanSpace ℝ (Fin 0)
  let Y := X × EuclideanSpace ℝ (Fin n)
  let L : X₀ →L[ℝ] Y := (ContinuousLinearMap.inl ℝ X _).comp (ContinuousLinearMap.fst ℝ X _)
  let g : ElementaryLieGroup m 0 0 PUnit.{1} → ℂ := fun y ↦ f (y.1, 0, a, b)
  let h (x : Y) := f (elementaryCover x a b)
  have he (v : Fin 0 → ℤ) (c : PUnit.{1}) : (fun x ↦ g (elementaryCover x v c)) = h ∘ L := by
    funext x
    apply congrArg f.val
    exact Prod.ext rfl (Prod.ext (funext fun _ ↦ (AddCircle.coe_zero (p := (1:ℝ))).symm) rfl)
  have hs : ContDiff ℝ ∞ h := f.property.1 a b
  have hpartial (β : Fin m → ℕ) (x : X₀) (v : Fin 0 → ℤ) (c : PUnit.{1}) :
      elementaryPartial g β 0 x v c = elementaryPartial f β 0 (L x) a b := by
    let l (d : ℕ) : List (X × EuclideanSpace ℝ (Fin d)) :=
      (List.ofFn fun j ↦ List.replicate (β j) (EuclideanSpace.single j 1, 0)).flatten
    have hz (d : ℕ) :
        (List.ofFn fun j : Fin d ↦ List.replicate ((0 : Fin d → ℕ) j)
          ((0 : X), EuclideanSpace.single j (1 : ℝ))).flatten = [] := by simp
    let dirs (d : ℕ) := (List.ofFn fun j : Fin d ↦ List.replicate ((0 : Fin d → ℕ) j)
      ((0 : X), EuclideanSpace.single j (1 : ℝ))).flatten
    let eval (s : List Y) := iteratedFDeriv ℝ s.length h (L x) s.get
    change (fun s : List X₀ ↦ iteratedFDeriv ℝ s.length (fun q ↦ g (elementaryCover q v c)) x s.get)
      (l 0 ++ dirs 0) = eval (l n ++ dirs n)
    rw [show dirs 0 = [] from hz 0, show dirs n = [] from hz n, List.append_nil, List.append_nil,
      he]
    dsimp only
    rw [L.iteratedFDeriv_comp_right hs x (by simp), ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have mapped (j : Fin m) : L (EuclideanSpace.single j 1, 0) = (EuclideanSpace.single j 1, 0) := rfl
    have hmap : (l 0).map L = l n := by
      simp only [l, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate, mapped]
    let ev (v : Σ d, Fin d → Y) := iteratedFDeriv ℝ v.1 h (L x) v.2
    have hv : List.ofFn (fun j ↦ L ((l 0).get j)) = l n := by
      exact (List.ofFn_getElem_eq_map (l 0) L).trans hmap
    exact (congrArg ev (List.equivSigmaTuple.apply_symm_apply
      ⟨(l 0).length, fun j ↦ L ((l 0).get j)⟩)).symm.trans (congrArg eval hv)
  obtain ⟨u, hu⟩ := (elementarySchwartzSubmodule_real_iff (fun x ↦ f (x, 0, a, b))).mp (by
    change g ∈ elementarySchwartzSubmodule m 0 0 PUnit
    refine ⟨fun v c ↦ (he v c) ▸ hs.comp L.contDiff, fun i ↦ ?_⟩
    obtain ⟨α, β, γ, δ⟩ := i
    rw [Subsingleton.elim γ 0, Subsingleton.elim δ 0]
    refine lt_of_le_of_lt ?_ (f.property.2 (α, β, 0, 0))
    unfold elementarySchwartzBound
    refine iSup_le fun x ↦ iSup_le fun v ↦ iSup_le fun c ↦ le_iSup_of_le (L x) <|
      le_iSup_of_le a <| le_iSup_of_le b ?_
    rw [hpartial]
    simp only [show (L x).1 = x.1 from rfl, Pi.zero_apply, pow_zero, Finset.prod_const_one, le_refl])
  exact ⟨u, congrFun hu⟩

universe uTor

/-- The standard torus characters belong to its elementary Schwartz space. -/
private theorem exists_elementary_torus_character (k : Fin n → ℤ) :
    ∃ v : ElementarySchwartz 0 n 0 PUnit.{uTor+1}, ∀ z : UnitAddTorus (Fin n),
      v (0, z, 0, PUnit.unit.{uTor+1}) = UnitAddTorus.mFourier k z := by
  let v (g : ElementaryLieGroup 0 n 0 PUnit.{uTor+1}) := UnitAddTorus.mFourier k g.2.1
  have hs (a b) : ContDiff ℝ ∞ (fun x ↦ v (elementaryCover x a b)) := by
    simp only [v, elementaryCover, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    have hR : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    have hcoord (j : Fin n) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n) ↦ (x.2 j : ℂ)) :=
      hR.comp (((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff).comp contDiff_snd)
    fun_prop
  let K := (Fin n → Icc (0 : ℝ) 1)
  let X := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n)
  let lift (t : K) : X := (0, WithLp.toLp 2 (fun j ↦ (t j : ℝ)))
  have hc : Continuous lift := continuous_const.prodMk
    ((PiLp.continuous_toLp ..).comp (continuous_pi fun j ↦ by fun_prop))
  have hv : v ∈ elementarySchwartzSubmodule 0 n 0 PUnit.{uTor+1} := by
    refine ⟨hs, fun i ↦ ?_⟩
    obtain ⟨hsmooth, heq⟩ := elementaryPartial_descends v i.2.1 i.2.2.1 0 PUnit.unit.{uTor+1} (hs 0 PUnit.unit.{uTor+1})
    obtain ⟨M, hM⟩ := (isCompact_range ((hsmooth.continuous.comp hc).norm)).bddAbove
    refine lt_of_le_of_lt (b := ENNReal.ofReal M) ?_ ENNReal.ofReal_lt_top
    refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
    choose t ht he using fun j ↦ AddCircle.eq_coe_Ico (x.2 j : AddCircle (1 : ℝ))
    let z : K := fun j ↦ ⟨t j, (ht j).1, (ht j).2.le⟩
    have hl : elementaryCover (lift z) (0 : Fin 0 → ℤ) PUnit.unit.{uTor+1} = elementaryCover x 0 PUnit.unit.{uTor+1} :=
      Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext he) rfl)
    simp only [Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, one_mul,
      Subsingleton.elim a 0, ENNReal.coe_nnreal_eq, coe_nnNorm, ← heq _ _ hl]
    exact ENNReal.ofReal_le_ofReal (hM (mem_range_self z))
  exact ⟨(⟨v, hv⟩ : elementarySchwartzSubmodule 0 n 0 PUnit.{uTor+1}), fun _ ↦ rfl⟩

omit [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] hF in
private theorem elementary_torus_slice_continuous (f : ElementarySchwartz m n r F)
    (x : EuclideanSpace ℝ (Fin m)) (a : Fin r → ℤ) (b : F) :
    Continuous (fun z : UnitAddTorus (Fin n) ↦ f (x, z, a, b)) := by
  have hq : IsOpenQuotientMap (fun t : EuclideanSpace ℝ (Fin n) ↦ fun i ↦ (t i : AddCircle (1 : ℝ))) :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
      (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isOpenQuotientMap
  exact hq.continuous_comp_iff.mp ((f.property.1 a b).continuous.comp (continuous_const.prodMk continuous_id))

/-- The single-fibre torus orbit is generated, in closed linear span, by pure tensors.
Its torus Fourier coefficients are Euclidean Schwartz functions times characters. -/
private theorem elementary_tensor_dense_group
    (φ : ElementarySchwartzTensor m n r F →ₗ[ℂ] ElementarySchwartz m n r F)
    (hmul : ∀ (u : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) (v : ElementarySchwartz 0 n 0 PUnit)
      (s : RapidDecaySequence r) (c : F → ℂ) (g : ElementaryLieGroup m n r F),
      φ (elementarySchwartzTmul u v s c) g =
        u g.1 * v (0, g.2.1, 0, PUnit.unit) * s g.2.2.1 * c g.2.2.2) : DenseRange φ := by
  classical
  intro f
  let E := ElementarySchwartz m n r F
  let G := ElementaryLieGroup m n r F
  let T := UnitAddTorus (Fin n)
  let M := (LinearMap.range φ).topologicalClosure
  have : PolynormableSpace ℂ E := (withGeneratingSeminorms_spec _ _).toPolynormableSpace
  have : MontelSpace ℂ E := (elementarySchwartz_frechet_montel (m := m) (n := n) (r := r) (F := F)).2
  have : T2Space E := elementarySchwartz_t2
  choose cut hcut using fun (B : Set ((Fin r → ℤ) × F)) (t : T) ↦ exists_elementary_cutoff_translate f B t
  have hpiece (ab : (Fin r → ℤ) × F) : (cut {ab} 0).val ∈ M := by
    let orbit (t : T) := cut {ab} t
    have ho : Continuous orbit := (elementaryDisk_isEmbedding f).isInducing.continuous_iff.mpr
      (continuous_pi fun g ↦ by
        change Continuous (fun t ↦ (cut {ab} t).val g)
        simp_rw [hcut]
        by_cases hg : g.2.2 ∈ ({ab} : Set _)
        · simp only [hg, ↓reduceIte]
          exact
            (elementary_torus_slice_continuous f g.1 g.2.2.1 g.2.2.2).comp ((continuous_const (y := g.2.1)).add (continuous_id (X := T)))
        · simp only [hg, ↓reduceIte]; exact continuous_const)
    apply torus_mem_closedSpan_fourier (continuous_subtype_val.comp ho) M (LinearMap.range φ).isClosed_topologicalClosure
    intro k v hv
    have hcoeff (g : G) : v g = UnitAddTorus.mFourierCoeff (fun t : T ↦
        if g.2.2 = ab then f (g.1, g.2.1 + t, g.2.2) else 0) k := by
      obtain ⟨L, hL⟩ := elementarySchwartz_eval g
      rw [← hL]
      simpa only [Function.comp_apply, orbit, hL, hcut, mem_singleton_iff] using hv L
    have hvsep (g : G) : v g = if g.2.2 = ab then
        v (g.1, 0, ab) * UnitAddTorus.mFourier k g.2.1 else 0 := by
      rw [hcoeff g, hcoeff (g.1, 0, ab)]
      simp only [ite_true, zero_add]
      split_ifs with hg
      · simpa only [hg, ↓reduceIte, mul_comm] using
          mFourierCoeff_add_left k (fun z : T ↦ f (g.1, z, ab)) g.2.1
      · simp [UnitAddTorus.mFourierCoeff]
    obtain ⟨u, hu⟩ := exists_schwartzMap_real_slice v ab.1 ab.2
    obtain ⟨χ, hχ⟩ := exists_elementary_torus_character k
    let a : (Fin r → ℤ) → ℂ := Pi.single ab.1 1
    have ha := mem_rapidDecaySequenceSubmodule_of_finiteSupport a
      ((finite_singleton ab.1).subset Pi.support_single_subset)
    let s : RapidDecaySequence r := (⟨a, ha⟩ : rapidDecaySequenceSubmodule r)
    apply (LinearMap.range φ).le_topologicalClosure
    refine ⟨elementarySchwartzTmul u χ s (Pi.single ab.2 1), Subtype.ext (funext fun g ↦ ?_)⟩
    change φ (elementarySchwartzTmul ..) g = v g
    rw [hmul, hu, hχ, hvsep g]
    change _ * (Pi.single (M := fun _ ↦ ℂ) ab.1 1 g.2.2.1) * (Pi.single (M := fun _ ↦ ℂ) ab.2 1 g.2.2.2) = _
    by_cases h₁ : g.2.2.1 = ab.1 <;> by_cases h₂ : g.2.2.2 = ab.2 <;>
      simp [h₁, h₂, Prod.ext_iff]
  have hfinite (B : Finset ((Fin r → ℤ) × F)) : (cut (B : Set _) 0).val ∈ M := by
    have heq : (cut (B : Set _) 0).val = ∑ ab ∈ B, (cut {ab} 0).val := by
      apply Subtype.ext
      funext g
      obtain ⟨L, hL⟩ := elementarySchwartz_eval g
      change (cut _ _).val g = (∑ ab ∈ B, (cut {ab} 0).val : E) g
      rw [← hL (∑ ab ∈ B, (cut {ab} 0).val), map_sum]
      simp [hL, hcut, Finset.sum_ite_eq]
    rw [heq]
    exact M.sum_mem fun ab _ ↦ hpiece ab
  let B := Finset ((Fin r → ℤ) × F)
  let lim : ElementaryDisk f := ⟨f, fun _ ↦ le_rfl⟩
  have hlim : Tendsto (fun b : B ↦ cut (b : Set _) 0) atTop (𝓝 lim) := by
    apply (elementaryDisk_isEmbedding f).isInducing.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro g
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop g.2.2] with B hB
    change f g = (cut _ _).val g
    rw [hcut]
    change g.2.2 ∈ B at hB
    simp [hB]
  exact (LinearMap.range φ).isClosed_topologicalClosure.mem_of_tendsto
    (continuous_subtype_val.continuousAt.tendsto.comp hlim) (.of_forall hfinite)

end TensorDensity

include hF in
/-- Paper: Lemma D.1.3.7(2), p. 992. Multiplication of the factors on pure tensors
extends uniquely to a linear topological isomorphism from the projective completion.
Deviation: We complete the iterated algebraic projective tensor product once. -/
theorem elementarySchwartzTensor_completion_equiv :
    ∃! e : UniformSpace.Completion (ElementarySchwartzTensor m n r F) ≃L[ℂ]
        ElementarySchwartz m n r F,
      ∀ (u : SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ) (v : ElementarySchwartz 0 n 0 PUnit)
        (s : RapidDecaySequence r) (c : F → ℂ) (g : ElementaryLieGroup m n r F),
        e (UniformSpace.Completion.coe' (α := ElementarySchwartzTensor m n r F)
          (elementarySchwartzTmul u v s c)) g =
          u g.1 * v (0, g.2.1, 0, PUnit.unit) * s g.2.2.1 * c g.2.2.2 := by
  classical
  let E := ElementarySchwartz m n r F
  let T := ElementarySchwartzTensor m n r F
  obtain ⟨φ, hem, hpure⟩ := elementarySchwartzTensor_isEmbedding (m := m) (n := n) (r := r) (F := F)
  have hd : DenseRange φ := by
    cases isEmpty_or_nonempty F with
    | inl h =>
      intro f
      exact subset_closure ⟨0, Subtype.ext (funext fun g ↦ isEmptyElim g.2.2.2)⟩
    | inr h =>
      let := Fintype.ofFinite F
      let : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩
      let : AddCommGroup F := (Fintype.equivFin F).addCommGroup
      let : TopologicalSpace F := ⊥
      let : DiscreteTopology F := discreteTopology_bot F
      exact elementary_tensor_dense_group φ hpure
  obtain ⟨⟨_, _, hmet, hcompl⟩, _⟩ := elementarySchwartz_frechet_montel (m := m) (n := n)
    (r := r) (F := F)
  have : CompleteSpace E := by rwa [IsUniformAddGroup.rightUniformSpace_eq] at hcompl
  let : UniformContinuousConstSMul ℂ E := uniformContinuousConstSMul_of_continuousConstSMul ℂ E
  let L : T →L[ℂ] E := ⟨φ, hem.continuous⟩
  let j := L.fromCompletion
  have hi : IsUniformInducing L := AddMonoidHom.isUniformInducing_of_isInducing (f := L) hem.isInducing
  have hj : IsUniformInducing j := UniformSpace.Completion.isUniformInducing_extension hi
  have hhome : IsHomeomorph j := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨hj.isUniformEmbedding.isEmbedding, fun y ↦ ?_⟩
    change y ∈ range j
    rw [← hj.isComplete_range.isClosed.closure_eq]
    refine Dense.mono ?_ hd y
    exact fun _ ⟨x, hx⟩ ↦ ⟨(x : UniformSpace.Completion T), (L.fromCompletion_apply_coe x).trans hx⟩
  let e : UniformSpace.Completion T ≃L[ℂ] E := .ofIsHomeomorph (.ofBijective j.toLinearMap hhome.bijective) hhome
  have he (t : T) : e (t : UniformSpace.Completion T) = φ t := L.fromCompletion_apply_coe t
  refine ⟨e, fun u v s c g ↦ ?_, fun e' he' ↦ ?_⟩
  · exact (congrArg (fun f : E ↦ f g) (he _)).trans (hpure u v s c g)
  · let q := e'.toContinuousLinearMap.comp (UniformSpace.Completion.toComplL : T →L[ℂ] _)
    have hq : q.toLinearMap = φ := by
      apply TensorProduct.ext_fourfold'
      intro u v s c
      exact Subtype.ext (funext fun g ↦ (he' u v s c g).trans (hpure u v s c g).symm)
    have h := L.fromCompletion_unique e'.toContinuousLinearMap (fun t ↦ (DFunLike.congr_fun hq t).symm)
    exact DFunLike.ext _ _ fun x ↦ (DFunLike.congr_fun h x).symm

section TensorPowers

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

section PowerSpace

variable (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Paper: Lemma D.1.3.7(2), p. 992. The projective seminorm family consists of
the seminorms whose pullbacks along the pure tensor map are continuous. -/
def schwartzProjectivePowerSeminorms :
    SeminormFamily ℂ (⨂[ℂ] _ : Fin d, E)
      {p : Seminorm ℂ (⨂[ℂ] _ : Fin d, E) //
        Continuous (fun u : Fin d → E ↦ p (PiTensorProduct.tprod ℂ u))} :=
  fun p ↦ p.val

/-- Paper: Lemma D.1.3.7(2), p. 992. The algebraic d-fold tensor power with
the projective topology, before completion. -/
def SchwartzProjectivePower :=
  WithGeneratingSeminorms (⨂[ℂ] _ : Fin d, E) (schwartzProjectivePowerSeminorms d E)

local notation "Pwr" => SchwartzProjectivePower d E
local notation "Model" =>
  WithGeneratingSeminorms (⨂[ℂ] _ : Fin d, E) (schwartzProjectivePowerSeminorms d E)

instance : AddCommGroup Pwr := inferInstanceAs (AddCommGroup Model)
instance : Module ℂ Pwr := inferInstanceAs (Module ℂ Model)
instance : UniformSpace Pwr := inferInstanceAs (UniformSpace Model)
instance : IsUniformAddGroup Pwr := inferInstanceAs (IsUniformAddGroup Model)

/-- Paper: Lemma D.1.3.7(2), p. 992. The projective seminorms generate the topology
on the algebraic tensor power. -/
theorem schwartzProjectivePower_withSeminorms :
    @WithSeminorms ℂ Pwr _ inferInstance inferInstance inferInstance
      (schwartzProjectivePowerSeminorms d E) inferInstance :=
  withGeneratingSeminorms_spec _ _

instance : PolynormableSpace ℂ Pwr :=
  (schwartzProjectivePower_withSeminorms d E).toPolynormableSpace

instance : ContinuousSMul ℂ Pwr := (schwartzProjectivePower_withSeminorms d E).continuousSMul

instance : UniformContinuousConstSMul ℂ Pwr :=
  uniformContinuousConstSMul_of_continuousConstSMul ℂ Pwr

/-- Paper: Lemma D.1.3.7(2), p. 992. A tuple of factors gives its canonical pure
tensor in the projective power. -/
def schwartzProjectivePowerTprod (u : Fin d → E) : Pwr := PiTensorProduct.tprod ℂ u

end PowerSpace

/-- Paper: Lemma D.1.3.7(2), p. 992. The completed projective power of the one-coordinate
space E identifies with the space S of functions on X by the prescribed values on pure
tensors. The projective topology uses all seminorms continuous along the pure tensor map. -/
def IsSchwartzTensorPower (d : ℕ) (E S : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] {X : Type*}
    (eval : S → X → ℂ) (productValue : (Fin d → E) → X → ℂ) : Prop :=
  ∃! e : UniformSpace.Completion (SchwartzProjectivePower d E) ≃L[ℂ] S, ∀ u x,
    eval (e (UniformSpace.Completion.coe' (schwartzProjectivePowerTprod d E u))) x =
      productValue u x

section

/-- Agreement on pure tensors determines a continuous linear map on the completed power. -/
private theorem schwartzPower_ext {d : ℕ} {E S : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] [T2Space S]
    {f g : UniformSpace.Completion (SchwartzProjectivePower d E) →L[ℂ] S}
    (h : ∀ u, f (UniformSpace.Completion.coe' (schwartzProjectivePowerTprod d E u)) =
      g (UniformSpace.Completion.coe' (schwartzProjectivePowerTprod d E u))) : f = g := by
  let T := SchwartzProjectivePower d E
  let j : T →L[ℂ] UniformSpace.Completion T := UniformSpace.Completion.toComplL
  have he : (f.comp j).toLinearMap = (g.comp j).toLinearMap := by
    apply PiTensorProduct.ext
    exact MultilinearMap.ext h
  apply DFunLike.ext
  exact UniformSpace.Completion.ext' f.continuous g.continuous
    (fun t : T ↦ DFunLike.congr_fun he t)

/-- Extending a continuous linear equivalence into a complete Hausdorff space gives
an equivalence from the completion. -/
private theorem schwartzCompletion_of_equiv {E S : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul ℂ E]
    [AddCommGroup S] [Module ℂ S] [UniformSpace S] [IsUniformAddGroup S]
    [UniformContinuousConstSMul ℂ S] [T2Space S] [CompleteSpace S]
    (e : E ≃L[ℂ] S) :
    ∃ k : UniformSpace.Completion E ≃L[ℂ] S,
      ∀ x : E, k (UniformSpace.Completion.coe' x) = e x := by
  let f := e.toContinuousLinearMap
  let k := f.fromCompletion
  have hi : IsUniformInducing f :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := f) e.toHomeomorph.isInducing
  have hk : IsUniformInducing k := UniformSpace.Completion.isUniformInducing_extension hi
  have hhome : IsHomeomorph k := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨hk.isUniformEmbedding.isEmbedding, fun y ↦
      ⟨UniformSpace.Completion.coe' (e.symm y),
        (f.fromCompletion_apply_coe _).trans (e.apply_symm_apply y)⟩⟩
  exact ⟨.ofIsHomeomorph (.ofBijective k.toLinearMap hhome.bijective) hhome,
    f.fromCompletion_apply_coe⟩

end

section

/-- The algebraic empty tensor power has the usual one-dimensional topology. -/
private theorem schwartzPower_emptyEquiv (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] :
    ∃ e : SchwartzProjectivePower 0 E ≃L[ℂ] ℂ,
      ∀ u, e (schwartzProjectivePowerTprod 0 E u) = 1 := by
  let T := SchwartzProjectivePower 0 E
  let e : T ≃ₗ[ℂ] ℂ := PiTensorProduct.isEmptyEquiv (Fin 0)
  have he (u : Fin 0 → E) : e (schwartzProjectivePowerTprod 0 E u) = 1 :=
    PiTensorProduct.isEmptyEquiv_apply_tprod _ u
  have hcont : Continuous e := by
    let p : Seminorm ℂ T := (normSeminorm ℂ ℂ).comp e.toLinearMap
    have hp : Continuous (fun u : Fin 0 → E ↦ p (PiTensorProduct.tprod ℂ u)) := by
      change Continuous (fun u : Fin 0 → E ↦ ‖e (schwartzProjectivePowerTprod 0 E u)‖)
      simp only [he, norm_one, continuous_const]
    have h := (schwartzProjectivePower_withSeminorms 0 E).continuous_seminorm ⟨p, hp⟩
    exact (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp e.toLinearMap (fun _ ↦ h)
  let t : ⨂[ℂ] _ : Fin 0, E := PiTensorProduct.tprod ℂ (fun i ↦ i.elim0)
  have hinv : Continuous (show ℂ → T from e.symm) := by
    refine (schwartzProjectivePower_withSeminorms 0 E).continuous_of_continuous_comp
      e.symm.toLinearMap fun p ↦ ?_
    change Continuous (fun z : ℂ ↦ p.val (z • t))
    simp only [map_smul_eq_mul]
    exact continuous_norm.mul continuous_const
  exact ⟨⟨e, hcont, hinv⟩, he⟩

end

/-- Paper: Lemma D.1.3.7(2), p. 992. The zeroth completed projective power is ℂ,
with the empty pure tensor corresponding to one. -/
theorem schwartzTensorPower_zero (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :
    IsSchwartzTensorPower 0 E ℂ (fun c (_ : Unit) ↦ c) (fun _ _ ↦ 1) := by
  obtain ⟨e, he⟩ := schwartzPower_emptyEquiv E
  obtain ⟨k, hk⟩ := schwartzCompletion_of_equiv e
  refine ⟨k, fun u _ ↦ (hk _).trans (he u), fun k' hk' ↦ ?_⟩
  have h : k'.toContinuousLinearMap = k.toContinuousLinearMap :=
    schwartzPower_ext fun u ↦ (hk' u ()).trans ((hk _).trans (he u)).symm
  exact DFunLike.ext _ _ (fun x ↦ DFunLike.congr_fun h x)

section

/-- Joint continuity on pure tensors gives a product bound by continuous
seminorms on the individual coordinates. -/
private theorem schwartzPower_tprod_bound {d : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E]
    (p : Seminorm ℂ (⨂[ℂ] _ : Fin (d + 1), E))
    (hp : ContinuousAt (fun u : Fin (d + 1) → E ↦ p (PiTensorProduct.tprod ℂ u)) 0) :
    ∃ q : Fin (d + 1) → {q : Seminorm ℂ E // Continuous q},
      ∀ u, p (PiTensorProduct.tprod ℂ u) ≤ ∏ i, (q i).val (u i) := by
  classical
  have hsmall := hp.preimage_mem_nhds (Iio_mem_nhds
    (show p (PiTensorProduct.tprod ℂ (0 : Fin (d + 1) → E)) < 1 by simp))
  rw [nhds_pi] at hsmall
  have hbase := Filter.hasBasis_pi fun _ : Fin (d + 1) ↦ PolynormableSpace.hasBasis_zero_ball ℂ E
  obtain ⟨⟨I, q⟩, ⟨_, hq⟩, hI⟩ := hbase.mem_iff.mp hsmall
  let r (i : Fin (d + 1)) : {q : Seminorm ℂ E // Continuous q} :=
    if hi : i ∈ I then ⟨q i, hq i hi⟩ else ⟨0, continuous_const⟩
  refine ⟨r, fun u ↦ ?_⟩
  let c (ε : ℝ) (i : Fin (d + 1)) := (r i).val (u i) + ε
  let S := {ε : ℝ | p (PiTensorProduct.tprod ℂ u) ≤ ∏ i, c ε i}
  have hS : IsClosed S := isClosed_le continuous_const
    (continuous_finsetProd _ fun i _ ↦ continuous_const.add continuous_id)
  have hpos (ε : ℝ) (hε : 0 < ε) (i : Fin (d + 1)) : 0 < c ε i :=
    add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
  have hsub : Ioi (0 : ℝ) ⊆ S := by
    intro ε hε
    let a (i : Fin (d + 1)) : ℂ := c ε i
    let v (i : Fin (d + 1)) : E := (a i)⁻¹ • u i
    have ha (i : Fin (d + 1)) : a i ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos ε hε i).ne'
    have hva : (fun i ↦ a i • v i) = u := funext fun i ↦ smul_inv_smul₀ (ha i) _
    have hvsmall : p (PiTensorProduct.tprod ℂ v) < 1 := by
      apply hI
      intro i hi
      change v i ∈ (q i).ball 0 1
      have hri : (r i).val = q i := by simp [r, hi]
      rw [Seminorm.mem_ball_zero, ← hri, show v i = (a i)⁻¹ • u i from rfl,
        map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg (hpos ε hε i).le,
        inv_mul_eq_div, div_lt_one (hpos ε hε i)]
      exact lt_add_of_pos_right _ hε
    change p (PiTensorProduct.tprod ℂ u) ≤ ∏ i, c ε i
    calc
      p (PiTensorProduct.tprod ℂ u) =
          (∏ i, c ε i) * p (PiTensorProduct.tprod ℂ v) := by
        conv_lhs => rw [← hva, MultilinearMap.map_smul_univ, map_smul_eq_mul, norm_prod]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦ Complex.norm_of_nonneg (hpos ε hε i).le
      _ ≤ _ := mul_le_of_le_one_right
        (Finset.prod_nonneg fun i _ ↦ (hpos ε hε i).le) hvsmall.le
  have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  simpa only [S, mem_ofPred_eq, c, add_zero] using closure_minimal hsub hS hzero

/-- A product bound for a seminorm on pure tensors gives continuity of its pullback. -/
private theorem schwartzPower_tprod_continuous_of_bound {d : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (p : Seminorm ℂ (⨂[ℂ] _ : Fin d, E))
    (q : Fin d → {q : Seminorm ℂ E // Continuous q})
    (hb : ∀ u, p (PiTensorProduct.tprod ℂ u) ≤ ∏ i, (q i).val (u i)) :
    Continuous (fun u : Fin d → E ↦
      (show WithLocalSeminorm p from PiTensorProduct.tprod ℂ u)) := by
  let X (i : Fin d) := WithLocalSeminorm (q i).val
  let : ∀ i, SeminormedAddCommGroup (X i) := fun i ↦ (q i).val.toSeminormedAddCommGroup
  let : ∀ i, Module ℂ (X i) := fun _ ↦ inferInstanceAs (Module ℂ E)
  let : ∀ i, NormedSpace ℂ (X i) := fun i ↦ inferInstanceAs (NormedSpace ℂ (WithLocalSeminorm (q i).val))
  let M : (Π i, X i) →ₘₗ[ℂ] WithLocalSeminorm p := PiTensorProduct.tprod ℂ (s := fun _ : Fin d ↦ E)
  have hm : Continuous M := M.continuous_of_bound 1 fun u ↦ by
    rw [one_mul]
    exact hb u
  let ι (u : Fin d → E) (i : Fin d) : X i := u i
  have hι : Continuous ι := by
    apply continuous_pi
    intro i
    have h := (norm_withSeminorms ℂ (X i)).continuous_of_continuous_comp
      (show E →ₗ[ℂ] X i from LinearMap.id) fun _ ↦ (q i).property
    exact h.comp (continuous_apply i)
  exact hm.comp hι

/-- A tuple gives a pure tensor continuously for the projective power topology. -/
private theorem schwartzPower_tprod_continuous (d : ℕ) (E : Type*)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E] :
    Continuous (schwartzProjectivePowerTprod d E) := by
  cases d with
  | zero =>
    have he (u : Fin 0 → E) : u = (fun i ↦ i.elim0) := Subsingleton.elim _ _
    exact continuous_const.congr fun u ↦ congrArg (schwartzProjectivePowerTprod 0 E) (he u).symm
  | succ d =>
    let : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup ℂ E
    refine continuous_iff_continuousAt.mpr fun u ↦ ?_
    refine ((schwartzProjectivePower_withSeminorms (d + 1) E).tendsto_nhds _ _).mpr
      fun p ε hε ↦ ?_
    obtain ⟨q, hq⟩ := schwartzPower_tprod_bound p.val p.property.continuousAt
    have h := schwartzPower_tprod_continuous_of_bound p.val q hq
    filter_upwards [(Metric.tendsto_nhds.mp (h.tendsto u)) ε hε] with v hv
    rw [dist_eq_norm] at hv
    exact hv

end

section

/-- Splitting off the last factor of the projective power preserves the
projective topologies, and sends pure tensors to concatenated tuples. -/
private theorem schwartzPower_split (d : ℕ) (E : Type*)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E]
    [T2Space E] [T2Space (SchwartzProjectivePower d E)] :
    ∃ e : ProjectiveTensor (SchwartzProjectivePower d E) E ≃L[ℂ] SchwartzProjectivePower (d + 1) E,
      ∀ (u : Fin d → E) (x : E),
        e (schwartzProjectivePowerTprod d E u ⊗ₜ[ℂ] x) =
          schwartzProjectivePowerTprod (d + 1) E (Fin.append u (fun _ : Fin 1 ↦ x)) := by
  classical
  let : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup ℂ E
  let P := SchwartzProjectivePower d E
  let Q := SchwartzProjectivePower (d + 1) E
  let T := ProjectiveTensor P E
  let P₀ := ⨂[ℂ] _ : Fin d, E
  let e₀ : P₀ ⊗[ℂ] E ≃ₗ[ℂ] (⨂[ℂ] _ : Fin (d + 1), E) :=
    ((PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 ↦ E) 0).symm.lTensor P₀).trans
      ((PiTensorProduct.tmulEquiv ℂ E).trans
        (PiTensorProduct.reindex ℂ (fun _ ↦ E) finSumFinEquiv))
  let e : T ≃ₗ[ℂ] Q := e₀
  have hlast : Fin.natAdd d (0 : Fin 1) = Fin.last d := by ext; simp
  have he (u : Fin d → E) (x : E) :
      e (schwartzProjectivePowerTprod d E u ⊗ₜ[ℂ] x) =
        schwartzProjectivePowerTprod (d + 1) E (Fin.append u (fun _ : Fin 1 ↦ x)) := by
    change e₀ (PiTensorProduct.tprod ℂ u ⊗ₜ[ℂ] x) = PiTensorProduct.tprod ℂ _
    simp only [e₀, LinearEquiv.trans_apply]
    rw [LinearEquiv.lTensor_tmul, PiTensorProduct.subsingletonEquiv_symm_apply',
      PiTensorProduct.tmulEquiv_apply, PiTensorProduct.reindex_tprod]
    congr 1
    apply funext
    intro i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hback : Continuous (show Q → T from e.symm) := by
    let tm : P × E → T := fun v ↦ v.1 ⊗ₜ[ℂ] v.2
    have htm : Continuous tm :=
      (continuous_projectiveTensor_iff (LinearMap.id : T →ₗ[ℂ] T)).mp continuous_id
    have hform (u : Fin (d + 1) → E) : e.symm (schwartzProjectivePowerTprod _ E u) =
        tm (schwartzProjectivePowerTprod d E (fun i ↦ u i.castSucc), u (Fin.last d)) := by
      apply e.injective
      rw [e.apply_symm_apply, he]
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [← hlast, Fin.append_right]
      · change u j.castSucc = Fin.append (fun i : Fin d ↦ u i.castSucc)
          (fun _ : Fin 1 ↦ u (Fin.last d)) (Fin.castAdd 1 j)
        rw [Fin.append_left]
    refine (PolynormableSpace.withSeminorms ℂ T).continuous_of_continuous_comp e.symm.toLinearMap
      fun p ↦ (schwartzProjectivePower_withSeminorms (d + 1) E).continuous_seminorm
        ⟨p.val.comp e.symm.toLinearMap, ?_⟩
    change Continuous (fun u ↦ p.val (e.symm (schwartzProjectivePowerTprod _ E u)))
    simp_rw [hform]
    exact p.property.comp (htm.comp
      (((schwartzPower_tprod_continuous d E).comp (continuous_pi
        (fun i : Fin d ↦ continuous_apply i.castSucc))).prodMk (continuous_apply _)))
  have hforward : Continuous (show T → Q from e) := by
    let B := fun p : {p : Seminorm ℂ (P ⊗[ℂ] E) //
      ContinuousAt (fun v : P × E ↦ p (v.1 ⊗ₜ[ℂ] v.2)) 0} ↦ p.val
    let hT : WithSeminorms (E := T) B := withGeneratingSeminorms_spec _ _
    refine (schwartzProjectivePower_withSeminorms (d + 1) E).continuous_of_continuous_comp
      e.toLinearMap fun p ↦ hT.continuous_seminorm ⟨p.val.comp e.toLinearMap, ?_⟩
    obtain ⟨q, hq⟩ := schwartzPower_tprod_bound p.val p.property.continuousAt
    let a := (q (Fin.last d)).val
    let U := {y : E // a y ≤ 1}
    let r (y : U) : Seminorm ℂ P :=
      p.val.comp (e.toLinearMap.comp ((TensorProduct.mk ℂ P E).flip y.val))
    have hr (y : U) (u : Fin d → E) :
        r y (schwartzProjectivePowerTprod d E u) ≤ ∏ i : Fin d, (q i.castSucc).val (u i) := by
      change p.val (e (schwartzProjectivePowerTprod d E u ⊗ₜ[ℂ] y.val)) ≤ _
      rw [he]
      refine (hq _).trans ?_
      rw [Fin.prod_univ_castSucc]
      have hl (i : Fin d) : Fin.append u (fun _ : Fin 1 ↦ y.val) i.castSucc = u i :=
        Fin.append_left (n := 1) u _ i
      have hr : Fin.append u (fun _ : Fin 1 ↦ y.val) (Fin.last d) = y.val := by
        rw [← hlast, Fin.append_right]
      simp only [hl, hr]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _) y.property
    have hb : BddAbove (range r) := Seminorm.bddAbove_range_iff.mpr fun z ↦ by
      change ⨂[ℂ] _ : Fin d, E at z
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c u =>
        refine ⟨‖c‖ * ∏ i : Fin d, (q i.castSucc).val (u i), forall_mem_range.mpr fun y ↦ ?_⟩
        change r y (c • schwartzProjectivePowerTprod d E u) ≤ _
        rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hr y u) (norm_nonneg _)
      | add v w hv hw =>
        obtain ⟨b, hb⟩ := hv
        obtain ⟨c, hc⟩ := hw
        refine ⟨b + c, forall_mem_range.mpr fun y ↦ (map_add_le_add (r y) _ _).trans ?_⟩
        exact add_le_add (hb (mem_range_self y)) (hc (mem_range_self y))
    let : Nonempty U := ⟨⟨0, by simp [a]⟩⟩
    let s := ⨆ y : U, r y
    let s₀ : Seminorm ℂ P₀ := s
    have hs₀ := schwartzPower_tprod_continuous_of_bound s₀ (fun i ↦ q i.castSucc) fun u ↦
      (Seminorm.iSup_apply hb).trans_le (ciSup_le fun y ↦ hr y u)
    have hs : Continuous s :=
      (schwartzProjectivePower_withSeminorms d E).continuous_seminorm ⟨s₀, hs₀.norm⟩
    have hU : {y : E | a y ≤ 1} ∈ 𝓝 (0 : E) :=
      mem_of_superset (a.ball_mem_nhds (q (Fin.last d)).property one_pos)
        (fun _ hx ↦ (a.mem_ball_zero.mp hx).le)
    have hnear := continuous_snd.continuousAt (x := (0 : P × E)).preimage_mem_nhds hU
    let p₀ : Seminorm ℂ (P ⊗[ℂ] E) := p.val.comp e.toLinearMap
    change ContinuousAt (fun v : P × E ↦ p₀ (v.1 ⊗ₜ[ℂ] v.2)) 0
    rw [ContinuousAt, Prod.fst_zero, TensorProduct.zero_tmul, map_zero p₀]
    apply squeeze_zero' (g := fun v : P × E ↦ s v.1) (Eventually.of_forall fun _ ↦ apply_nonneg _ _) ?_ ?_
    · filter_upwards [hnear] with v hv
      exact (le_ciSup hb ⟨v.2, hv⟩ : r ⟨v.2, hv⟩ ≤ s) v.1
    · exact (hs.comp continuous_fst).tendsto' 0 0 (map_zero s)
  exact ⟨⟨e, hforward, hback⟩, he⟩

end

section

open UniformSpace

/-- A continuous linear equivalence extends to the completions. -/
private theorem schwartzCompletion_congr {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul ℂ E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [UniformContinuousConstSMul ℂ F] (e : E ≃L[ℂ] F) :
    ∃ K : Completion E ≃L[ℂ] Completion F, ∀ z : E, K (Completion.coe' z) = Completion.coe' (e z) := by
  let f := e.toContinuousLinearMap.completion
  let g := e.symm.toContinuousLinearMap.completion
  have hfg : Function.LeftInverse g f := by
    refine Completion.ext' (g.continuous.comp f.continuous) continuous_id fun z : E ↦ ?_
    simp only [f, g, ContinuousLinearMap.completion_apply_coe, ContinuousLinearEquiv.coe_coe,
      e.symm_apply_apply]
  have hgf : Function.RightInverse g f := by
    refine Completion.ext' (f.continuous.comp g.continuous) continuous_id fun z : F ↦ ?_
    simp only [f, g, ContinuousLinearMap.completion_apply_coe, ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply]
  have hhome : IsHomeomorph f := isHomeomorph_iff_exists_inverse.mpr
    ⟨f.continuous, g, hfg, hgf, g.continuous⟩
  exact ⟨.ofIsHomeomorph (.ofBijective f.toLinearMap hhome.bijective) hhome,
    e.toContinuousLinearMap.completion_apply_coe⟩

/-- Transport both factors of a completed projective product along linear
homeomorphisms. -/
private theorem schwartzKernel_transport {E F G H : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E] [T2Space E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F] [T2Space F]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [PolynormableSpace ℂ G] [T2Space G]
    [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [PolynormableSpace ℂ H] [T2Space H]
    (e : E ≃L[ℂ] G) (f : F ≃L[ℂ] H) :
    ∃ K : Completion (ProjectiveTensor E F) ≃L[ℂ] Completion (ProjectiveTensor G H),
      ∀ x y, K (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y)) =
        Completion.coe' (α := ProjectiveTensor G H) (e x ⊗ₜ[ℂ] f y) := by
  let X := ProjectiveTensor E F
  let Y := ProjectiveTensor G H
  let k₀ : X ≃ₗ[ℂ] Y := TensorProduct.congr e.toLinearEquiv f.toLinearEquiv
  let k : X ≃L[ℂ] Y := ⟨k₀,
    projectiveTensorMap_continuous e.toContinuousLinearMap f.toContinuousLinearMap,
    projectiveTensorMap_continuous e.symm.toContinuousLinearMap f.symm.toContinuousLinearMap⟩
  obtain ⟨K, hK⟩ := schwartzCompletion_congr k
  exact ⟨K, fun x y ↦ (hK _).trans (congrArg (Completion.coe' (α := Y))
    (TensorProduct.congr_tmul e.toLinearEquiv f.toLinearEquiv x y))⟩

/-- The binary Euclidean kernel theorem in concatenated coordinates. -/
private theorem euclideanSchwartz_append_kernel (n m : ℕ) :
    let V (d : ℕ) := EuclideanSpace ℝ (Fin d)
    let S (d : ℕ) := SchwartzMap (V d) ℂ
    ∃ K : Completion (ProjectiveTensor (S n) (S m)) ≃L[ℂ] S (n + m),
      ∀ (f : S n) (g : S m) (x : V n) (y : V m),
        K (Completion.coe' (α := ProjectiveTensor (S n) (S m)) (f ⊗ₜ[ℂ] g))
          (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) = f x * g y := by
  intro V S
  obtain ⟨K, hK⟩ := euclideanSchwartz_projectiveKernel n m
  let e : V (n + m) ≃L[ℝ] V n × V m :=
    LinearEquiv.toContinuousLinearEquiv
      { toEquiv := (WithLp.equiv 2 (Fin (n + m) → ℝ)).trans
          ((Fin.appendEquiv n m).symm.trans
            (Equiv.prodCongr (WithLp.equiv 2 (Fin n → ℝ)).symm
              (WithLp.equiv 2 (Fin m → ℝ)).symm))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let a := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) e
  let b := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) e.symm
  let c : SchwartzMap (V n × V m) ℂ ≃L[ℂ] S (n + m) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap a.toLinearMap b.toLinearMap
        (by ext f x; exact congrArg f (e.symm_apply_apply x))
        (by ext f x; exact congrArg f (e.apply_symm_apply x))
      continuous_toFun := a.continuous
      continuous_invFun := b.continuous }
  refine ⟨K.trans c, fun f g x y ↦ ?_⟩
  have he : e (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) = (x, y) := by
    change (Equiv.prodCongr (WithLp.equiv 2 _).symm (WithLp.equiv 2 _).symm)
      ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (x.ofLp, y.ofLp))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  change K (Completion.coe' (α := ProjectiveTensor (S n) (S m)) (f ⊗ₜ[ℂ] g))
    (e (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) = _
  rw [he]
  exact hK f g x y

end

section

open UniformSpace

/-- Iterate the binary kernel isomorphism, with the algebraic projective split
followed by completion in the two factors. -/
private theorem schwartzPower_of_kernels {E A : Type*} (S : ℕ → Type*)
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
    [∀ d, AddCommGroup (S d)] [∀ d, Module ℂ (S d)]
    [∀ d, UniformSpace (S d)] [∀ d, IsUniformAddGroup (S d)]
    [∀ d, T2Space (S d)] [∀ d, PolynormableSpace ℂ (S d)]
    [CompleteSpace (S 0)] [ContinuousSMul ℂ (S 0)]
    (ev : ∀ d, S d → (Fin d → A) → ℂ)
    (evE : E → A → ℂ)
    (hinj : ∀ d, Function.Injective (ev d))
    (e₀ : ℂ ≃L[ℂ] S 0) (h₀ : ∀ a, ev 0 (e₀ 1) a = 1)
    (hstep : ∀ d, ∃ K : Completion (ProjectiveTensor (S d) E) ≃L[ℂ] S (d + 1),
      ∀ s x a b, ev (d + 1) (K (Completion.coe' (α := ProjectiveTensor (S d) E) (s ⊗ₜ[ℂ] x)))
        (Fin.append a (fun _ : Fin 1 ↦ b)) = ev d s a * evE x b) :
    ∀ d, IsSchwartzTensorPower d E (S d) (ev d) (fun u a ↦ ∏ i, evE (u i) (a i)) := by
  let T (d : ℕ) := SchwartzProjectivePower d E
  obtain ⟨U, hU⟩ := schwartzCompletion_of_equiv (ContinuousLinearEquiv.refl ℂ E)
  have hex (d : ℕ) : ∃ k : Completion (T d) ≃L[ℂ] S d,
      T2Space (T d) ∧ ∀ u a,
        ev d (k (Completion.coe' (schwartzProjectivePowerTprod d E u))) a =
          ∏ i, evE (u i) (a i) := by
    induction d with
    | zero =>
      obtain ⟨c, hc⟩ := schwartzPower_emptyEquiv E
      obtain ⟨k, hk⟩ := schwartzCompletion_of_equiv (c.trans e₀)
      refine ⟨k, c.symm.toHomeomorph.t2Space, fun u a ↦ ?_⟩
      rw [hk, ContinuousLinearEquiv.trans_apply, hc, h₀]
      simp
    | succ d ih =>
      obtain ⟨k, hHaus, hk⟩ := ih
      let : T2Space (T d) := hHaus
      obtain ⟨e, he⟩ := schwartzPower_split d E
      obtain ⟨A₀, hA₀⟩ := schwartzCompletion_congr e
      let X := ProjectiveTensor (T d) E
      let Y := ProjectiveTensor (Completion (T d)) (Completion E)
      let : PolynormableSpace ℂ (Completion (T d)) :=
        k.toHomeomorph.isInducing.polynormableSpace (f := k.toLinearEquiv.toLinearMap)
      let : PolynormableSpace ℂ (Completion E) :=
        U.toHomeomorph.isInducing.polynormableSpace (f := U.toLinearEquiv.toLinearMap)
      let J : X →L[ℂ] Y := ⟨projectiveTensorMap
        (Completion.toComplL : T d →L[ℂ] Completion (T d)).toLinearMap
        (Completion.toComplL : E →L[ℂ] Completion E).toLinearMap,
        projectiveTensorMap_continuous Completion.toComplL Completion.toComplL⟩
      have hJ : IsHomeomorph J.completion := completedProjectiveTensor_completionFactors (T d) E
      let C : Completion X ≃L[ℂ] Completion Y :=
        .ofIsHomeomorph (.ofBijective J.completion.toLinearMap hJ.bijective) hJ
      have ht (x : T d) (y : E) :
          C (Completion.coe' (α := X) (x ⊗ₜ[ℂ] y)) =
            Completion.coe' (α := Y) (Completion.coe' x ⊗ₜ[ℂ] Completion.coe' y) :=
        (J.completion_apply_coe _).trans (congrArg (Completion.coe' (α := Y))
          (TensorProduct.map_tmul _ _ _ _))
      obtain ⟨B, hB⟩ := schwartzKernel_transport k U
      obtain ⟨D, hD⟩ := hstep d
      let K := A₀.symm.trans (C.trans (B.trans D))
      let : T2Space X := projectiveTensor_t2 (E := T d) (F := E)
      refine ⟨K, e.toHomeomorph.t2Space, fun u a ↦ ?_⟩
      have happ (v : Fin (d + 1) → E) :
          Fin.append (Fin.init v) (fun _ : Fin 1 ↦ v (Fin.last d)) = v := by
        rw [Fin.append_right_eq_snoc, Fin.snoc_init_self]
      have happA (v : Fin (d + 1) → A) :
          Fin.append (Fin.init v) (fun _ : Fin 1 ↦ v (Fin.last d)) = v := by
        rw [Fin.append_right_eq_snoc, Fin.snoc_init_self]
      let x := schwartzProjectivePowerTprod d E (Fin.init u)
      let y := u (Fin.last d)
      have h₁ : A₀.symm (Completion.coe' (schwartzProjectivePowerTprod (d + 1) E u)) =
          Completion.coe' (α := X) (x ⊗ₜ[ℂ] y) := by
        apply A₀.injective
        rw [A₀.apply_symm_apply]
        have hx : e (x ⊗ₜ[ℂ] y) = schwartzProjectivePowerTprod (d + 1) E u :=
          (he (Fin.init u) y).trans (congrArg (schwartzProjectivePowerTprod (d + 1) E) (happ u))
        exact (congrArg (Completion.coe' (α := SchwartzProjectivePower (d + 1) E)) hx).symm.trans
          (hA₀ (show ProjectiveTensor (SchwartzProjectivePower d E) E from x ⊗ₜ[ℂ] y)).symm
      dsimp only [K, ContinuousLinearEquiv.trans_apply]
      rw [h₁, ht, hB, hU]
      nth_rw 1 [← happA a]
      rw [hD, hk, Fin.prod_univ_castSucc]
      rfl
  intro d
  obtain ⟨k, _, hk⟩ := hex d
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  have h : k'.toContinuousLinearMap = k.toContinuousLinearMap :=
    schwartzPower_ext fun u ↦ hinj d (funext fun a ↦ (hk' u a).trans (hk u a).symm)
  exact DFunLike.ext _ _ (fun u ↦ DFunLike.congr_fun h u)

end

section

open UniformSpace

/-- Evaluation at a fixed point is continuous in the Schwartz topology. -/
private theorem schwartzMap_pointEval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) :
    ∃ L : StrongDual ℂ (SchwartzMap V ℂ), ∀ f, L f = f x := by
  let L : SchwartzMap V ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm (0, 0)
  refine ⟨⟨L, (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp L fun _ ↦ ?_⟩, fun _ ↦ rfl⟩
  exact Seminorm.continuous_of_le h (fun f ↦ SchwartzMap.norm_le_seminorm ℂ f x)

/-- A Schwartz function on a one-point Euclidean space is determined by its
value, and any scalar is attained by a constant Schwartz function. -/
private theorem euclideanSchwartz_emptyEquiv :
    ∃ e : ℂ ≃L[ℂ] SchwartzMap (EuclideanSpace ℝ (Fin 0)) ℂ, ∀ x, e 1 x = 1 := by
  let V := EuclideanSpace ℝ (Fin 0)
  let S := SchwartzMap V ℂ
  have : Subsingleton V :=
    ⟨fun x y ↦ (WithLp.equiv 2 (Fin 0 → ℝ)).injective (Subsingleton.elim _ _)⟩
  let f₁ : S :=
    { toFun := fun _ ↦ 1
      smooth' := contDiff_const
      decay' := fun k n ↦
        ⟨‖(0 : V)‖ ^ k * ‖iteratedFDeriv ℝ n (fun _ : V ↦ (1 : ℂ)) 0‖, fun x ↦ by
          rw [Subsingleton.elim x (0 : V)]⟩ }
  obtain ⟨L, hL⟩ := schwartzMap_pointEval (0 : V)
  have hinj : Function.Injective L := by
    intro f g h
    apply SchwartzMap.ext
    intro x
    rw [Subsingleton.elim x (0 : V), ← hL, ← hL, h]
  have hsmul (c : ℂ) : L (c • f₁) = c := by
    rw [hL]
    change c * 1 = c
    exact mul_one c
  have hsurj : Function.Surjective L := fun c ↦ ⟨c • f₁, hsmul c⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).symm
  have he (c : ℂ) : e c = c • f₁ :=
    (LinearEquiv.symm_apply_eq _).mpr (hsmul c).symm
  have hcont : Continuous e := (continuous_id.smul (continuous_const (y := f₁))).congr fun _ ↦ (he _).symm
  refine ⟨⟨e, hcont, L.continuous⟩, fun x ↦ ?_⟩
  change e 1 x = 1
  rw [he, one_smul]
  rfl

end

/-- Paper: Lemma D.1.3.7(2), p. 992. Multiplication in separate real coordinates
identifies the completed projective power of the Schwartz space on ℝ with that on ℝᵐ. -/
theorem euclideanSchwartz_tensorPower (m : ℕ) :
    IsSchwartzTensorPower m (SchwartzMap ℝ ℂ) (SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ)
      (fun f x ↦ f x) (fun u x ↦ ∏ i, u i (x i)) := by
  let V (d : ℕ) := EuclideanSpace ℝ (Fin d)
  let S (d : ℕ) := SchwartzMap (V d) ℂ
  let E := SchwartzMap ℝ ℂ
  let : CompleteSpace E := completeSpace_schwartzMap
  let : CompleteSpace (S 0) := completeSpace_schwartzMap
  let : PolynormableSpace ℂ E := (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  let : ∀ d, PolynormableSpace ℂ (S d) :=
    fun d ↦ (schwartz_withSeminorms ℂ (V d) ℂ).toPolynormableSpace
  let ev (d : ℕ) (f : S d) (x : Fin d → ℝ) := f (WithLp.toLp 2 x)
  let evE (f : E) (x : ℝ) := f x
  let v : V 1 ≃L[ℝ] ℝ := LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (WithLp.equiv 2 (Fin 1 → ℝ)).trans (Equiv.funUnique (Fin 1) ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let F : E →L[ℂ] S 1 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ v
  let G : S 1 →L[ℂ] E := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ v.symm
  let e₁ : E ≃L[ℂ] S 1 :=
    { toLinearEquiv := LinearEquiv.ofLinearMap F.toLinearMap G.toLinearMap
        (by ext f x; exact congrArg f (v.symm_apply_apply x))
        (by ext f x; exact congrArg f (v.apply_symm_apply x))
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  have hstep (d : ℕ) :
      ∃ K : UniformSpace.Completion (ProjectiveTensor (S d) E) ≃L[ℂ] S (d + 1),
        ∀ f g a b, ev (d + 1)
          (K (UniformSpace.Completion.coe' (α := ProjectiveTensor (S d) E) (f ⊗ₜ[ℂ] g)))
          (Fin.append a (fun _ : Fin 1 ↦ b)) = ev d f a * evE g b := by
    obtain ⟨B, hB⟩ := schwartzKernel_transport (ContinuousLinearEquiv.refl ℂ (S d)) e₁
    obtain ⟨K, hK⟩ := euclideanSchwartz_append_kernel d 1
    refine ⟨B.trans K, fun f g a b ↦ ?_⟩
    rw [ContinuousLinearEquiv.trans_apply, hB]
    exact hK f (e₁ g) (WithLp.toLp 2 a) (WithLp.toLp 2 (fun _ ↦ b))
  obtain ⟨e₀, h₀⟩ := euclideanSchwartz_emptyEquiv
  have hinj (d : ℕ) : Function.Injective (ev d) := by
    intro f g h
    apply SchwartzMap.ext
    intro x
    exact congrFun h x.ofLp
  have h := schwartzPower_of_kernels S ev evE hinj e₀ (fun a ↦ h₀ (WithLp.toLp 2 a)) hstep m
  rcases h with ⟨K, hK, huniq⟩
  refine ⟨K, fun u x ↦ hK u x.ofLp, fun K' hK' ↦ ?_⟩
  exact huniq K' (fun u a ↦ hK' u (WithLp.toLp 2 a))

section

open UniformSpace

/-- A dense embedding of a projective tensor into a complete test space
extends to a continuous linear equivalence. -/
private theorem schwartzKernel_of_embedding {E F P : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup P] [Module ℂ P] [UniformSpace P] [IsUniformAddGroup P]
    [UniformContinuousConstSMul ℂ P] [T2Space P] [CompleteSpace P]
    (L : ProjectiveTensor E F →ₗ[ℂ] P) (he : IsEmbedding L) (hd : DenseRange L) :
    ∃ K : Completion (ProjectiveTensor E F) ≃L[ℂ] P,
      ∀ z : ProjectiveTensor E F, K (Completion.coe' z) = L z := by
  let f : ProjectiveTensor E F →L[ℂ] P := ⟨L, he.continuous⟩
  let K := f.fromCompletion
  have hi : IsUniformInducing f :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := f) he.isInducing
  have hk : IsUniformInducing K := Completion.isUniformInducing_extension hi
  have hz : IsHomeomorph K := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨hk.isUniformEmbedding.isEmbedding, fun p ↦ by
      change p ∈ range K
      rw [← hk.isComplete_range.isClosed.closure_eq]
      refine (Dense.mono ?_ hd) p
      rintro _ ⟨z, rfl⟩
      exact ⟨Completion.coe' z, f.fromCompletion_apply_coe z⟩⟩
  exact ⟨.ofIsHomeomorph (.ofBijective K.toLinearMap hz.bijective) hz,
    f.fromCompletion_apply_coe⟩

end

section

open UniformSpace

/-- The span of the Fourier characters is dense for the smooth torus topology. -/
private theorem torusSchwartz_dense_of_characters.{u} {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (r : ℕ) (φ : Z →ₗ[ℂ] ElementarySchwartz 0 r 0 PUnit.{u + 1})
    (hχ : ∀ k : Fin r → ℤ, ∃ v : Z, ∀ z : UnitAddTorus (Fin r),
      φ v (0, z, 0, PUnit.unit) = UnitAddTorus.mFourier k z) : DenseRange φ := by
  classical
  let S := ElementarySchwartz 0 r 0 PUnit.{u + 1}
  let G := ElementaryLieGroup 0 r 0 PUnit.{u + 1}
  let T := UnitAddTorus (Fin r)
  let M := (LinearMap.range φ).topologicalClosure
  let : PolynormableSpace ℂ S := elementarySchwartz_withSeminorms.toPolynormableSpace
  let : T2Space S := elementarySchwartz_t2
  let : MontelSpace ℂ S := (elementarySchwartz_frechet_montel (m := 0) (n := r) (r := 0) (F := PUnit.{u + 1})).2
  intro f
  choose orbit horbit using fun t : T ↦ exists_elementary_cutoff_translate f univ t
  have horbit' (t : T) (g : G) : (orbit t).val g = f (0, g.2.1 + t, 0, PUnit.unit) := by
    rw [horbit]
    simp only [mem_univ, ite_true]
    exact congrArg f (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)))
  have hcont : Continuous orbit := (elementaryDisk_isEmbedding f).isInducing.continuous_iff.mpr <|
    continuous_pi fun g ↦ by
      change Continuous (fun t ↦ (orbit t).val g)
      simp_rw [horbit']
      exact (elementary_torus_slice_continuous f 0 0 PUnit.unit).comp (continuous_const.add continuous_id)
  have hmem : (orbit 0).val ∈ M := by
    apply torus_mem_closedSpan_fourier (continuous_subtype_val.comp hcont) M
      (LinearMap.range φ).isClosed_topologicalClosure
    intro k v hv
    have hcoeff (g : G) : v g = UnitAddTorus.mFourierCoeff
        (fun t : T ↦ f (0, g.2.1 + t, 0, PUnit.unit)) k := by
      obtain ⟨L, hL⟩ := elementarySchwartz_eval g
      simpa only [hL, Function.comp_apply, horbit'] using hv L
    obtain ⟨a, ha⟩ := hχ k
    apply (LinearMap.range φ).le_topologicalClosure
    refine ⟨UnitAddTorus.mFourierCoeff (fun t : T ↦ f (0, t, 0, PUnit.unit)) k • a,
      Subtype.ext (funext fun g ↦ ?_)⟩
    change φ (_ • a) g = v g
    rw [map_smul, hcoeff]
    have hg : g = (0, g.2.1, 0, PUnit.unit) :=
      Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))
    change UnitAddTorus.mFourierCoeff _ _ * φ a g = _
    rw [show φ a g = UnitAddTorus.mFourier k g.2.1 from (congrArg (φ a) hg).trans (ha g.2.1)]
    simpa only [mul_comm] using (mFourierCoeff_add_left k
      (fun t : T ↦ f (0, t, 0, PUnit.unit)) g.2.1).symm
  have h0 : (orbit 0).val = f := Subtype.ext (funext fun g ↦ by
    rw [horbit', add_zero]
    exact congrArg f (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))))
  exact h0 ▸ hmem

/-- The product of two torus functions has factored mixed derivatives when
the torus coordinates are concatenated. -/
private theorem torusSchwartz_append_embedding.{u, v, w} (m n : ℕ) :
    let E := ElementarySchwartz 0 m 0 PUnit.{u + 1}
    let F := ElementarySchwartz 0 n 0 PUnit.{v + 1}
    let S := ElementarySchwartz 0 (m + n) 0 PUnit.{w + 1}
    ∃ φ : ProjectiveTensor E F →ₗ[ℂ] S, IsEmbedding φ ∧
      ∀ f g (z : UnitAddTorus (Fin (m + n))),
        φ (f ⊗ₜ[ℂ] g) (0, z, 0, PUnit.unit) =
          f (0, (fun i ↦ z (Fin.castAdd n i)), 0, PUnit.unit) *
            g (0, (fun j ↦ z (Fin.natAdd m j)), 0, PUnit.unit) := by
  intro E F S
  let W (d : ℕ) := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin d)
  let L : W (m + n) →L[ℝ] W m :=
    (show W (m + n) →ₗ[ℝ] W m from
      { toFun := fun x ↦ (0, WithLp.toLp 2 (fun i ↦ x.2 (Fin.castAdd n i)))
        map_add' := fun _ _ ↦ Prod.ext (zero_add _).symm rfl
        map_smul' := fun c _ ↦ Prod.ext (smul_zero c).symm rfl }).toContinuousLinearMap
  let R : W (m + n) →L[ℝ] W n :=
    (show W (m + n) →ₗ[ℝ] W n from
      { toFun := fun x ↦ (0, WithLp.toLp 2 (fun j ↦ x.2 (Fin.natAdd m j)))
        map_add' := fun _ _ ↦ Prod.ext (zero_add _).symm rfl
        map_smul' := fun c _ ↦ Prod.ext (smul_zero c).symm rfl }).toContinuousLinearMap
  let pr (z : ElementaryLieGroup 0 (m + n) 0 PUnit.{w + 1}) :
      ElementaryLieGroup 0 m 0 PUnit.{u + 1} × ElementaryLieGroup 0 n 0 PUnit.{v + 1} :=
    ((0, (fun i ↦ z.2.1 (Fin.castAdd n i)), 0, PUnit.unit),
      (0, (fun j ↦ z.2.1 (Fin.natAdd m j)), 0, PUnit.unit))
  let π (x : ElementaryCoverPoint 0 (m + n) 0 PUnit.{w + 1}) :
      ElementaryCoverPoint 0 m 0 PUnit.{u + 1} × ElementaryCoverPoint 0 n 0 PUnit.{v + 1} :=
    ((L x.1, 0, PUnit.unit), (R x.1, 0, PUnit.unit))
  let idx (i : ElementarySchwartzIndex 0 (m + n) 0) :
      ElementarySchwartzIndex 0 m 0 × ElementarySchwartzIndex 0 n 0 :=
    ((0, 0, (fun j ↦ i.2.2.1 (Fin.castAdd n j)), 0), (0, 0, (fun j ↦ i.2.2.1 (Fin.natAdd m j)), 0))
  have hπ : Function.Surjective π := by
    rintro ⟨⟨x, a, b⟩, ⟨y, c, d⟩⟩
    refine ⟨((0, WithLp.toLp 2 (Fin.append x.2.ofLp y.2.ofLp)), 0, PUnit.unit), ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_) (Subsingleton.elim _ _))
      (Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_) (Subsingleton.elim _ _))
    · ext j
      exact Fin.append_left _ _ j
    · ext j
      exact Fin.append_right _ _ j
  have hi : Function.Surjective idx := by
    rintro ⟨⟨α, β, γ, δ⟩, ⟨α', β', γ', δ'⟩⟩
    refine ⟨(0, 0, Fin.append γ γ', 0), ?_⟩
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (funext fun j ↦ Fin.append_left γ γ' j) (Subsingleton.elim _ _))))
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (funext fun j ↦ Fin.append_right γ γ' j) (Subsingleton.elim _ _))))
  let f₀ (f : E) (x : W m) := f (elementaryCover x 0 PUnit.unit)
  let g₀ (g : F) (x : W n) := g (elementaryCover x 0 PUnit.unit)
  have hf₀ (f : E) : ContDiff ℝ ∞ (f₀ f) := f.property.1 _ _
  have hg₀ (g : F) : ContDiff ℝ ∞ (g₀ g) := g.property.1 _ _
  have hprod (f : E) (g : F) (a : Fin 0 → ℤ) (b : PUnit.{w + 1}) :
      (fun x ↦ f (pr (elementaryCover x a b)).1 * g (pr (elementaryCover x a b)).2) =
        ((fun z : W m × W n ↦ f₀ f z.1 * g₀ g z.2) ∘ L.prod R) := rfl
  have hdisj (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
    intro h
    have h' := congrArg Fin.val h
    have := i.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    omega
  let dir (d : ℕ) (j : Fin d) : W d := (0, EuclideanSpace.single j 1)
  have hl (j : Fin m) : (L.prod R) (dir _ (Fin.castAdd n j)) = (dir m j, 0) := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · ext i
      change EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ) (Fin.castAdd n i) =
        EuclideanSpace.single j (1 : ℝ) i
      simp [EuclideanSpace.single, PiLp.single_apply]
    · ext i
      exact PiLp.single_eq_of_ne 2 (Ne.symm (hdisj j i)) _
  have hr (j : Fin n) : (L.prod R) (dir _ (Fin.natAdd m j)) = (0, dir n j) := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
    · ext i
      exact PiLp.single_eq_of_ne 2 (hdisj i j) _
    · ext i
      change EuclideanSpace.single (Fin.natAdd m j) (1 : ℝ) (Fin.natAdd m i) =
        EuclideanSpace.single j (1 : ℝ) i
      simp [EuclideanSpace.single, PiLp.single_apply]
  let D (d : ℕ) (γ : Fin d → ℕ) := (List.ofFn fun j ↦ List.replicate (γ j) (dir d j)).flatten
  have hD (γ : Fin (m + n) → ℕ) :
      (D _ γ).map (L.prod R) =
        (D _ (fun i ↦ γ (Fin.castAdd n i))).map (fun w ↦ (w, 0)) ++
          (D _ (fun j ↦ γ (Fin.natAdd m j))).map (fun w ↦ (0, w)) := by
    have hcast (i : Fin m) : i.castLE (Nat.le_add_right m n) = Fin.castAdd n i := rfl
    simp only [D, List.ofFn_add, hcast, List.flatten_append, List.map_append, List.map_flatten,
      List.map_ofFn, Function.comp_def, List.map_replicate, hl, hr]
  have hjet (f : E) (g : F) (i : ElementarySchwartzIndex 0 (m + n) 0)
      (x : ElementaryCoverPoint 0 (m + n) 0 PUnit.{w + 1}) :
      elementaryWeightedJet (fun z ↦ f (pr z).1 * g (pr z).2) i x =
        elementaryWeightedJet f (idx i).1 (π x).1 * elementaryWeightedJet g (idx i).2 (π x).2 := by
    have hsm : ContDiff ℝ ∞ (fun z : W m × W n ↦ f₀ f z.1 * g₀ g z.2) :=
      ((hf₀ f).comp contDiff_fst).mul ((hg₀ g).comp contDiff_snd)
    have hmul := listDerivative_comp_linear (L.prod R) hsm (D _ i.2.2.1) x.1
    rw [hD] at hmul
    change _ = listDerivative _ _ (L x.1, R x.1) at hmul
    rw [listDerivative_prod (hf₀ f) (hg₀ g)] at hmul
    have fbase (γ : Fin m → ℕ) (w : W m) :
        elementaryPartial f 0 γ w 0 PUnit.unit = listDerivative (f₀ f) (D m γ) w := rfl
    have gbase (γ : Fin n → ℕ) (w : W n) :
        elementaryPartial g 0 γ w 0 PUnit.unit = listDerivative (g₀ g) (D n γ) w := rfl
    simp only [elementaryWeightedJet, elementarySchwartzMonomial, Finset.univ_eq_empty (α := Fin 0),
      Finset.prod_empty, one_mul, idx, π, fbase, gbase]
    rw [← hmul, ← hprod f g x.2.1 x.2.2]
    rfl
  let : T2Space E := elementarySchwartz_t2
  let : T2Space F := elementarySchwartz_t2
  let : PolynormableSpace ℂ E := elementarySchwartz_withSeminorms.toPolynormableSpace
  have hc := (elementarySchwartz_nuclear_of_finite : IsNuclearTVS F).tensorComparison_right (X := E)
  have hsm (f : E) (g : F) (a : Fin 0 → ℤ) (b : PUnit.{w + 1}) :
      ContDiff ℝ ∞ (fun x ↦ f (pr (elementaryCover x a b)).1 * g (pr (elementaryCover x a b)).2) := by
    rw [hprod]
    exact (((hf₀ f).comp contDiff_fst).mul ((hg₀ g).comp contDiff_snd)).comp (L.prod R).contDiff
  obtain ⟨φ, hφ, hmul⟩ := elementary_product_tensor pr π idx hπ hi hsm hjet hc
  exact ⟨φ, hφ, fun f g z ↦ hmul f g (0, z, 0, PUnit.unit)⟩

/-- The tensor products of pairs of characters give all characters on the
concatenated torus, hence a dense image in the smooth topology. -/
private theorem torusSchwartz_append_dense.{u, v, w} (m n : ℕ)
    (φ : ProjectiveTensor (ElementarySchwartz 0 m 0 PUnit.{u + 1})
      (ElementarySchwartz 0 n 0 PUnit.{v + 1}) →ₗ[ℂ] ElementarySchwartz 0 (m + n) 0 PUnit.{w + 1})
    (he : ∀ (f : ElementarySchwartz 0 m 0 PUnit.{u + 1}) (g : ElementarySchwartz 0 n 0 PUnit.{v + 1})
        (z : UnitAddTorus (Fin (m + n))),
        φ (f ⊗ₜ[ℂ] g) (0, z, 0, PUnit.unit) =
          f (0, (fun i ↦ z (Fin.castAdd n i)), 0, PUnit.unit) *
            g (0, (fun j ↦ z (Fin.natAdd m j)), 0, PUnit.unit)) : DenseRange φ := by
  refine torusSchwartz_dense_of_characters.{w} (m + n) φ fun k ↦ ?_
  obtain ⟨f, hf⟩ := exists_elementary_torus_character.{u} (fun i ↦ k (Fin.castAdd n i))
  obtain ⟨g, hg⟩ := exists_elementary_torus_character.{v} (fun i ↦ k (Fin.natAdd m i))
  refine ⟨f ⊗ₜ[ℂ] g, fun z ↦ ?_⟩
  rw [he, hf, hg]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_add]

/-- The binary torus kernel, with its pure tensors evaluated in concatenated coordinates. -/
private theorem torusSchwartz_append_kernel.{u, v, w} (m n : ℕ) :
    let E := ElementarySchwartz 0 m 0 PUnit.{u + 1}
    let F := ElementarySchwartz 0 n 0 PUnit.{v + 1}
    let S := ElementarySchwartz 0 (m + n) 0 PUnit.{w + 1}
    ∃ K : Completion (ProjectiveTensor E F) ≃L[ℂ] S,
      ∀ f g (a : UnitAddTorus (Fin m)) (b : UnitAddTorus (Fin n)),
        K (Completion.coe' (α := ProjectiveTensor E F) (f ⊗ₜ[ℂ] g))
          (0, Fin.append a b, 0, PUnit.unit) =
          f (0, a, 0, PUnit.unit) * g (0, b, 0, PUnit.unit) := by
  intro E F S
  obtain ⟨φ, hφ, hp⟩ := torusSchwartz_append_embedding.{u, v, w} m n
  have hd := torusSchwartz_append_dense m n φ hp
  let : T2Space S := elementarySchwartz_t2
  let : CompleteSpace S := elementarySchwartz_complete
  obtain ⟨K, hK⟩ := schwartzKernel_of_embedding φ hφ hd
  refine ⟨K, fun f g a b ↦ ?_⟩
  refine (congrArg (fun p : S ↦ p (0, Fin.append a b, 0, PUnit.unit)) (hK _)).trans ?_
  exact (hp f g (Fin.append a b)).trans (by
    simp only [Fin.append_left, Fin.append_right])

end

section

/-- The elementary Schwartz space with no coordinates consists of constants. -/
private theorem elementarySchwartz_emptyEquiv.{u} :
    ∃ e : ℂ ≃L[ℂ] ElementarySchwartz 0 0 0 PUnit.{u + 1},
      ∀ x : ElementaryLieGroup 0 0 0 PUnit.{u + 1}, e 1 x = 1 := by
  let S := ElementarySchwartz 0 0 0 PUnit.{u + 1}
  let G := ElementaryLieGroup 0 0 0 PUnit.{u + 1}
  let x₀ : G := (0, 0, 0, PUnit.unit)
  obtain ⟨L, hL⟩ := elementarySchwartz_eval x₀
  obtain ⟨f, hf⟩ := exists_elementary_torus_character.{u} (0 : Fin 0 → ℤ)
  have hfx : f x₀ = 1 := by
    change f (0, 0, 0, PUnit.unit) = 1
    rw [hf, UnitAddTorus.mFourier_zero]
    rfl
  have hinj : Function.Injective L := by
    intro f g h
    apply Subtype.ext
    funext x
    change f x = g x
    rw [show x = x₀ from Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _), ← hL, ← hL, h]
  have hsmul (c : ℂ) : L (c • f) = c := by
    rw [map_smul, hL, hfx, smul_eq_mul, mul_one]
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, fun c ↦ ⟨c • f, hsmul c⟩⟩).symm
  have he (c : ℂ) : e c = c • f :=
    (LinearEquiv.symm_apply_eq _).mpr (hsmul c).symm
  let : ContinuousSMul ℂ S := elementarySchwartz_withSeminorms.continuousSMul
  have hcont : Continuous e := (continuous_id.smul (continuous_const (y := f))).congr fun _ ↦ (he _).symm
  refine ⟨⟨e, hcont, L.continuous⟩, fun x ↦ ?_⟩
  change e 1 x = 1
  rw [he, one_smul, show x = x₀ from Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)]
  exact hfx

end

/-- Paper: Lemma D.1.3.7(2), p. 992. The n-fold completed projective power on the
circle gives the Schwartz space on the n-torus by coordinatewise multiplication. -/
theorem torusSchwartz_tensorPower (n : ℕ) :
    IsSchwartzTensorPower n (ElementarySchwartz 0 1 0 PUnit) (ElementarySchwartz 0 n 0 PUnit)
      (fun f z ↦ f (0, z, 0, PUnit.unit))
      (fun u z ↦ ∏ i, u i (0, (fun _ ↦ z i), 0, PUnit.unit)) := by
  let S (d : ℕ) := ElementarySchwartz 0 d 0 PUnit
  let E := ElementarySchwartz 0 1 0 PUnit
  let : ∀ (d : ℕ), T2Space (S d) := fun _ ↦ elementarySchwartz_t2
  let : ∀ (d : ℕ), PolynormableSpace ℂ (S d) := fun _ ↦
    elementarySchwartz_withSeminorms.toPolynormableSpace
  let : T2Space E := elementarySchwartz_t2
  let : PolynormableSpace ℂ E := elementarySchwartz_withSeminorms.toPolynormableSpace
  let : CompleteSpace E := elementarySchwartz_complete
  let : CompleteSpace (S 0) := elementarySchwartz_complete
  let : ContinuousSMul ℂ E := elementarySchwartz_withSeminorms.continuousSMul
  let : ContinuousSMul ℂ (S 0) := elementarySchwartz_withSeminorms.continuousSMul
  let ev (d : ℕ) (f : S d) (z : Fin d → AddCircle (1 : ℝ)) := f (0, z, 0, PUnit.unit)
  let evE (f : E) (z : AddCircle (1 : ℝ)) := f (0, (fun _ : Fin 1 ↦ z), 0, PUnit.unit)
  have hinj (d : ℕ) : Function.Injective (ev d) := by
    intro f g h
    apply Subtype.ext
    funext x
    change f x = g x
    rw [show x = (0, x.2.1, 0, PUnit.unit) from
      Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))]
    exact congrFun h x.2.1
  obtain ⟨e₀, h₀⟩ := elementarySchwartz_emptyEquiv
  exact schwartzPower_of_kernels S ev evE hinj e₀ (fun a ↦ h₀ (0, a, 0, PUnit.unit))
    (fun d ↦ by
      obtain ⟨K, hK⟩ := torusSchwartz_append_kernel d 1
      exact ⟨K, fun f g a b ↦ hK f g a (fun _ ↦ b)⟩) n

section

open UniformSpace

/-- Cutoffs on finite subsets show that the point masses span a dense subspace
of the elementary lattice Schwartz space. -/
private theorem elementaryLattice_dense_of_pointMass {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (r : ℕ) (φ : Z →ₗ[ℂ] ElementarySchwartz 0 0 r PUnit.{1})
    (hδ : ∀ a : Fin r → ℤ, ∃ z : Z, ∀ g : ElementaryLieGroup 0 0 r PUnit.{1},
      φ z g = if g.2.2.1 = a then 1 else 0) : DenseRange φ := by
  classical
  let S := ElementarySchwartz 0 0 r PUnit.{1}
  let G := ElementaryLieGroup 0 0 r PUnit.{1}
  let I := Fin r → ℤ
  intro f
  choose v hv using hδ
  choose cut hcut using fun (B : Finset I) ↦
    exists_elementary_cutoff_translate f ((B : Set I) ×ˢ (univ : Set PUnit.{1})) 0
  have hcut' (B : Finset I) (g : G) : (cut B).val g = if g.2.2.1 ∈ B then f g else 0 := by
    rw [hcut]
    by_cases h : g.2.2.1 ∈ B
    · simp [h]
      exact congrArg f (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))
    · simp [h]
  have hfin (B : Finset I) : (cut B).val ∈ range φ := by
    refine ⟨∑ a ∈ B, f (0, 0, a, PUnit.unit) • v a, Subtype.ext (funext fun g ↦ ?_)⟩
    obtain ⟨L, hL⟩ := elementarySchwartz_eval g
    change φ (∑ a ∈ B, f (0, 0, a, PUnit.unit) • v a) g = (cut B).val g
    rw [← hL, map_sum, map_sum, hcut']
    simp only [map_smul, hL]
    change (∑ a ∈ B, f (0, 0, a, PUnit.unit) * φ (v a) g) =
      if g.2.2.1 ∈ B then f g else 0
    simp only [hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    rw [show (0, 0, g.2.2.1, PUnit.unit) = g from
      Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
        (Prod.ext rfl (Subsingleton.elim _ _)))]
  let lim : ElementaryDisk f := ⟨f, fun _ ↦ le_rfl⟩
  have hlim : Tendsto cut atTop (𝓝 lim) := by
    apply (elementaryDisk_isEmbedding f).isInducing.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro g
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop g.2.2.1] with B hB
    exact ((hcut' B g).trans (ite_eq_left hB)).symm
  exact isClosed_closure.mem_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp hlim)
    (.of_forall fun B ↦ subset_closure (hfin B))

/-- The point mass in a lattice Schwartz space evaluates to the Kronecker
delta in lattice coordinates. -/
private theorem elementaryLattice_pointMass (r : ℕ) (a : Fin r → ℤ) :
    ∃ f : ElementarySchwartz 0 0 r PUnit.{1}, ∀ g : ElementaryLieGroup 0 0 r PUnit.{1},
      f g = if g.2.2.1 = a then 1 else 0 := by
  classical
  let s : (Fin r → ℤ) → ℂ := Pi.single a 1
  have hs := mem_rapidDecaySequenceSubmodule_of_finiteSupport s
    ((finite_singleton a).subset Pi.support_single_subset)
  obtain ⟨e, he⟩ := rapidDecaySequence_equiv_elementarySchwartz.{0} (r := r)
  let s₀ : RapidDecaySequence r := (⟨s, hs⟩ : rapidDecaySequenceSubmodule r)
  refine ⟨e s₀, fun g ↦ (he s₀ g).trans ?_⟩
  change Pi.single (M := fun _ ↦ ℂ) a 1 g.2.2.1 = _
  by_cases h : g.2.2.1 = a <;> simp [h]

/-- Splitting lattice coordinates turns the weighted evaluation of an
elementary tensor into the product of two weighted evaluations. -/
private theorem elementaryLattice_append_embedding (m n : ℕ) :
    let S (r : ℕ) := ElementarySchwartz 0 0 r PUnit.{1}
    let G (r : ℕ) := ElementaryLieGroup 0 0 r PUnit.{1}
    ∃ φ : ProjectiveTensor (S m) (S n) →ₗ[ℂ] S (m + n), IsEmbedding φ ∧
      ∀ f g (x : G (m + n)), φ (f ⊗ₜ[ℂ] g) x =
        f (0, 0, ((Fin.appendEquiv m n).symm x.2.2.1).1, PUnit.unit) *
          g (0, 0, ((Fin.appendEquiv m n).symm x.2.2.1).2, PUnit.unit) := by
  intro S G
  let pr (g : G (m + n)) : G m × G n :=
    let a := (Fin.appendEquiv m n).symm g.2.2.1
    ((0, 0, a.1, PUnit.unit), (0, 0, a.2, PUnit.unit))
  let π (p : ElementaryCoverPoint 0 0 (m + n) PUnit.{1}) :
      ElementaryCoverPoint 0 0 m PUnit.{1} × ElementaryCoverPoint 0 0 n PUnit.{1} :=
    let a := (Fin.appendEquiv m n).symm p.2.1
    (((0, 0), a.1, PUnit.unit), ((0, 0), a.2, PUnit.unit))
  let idx (i : ElementarySchwartzIndex 0 0 (m + n)) :
      ElementarySchwartzIndex 0 0 m × ElementarySchwartzIndex 0 0 n :=
    let δ := (Fin.appendEquiv m n).symm i.2.2.2
    ((0, 0, 0, δ.1), (0, 0, 0, δ.2))
  have hπ : Function.Surjective π := by
    rintro ⟨⟨x, a, c⟩, ⟨y, b, d⟩⟩
    refine ⟨((0, 0), Fin.append a b, PUnit.unit), ?_⟩
    change (((0, 0), ((Fin.appendEquiv m n).symm (Fin.append a b)).1, PUnit.unit),
      ((0, 0), ((Fin.appendEquiv m n).symm (Fin.append a b)).2, PUnit.unit)) = _
    rw [show Fin.append a b = Fin.appendEquiv m n (a,b) from rfl, Equiv.symm_apply_apply]
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)))
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)))
  have hi : Function.Surjective idx := by
    rintro ⟨⟨α, β, γ, δ⟩, ⟨α', β', γ', δ'⟩⟩
    refine ⟨(0, 0, 0, Fin.append δ δ'), ?_⟩
    dsimp only [idx]
    rw [show Fin.append δ δ' = Fin.appendEquiv m n (δ, δ') from rfl, Equiv.symm_apply_apply]
    exact Prod.ext
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)))
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)))
  have hjet (r : ℕ) (f : G r → ℂ) (i : ElementarySchwartzIndex 0 0 r)
      (p : ElementaryCoverPoint 0 0 r PUnit.{1}) :
      elementaryWeightedJet f i p =
        (∏ k, (p.2.1 k : ℂ) ^ i.2.2.2 k) * f (0, 0, p.2.1, PUnit.unit) := by
    rcases i with ⟨α, β, γ, δ⟩
    rcases p with ⟨xt, a, b⟩
    rw [Subsingleton.elim β 0, Subsingleton.elim γ 0, Subsingleton.elim xt (0, 0),
      Subsingleton.elim b PUnit.unit]
    simp only [elementaryWeightedJet, elementarySchwartzMonomial, elementaryPartial_zero,
      Finset.univ_eq_empty (α := Fin 0), Finset.prod_empty, one_mul]
    congr 2
  let : T2Space (S m) := elementarySchwartz_t2
  let : T2Space (S n) := elementarySchwartz_t2
  let : PolynormableSpace ℂ (S m) := elementarySchwartz_withSeminorms.toPolynormableSpace
  have hc := (elementarySchwartz_nuclear_of_finite : IsNuclearTVS (S n)).tensorComparison_right (X := S m)
  have hj (f : S m) (g : S n) (i : ElementarySchwartzIndex 0 0 (m + n))
      (p : ElementaryCoverPoint 0 0 (m + n) PUnit.{1}) :
      elementaryWeightedJet (fun x ↦ f (pr x).1 * g (pr x).2) i p =
        elementaryWeightedJet f (idx i).1 (π p).1 * elementaryWeightedJet g (idx i).2 (π p).2 := by
    simp only [hjet, π, idx, pr, Fin.prod_univ_add, Fin.appendEquiv_symm_apply]
    ring
  have hsm (f : S m) (g : S n) (a : Fin (m + n) → ℤ) (b : PUnit.{1}) :
      ContDiff ℝ ∞ (fun x ↦ f (pr (elementaryCover x a b)).1 * g (pr (elementaryCover x a b)).2) := by
    change ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0) ↦
      f (pr (0, 0, a, b)).1 * g (pr (0, 0, a, b)).2)
    exact contDiff_const
  obtain ⟨φ, he, hp⟩ := elementary_product_tensor pr π idx hπ hi hsm hj hc
  exact ⟨φ, he, hp⟩

/-- The product of lattice point masses is the point mass of the concatenated coordinates. -/
private theorem elementaryLattice_append_dense (m n : ℕ)
    (φ : ProjectiveTensor (ElementarySchwartz 0 0 m PUnit.{1}) (ElementarySchwartz 0 0 n PUnit.{1})
      →ₗ[ℂ] ElementarySchwartz 0 0 (m + n) PUnit.{1})
    (hp : ∀ (f : ElementarySchwartz 0 0 m PUnit.{1}) (g : ElementarySchwartz 0 0 n PUnit.{1})
        (x : ElementaryLieGroup 0 0 (m + n) PUnit.{1}), φ (f ⊗ₜ[ℂ] g) x =
      f (0, 0, ((Fin.appendEquiv m n).symm x.2.2.1).1, PUnit.unit) *
        g (0, 0, ((Fin.appendEquiv m n).symm x.2.2.1).2, PUnit.unit)) : DenseRange φ := by
  refine elementaryLattice_dense_of_pointMass (m + n) φ fun a ↦ ?_
  let ab := (Fin.appendEquiv m n).symm a
  obtain ⟨f, hf⟩ := elementaryLattice_pointMass m ab.1
  obtain ⟨g, hg⟩ := elementaryLattice_pointMass n ab.2
  refine ⟨f ⊗ₜ[ℂ] g, fun x ↦ ?_⟩
  rw [hp, hf, hg]
  have ha : ((Fin.appendEquiv m n).symm x.2.2.1).1 = ab.1 ∧
      ((Fin.appendEquiv m n).symm x.2.2.1).2 = ab.2 ↔ x.2.2.1 = a := by
    rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
  simp only [← ha]
  by_cases h₁ : ((Fin.appendEquiv m n).symm x.2.2.1).1 = ab.1 <;>
    by_cases h₂ : ((Fin.appendEquiv m n).symm x.2.2.1).2 = ab.2 <;>
    simp only [h₁, h₂, true_and, false_and, ite_true, ite_false, one_mul, zero_mul, mul_zero]

/-- The completed kernel for the product of two discrete lattices. -/
private theorem elementaryLattice_append_kernel (m n : ℕ) :
    let S (r : ℕ) := ElementarySchwartz 0 0 r PUnit.{1}
    ∃ K : Completion (ProjectiveTensor (S m) (S n)) ≃L[ℂ] S (m + n),
      ∀ f g (a : Fin m → ℤ) (b : Fin n → ℤ),
        K (Completion.coe' (α := ProjectiveTensor (S m) (S n)) (f ⊗ₜ[ℂ] g))
          (0, 0, Fin.append a b, PUnit.unit) =
          f (0, 0, a, PUnit.unit) * g (0, 0, b, PUnit.unit) := by
  intro S
  obtain ⟨φ, he, hp⟩ := elementaryLattice_append_embedding m n
  have hd := elementaryLattice_append_dense m n φ hp
  let : T2Space (S (m + n)) := elementarySchwartz_t2
  let : CompleteSpace (S (m + n)) := elementarySchwartz_complete
  obtain ⟨K, hK⟩ := schwartzKernel_of_embedding φ he hd
  refine ⟨K, fun f g a b ↦ ?_⟩
  let x : ElementaryLieGroup 0 0 (m + n) PUnit.{1} := (0, 0, Fin.append a b, PUnit.unit)
  refine (congrArg (fun p : S (m + n) ↦ p x) (hK _)).trans ((hp f g x).trans ?_)
  simp only [x, show Fin.append a b = Fin.appendEquiv m n (a, b) from rfl, Equiv.symm_apply_apply]


/-- The lattice kernel theorem in the weighted absolute-sum models. -/
private theorem rapidDecaySequence_append_kernel (m n : ℕ) :
    ∃ K : Completion (ProjectiveTensor (RapidDecaySequence m) (RapidDecaySequence n))
      ≃L[ℂ] RapidDecaySequence (m + n),
      ∀ f g a b, K (Completion.coe' (α := ProjectiveTensor (RapidDecaySequence m)
        (RapidDecaySequence n)) (f ⊗ₜ[ℂ] g)) (Fin.append a b) = f a * g b := by
  let (r : ℕ) : PolynormableSpace ℂ (RapidDecaySequence r) :=
    rapidDecaySequence_withSeminorms.toPolynormableSpace
  let (r : ℕ) : PolynormableSpace ℂ (ElementarySchwartz 0 0 r PUnit.{1}) :=
    elementarySchwartz_withSeminorms.toPolynormableSpace
  let (r : ℕ) : T2Space (ElementarySchwartz 0 0 r PUnit.{1}) := elementarySchwartz_t2
  choose e he using fun r ↦ rapidDecaySequence_equiv_elementarySchwartz.{0} (r := r)
  let (r : ℕ) : T2Space (RapidDecaySequence r) := (e r).symm.toHomeomorph.t2Space
  obtain ⟨B, hB⟩ := schwartzKernel_transport (e m) (e n)
  obtain ⟨C, hC⟩ := elementaryLattice_append_kernel m n
  refine ⟨B.trans (C.trans (e (m + n)).symm), fun f g a b ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply, hB]
  rw [← he (m + n) _ (0, 0, Fin.append a b, PUnit.unit), ContinuousLinearEquiv.apply_symm_apply,
    hC, he, he]

end

/-- Paper: Lemma D.1.3.7(2), p. 992. Multiplication on separate lattice coordinates
identifies the r-fold completed projective power of s₁ with sᵣ. -/
theorem rapidDecaySequence_tensorPower (r : ℕ) :
    IsSchwartzTensorPower r (RapidDecaySequence 1) (RapidDecaySequence r)
      (fun f a ↦ f a) (fun u a ↦ ∏ i, u i (fun _ ↦ a i)) := by
  let S := RapidDecaySequence
  let E := S 1
  let : ∀ (d : ℕ), PolynormableSpace ℂ (S d) :=
    fun _ ↦ rapidDecaySequence_withSeminorms.toPolynormableSpace
  let : ∀ (d : ℕ), T2Space (S d) := fun d ↦ (rapidDecaySequence_nuclear.{0} d).1
  have hcomp (d : ℕ) : CompleteSpace (S d) := by
    have h := (rapidDecaySequence_isFrechet (r := d)).2.2.2
    rwa [IsUniformAddGroup.rightUniformSpace_eq] at h
  let : CompleteSpace E := hcomp 1
  let : CompleteSpace (S 0) := hcomp 0
  let : ContinuousSMul ℂ E := rapidDecaySequence_withSeminorms.continuousSMul
  let : ContinuousSMul ℂ (S 0) := rapidDecaySequence_withSeminorms.continuousSMul
  let ev (d : ℕ) (f : S d) (a : Fin d → ℤ) := f a
  let evE (f : E) (a : ℤ) := f (fun _ ↦ a)
  have hinj (d : ℕ) : Function.Injective (ev d) := fun _ _ h ↦ Subtype.ext h
  obtain ⟨e₀, h₀⟩ := elementarySchwartz_emptyEquiv.{0}
  obtain ⟨c, hc⟩ := rapidDecaySequence_equiv_elementarySchwartz.{0} (r := 0)
  refine schwartzPower_of_kernels S ev evE hinj (e₀.trans c.symm)
    (fun a ↦ ?_) (fun d ↦ ?_) r
  · change c.symm (e₀ 1) a = 1
    rw [← hc (c.symm (e₀ 1)) (0, 0, a, PUnit.unit), c.apply_symm_apply]
    exact h₀ _
  · obtain ⟨K, hK⟩ := rapidDecaySequence_append_kernel d 1
    exact ⟨K, fun f g a b ↦ hK f g a (fun _ ↦ b)⟩

end TensorPowers

/-- Paper: Lemma D.1.3.7(3), p. 992. The strong dual of the elementary Schwartz
space is complete. Completeness of the Schwartz space is part of Lemma D.1.3.5(2). -/
theorem elementarySchwartz_strongDual_complete :
    CompleteSpace (StrongDual ℂ (ElementarySchwartz m n r F)) := by
  let : FirstCountableTopology (ElementarySchwartz m n r F) :=
    (withGeneratingSeminorms_spec _ _).firstCountableTopology
  infer_instance

/-- Paper: Lemma D.1.3.7(3), p. 992. Evaluation gives a linear topological
isomorphism from the elementary Schwartz space to its strong double dual. -/
theorem elementarySchwartz_reflexive :
    ∃ e : ElementarySchwartz m n r F ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (ElementarySchwartz m n r F)),
      ∀ f L, e f L = L f := by
  let E := ElementarySchwartz m n r F
  obtain ⟨hFrec, hMontel⟩ := elementarySchwartz_frechet_montel (m := m) (n := n) (r := r) (F := F)
  have : BarrelledSpace ℂ E := isFrechetTVS_barrelled hFrec
  obtain ⟨_, hpoly, hmet, _⟩ := hFrec
  let j := ContinuousLinearMap.applyₗ (E := E) ℂ (RingHom.id ℂ)
  have hj : IsHomeomorph j := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨isEmbedding_strongBidual_eval, surjective_strongBidual_eval⟩
  exact ⟨.ofIsHomeomorph (.ofBijective j hj.bijective) hj, fun _ _ ↦ rfl⟩

/-- Paper: Lemma D.1.3.7(3), p. 992. Evaluation gives a linear topological
isomorphism from the strong dual to its own strong double dual. -/
theorem elementarySchwartz_strongDual_reflexive :
    let D := StrongDual ℂ (ElementarySchwartz m n r F)
    ∃ e : D ≃L[ℂ] StrongDual ℂ (StrongDual ℂ D), ∀ L M, e L M = M L := by
  obtain ⟨e, he⟩ := elementarySchwartz_reflexive (m := m) (n := n) (r := r) (F := F)
  refine ⟨e.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ), fun L M ↦ ?_⟩
  change L (e.symm M) = M L
  rw [← he, e.apply_symm_apply]

/-- Paper: Lemma D.1.3.7(3), p. 992. Closed bounded subsets of the elementary
Schwartz space are compact. -/
theorem elementarySchwartz_isCompact_of_isClosed_isVonNBounded
    {A : Set (ElementarySchwartz m n r F)} (hA : IsClosed A) (hb : IsVonNBounded ℂ A) :
    IsCompact A := by
  have := (elementarySchwartz_frechet_montel (m := m) (n := n) (r := r) (F := F)).2
  exact MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ hA hb

/-- Paper: Lemma D.1.3.7(3), p. 992. Closed bounded subsets of the strong dual
of the elementary Schwartz space are compact. -/
theorem elementarySchwartz_strongDual_isCompact_of_isClosed_isVonNBounded
    {A : Set (StrongDual ℂ (ElementarySchwartz m n r F))}
    (hA : IsClosed A) (hb : IsVonNBounded ℂ A) :
    IsCompact A := by
  let E := ElementarySchwartz m n r F
  obtain ⟨hFrec, hMontel⟩ := elementarySchwartz_frechet_montel (m := m) (n := n) (r := r) (F := F)
  have : BarrelledSpace ℂ E := isFrechetTVS_barrelled hFrec
  obtain ⟨_, _, hmet, _⟩ := hFrec
  have : MontelSpace ℂ (StrongDual ℂ E) := montelSpace_strongDual
  exact MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ hA hb

/-- Paper: Lemma D.1.3.7(3), p. 992. The elementary Schwartz space is barrelled. -/
theorem elementarySchwartz_barrelled : BarrelledSpace ℂ (ElementarySchwartz m n r F) :=
  isFrechetTVS_barrelled (elementarySchwartz_frechet_montel (m := m) (n := n) (r := r) (F := F)).1

open scoped ComplexOrder in
/-- Paper: Lemma D.1.3.7(3), p. 992. The strong dual of the elementary Schwartz
space is barrelled. -/
theorem elementarySchwartz_strongDual_barrelled :
    BarrelledSpace ℂ (StrongDual ℂ (ElementarySchwartz m n r F)) := by
  let E := ElementarySchwartz m n r F
  let D := StrongDual ℂ E
  obtain ⟨⟨_, hpoly, hmet, _⟩, hMontel⟩ :=
    elementarySchwartz_frechet_montel (m := m) (n := n) (r := r) (F := F)
  let tests := {B : Set E | IsVonNBounded ℂ B}
  have : PolynormableSpace ℂ D := uniformConvergenceCLM_polynormable (F := ℂ) tests (fun _ h ↦ h)
    (by rw [show ⋃₀ tests = univ from sUnion_isVonNBounded_eq_univ, Submodule.span_univ]; simp)
  refine ⟨fun p hp ↦ Seminorm.continuous' (r := 1) ?_⟩
  let U := p.closedBall 0 1
  let A := (topDualPairing ℂ E).polar U
  -- The absorbing ball has a pointwise bounded polar.
  have hA : IsVonNBounded ℂ A := by
    apply (isVonNBounded_iff_dual_image A).mpr
    intro L
    obtain ⟨c, hc⟩ := (p.absorbent_closedBall_zero one_pos L).exists
    refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ψ, hψ, rfl⟩ := hc (mem_singleton L)
    change ‖c • ψ x‖ ≤ ‖c‖
    exact (norm_smul c (ψ x)).le.trans (mul_le_of_le_one_right (norm_nonneg _) (hx ψ hψ))
  have hU : IsClosed U := by
    rw [show U = {L | p L ≤ 1} from p.closedBall_zero_eq]
    exact hp.isClosed_preimage 1
  let : Module ℝ D := Module.restrictScalars ℝ ℂ D
  let : IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D
  have hconv : AbsConvex ℂ U := ⟨p.balanced_closedBall_zero 1,
    convex_RCLike_iff_convex_real.mpr (p.convex_closedBall 0 1)⟩
  -- Separation and bidual surjectivity put the strong neighborhood defined by A inside U.
  filter_upwards [ContinuousLinearMap.eventually_nhds_zero_mapsTo (σ := RingHom.id ℂ) hA
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with L hL
  by_contra hn
  obtain ⟨l, hl, hlt⟩ := exists_dual_norm_le_one_lt_of_notMem hU hconv
    (p.mem_closedBall_zero.mpr (by simp)) hn
  obtain ⟨x, rfl⟩ := surjective_strongBidual_eval (E := E) l
  have hx : x ∈ A := fun ψ hψ ↦ hl ψ hψ
  exact (not_lt_of_ge (mem_ball_zero_iff.mp (hL hx)).le) hlt

/-- Paper: Lemma D.1.3.7(3), p. 992. The strong dual of the elementary Schwartz
space is nuclear. -/
theorem elementarySchwartz_strongDual_nuclear [AddCommGroup F] :
    IsNuclearTVS (StrongDual ℂ (ElementarySchwartz m n r F)) := by
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := discreteTopology_bot F
  exact (isNuclearTVS_strongDual_iff elementarySchwartz_isFrechet).mpr
    elementarySchwartz_nuclear_of_finite

section DistributionTensors

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

-- TODO(later): The vector-valued Schwartz space in (D.1.3.21) needs the section
-- isomorphisms of Theorem C.5.1.30(4). The scalar contractions below use their
-- pointwise characterizations.

/-- Paper: Remark D.1.3.8, p. 993. A continuous linear map on the completed projective
product of two strong duals gives the distribution tensor if, on pure tensors, it acts
by either order of contraction of the test function. Products of equicontinuous
families are equicontinuous on the product test space. -/
def IsDistributionTensorMap {E F P X Y : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    (evE : E → X → ℂ) (evF : F → Y → ℂ) (evP : P → X → Y → ℂ)
    (L : UniformSpace.Completion (ProjectiveTensor (StrongDual ℂ E) (StrongDual ℂ F)) →L[ℂ]
      StrongDual ℂ P) : Prop :=
  let tensor (T : StrongDual ℂ E) (S : StrongDual ℂ F) := L (UniformSpace.Completion.coe'
    (α := ProjectiveTensor (StrongDual ℂ E) (StrongDual ℂ F)) (T ⊗ₜ[ℂ] S))
  (∀ S : StrongDual ℂ F, ∃ row : P →L[ℂ] E, ∀ p : P,
    (∀ x, ∃ v : F, (∀ y, evF v y = evP p x y) ∧ evE (row p) x = S v) ∧
    ∀ T : StrongDual ℂ E, tensor T S p = T (row p)) ∧
  (∀ T : StrongDual ℂ E, ∃ col : P →L[ℂ] F, ∀ p : P,
    (∀ y, ∃ u : E, (∀ x, evE u x = evP p x y) ∧ evF (col p) y = T u) ∧
    ∀ S : StrongDual ℂ F, tensor T S p = S (col p)) ∧
  ∀ (A : Set (StrongDual ℂ E)) (B : Set (StrongDual ℂ F)),
    EquicontinuousAt (fun t : A ↦ (t.val : E → ℂ)) 0 →
    EquicontinuousAt (fun s : B ↦ (s.val : F → ℂ)) 0 →
    EquicontinuousAt (fun ts : A × B ↦ (tensor ts.1.val ts.2.val : P → ℂ)) 0

/-- Paper: Remark D.1.3.8, p. 993. The tensor of point evaluations at x and y
evaluates a product-space test function at (x,y). -/
theorem IsDistributionTensorMap.pointEvaluations {E F P X Y : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    {evE : E → X → ℂ} {evF : F → Y → ℂ} {evP : P → X → Y → ℂ}
    {L} (hL : IsDistributionTensorMap evE evF evP L) {x : X} {y : Y}
    (T : StrongDual ℂ E) (hx : ∀ u, T u = evE u x)
    (S : StrongDual ℂ F) (hy : ∀ v, S v = evF v y) (p : P) :
    L (UniformSpace.Completion.coe' (α := ProjectiveTensor (StrongDual ℂ E) (StrongDual ℂ F))
      (T ⊗ₜ[ℂ] S)) p = evP p x y := by
  obtain ⟨row, hrow⟩ := hL.1 S
  obtain ⟨v, hv, hr⟩ := (hrow p).1 x
  calc
    _ = T (row p) := (hrow p).2 T
    _ = evE (row p) x := hx _
    _ = S v := hr
    _ = evF v y := hy v
    _ = evP p x y := hv y

section

open UniformSpace

/-- A continuous linear functional on a completed projective tensor is determined
by its values on the elementary tensors. -/
private theorem schwartzKernel_dual_ext {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    {L M : StrongDual ℂ (Completion (ProjectiveTensor E F))}
    (h : ∀ x y, L (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y)) =
      M (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y))) : L = M := by
  let Q := ProjectiveTensor E F
  let j : Q →L[ℂ] Completion Q := Completion.toComplL
  have he : (L.comp j).toLinearMap = (M.comp j).toLinearMap := TensorProduct.ext' h
  exact DFunLike.ext _ _ (Completion.ext' L.continuous M.continuous
    fun z : Q ↦ DFunLike.congr_fun he z)

/-- Contracting one of the two test-space factors is continuous on the completed tensor. -/
private theorem schwartzKernel_right_contract {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F] [T2Space F]
    (S : StrongDual ℂ F) :
    ∃ R : Completion (ProjectiveTensor E F) →L[ℂ] E,
      ∀ x y, R (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y)) = S y • x := by
  let b : E →ₗ[ℂ] F →ₗ[ℂ] E :=
    LinearMap.mk₂ ℂ (fun x y ↦ S y • x)
      (fun _ _ _ ↦ smul_add ..) (fun _ _ _ ↦ smul_comm ..)
      (fun _ _ _ ↦ by rw [map_add, add_smul])
      (fun c x y ↦ by simp only [map_smul, smul_eq_mul, mul_smul])
  let T : ProjectiveTensor E F →ₗ[ℂ] E := TensorProduct.lift b
  have ht (x : E) (y : F) : T (x ⊗ₜ[ℂ] y) = S y • x := TensorProduct.lift.tmul (f' := b) x y
  let L : ProjectiveTensor E F →L[ℂ] E := ⟨T, (continuous_projectiveTensor_iff T).mpr (by
    simp only [ht]
    exact (S.continuous.comp continuous_snd).smul continuous_fst)⟩
  exact ⟨L.fromCompletion, fun x y ↦ (L.fromCompletion_apply_coe _).trans (ht x y)⟩

/-- The two uncurried contractions agree because both give the same product
of scalar evaluations on pure tensors. -/
private theorem schwartzKernel_left_contract {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E] [T2Space E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℂ F] [PolynormableSpace ℂ F] [T2Space F] [CompleteSpace F]
    (T : StrongDual ℂ E) :
    ∃ R : Completion (ProjectiveTensor E F) →L[ℂ] F,
      ∀ x y, R (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y)) = T x • y := by
  let b : E →ₗ[ℂ] F →ₗ[ℂ] F :=
    LinearMap.mk₂ ℂ (fun x y ↦ T x • y)
      (fun _ _ _ ↦ by rw [map_add, add_smul])
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_smul])
      (fun _ _ _ ↦ smul_add ..) (fun _ _ _ ↦ smul_comm ..)
  let A : ProjectiveTensor E F →ₗ[ℂ] F := TensorProduct.lift b
  have ha (x : E) (y : F) : A (x ⊗ₜ[ℂ] y) = T x • y := TensorProduct.lift.tmul (f' := b) x y
  let L : ProjectiveTensor E F →L[ℂ] F := ⟨A, (continuous_projectiveTensor_iff A).mpr (by
    simp only [ha]
    exact (T.continuous.comp continuous_fst).smul continuous_snd)⟩
  exact ⟨L.fromCompletion, fun x y ↦ (L.fromCompletion_apply_coe _).trans (ha x y)⟩

end

section

open UniformSpace
open scoped ComplexOrder

/-- A bilinear family of functionals with the pure-tensor evaluation rule is
jointly continuous for the strong topologies when bounded sets admit rectangles. -/
private theorem schwartzKernel_strong_continuous {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [T2Space E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [PolynormableSpace ℂ F] [T2Space F]
    (hE : IsFrechetTVS E) (hF : IsFrechetTVS F)
    (b : StrongDual ℂ E →ₗ[ℂ] StrongDual ℂ F →ₗ[ℂ]
      StrongDual ℂ (Completion (ProjectiveTensor E F)))
    (hb : ∀ T S x y, b T S (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y)) =
      T x * S y)
    (hsep₁ : ∀ S, Continuous (fun T ↦ b T S))
    (hsep₂ : ∀ T, Continuous (fun S ↦ b T S))
    (hrect : ∀ B : Set (Completion (ProjectiveTensor E F)), IsVonNBounded ℂ B →
      IsRelativelyCompact B) :
    Continuous (fun p : StrongDual ℂ E × StrongDual ℂ F ↦ b p.1 p.2) := by
  let P := Completion (ProjectiveTensor E F)
  let f (p : StrongDual ℂ E × StrongDual ℂ F) := b p.1 p.2
  have h0 : ContinuousAt f 0 := by
    rw [ContinuousAt, show f 0 = 0 by simp [f], ContinuousLinearMap.nhds_zero_eq_of_basis
      (E := P) (σ := RingHom.id ℂ) Metric.nhds_basis_closedBall]
    simp only [tendsto_iInf, tendsto_principal]
    intro B hB ε hε
    obtain ⟨U, V, hU, hV, hsub⟩ := completedProjectiveTensor_bounded_rectangle hE hF (hrect B hB)
    have hsmall₁ := ContinuousLinearMap.eventually_nhds_zero_mapsTo (σ := RingHom.id ℂ) hU
      (Metric.closedBall_mem_nhds (0 : ℂ) hε)
    have hsmall₂ := ContinuousLinearMap.eventually_nhds_zero_mapsTo (σ := RingHom.id ℂ) hV
      (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)
    let W := StrongDual ℂ E × StrongDual ℂ F
    have hn₁ := (continuous_fst.continuousAt (x := (0 : W))).preimage_mem_nhds hsmall₁
    have hn₂ := (continuous_snd.continuousAt (x := (0 : W))).preimage_mem_nhds hsmall₂
    filter_upwards [hn₁, hn₂] with p hp₁ hp₂
    let K := Metric.closedBall (0 : ℂ) ε
    have hK : AbsConvex ℂ K :=
      ⟨balanced_closedBall_zero,
        (convex_RCLike_iff_convex_real (K := ℂ)).mpr (convex_closedBall _ _)⟩
    have hpre : AbsConvex ℂ (f p ⁻¹' K) :=
      ⟨hK.1.mulActionHom_preimage (f p).toLinearMap.toDistribMulActionHom.toMulActionHom,
        hK.2.linear_preimage (f p).toLinearMap⟩
    refine hsub.trans (closedAbsConvexHull_min ?_ hpre
      (Metric.isClosed_closedBall.preimage (f p).continuous))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change f p _ ∈ K
    have hx' : ‖p.1 x‖ ≤ ε := mem_closedBall_zero_iff.mp (hp₁ hx)
    have hy' : ‖p.2 y‖ ≤ 1 := mem_closedBall_zero_iff.mp (hp₂ hy)
    rw [mem_closedBall_zero_iff, show f p _ = p.1 x * p.2 y from hb _ _ _ _, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy').trans hx'
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  let shift : StrongDual ℂ E × StrongDual ℂ F → StrongDual ℂ E × StrongDual ℂ F := fun p ↦ p - a
  have hs : ContinuousAt shift a := (continuous_id.sub continuous_const).continuousAt
  have ha : shift a = 0 := sub_self a
  have h₁ := (hsep₁ a.2).continuousAt.comp (continuous_fst.continuousAt.comp hs)
  have h₂ := (hsep₂ a.1).continuousAt.comp (continuous_snd.continuousAt (x := a))
  refine (((h0.comp_of_eq hs ha).add h₁).add h₂).congr (Eventually.of_forall fun p ↦ ?_)
  change b (p.1 - a.1) (p.2 - a.2) + b (p.1 - a.1) a.2 + b a.1 p.2 = b p.1 p.2
  rw [← map_add, sub_add_cancel, ← LinearMap.add_apply, ← map_add, sub_add_cancel]

/-- Equicontinuous families give tensor functionals bounded by a single
projective seminorm, which extends to the completion. -/
private theorem schwartzKernel_equicontinuous {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℂ F] [PolynormableSpace ℂ F] [T2Space F]
    {I J : Type*} (T : I → StrongDual ℂ E) (S : J → StrongDual ℂ F)
    (hT : EquicontinuousAt (fun i ↦ (T i : E → ℂ)) 0)
    (hS : EquicontinuousAt (fun j ↦ (S j : F → ℂ)) 0)
    (D : I × J → StrongDual ℂ (Completion (ProjectiveTensor E F)))
    (hD : ∀ i j x y, D (i, j)
      (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y)) = T i x * S j y) :
    EquicontinuousAt (fun ij ↦ (D ij : Completion (ProjectiveTensor E F) → ℂ)) 0 := by
  let U := ProjectiveTensor E F
  obtain ⟨p, hp, hTp⟩ := (((norm_withSeminorms ℂ ℂ).equicontinuous_tfae
    (fun i ↦ (T i).toLinearMap)).out 1 4 (h₁ := rfl) (h₂ := rfl)).mp hT ()
  obtain ⟨q, hq, hSq⟩ := (((norm_withSeminorms ℂ ℂ).equicontinuous_tfae
    (fun j ↦ (S j).toLinearMap)).out 1 4 (h₁ := rfl) (h₂ := rfl)).mp hS ()
  obtain ⟨P, hP, htop⟩ := projectiveTensor_has_factorSeminorms (E := E) (F := F)
  let r : Seminorm ℂ U := P (⟨p, hp⟩, ⟨q, hq⟩)
  have hr : Continuous r := htop.continuous_seminorm _
  have hbound (ij : I × J) (z : U) : ‖D ij (Completion.coe' z)‖ ≤ r z := by
    let j : U →L[ℂ] Completion U := Completion.toComplL
    let s := (normSeminorm ℂ ℂ).comp ((D ij).comp j).toLinearMap
    change s z ≤ r z
    have hpure (x : E) (y : F) : s (x ⊗ₜ[ℂ] y) ≤ p x * q y := by
      change ‖D ij (Completion.coe' (α := U) (x ⊗ₜ[ℂ] y))‖ ≤ _
      rw [show ij = (ij.1, ij.2) from rfl, hD, norm_mul]
      exact mul_le_mul (hTp ij.1 x) (hSq ij.2 y) (norm_nonneg _) (apply_nonneg _ _)
    rw [show r z = _ from hP _ _]
    refine le_csInf ?_ ?_
    · have hz : ∃ l : List (E × F), (l.map (fun xy ↦ xy.1 ⊗ₜ[ℂ] xy.2)).sum = z := by
        change E ⊗[ℂ] F at z
        induction z using TensorProduct.inductionOn with
        | tmul x y => exact ⟨[(x, y)], by simp⟩
        | add x y hx hy =>
          obtain ⟨l, rfl⟩ := hx
          obtain ⟨k, rfl⟩ := hy
          exact ⟨l ++ k, by simp⟩
      obtain ⟨l, hl⟩ := hz
      exact ⟨_, l, hl, rfl⟩
    · rintro _ ⟨l, rfl, rfl⟩
      induction l with
      | nil => exact le_of_eq (map_zero s)
      | cons xy l ih =>
        exact (map_add_le_add s _ _).trans (add_le_add (hpure xy.1 xy.2) ih)
  have hur := Seminorm.uniformContinuous_of_continuousAt_zero hr.continuousAt
  let R := Completion.extension (⇑r)
  have hR : Continuous R := Completion.continuous_extension
  have hval (z : U) : R (Completion.coe' z) = r z := Completion.extension_coe hur z
  have hnorm (ij : I × J) (z : Completion U) : ‖D ij z‖ ≤ R z :=
    Completion.induction_on z (isClosed_le (D ij).continuous.norm hR)
      fun x ↦ (hbound ij x).trans_eq (hval x).symm
  have hzero : R 0 = 0 := (hval 0).trans (map_zero r)
  apply Metric.equicontinuousAt_of_continuity_modulus R (hzero ▸ hR.tendsto 0)
  exact Eventually.of_forall fun z ij ↦ by simpa only [map_zero, dist_zero_left] using hnorm ij z

/-- The binary kernel identifies restrictions to rows and columns with contraction
against scalar evaluations, and supplies a completed tensor map on the strong duals. -/
private theorem distributionTensor_of_kernel {E F P X Y : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℂ F] [PolynormableSpace ℂ F] [T2Space F] [CompleteSpace F]
    [AddCommGroup P] [Module ℂ P] [UniformSpace P] [IsUniformAddGroup P] [ContinuousSMul ℂ P]
    [T2Space P] [CompleteSpace (StrongDual ℂ P)]
    [PolynormableSpace ℂ (StrongDual ℂ P)] [PolynormableSpace ℂ (StrongDual ℂ E)]
    [PolynormableSpace ℂ (StrongDual ℂ F)]
    (hE : IsFrechetTVS E) (hF : IsFrechetTVS F) (hP : MontelSpace ℂ P)
    (δE : X → StrongDual ℂ E) (δF : Y → StrongDual ℂ F) (δP : X → Y → StrongDual ℂ P)
    (e : Completion (ProjectiveTensor E F) ≃L[ℂ] P)
    (he : ∀ a b x y, δP x y (e (Completion.coe' (α := ProjectiveTensor E F) (a ⊗ₜ[ℂ] b))) =
      δE x a * δF y b) :
    ∃ L, IsDistributionTensorMap (fun a x ↦ δE x a) (fun b y ↦ δF y b)
      (fun p x y ↦ δP x y p) L := by
  let Q := Completion (ProjectiveTensor E F)
  choose row hrow using fun S : StrongDual ℂ F ↦ schwartzKernel_right_contract (E := E) S
  choose col hcol using fun T : StrongDual ℂ E ↦ schwartzKernel_left_contract (F := F) T
  have hcomm (T : StrongDual ℂ E) (S : StrongDual ℂ F) :
      T.comp (row S) = S.comp (col T) := by
    apply schwartzKernel_dual_ext
    intro a b
    simp only [ContinuousLinearMap.comp_apply, hrow, hcol, map_smul, smul_eq_mul, mul_comm]
  let b : StrongDual ℂ E →ₗ[ℂ] StrongDual ℂ F →ₗ[ℂ] StrongDual ℂ Q :=
    LinearMap.mk₂ ℂ (fun T S ↦ T.comp (row S))
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun T S S' ↦ by simp_rw [hcomm]; rfl)
      (fun c T S ↦ by simp_rw [hcomm]; rfl)
  have hb (T : StrongDual ℂ E) (S : StrongDual ℂ F) (x : E) (y : F) :
      b T S (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y)) = T x * S y := by
    change T (row S (Completion.coe' (α := ProjectiveTensor E F) (x ⊗ₜ[ℂ] y))) = _
    rw [hrow, map_smul, smul_eq_mul, mul_comm]
  have hrect (B : Set Q) (hB : IsVonNBounded ℂ B) : IsRelativelyCompact B := by
    have hK := hP.heine_borel (closure (e '' B)) isClosed_closure
      (hB.image e.toContinuousLinearMap).closure
    have hsub : B ⊆ e.symm '' closure (e '' B) :=
      fun z hz ↦ ⟨e z, subset_closure (mem_image_of_mem e hz), e.symm_apply_apply z⟩
    exact ((hK.image e.symm.continuous).closure_of_subset hsub)
  have hbc := schwartzKernel_strong_continuous hE hF b hb
    (fun S ↦ (ContinuousLinearMap.precomp ℂ (row S)).continuous)
    (fun T ↦ (ContinuousLinearMap.precomp ℂ (col T)).continuous.congr fun S ↦ (hcomm T S).symm)
    hrect
  let post : StrongDual ℂ Q →L[ℂ] StrongDual ℂ P := ContinuousLinearMap.precomp ℂ e.symm.toContinuousLinearMap
  let A : ProjectiveTensor (StrongDual ℂ E) (StrongDual ℂ F) →ₗ[ℂ] StrongDual ℂ P :=
    post.toLinearMap.comp (TensorProduct.lift b)
  have hA (T : StrongDual ℂ E) (S : StrongDual ℂ F) : A (T ⊗ₜ[ℂ] S) = post (b T S) :=
    congrArg post (TensorProduct.lift.tmul (f' := b) T S)
  let L₀ : ProjectiveTensor (StrongDual ℂ E) (StrongDual ℂ F) →L[ℂ] StrongDual ℂ P :=
    ⟨A, (continuous_projectiveTensor_iff A).mpr (by
      simp only [hA]
      exact post.continuous.comp hbc)⟩
  let L := L₀.fromCompletion
  have hL (T : StrongDual ℂ E) (S : StrongDual ℂ F) :
      L (Completion.coe' (α := ProjectiveTensor (StrongDual ℂ E) (StrongDual ℂ F))
        (T ⊗ₜ[ℂ] S)) = post (b T S) := (L₀.fromCompletion_apply_coe _).trans
      (hA T S)
  have hval (x : X) (y : Y) : b (δE x) (δF y) = (δP x y).comp e.toContinuousLinearMap := by
    apply schwartzKernel_dual_ext
    intro a b
    exact (hb _ _ _ _).trans (he a b x y).symm
  refine ⟨L, ?_, ?_, ?_⟩
  · intro S
    refine ⟨(row S).comp e.symm.toContinuousLinearMap, fun p ↦ ⟨fun x ↦ ?_, fun T ↦ ?_⟩⟩
    · refine ⟨col (δE x) (e.symm p), fun y ↦ ?_, ?_⟩
      · have h := DFunLike.congr_fun (hcomm (δE x) (δF y)).symm (e.symm p)
        change δF y (col (δE x) (e.symm p)) = δP x y p
        rw [show δF y (col (δE x) (e.symm p)) = b (δE x) (δF y) (e.symm p) from h,
          hval]
        exact congrArg (δP x y) (e.apply_symm_apply p)
      · exact DFunLike.congr_fun (hcomm (δE x) S) _
    · exact DFunLike.congr_fun (hL T S) p
  · intro T
    refine ⟨(col T).comp e.symm.toContinuousLinearMap, fun p ↦ ⟨fun y ↦ ?_, fun S ↦ ?_⟩⟩
    · refine ⟨row (δF y) (e.symm p), fun x ↦ ?_, ?_⟩
      · change b (δE x) (δF y) (e.symm p) = _
        rw [hval]
        exact congrArg (δP x y) (e.apply_symm_apply p)
      · exact DFunLike.congr_fun (hcomm T (δF y)).symm _
    · exact (DFunLike.congr_fun (hL T S) p).trans (DFunLike.congr_fun (hcomm T S) _)
  · intro U V hU hV
    have heq := schwartzKernel_equicontinuous (fun t : U ↦ t.val) (fun s : V ↦ s.val)
      hU hV (fun ij : U × V ↦ b ij.1.val ij.2.val) (fun _ _ ↦ hb _ _)
    intro W hW
    have h := (e.symm.continuous.tendsto' 0 0 (map_zero _)).eventually (heq W hW)
    filter_upwards [h] with p hp ij
    let t : ProjectiveTensor (StrongDual ℂ E) (StrongDual ℂ F) := ij.1.val ⊗ₜ[ℂ] ij.2.val
    change (L (Completion.coe' t) 0, L (Completion.coe' t) p) ∈ W
    have ht : L (Completion.coe' t) = post (b ij.1.val ij.2.val) := hL _ _
    rw [ht, map_zero]
    change (0, b ij.1.val ij.2.val (e.symm p)) ∈ W
    simpa only [map_zero] using hp ij

end

section

open UniformSpace

/-- For nuclear Fréchet test spaces the dual topologies, completeness, and
compactness of closures of bounded test sets provide the kernel hypotheses. -/
private theorem distributionTensor_of_nuclear_kernel {E F P X Y : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [AddCommGroup P] [Module ℂ P] [UniformSpace P] [IsUniformAddGroup P]
    (hE : IsFrechetTVS E ∧ IsNuclearTVS.{0} E)
    (hF : IsFrechetTVS F ∧ IsNuclearTVS.{0} F)
    (hP : IsFrechetTVS P ∧ IsNuclearTVS.{0} P)
    (evE : E → X → ℂ) (evF : F → Y → ℂ) (evP : P → X → Y → ℂ)
    (hδE : ∀ x, ∃ δ : StrongDual ℂ E, ∀ f, δ f = evE f x)
    (hδF : ∀ y, ∃ δ : StrongDual ℂ F, ∀ f, δ f = evF f y)
    (hδP : ∀ x y, ∃ δ : StrongDual ℂ P, ∀ f, δ f = evP f x y)
    (kernel : ∃ e : Completion (ProjectiveTensor E F) ≃L[ℂ] P,
      ∀ a b x y, evP (e (Completion.coe' (α := ProjectiveTensor E F) (a ⊗ₜ[ℂ] b))) x y =
        evE a x * evF b y) :
    ∃ L, IsDistributionTensorMap evE evF evP L := by
  obtain ⟨hE, nE⟩ := hE
  obtain ⟨hF, nF⟩ := hF
  obtain ⟨hP, nP⟩ := hP
  obtain ⟨e, he⟩ := kernel
  let : T2Space E := nE.1
  let : T2Space F := nF.1
  let : T2Space P := nP.1
  let : PolynormableSpace ℂ E := nE.2.1
  let : PolynormableSpace ℂ F := nF.2.1
  let : PolynormableSpace ℂ P := nP.2.1
  let : ContinuousSMul ℂ E := PolynormableSpace.continuousSMul ℂ E
  let : ContinuousSMul ℂ F := PolynormableSpace.continuousSMul ℂ F
  let : ContinuousSMul ℂ P := PolynormableSpace.continuousSMul ℂ P
  let : PolynormableSpace ℂ (StrongDual ℂ E) := ((isNuclearTVS_strongDual_iff hE).mpr nE).2.1
  let : PolynormableSpace ℂ (StrongDual ℂ F) := ((isNuclearTVS_strongDual_iff hF).mpr nF).2.1
  let : PolynormableSpace ℂ (StrongDual ℂ P) := ((isNuclearTVS_strongDual_iff hP).mpr nP).2.1
  let : TopologicalSpace.MetrizableSpace P := hP.2.2.1
  let : CompleteSpace (StrongDual ℂ P) := inferInstance
  have hEc := hE.2.2.2
  have hFc := hF.2.2.2
  let : CompleteSpace E := by rwa [IsUniformAddGroup.rightUniformSpace_eq] at hEc
  let : CompleteSpace F := by rwa [IsUniformAddGroup.rightUniformSpace_eq] at hFc
  choose δE hδE using hδE
  choose δF hδF using hδF
  choose δP hδP using hδP
  obtain ⟨L, hL⟩ := distributionTensor_of_kernel hE hF
    (montelSpace_of_schwartz_frechet hP (isSchwartzTVS_of_isNuclearTVS nP)) δE δF δP e
    (fun a b x y ↦ by rw [hδE, hδF, hδP, he])
  exact ⟨L, by simpa only [hδE, hδF, hδP] using hL⟩

/-- Euclidean Schwartz spaces are nuclear Fréchet spaces. -/
private theorem euclideanSchwartz_frechet_nuclear_local (d : ℕ) :
    IsFrechetTVS (SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) ∧
      IsNuclearTVS.{0} (SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) := by
  let X := EuclideanSpace ℝ (Fin d)
  let S := SchwartzMap X ℂ
  let : CompleteSpace S := completeSpace_schwartzMap
  let : PolynormableSpace ℂ S := (schwartz_withSeminorms ℂ X ℂ).toPolynormableSpace
  have : (uniformity S).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero S]
    infer_instance
  obtain ⟨e, _⟩ := elementarySchwartz_tensorRealFactor_equiv d
  refine ⟨⟨inferInstance, inferInstance, UniformSpace.metrizableSpace, ?_⟩,
    nuclear_of_equiv e.symm elementarySchwartz_nuclear_of_finite⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

end

/-- Paper: Remark D.1.3.8, p. 993. Euclidean tempered distributions have a tensor
product characterized by contraction in either order, extending to the completed
projective tensor product of the strong duals. -/
theorem euclideanSchwartz_distributionTensor (m n : ℕ) :
    let V (d : ℕ) := EuclideanSpace ℝ (Fin d)
    ∃ L, IsDistributionTensorMap
      (fun (f : SchwartzMap (V m) ℂ) x ↦ f x) (fun (g : SchwartzMap (V n) ℂ) y ↦ g y)
      (fun (p : SchwartzMap (V (m + n)) ℂ) x y ↦ p (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) L := by
  intro V
  let S (d : ℕ) := SchwartzMap (V d) ℂ
  exact distributionTensor_of_nuclear_kernel (E := S m) (F := S n) (P := S (m + n))
    (euclideanSchwartz_frechet_nuclear_local m) (euclideanSchwartz_frechet_nuclear_local n)
    (euclideanSchwartz_frechet_nuclear_local (m + n))
    (fun f x ↦ f x) (fun g y ↦ g y)
    (fun p x y ↦ p (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)))
    schwartzMap_pointEval schwartzMap_pointEval
    (fun x y ↦ schwartzMap_pointEval (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)))
    (euclideanSchwartz_append_kernel m n)

/-- Paper: Remark D.1.3.8, p. 993. Tensor products of torus distributions act by
the two orders of contraction on smooth functions on the product torus. -/
theorem torusSchwartz_distributionTensor (m n : ℕ) :
    ∃ L, IsDistributionTensorMap
      (fun (f : ElementarySchwartz 0 m 0 PUnit) x ↦ f (0, x, 0, PUnit.unit))
      (fun (g : ElementarySchwartz 0 n 0 PUnit) y ↦ g (0, y, 0, PUnit.unit))
      (fun (p : ElementarySchwartz 0 (m + n) 0 PUnit) x y ↦
        p (0, Fin.append x y, 0, PUnit.unit)) L := by
  let E := ElementarySchwartz 0 m 0 PUnit
  let F := ElementarySchwartz 0 n 0 PUnit
  let P := ElementarySchwartz 0 (m + n) 0 PUnit
  exact distributionTensor_of_nuclear_kernel (E := E) (F := F) (P := P)
    ⟨elementarySchwartz_isFrechet, elementarySchwartz_nuclear_of_finite⟩
    ⟨elementarySchwartz_isFrechet, elementarySchwartz_nuclear_of_finite⟩
    ⟨elementarySchwartz_isFrechet, elementarySchwartz_nuclear_of_finite⟩
    (fun f x ↦ f (0, x, 0, PUnit.unit)) (fun g y ↦ g (0, y, 0, PUnit.unit))
    (fun p x y ↦ p (0, Fin.append x y, 0, PUnit.unit))
    (fun x ↦ elementarySchwartz_eval (0, x, 0, PUnit.unit))
    (fun y ↦ elementarySchwartz_eval (0, y, 0, PUnit.unit))
    (fun x y ↦ elementarySchwartz_eval (0, Fin.append x y, 0, PUnit.unit))
    (torusSchwartz_append_kernel m n)

section

/-- Evaluation of a rapidly decreasing sequence at a lattice point is
continuous for the weighted absolute-sum topology. -/
private theorem rapidDecaySequence_pointEval (r : ℕ) (a : Fin r → ℤ) :
    ∃ L : StrongDual ℂ (RapidDecaySequence r), ∀ f, L f = f a := by
  obtain ⟨e, he⟩ := rapidDecaySequence_equiv_elementarySchwartz.{0} (r := r)
  obtain ⟨L, hL⟩ := elementarySchwartz_eval (F := PUnit.{1}) (0, 0, a, PUnit.unit)
  exact ⟨L.comp e.toContinuousLinearMap, fun f ↦ (hL (e f)).trans (he f _)⟩

end

/-- Paper: Remark D.1.3.8, p. 993. The tensor product of two lattice distributions
acts on rapidly decreasing sequences on the product lattice. -/
theorem rapidDecaySequence_distributionTensor (m n : ℕ) :
    ∃ L, IsDistributionTensorMap
      (fun (f : RapidDecaySequence m) x ↦ f x) (fun (g : RapidDecaySequence n) y ↦ g y)
      (fun (p : RapidDecaySequence (m + n)) x y ↦ p (Fin.append x y)) L := by
  exact distributionTensor_of_nuclear_kernel
    ⟨rapidDecaySequence_isFrechet, rapidDecaySequence_nuclear m⟩
    ⟨rapidDecaySequence_isFrechet, rapidDecaySequence_nuclear n⟩
    ⟨rapidDecaySequence_isFrechet, rapidDecaySequence_nuclear (m + n)⟩
    (fun f a ↦ f a) (fun g b ↦ g b) (fun p a b ↦ p (Fin.append a b))
    (rapidDecaySequence_pointEval m) (rapidDecaySequence_pointEval n)
    (fun a b ↦ rapidDecaySequence_pointEval (m + n) (Fin.append a b))
    (rapidDecaySequence_append_kernel m n)

end DistributionTensors

end ElementaryTensor

end RiemannMasullo
