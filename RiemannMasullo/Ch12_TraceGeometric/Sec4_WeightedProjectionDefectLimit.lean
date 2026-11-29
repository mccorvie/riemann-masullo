module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalCompressedTraceSharpLimit
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualFlatFactorization
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ProjectionDefectSum
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedBandMembership
public import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.SupportProjection
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedAdjoint
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedRowBounds
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.MaskedTranslateEnergy
import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Convolution
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularWeightTransport
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.TranslationContinuity
import RiemannMasullo.Ch12_TraceGeometric.Sec4_DefectRowColumnBounds

/-!
# The weighted projection defect tends to zero along the square-root path

Lemma L12 of the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354).
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators Convolution ContDiff ENNReal FourierTransform InnerProductSpace NNReal
  NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

section General

local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)

/-- The squared norm of an element of `L²(μ)` is the integral of its squared pointwise norm. -/
private theorem sq_norm_Lp_two_eq_integral_defect {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f u))

/-- Paper: Theorem 12.4.1.1, pp. 515–519. Hilbert–Schmidt norms of the factors of the projection
defect, without continuity. If `V : E → L²(μ)` is bounded with `V f = ⟪e ·, f⟫` almost everywhere
and `∫ ‖e u‖² dμ < ∞`, then `V` is Hilbert–Schmidt and `∑ᵢ ‖V bᵢ‖² ≤ ∫ ‖e u‖² dμ` on every
Hilbert basis `b` (Bessel's inequality under the integral). Unlike
`hilbertSchmidt_analysisOperator`, `e` need not be continuous, so it may be cut off by the
indicator of a region of centres. -/
theorem hilbertSchmidt_analysisOperator_of_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (b : HilbertBasis ι ℂ E) (V : E →L[ℂ] Lp ℂ 2 μ) (e : X → E)
    (he₂ : Integrable (fun u ↦ ‖e u‖ ^ 2) μ)
    (hV : ∀ f, (V f : X → ℂ) =ᵐ[μ] fun u ↦ ⟪e u, f⟫_ℂ) :
    V ∈ hilbertSchmidtOperators E (Lp ℂ 2 μ) ∧ ∑' i, ‖V (b i)‖ ^ 2 ≤ ∫ u, ‖e u‖ ^ 2 ∂μ := by
  let a : ι → X → ℝ := fun i u ↦ ‖V (b i) u‖ ^ 2
  have hint (i : ι) : Integrable (a i) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hnorm (i : ι) : ‖V (b i)‖ ^ 2 = ∫ u, a i u ∂μ := sq_norm_Lp_two_eq_integral_defect _
  have hfin (s : Finset ι) : ∑ i ∈ s, ‖V (b i)‖ ^ 2 ≤ ∫ u, ‖e u‖ ^ 2 ∂μ := by
    simp_rw [hnorm]
    rw [← integral_finsetSum s (fun i _ ↦ hint i)]
    refine integral_mono_ae (integrable_finsetSum s fun i _ ↦ hint i) he₂ ?_
    have hall : ∀ᵐ u ∂μ, ∀ i ∈ s, V (b i) u = ⟪e u, b i⟫_ℂ :=
      (eventually_all_finset s).2 fun i _ ↦ hV (b i)
    filter_upwards [hall] with u hu
    calc ∑ i ∈ s, a i u = ∑ i ∈ s, ‖⟪b i, e u⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [a, hu i hi, norm_inner_symm]
      _ ≤ ‖e u‖ ^ 2 := b.orthonormal.sum_inner_products_le (e u)
  have hsum : Summable (fun i ↦ ‖V (b i)‖ ^ 2) :=
    summable_of_sum_le (fun i ↦ by positivity) hfin
  exact ⟨(mem_hilbertSchmidtOperators_iff_summable_basis b V).mpr hsum,
    hsum.tsum_le_of_sum_le hfin⟩

/-- Post-composing a nuclear endomorphism with a bounded map between Hilbert spaces is
nuclear. -/
private theorem isNuclearOperator_postcomp_defect
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : F →L[ℂ] E) (T : nuclearEndomorphisms F) : IsNuclearOperator (U.comp T.val) := by
  obtain ⟨c, φ, y, hc, hφ, hy, hsum⟩ :=
    (isNuclearOperator_iff_isBanachNuclear T.val).mp T.property
  refine (isNuclearOperator_iff_isBanachNuclear _).mpr
    ⟨c, φ, U ∘ y, hc, hφ, (U.continuous.tendsto' 0 0 (map_zero U)).comp hy, fun x ↦ ?_⟩
  change HasSum (fun n ↦ (c n * φ n x) • U (y n)) (U (T.val x))
  simpa only [map_smul] using U.hasSum (hsum x)

/-- The indicator multiplier of `L²(ℝ)` is self-adjoint. -/
private theorem l2IndicatorMultiplier_adjoint (S : Set ℝ) (hS : MeasurableSet S) :
    (l2IndicatorMultiplier volume S hS).adjoint = l2IndicatorMultiplier volume S hS := by
  rw [← starProjection_l2AESupported]
  exact (isSelfAdjoint_starProjection _).adjoint_eq

/-- The indicator multiplier of `L²(ℝ)` is idempotent. -/
private theorem l2IndicatorMultiplier_comp_self (S : Set ℝ) (hS : MeasurableSet S) :
    (l2IndicatorMultiplier volume S hS).comp (l2IndicatorMultiplier volume S hS) =
      l2IndicatorMultiplier volume S hS := by
  rw [← starProjection_l2AESupported]
  exact (Submodule.isIdempotentElem_starProjection _).eq

/-- The indicator multipliers of a finite measurable partition of `ℝ` add up to the identity. -/
private theorem sum_l2IndicatorMultiplier {m : ℕ} (S : Fin m → Set ℝ)
    (hSm : ∀ r, MeasurableSet (S r))
    (hS : ∀ u, ∑ r, (S r).indicator (fun _ ↦ (1 : ℂ)) u = 1) :
    ∑ r, l2IndicatorMultiplier volume (S r) (hSm r) = 1 := by
  ext1 v
  apply Lp.ext
  rw [sum_apply, one_apply_eq_self]
  have hall : ∀ᵐ u ∂(volume : Measure ℝ), ∀ r ∈ (Finset.univ : Finset (Fin m)),
      (l2IndicatorMultiplier volume (S r) (hSm r) v) u = (S r).indicator (v : ℝ → ℂ) u :=
    (eventually_all_finset _).2 fun r _ ↦ l2IndicatorMultiplier_ae volume (S r) (hSm r) v
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun r ↦ l2IndicatorMultiplier volume (S r) (hSm r) v), hall] with u hu hu'
  rw [hu, Finset.sum_congr rfl hu']
  have h1 := hS u
  calc ∑ r, (S r).indicator (v : ℝ → ℂ) u
      = ∑ r, (S r).indicator (fun _ ↦ (1 : ℂ)) u * v u := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : u ∈ S r <;> simp [hr]
    _ = v u := by rw [← Finset.sum_mul, h1, one_mul]

/-- An almost-everywhere inner-product formula is cut off by an indicator multiplier. -/
private theorem l2IndicatorMultiplier_apply_inner_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Set ℝ) (hS : MeasurableSet S) (g : Lp ℂ 2 (volume : Measure ℝ)) (e : ℝ → E) (f : E)
    (hg : (g : ℝ → ℂ) =ᵐ[volume] fun u ↦ ⟪e u, f⟫_ℂ) :
    (l2IndicatorMultiplier volume S hS g : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ ⟪S.indicator e u, f⟫_ℂ := by
  filter_upwards [l2IndicatorMultiplier_ae volume S hS g, hg] with u hu hgu
  rw [hu]
  by_cases hus : u ∈ S
  · rw [indicator_of_mem hus, indicator_of_mem hus, hgu]
  · rw [indicator_of_notMem hus, indicator_of_notMem hus, inner_zero_left]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The projection defect, split by regions of centres.
Let `J : E → F` be injective, `L : F → E`, `P` an idempotent on `E`, `R = 1 - P` and
`D = (J P - J) L`. Let a nuclear `A` on `F` factor as `A = ∑ᵢ Xᵢ Yᵢ` through `L²(ℝ)`, and let the
analysis operators of the column and row factors be given by vectors `col i u`, `row i u` of `E`:
`(R L Xᵢ)* f = ⟪col i ·, f⟫` and `Yᵢ J R f = ⟪row i ·, f⟫` almost everywhere. For a finite
measurable partition `S` of the centres on each piece of which the column and row energies are
integrable,
`‖tr (D A)‖ ≤ ∑ᵢ ∑ᵣ √(∫_{S r} ‖col i u‖²) √(∫_{S r} ‖row i u‖²)`.
Each factorization is cut by the indicator multipliers of the pieces
(`norm_hilbertTrace_projectionDefect_le_sum_factors`), and each Hilbert–Schmidt sum is bounded
by Bessel's inequality (`hilbertSchmidt_analysisOperator_of_integrable`). -/
theorem norm_hilbertTrace_projectionDefect_le_sum_regions
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →L[ℂ] F) (hJ : Function.Injective J) (Lm : F →L[ℂ] E)
    (P : E →L[ℂ] E) (hP : P * P = P) (A : nuclearEndomorphisms F) {n m : ℕ}
    (X : Fin n → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] F)
    (Y : Fin n → F →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hA : A.val = ∑ i, (X i).comp (Y i))
    (S : Fin m → Set ℝ) (hSm : ∀ r, MeasurableSet (S r))
    (hS : ∀ u, ∑ r, (S r).indicator (fun _ ↦ (1 : ℂ)) u = 1)
    (col row : Fin n → ℝ → E)
    (hcol : ∀ i f, ((((1 : E →L[ℂ] E) - P).comp (Lm.comp (X i))).adjoint f : ℝ → ℂ)
      =ᵐ[volume] fun u ↦ ⟪col i u, f⟫_ℂ)
    (hrow : ∀ i f, (((Y i).comp (J.comp ((1 : E →L[ℂ] E) - P))) f : ℝ → ℂ)
      =ᵐ[volume] fun u ↦ ⟪row i u, f⟫_ℂ)
    (hcol₂ : ∀ i r, IntegrableOn (fun u ↦ ‖col i u‖ ^ 2) (S r))
    (hrow₂ : ∀ i r, IntegrableOn (fun u ↦ ‖row i u‖ ^ 2) (S r)) :
    let D := (J.comp P - J).comp Lm
    ‖hilbertTrace ⟨D * A.val, mul_mem_nuclearEndomorphisms_left D A⟩‖ ≤
      ∑ i, ∑ r, √(∫ u in S r, ‖col i u‖ ^ 2) * √(∫ u in S r, ‖row i u‖ ^ 2) := by
  intro D
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  let R : E →L[ℂ] E := 1 - P
  let M (r : Fin m) := l2IndicatorMultiplier volume (S r) (hSm r)
  let X' (p : Fin n × Fin m) := (X p.1).comp (M p.2)
  let Y' (p : Fin n × Fin m) := (M p.2).comp (Y p.1)
  have hFactor : A.val = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin m)), (X' p).comp (Y' p) := by
    rw [hA, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext1 v
    have hv := congrArg (fun T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] _ ↦ T (Y i v))
      (sum_l2IndicatorMultiplier S hSm hS)
    simp only [sum_apply, one_apply_eq_self] at hv
    rw [sum_apply, ContinuousLinearMap.comp_apply, ← hv, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change X i (M r (Y i v)) = X i (M r (M r (Y i v)))
    rw [← ContinuousLinearMap.comp_apply (M r) (M r), l2IndicatorMultiplier_comp_self]
  have hTransfer : IsNuclearOperator ((Lm.comp A.val).comp J) :=
    (isNuclearOperator_factor_comps J hJ (Lm.comp A.val)
      (isNuclearOperator_postcomp_defect Lm A)).1
  have hcolHS (p : Fin n × Fin m) :=
    hilbertSchmidt_analysisOperator_of_integrable b ((R.comp (Lm.comp (X' p))).adjoint)
      ((S p.2).indicator (col p.1))
      (by
        have h := (integrable_indicator_iff (hSm p.2)).mpr (hcol₂ p.1 p.2)
        refine h.congr (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ S p.2 <;> simp [hu])
      (fun f ↦ by
        have hc : (R.comp (Lm.comp (X' p))) = (R.comp (Lm.comp (X p.1))).comp (M p.2) := rfl
        rw [hc, ContinuousLinearMap.adjoint_comp, l2IndicatorMultiplier_adjoint]
        exact l2IndicatorMultiplier_apply_inner_ae _ _ _ _ _ (hcol p.1 f))
  have hrowHS (p : Fin n × Fin m) :=
    hilbertSchmidt_analysisOperator_of_integrable b ((Y' p).comp (J.comp R))
      ((S p.2).indicator (row p.1))
      (by
        have h := (integrable_indicator_iff (hSm p.2)).mpr (hrow₂ p.1 p.2)
        refine h.congr (Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ S p.2 <;> simp [hu])
      (fun f ↦ l2IndicatorMultiplier_apply_inner_ae _ _ _ _ _ (hrow p.1 f))
  have hBound := norm_hilbertTrace_projectionDefect_le_sum_factors b J hJ Lm P hP A
    Finset.univ X' Y' hFactor hTransfer
    (fun p _ ↦ (hcolHS p).1) (fun p _ ↦ (hrowHS p).1)
  refine hBound.trans ?_
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
  have hint (g : ℝ → E) : ∫ u, ‖(S r).indicator g u‖ ^ 2 = ∫ u in S r, ‖g u‖ ^ 2 := by
    rw [← integral_indicator (hSm r)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ S r <;> simp [hu]
  have h1 := (hcolHS (i, r)).2
  have h2 := (hrowHS (i, r)).2
  rw [hint] at h1 h2
  exact mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The column factors of the projection defect.
The adjoint of an `L²(ℝ)` convolution operator: if `C v = ∫ H(· - y) v(y) dy` almost everywhere
with `H` continuous and integrable, then `C* g (u) = ∫ conj(H(x - u)) g(x) dx` almost everywhere.
The proof exchanges the two integrals; the integrand is dominated by
`‖H(x - u)‖ (‖g x‖² + ‖v u‖²)`, which is integrable on `ℝ × ℝ` (Young). -/
theorem l2Convolution_adjoint_ae {H : ℝ → ℂ} (hHc : Continuous H) (hH : Integrable H)
    (C : FlatL2 →L[ℂ] FlatL2)
    (hC : ∀ v, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, H (x - y) * v y) (g : FlatL2) :
    (C.adjoint g : ℝ → ℂ) =ᵐ[volume] fun u ↦ ∫ x, star (H (x - u)) * g x := by
  let Hs : ℝ → ℂ := fun x ↦ star (H (-x))
  have hHs : Integrable Hs :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hH.comp_neg)
  obtain ⟨C', hC', -⟩ := exists_l2ConvolutionCLM hHs
  have hEq : C' = C.adjoint := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro w v
    let Fn : ℝ → ℝ → ℂ := fun u x ↦ H (x - u) * star (w x) * v u
    have hmeas : AEStronglyMeasurable (uncurry Fn) ((volume : Measure ℝ).prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ H (p.2 - p.1))
          ((volume : Measure ℝ).prod volume) :=
        (hHc.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ star (w p.2))
          ((volume : Measure ℝ).prod volume) :=
        ((Lp.aestronglyMeasurable w).star).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1)
          ((volume : Measure ℝ).prod volume) :=
        (Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      exact (h1.mul h2).mul h3
    have hv2 : Integrable (fun u ↦ ‖v u‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    have hw2 : Integrable (fun x ↦ ‖w x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
    have hD1 : Integrable (fun p : ℝ × ℝ ↦ ‖v p.1‖ ^ 2 * ‖H (p.2 - p.1)‖)
        ((volume : Measure ℝ).prod volume) := by
      have h := hv2.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hH.norm
        (μ := volume) (ν := volume)
      exact h.swap
    have hD2 : Integrable (fun p : ℝ × ℝ ↦ ‖w p.2‖ ^ 2 * ‖H (p.2 - p.1)‖)
        ((volume : Measure ℝ).prod volume) := by
      have h := hw2.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hH.comp_neg.norm
        (μ := volume) (ν := volume)
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply', neg_sub]
    have hF : Integrable (uncurry Fn) ((volume : Measure ℝ).prod volume) := by
      refine (hD1.add hD2).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
      change ‖H (p.2 - p.1) * star (w p.2) * v p.1‖ ≤ _
      rw [norm_mul, norm_mul, norm_star, Pi.add_apply]
      have ha := norm_nonneg (v p.1)
      have hb := norm_nonneg (w p.2)
      have hc := norm_nonneg (H (p.2 - p.1))
      nlinarith [sq_nonneg (‖v p.1‖ - ‖w p.2‖), mul_nonneg hc (sq_nonneg (‖v p.1‖ - ‖w p.2‖))]
    have hL : ⟪C' w, v⟫_ℂ = ∫ u, ∫ x, Fn u x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hC' w] with u hu
      rw [RCLike.inner_apply, hu, ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [Fn, Hs, map_mul, neg_sub, Complex.star_def, Complex.conj_conj]
      ring
    have hR : ⟪w, C v⟫_ℂ = ∫ x, ∫ u, Fn u x := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hC v] with x hx
      rw [RCLike.inner_apply, hx, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [Fn, Complex.star_def]
      ring
    rw [hL, hR]
    exact integral_integral_swap hF
  rw [← hEq]
  filter_upwards [hC' g] with u hu
  rw [hu]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Hs, neg_sub]

/-- The partition of the centres used for the projection defect: `(-∞, c₁]`, `(c₁, c₂]`,
`(c₂, c₃]` and `(c₃, ∞)`. -/
private def defectRegion (c₁ c₂ c₃ : ℝ) : Fin 4 → Set ℝ :=
  ![Iic c₁, Ioc c₁ c₂, Ioc c₂ c₃, Ioi c₃]

private theorem measurableSet_defectRegion (c₁ c₂ c₃ : ℝ) (r : Fin 4) :
    MeasurableSet (defectRegion c₁ c₂ c₃ r) := by
  fin_cases r
  · exact measurableSet_Iic
  · exact measurableSet_Ioc
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

private theorem sum_indicator_defectRegion {c₁ c₂ c₃ : ℝ} (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃)
    (u : ℝ) : ∑ r, (defectRegion c₁ c₂ c₃ r).indicator (fun _ ↦ (1 : ℂ)) u = 1 := by
  simp only [Fin.sum_univ_four, defectRegion, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    indicator_apply, mem_Iic, mem_Ioc, mem_Ioi]
  rcases le_or_gt u c₁ with h1 | h1
  · rw [ite_eq_left h1, ite_eq_right (fun h ↦ (not_lt.mpr h1) h.1),
      ite_eq_right (fun h ↦ by linarith [h.1]), ite_eq_right (fun h ↦ by linarith)]
    norm_num
  · rcases le_or_gt u c₂ with h2 | h2
    · rw [ite_eq_right (not_le.mpr h1), ite_eq_left ⟨h1, h2⟩, ite_eq_right (fun h ↦ by linarith [h.1]),
        ite_eq_right (fun h ↦ by linarith)]
      norm_num
    · rcases le_or_gt u c₃ with h3 | h3
      · rw [ite_eq_right (not_le.mpr h1), ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨h2, h3⟩,
          ite_eq_right (not_lt.mpr h3)]
        norm_num
      · rw [ite_eq_right (not_le.mpr h1), ite_eq_right (fun h ↦ by linarith [h.2]),
          ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left h3]
        norm_num

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The projection defect tends to zero once its column and
row energies are bounded on the four regions of centres. Along a filter on which `N → ∞`, let
`J` be injective, `P` idempotent, `R = 1 - P`, and let the nuclear `A` factor as
`∑ⱼ Xⱼ Yⱼ` through `L²(ℝ)` with continuous column and row vectors `col j u`, `row j u` of the
analysis operators of `(R L Xⱼ)*` and `Yⱼ J R`. Suppose that the columns are bounded by the masked
energies `E_in(u) = ∫ (1 + t²)^{s/2} ‖m t‖² ‖Hⱼ(t - u)‖² dt` everywhere and by the leakage
`E_out(u) = ∫ (1 + t²)^{s/2} ‖1 - m t‖² ‖Hⱼ(t - u)‖² dt` on `[-N/2 + M + 1, N - √N]`, for masks
`m` with `‖m‖ ≤ 1`, `m = 0` off `[-N, N]` and `m = 1` on `[-N + 1, N - 1]`, that the rows satisfy
`‖row j u‖² ≤ C_r (1 + u²)^{-(s+2)/2}` and vanish for `u < -N/2 - M`. Then
`tr ((J P - J) L A) → 0`. The trace is split by the regions
`(-∞, -N/2 + M + 1]`, `(-N/2 + M + 1, N - √N]`, `(N - √N, N + √N]`, `(N + √N, ∞)`
(`norm_hilbertTrace_projectionDefect_le_sum_regions`) and each summand tends to zero by the
region limits (`tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion` and the others). -/
theorem tendsto_hilbertTrace_projectionDefect_of_columnRowBounds
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (H : Fin n → ℝ → ℂ)
    (hH : ∀ j, ∀ K : ℕ, ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)))
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop) (m : ι → ℝ → ℂ)
    (hm : ∀ᶠ i in l, ∀ t, ‖m i t‖ ≤ 1) (hm0 : ∀ᶠ i in l, ∀ t, N i < |t| → m i t = 0)
    (hm1 : ∀ᶠ i in l, ∀ t, |t| ≤ N i - 1 → m i t = 1) {M : ℝ} (hM : 0 ≤ M) (Cr : ℝ)
    (J : ι → E →L[ℂ] F) (Lm : ι → F →L[ℂ] E) (P : ι → E →L[ℂ] E)
    (A : ι → nuclearEndomorphisms F)
    (hdata : ∀ᶠ i in l, ∃ (X : Fin n → Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] F)
      (Y : Fin n → F →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) (col row : Fin n → ℝ → E),
      Function.Injective (J i) ∧ P i * P i = P i ∧ (A i).val = ∑ j, (X j).comp (Y j) ∧
      (∀ j f, ((((1 : E →L[ℂ] E) - P i).comp ((Lm i).comp (X j))).adjoint f : ℝ → ℂ)
        =ᵐ[volume] fun u ↦ ⟪col j u, f⟫_ℂ) ∧
      (∀ j f, (((Y j).comp ((J i).comp ((1 : E →L[ℂ] E) - P i))) f : ℝ → ℂ)
        =ᵐ[volume] fun u ↦ ⟪row j u, f⟫_ℂ) ∧
      (∀ j, Continuous (col j) ∧ Continuous (row j)) ∧
      (∀ j u, ‖col j u‖ ^ 2 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) ∧
      (∀ j u, -(N i / 2) + M + 1 ≤ u → u ≤ N i - √(N i) →
        ‖col j u‖ ^ 2 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - m i t‖ ^ 2 * ‖H j (t - u)‖ ^ 2) ∧
      (∀ j u, ‖row j u‖ ^ 2 ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) ∧
      (∀ j u, u < -(N i / 2) - M → row j u = 0)) :
    Tendsto (fun i ↦ hilbertTrace ⟨((J i).comp (P i) - J i).comp (Lm i) * (A i).val,
      mul_mem_nuclearEndomorphisms_left _ (A i)⟩) l (𝓝 0) := by
  classical
  obtain ⟨G, hG, hGp⟩ := Filter.eventually_iff_exists_mem.mp hdata
  choose! X Y col row hfacts using hGp
  let c₁ (i : ι) : ℝ := -(N i / 2) + M + 1
  let c₂ (i : ι) : ℝ := N i - √(N i)
  let c₃ (i : ι) : ℝ := N i + √(N i)
  let S (i : ι) (r : Fin 4) : Set ℝ := defectRegion (c₁ i) (c₂ i) (c₃ i) r
  have hSm (i : ι) (r : Fin 4) : MeasurableSet (S i r) := measurableSet_defectRegion _ _ _ r
  let g (i : ι) : ℝ := ∑ j, ∑ r, √(∫ u in S i r, ‖col i j u‖ ^ 2) *
    √(∫ u in S i r, ‖row i j u‖ ^ 2)
  have hG' : ∀ᶠ i in l, i ∈ G := hG
  have hGood : ∀ᶠ i in l, i ∈ G ∧ max 4 (M + 1) ≤ N i := hG'.and (hN.eventually_ge_atTop _)
  have hRowInt : ∀ (Cr : ℝ) (f : ℝ → ℝ), Continuous f → (∀ u, 0 ≤ f u) →
      (∀ u, f u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2)) → Integrable f := by
    intro Cr f hf hf0 hfle
    refine ((integrable_inv_one_add_sq).const_mul (max Cr 0)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hf0 u)]
    have h1 : (1 + u ^ 2) ^ (-(s + 2) / 2) ≤ (1 + u ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) (by linarith)
    calc f u ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) := hfle u
      _ ≤ max Cr 0 * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max Cr 0 * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  have hBound : ∀ᶠ i in l, ‖hilbertTrace ⟨((J i).comp (P i) - J i).comp (Lm i) * (A i).val,
      mul_mem_nuclearEndomorphisms_left _ (A i)⟩‖ ≤ g i := by
    filter_upwards [hGood, hm, hm0] with i hi hmi hm0i
    obtain ⟨hJ, hP, hA, hcol, hrow, hcont, hin, -, hrowle, -⟩ := hfacts i hi.1
    have hN0 : 0 ≤ N i := le_trans (by norm_num) ((le_max_left _ _).trans hi.2)
    have hsq : √(N i) ≤ N i / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [le_max_left 4 (M + 1), hi.2]
    have h₁₂ : c₁ i ≤ c₂ i := by
      simp only [c₁, c₂]
      nlinarith [le_max_right 4 (M + 1), hi.2]
    have h₂₃ : c₂ i ≤ c₃ i := by
      simp only [c₂, c₃]
      linarith [Real.sqrt_nonneg (N i)]
    refine norm_hilbertTrace_projectionDefect_le_sum_regions (J i) hJ (Lm i) (P i) hP (A i)
      (X i) (Y i) hA (S i) (hSm i) (sum_indicator_defectRegion h₁₂ h₂₃) (col i) (row i) hcol
      hrow (fun j r ↦ ?_) (fun j r ↦ ?_)
    · obtain ⟨Aj, -, hAj⟩ := exists_integrable_and_integral_le_of_le_maskedEnergy hs (hH j)
      exact (hAj (N i) hN0 (m i) hmi hm0i (fun u ↦ ‖col i j u‖ ^ 2)
        ((hcont j).1.norm.pow 2).aestronglyMeasurable (fun u ↦ by positivity)
        (hin j)).1.integrableOn
    · exact (hRowInt Cr (fun u ↦ ‖row i j u‖ ^ 2) ((hcont j).2.norm.pow 2)
        (fun u ↦ by positivity) (hrowle j)).integrableOn
  refine squeeze_zero_norm' hBound ?_
  rw [show (0 : ℝ) = ∑ j : Fin n, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  simp only [Fin.sum_univ_four]
  rw [show (0 : ℝ) = 0 + 0 + 0 + 0 by norm_num]
  have hfacts' : ∀ᶠ i in l, i ∈ G := hG'
  refine ((Tendsto.add ?_ ?_).add ?_).add ?_
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_lowerRegion hs (hH j) hN hm hm0 hM
      (fun i ↦ hSm i 0) (Eventually.of_forall fun i u hu ↦ hu) (Cr := Cr) ?_ ?_ ?_
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _ hu
      rw [(hfacts i hi).2.2.2.2.2.2.2.2.2 j u hu, norm_zero]
      norm_num
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_plateauRegion hs (hH j) hN hm hm1 M
      (fun i ↦ hSm i 1) (Eventually.of_forall fun i u hu ↦ ⟨hu.1.le, hu.2⟩) (Cr := Cr) ?_ ?_
    · filter_upwards [hfacts'] with i hi u hu
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.1 j u hu.1.le hu.2⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_edgeRegion hs (hH j) hN hm
      (fun i ↦ hSm i 2) (Eventually.of_forall fun i u hu ↦ ⟨hu.1.le, hu.2⟩) (Cr := Cr) ?_ ?_
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩
  · refine tendsto_sqrt_setIntegral_mul_sqrt_setIntegral_upperRegion hs (hH j) hN hm hm0
      (fun i ↦ hSm i 3) (Eventually.of_forall fun i u hu ↦ le_of_lt hu) (Cr := Cr) ?_ ?_
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.1 j u⟩
    · filter_upwards [hfacts'] with i hi u _
      exact ⟨by positivity, (hfacts i hi).2.2.2.2.2.2.2.2.1 j u⟩

end General

end RiemannMasullo
