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
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport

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

/-- Translation is continuous from `ℝ` to `L²(ℝ)` on a Schwartz function. -/
theorem continuous_toLp_compSubConstCLM (h : 𝓢(ℝ, ℂ)) :
    Continuous fun u : ℝ ↦ (SchwartzMap.compSubConstCLM ℂ u h).toLp 2 (volume : Measure ℝ) := by
  refine (SchwartzMap.continuous_toLp (p := 2) (μ := (volume : Measure ℝ))).comp ?_
  refine continuous_iff_continuousAt.2 fun u₀ ↦ ?_
  have hEq : (fun u : ℝ ↦ SchwartzMap.compSubConstCLM ℂ u h) =
      fun u ↦ SchwartzMap.compSubConstCLM ℂ (u - u₀) (SchwartzMap.compSubConstCLM ℂ u₀ h) := by
    funext u
    rw [SchwartzMap.compSubConstCLM_comp, add_sub_cancel]
  have h0 : Tendsto (fun u : ℝ ↦ u - u₀) (𝓝 u₀) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto u₀ (f := fun u : ℝ ↦ u - u₀)
  have h1 := (SchwartzMap.tendsto_compSubConstCLM_nhds_zero (𝕜 := ℂ)
    (SchwartzMap.compSubConstCLM ℂ u₀ h)).comp h0
  rw [ContinuousAt, hEq]
  simpa only [sub_self, SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply,
    Function.comp_def] using h1

/-- A Schwartz function decays faster than any power, in the form used by the region limits. -/
theorem schwartz_norm_le_one_add_abs_rpow_neg (h : 𝓢(ℝ, ℂ)) (K : ℕ) :
    ∃ C, ∀ t : ℝ, ‖h t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)) := by
  refine ⟨2 ^ K * (Finset.Iic (K, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) h,
    fun t ↦ ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (K, 0)) le_rfl le_rfl h t
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hpos : 0 < (1 + |t|) ^ K := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ hpos, mul_comm]
  exact h1

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The column vectors of the projection defect. For a
bounded `Z : L²(ℝ) → E` and the `L²` convolution `C` by a Schwartz kernel `h`, the analysis
operator `(Z C)*` has the vectors `Z (h(· - u))`: `(Z C)* f (u) = ⟪Z (h(· - u)), f⟫` almost
everywhere. -/
theorem adjoint_comp_l2Convolution_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Z : FlatL2 →L[ℂ] E) (h : 𝓢(ℝ, ℂ)) (C : FlatL2 →L[ℂ] FlatL2)
    (hC : ∀ v, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, h (x - y) * v y) (f : E) :
    ((Z.comp C).adjoint f : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ ⟪Z ((SchwartzMap.compSubConstCLM ℂ u h).toLp 2), f⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_comp]
  filter_upwards [l2Convolution_adjoint_ae h.continuous h.integrable C hC (Z.adjoint f)]
    with u hu
  rw [ContinuousLinearMap.comp_apply, hu, ← ContinuousLinearMap.adjoint_inner_right,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.compSubConstCLM ℂ u h) 2
    (volume : Measure ℝ)] with x hx
  rw [RCLike.inner_apply, hx, SchwartzMap.compSubConstCLM_apply, mul_comm]
  rfl

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The row vectors of the projection defect. For a
bounded `Z : E → L²(ℝ)` and the `L²` convolution `C` by a Schwartz kernel `ψ`, with `ψ⋆` the
Schwartz function `x ↦ conj (ψ (-x))`, the operator `C Z` is the analysis operator of the
vectors `Z* (ψ⋆(· - u))`: `C Z f (u) = ⟪Z* (ψ⋆(· - u)), f⟫` almost everywhere. -/
theorem l2Convolution_comp_apply_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Z : E →L[ℂ] FlatL2) (ψ ψs : 𝓢(ℝ, ℂ)) (hψs : ∀ x, ψs x = star (ψ (-x)))
    (C : FlatL2 →L[ℂ] FlatL2)
    (hC : ∀ v, (C v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, ψ (x - y) * v y) (f : E) :
    ((C.comp Z) f : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ ⟪Z.adjoint ((SchwartzMap.compSubConstCLM ℂ u ψs).toLp 2), f⟫_ℂ := by
  filter_upwards [hC (Z f)] with u hu
  rw [ContinuousLinearMap.comp_apply, hu, ContinuousLinearMap.adjoint_inner_left,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.compSubConstCLM ℂ u ψs) 2
    (volume : Measure ℝ)] with y hy
  rw [RCLike.inner_apply, hy, SchwartzMap.compSubConstCLM_apply, hψs, neg_sub, mul_comm]
  simp

/-- A multiplication operator of `L²(ℝ)` by a real-valued symbol is self-adjoint. -/
theorem adjoint_eq_self_of_ae_mul {g : ℝ → ℂ} (hg : ∀ x, star (g x) = g x)
    (M : FlatL2 →L[ℂ] FlatL2) (hM : ∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ g x * r x) :
    M.adjoint = M := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hM v, hM w] with x hv hw
  rw [RCLike.inner_apply, RCLike.inner_apply, hv, hw, map_mul]
  have hgx : (starRingEnd ℂ) (g x) = g x := hg x
  rw [hgx]
  ring

/-- A bounded measurable symbol defines a multiplication operator on `L²`. -/
theorem exists_l2Multiplier {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℂ)
    (hg : AEStronglyMeasurable g μ) (C : ℝ) (hb : ∀ x, ‖g x‖ ≤ C) :
    ∃ M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ r, (M r : X → ℂ) =ᵐ[μ] fun x ↦ g x * r x := by
  have hm : MemLp g (⊤ : ℝ≥0∞) μ := memLp_top_of_bound hg C (ae_of_all _ hb)
  refine ⟨(ContinuousLinearMap.mul ℂ ℂ).holderL μ (⊤ : ℝ≥0∞) 2 2 (hm.toLp g), fun r ↦ ?_⟩
  have hprod := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp g) r
  filter_upwards [hprod, hm.coeFn_toLp] with x h1 h2
  change (ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ) (hm.toLp g) r) x = _
  rw [h1, h2]
  rfl

end General

section Concrete

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "νR(" s ")" => intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s
local notation "FlatW(" s ")" => Lp ℂ 2 (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "full(" t ", " ht ", " w ", " Λ ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := t) ht (a := 1 / 2) halfPos w Λ
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
local notation "M(" χ ")" => SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassT2Sec1
  instIdeleClassLocallyCompactSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

/-- The Tate-phase multiplier commutes with translations on Schwartz functions:
`M(χ) (r (· - a)) = (M(χ) r)(· - a)` almost everywhere. -/
theorem fourierMultiplier_criticalPhase_compSub_ae (χ : PontryaginDual Jₛ)
    (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (r : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (M(χ) (SchwartzMap.compSubConstCLM ℂ a r) : ℝ → ℂ) =ᵐ[volume] fun t ↦ M(χ) r (t - a) := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (-a)
  have h2 : (SchwartzMap.compSubConstCLM ℂ a r).toLp 2 (volume : Measure ℝ) =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + -a) hmp (r.toLp 2) := by
    apply Lp.ext
    refine (SchwartzMap.coeFn_toLp _ 2 volume).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm
    have h := hmp.quasiMeasurePreserving.ae_eq_comp (SchwartzMap.coeFn_toLp r 2 volume)
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
  have h1 := reflected_symm_toLp_schwartz χ U hU (SchwartzMap.compSubConstCLM ℂ a r)
  rw [h2, reflected_symm_comp_add_right χ U hU, reflected_symm_toLp_schwartz χ U hU r] at h1
  have h3 := (SchwartzMap.coeFn_toLp (M(χ) (SchwartzMap.compSubConstCLM ℂ a r)) 2
    (volume : Measure ℝ)).symm
  rw [← h1] at h3
  refine h3.trans ((Lp.coeFn_compMeasurePreserving _ _).trans ?_)
  have h := hmp.quasiMeasurePreserving.ae_eq_comp
    (SchwartzMap.coeFn_toLp (M(χ) r) 2 (volume : Measure ℝ))
  filter_upwards [h] with x hx
  simp only [Function.comp_apply] at hx ⊢
  rw [hx, sub_eq_add_neg]

/-- The logarithm of the norm of `τ (exp x)` is `x`. -/
theorem logSIdeleQuotientNorm_mk_expLog_of_rightInverse (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (x : ℝ) :
    ℓ (QuotientGroup.mk (τ (expLog x)) : Jₛ) = x := by
  have hn := (sIdeleQuotientNorm_mk F S (τ (expLog x))).trans (hτ (expLog x))
  change Real.log ((sIdeleQuotientNorm F S (QuotientGroup.mk (τ (expLog x)))).val : ℝ) = x
  rw [hn]
  have h := congrArg Multiplicative.toAdd
    (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd x))
  exact (positiveRealLogEquiv_apply _).symm.trans h

/-- The norm of `τ (exp x)` is `exp x`. -/
theorem continuousSIdeleQuotientNorm_mk_expLog_of_rightInverse (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (x : ℝ) :
    (((Q) (QuotientGroup.mk (τ (expLog x)) : Jₛ)).val : ℝ) = Real.exp x := by
  have h := logSIdeleQuotientNorm_mk_expLog_of_rightInverse τ hτ x
  have hpos : 0 < (((Q) (QuotientGroup.mk (τ (expLog x)) : Jₛ)).val : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  rw [← Real.exp_log hpos]
  congr 1

/-- An almost-everywhere statement for the flat Sobolev measure holds for Lebesgue measure. -/
theorem ae_volume_of_ae_intervalSobolevMeasure {s : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ x ∂νR(s), P x) : ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  have hd : Measurable (intervalSobolevDensity 0 0 s) := by
    unfold intervalSobolevDensity
    fun_prop
  exact Isolated.levelPolarTransport_ae_of_withDensity hd.aemeasurable
    (fun x ↦ mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)) h

/-- The inclusion `W(s) → W(0)` is injective. -/
theorem compactIntervalSobolev_inclusion_injective {s : ℝ} (Jinc : W(s) →L[ℂ] W(0))
    (hJ : ∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) : Function.Injective Jinc := by
  intro f g hfg
  have hzero : ν(0) = μJ := by
    have hden (x : ℝ) : intervalSobolevDensity 0 0 0 x = 1 := by
      simp [intervalSobolevDensity]
    change (μJ).withDensity (fun q ↦ ENNReal.ofReal (intervalSobolevDensity 0 0 0 (ℓ q))) = μJ
    simp only [hden, ENNReal.ofReal_one]
    exact withDensity_one
  have hac : (ν(s) : Measure Jₛ) ≪ ν(0) := by
    rw [hzero]
    exact withDensity_absolutelyContinuous _ _
  apply Lp.ext
  have h1 : (f : Jₛ → ℂ) =ᵐ[ν(0)] g := by
    have h := hJ f
    rw [hfg] at h
    exact h.symm.trans (hJ g)
  exact hac.ae_eq h1

/-- A compactly supported function vanishes outside a centred interval. -/
theorem exists_eq_zero_of_lt_abs_of_hasCompactSupport {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    ∃ R, 0 ≤ R ∧ ∀ x, R < |x| → f x = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have h := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
  linarith [le_max_left R 0]

set_option maxHeartbeats 400000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. Lemma L12 of the cofinal projection
comparison (#7354): the weighted projection defect tends to zero along the square-root path.
Let `s ≥ 0`, let `J : W(s) → W(0)` be the inclusion, `L : W(0) → W(s)` the multiplication by the
indicator of the annulus `L⁻¹ ≤ |q| ≤ L` (for all large `L`), `P` the orthogonal projection of
`W(s)` onto the full
band `Isolated.sLocalFullPWSobolev` of order `s` and radius `√L`, and let `A₀ L` be actual
order-zero operators of the square-root path in the sense of
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_orderZero` (`R CΦ T* M T`
for a modulated cutoff `R` of radius `L`, a reflected contraction `T` and the frequency cutoff
`M` of radius `√L` of a smooth probability law `γ`). Then `tr ((J P - J) L A₀ L) → 0`.

The proof: the flat factorization `A₀ = ∑ᵢ (Lf Mρ C_{Hᵢ}) (C_{ψᵢ} M T)`
(`exists_sLocalFullReflected_flatFactorization_orderZero`) has column vectors
`R L Lf (ρ · Hᵢ(· - u))` and row vectors `R J* T* (b(e^{-·}) conj ψᵢ(u - ·))`
(`adjoint_comp_l2Convolution_ae`, `l2Convolution_comp_apply_ae`); their norms are bounded by the
masked energies, by the leakage after the band vector `Ls (Hᵢ(· - u))` is subtracted, and by
`C (1 + u²)^{-(s+2)/2}` after the band vector `w_s(u)⁻¹ Ls (U* φ_u)` is subtracted
(`Sec4_DefectRowColumnBounds`, with band membership from
`weightedLift_reflected_mem_sLocalFullPWSobolev`), and the rows vanish below `-log √L - M`.
`tendsto_hilbertTrace_projectionDefect_of_columnRowBounds` concludes with `N = log L`.
Deviation: the angular type is a single norm-one character, the band is the full band, and the
path is the square-root cofinal path of the order-zero theorem; only the hypotheses on `γ` that
the proof uses are assumed (probability, support below `√L`, smoothness of the cutoff). -/
theorem tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport Jₛ) (angular : PontryaginDual J₁)
    (σ γ : ℝ × ℝ → Measure ℝ)
    (Jinc : ℝ → W(s) →L[ℂ] W(0)) (hJ : ∀ L f, (Jinc L f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ))
    (Llift : ℝ → W(0) →L[ℂ] W(s))
    (hL : ∀ᶠ L : ℝ in atTop, ∀ f, (Llift L f : Jₛ → ℂ) =ᵐ[ν(s)]
      {q : Jₛ | (((Q) q).val : ℝ) ∈ Icc L⁻¹ L}.indicator (f : Jₛ → ℂ))
    (A0 : ℝ → nuclearEndomorphisms W(0)) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : Jₛ) : ℝ := ((Q) q).val
    let ρ (p : ℝ × ℝ) (q : Jₛ) := Isolated.avgCutoff (σ p) (N q) -
      Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
    let Actual (L : ℝ) (Cn : nuclearEndomorphisms W(0)) : Prop :=
      ∃ (hρ : IsModulatedCutoff Q L (ε (path L)) (ρ (path L)))
        (χ : PontryaginDual Jₛ) (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = angular ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ angular χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b (path L) (Real.exp (-x)) * r x) ∧
        L⁻¹ + ε (path L) < L - ε (path L) ∧
        sLocalReflectedPolarLineData (F := F) (S := S) angular (Real.sqrt L) T ∧
        let R : W(0) →L[ℂ] W(0) :=
          lpCutoffMultiplier ν(0) (ρ (path L)) hρ.measurable hρ.abs_le_one
        let CΦ : W(0) →L[ℂ] W(0) := hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ
        Cn.val = (R.comp CΦ).comp (T.adjoint.comp (M.comp T))
    (∀ p, IsProbabilityMeasure (γ p) ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) →
    (∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b p)) →
    (∀ᶠ L : ℝ in atTop, Actual L (A0 L)) →
    let defectTrace (L : ℝ) : ℂ :=
      let K : Submodule ℂ W(s) := full(s, hs, angular, Real.sqrt L)
      letI : CompleteSpace K :=
        (show IsClosed (K : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      let E := ((Jinc L).comp K.starProjection - Jinc L).comp (Llift L)
      hilbertTrace ⟨E * (A0 L).val, mul_mem_nuclearEndomorphisms_left E (A0 L)⟩
    Tendsto defectTrace atTop (𝓝 0) := by
  intro ε path N ρ b Actual hγ hbs hAct defectTrace
  classical
  -- The flat factorization (L11).
  have h11 := exists_sLocalFullReflected_flatFactorization_orderZero τ hτ angular Φ
  obtain ⟨χ₀, Lf, U₀, k, u₁, v₁, u₂, H, ψ, CH, Cψ, h11⟩ := h11
  obtain ⟨hχ₀, hsec₀, hLf, -, -, hkc, hu₁c, hv₁c, hu₂c, -, hH0, hH1, hψ0, hψ1, hCH, hCψ,
    hFac⟩ := h11
  -- The adjoint of the reflected coordinates (L10).
  have h10 := exists_sLocalFullReflectedCoordinates_adjoint_eq_lift τ hτ angular
  obtain ⟨Qr, Lr, Ur, -, hr1, hr2⟩ := h10
  obtain ⟨hLr, hUr, -⟩ := hr1 χ₀ hχ₀ hsec₀
  -- Band membership of weighted lifts (L9).
  have h9 := exists_sLocalFullReflectedCoordinates_weightedLift_mem hs τ hτ angular
  obtain ⟨χ₉, Q₉, Lf₉, U₉, Ls, h9⟩ := h9
  obtain ⟨hχ₉, hsec₉, -, -, -, -, hLs, hBand⟩ := h9
  have hχeq : χ₉ = χ₀ :=
    pontryaginDual_sIdeleQuotient_eq_of_section τ hτ (hχ₉.trans hχ₀.symm) hsec₉ hsec₀
  rw [hχeq] at hLs hBand
  -- Supports of the compactly supported factors.
  let uu : Fin 2 → 𝓢(ℝ, ℂ) := ![u₁, u₂]
  have hHu : ∀ j : Fin 2, H j = M(χ₀) (uu j) := Fin.forall_fin_two.mpr ⟨hH0, hH1⟩
  have huuc : ∀ j : Fin 2, HasCompactSupport (uu j) := Fin.forall_fin_two.mpr ⟨hu₁c, hu₂c⟩
  have hψc : ∀ j : Fin 2, HasCompactSupport (ψ j) :=
    Fin.forall_fin_two.mpr ⟨hψ0 ▸ hv₁c, hψ1 ▸ hkc⟩
  obtain ⟨R₁, hR₁, hR₁z⟩ := exists_eq_zero_of_lt_abs_of_hasCompactSupport (huuc 0)
  obtain ⟨R₂, hR₂, hR₂z⟩ := exists_eq_zero_of_lt_abs_of_hasCompactSupport (huuc 1)
  obtain ⟨R₃, hR₃, hR₃z⟩ := exists_eq_zero_of_lt_abs_of_hasCompactSupport (hψc 0)
  obtain ⟨R₄, hR₄, hR₄z⟩ := exists_eq_zero_of_lt_abs_of_hasCompactSupport (hψc 1)
  let Msupp : ℝ := max (max R₁ R₂) (max R₃ R₄)
  have hMsupp : 0 ≤ Msupp := le_max_of_le_left (le_max_of_le_left hR₁)
  have huuz : ∀ (j : Fin 2) (x : ℝ), Msupp < |x| → uu j x = 0 := Fin.forall_fin_two.mpr
    ⟨fun x hx ↦ hR₁z x (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx),
     fun x hx ↦ hR₂z x (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx)⟩
  have hψz : ∀ (j : Fin 2) (x : ℝ), Msupp < |x| → ψ j x = 0 := Fin.forall_fin_two.mpr
    ⟨fun x hx ↦ hR₃z x (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx),
     fun x hx ↦ hR₄z x (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx)⟩
  -- The reflected kernels `ψ⋆ (x) = conj (ψ (-x))`.
  have hψsc (j : Fin 2) : HasCompactSupport (fun x ↦ star (ψ j (-x))) :=
    ((hψc j).comp_homeomorph (Homeomorph.neg ℝ)).comp_left (star_zero _)
  let ψs (j : Fin 2) : 𝓢(ℝ, ℂ) := (hψsc j).toSchwartzMap
    (Complex.conjCLE.contDiff.comp (((ψ j).smooth ⊤).comp contDiff_neg))
  -- The inclusions are all equal.
  have hJeq (L : ℝ) : Jinc L = Jinc 0 := by
    ext1 f
    exact Lp.ext ((hJ L f).trans (hJ 0 f).symm)
  -- The row constants.
  choose Crow hCrow0 hCrow using fun j : Fin 2 ↦
    exists_sq_norm_inclusion_adjoint_reflectedRow_sub_le hs τ hτ χ₀ Ur hUr Lr hLr (Jinc 0)
      (hJ 0) Ls hLs ((ψ j).smooth 1) (hψc j)
  let Cr : ℝ := ∑ j, Crow j
  have hCr (j : Fin 2) : Crow j ≤ Cr :=
    Finset.single_le_sum (fun j _ ↦ hCrow0 j) (Finset.mem_univ j)
  -- The flat masks.
  let σ' : ℝ → Jₛ := fun t ↦ QuotientGroup.mk (τ (expLog t))
  have hσ'c : Continuous σ' := QuotientGroup.continuous_mk.comp
    (τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd))
  let ρf (L t : ℝ) : ℝ := ρ (path L) (σ' t)
  let mask (L t : ℝ) : ℂ := (Icc (-Real.log L) (Real.log L)).indicator (fun t ↦ (ρf L t : ℂ)) t
  have hρρf (L : ℝ) (q : Jₛ) : ρ (path L) q = ρf L (ℓ q) := by
    have hNq : N (σ' (ℓ q)) = N q := by
      change (((Q) (QuotientGroup.mk (τ (expLog (ℓ q))) : Jₛ)).val : ℝ) = N q
      rw [continuousSIdeleQuotientNorm_mk_expLog_of_rightInverse τ hτ]
      exact Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt _))
    change _ = Isolated.avgCutoff (σ (path L)) (N (σ' (ℓ q))) -
      Isolated.avgCutoff ((σ (path L)).map (Inv.inv : ℝ → ℝ)) (N (σ' (ℓ q)))
    rw [hNq]
  have hmask : ∀ᶠ L : ℝ in atTop, (∀ t, ‖mask L t‖ ≤ 1) ∧
      (∀ t, |t| ≤ Real.log L - 1 → mask L t = 1) := by
    filter_upwards [hAct, eventually_ge_atTop (2 : ℝ)] with L hActL hL2
    obtain ⟨hρ, -⟩ := hActL
    refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases ht : t ∈ Icc (-Real.log L) (Real.log L)
      · simp only [mask, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
        exact hρ.abs_le_one _
      · simp only [mask, indicator_of_notMem ht, norm_zero, zero_le_one]
    · have hlog : 0 < Real.log L := Real.log_pos (by linarith)
      have htI : t ∈ Icc (-Real.log L) (Real.log L) :=
        ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simp only [mask, indicator_of_mem htI]
      have hone := hρ.eq_one (x := σ' t) ?_
      · change ((ρ (path L) (σ' t) : ℝ) : ℂ) = 1
        rw [hone, Pi.one_apply, Complex.ofReal_one]
      · change (((Q) (σ' t)).val : ℝ) ∈ Icc (L⁻¹ + ε (path L)) (L - ε (path L))
        rw [continuousSIdeleQuotientNorm_mk_expLog_of_rightInverse τ hτ]
        have hL0 : 0 < L := by linarith
        have hεle : ε (path L) ≤ L⁻¹ := by
          change (1 + |L|)⁻¹ ≤ L⁻¹
          exact inv_anti₀ hL0 (by rw [abs_of_pos hL0]; linarith)
        have hLinv : L⁻¹ ≤ 1 / 2 := by
          rw [inv_le_comm₀ hL0 (by norm_num)]
          linarith
        have he : 2 < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
          linarith
        have ht1 : t ≤ Real.log L - 1 := le_trans (le_abs_self t) ht
        have ht2 : 1 - Real.log L ≤ t := by linarith [neg_abs_le t]
        constructor
        · have h1 : Real.exp (1 - Real.log L) ≤ Real.exp t := Real.exp_le_exp.mpr ht2
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : 2 / L ≤ Real.exp 1 / L := div_le_div_of_nonneg_right he.le hL0.le
          have h3 : 2 / L = L⁻¹ + L⁻¹ := by ring
          linarith
        · have h1 : Real.exp t ≤ Real.exp (Real.log L - 1) := Real.exp_le_exp.mpr ht1
          rw [Real.exp_sub, Real.exp_log hL0] at h1
          have h2 : L / Real.exp 1 ≤ L / 2 :=
            div_le_div_of_nonneg_left hL0.le (by norm_num) he.le
          linarith
  have hmask0 : ∀ᶠ L : ℝ in atTop, ∀ t, Real.log L < |t| → mask L t = 0 :=
    Eventually.of_forall fun L t ht ↦ indicator_of_notMem
      (fun (h : t ∈ Icc (-Real.log L) (Real.log L)) ↦ (not_le.mpr ht) (abs_le.mpr ⟨h.1, h.2⟩)) _
  have hHdecay (j : Fin 2) (K : ℕ) : ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)) :=
    schwartz_norm_le_one_add_abs_rpow_neg (H j) K
  let Kb (L : ℝ) : Submodule ℂ W(s) := full(s, hs, angular, Real.sqrt L)
  have hKc (L : ℝ) : CompleteSpace (Kb L) :=
    (show IsClosed (Kb L : Set W(s)) from
      Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let Pb (L : ℝ) : W(s) →L[ℂ] W(s) :=
    letI := hKc L
    (Kb L).starProjection
  have key := tendsto_hilbertTrace_projectionDefect_of_columnRowBounds hs (fun j ↦ (H j : ℝ → ℂ))
    hHdecay Real.tendsto_log_atTop mask (hmask.mono fun _ h ↦ h.1) hmask0
    (hmask.mono fun _ h ↦ h.2) hMsupp Cr Jinc Llift Pb A0 ?_
  · exact key
  have := hasTemperateGrowth_intervalSobolevMeasure s
  filter_upwards [hAct, eventually_ge_atTop (2 : ℝ), hL] with L hActL hL2 hLL
  obtain ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, -, hLine, hOp⟩ := hActL
  have hL0 : 0 < L := by linarith
  let B : ℝ := Real.sqrt L
  have hB : 0 < B := Real.sqrt_pos.mpr hL0
  have hlogB : Real.log B = Real.log L / 2 := Real.log_sqrt hL0.le
  let : IsProbabilityMeasure (γ (path L)) := (hγ (path L)).1
  have hbB : ∀ r, B < r → b (path L) r = 0 := fun r hr ↦ by
    change (Isolated.avgCutoff (γ (path L)) r : ℂ) = 0
    rw [Isolated.avgCutoff_eq_zero _ (hγ (path L)).2 hr, Complex.ofReal_zero]
  -- The spatial mask on the line.
  have hρfm : Measurable (ρf L) := hρ.measurable.comp hσ'c.measurable
  have hρfb : ∀ t, |ρf L t| ≤ 1 := fun t ↦ hρ.abs_le_one _
  have hρfT : ∀ t, Real.log L < t → ρf L t = 0 := by
    intro t ht
    by_contra hne
    have hmem : σ' t ∈ tsupport (ρ (path L)) := subset_closure (mem_support.mpr hne)
    have hle : (((Q) (σ' t)).val : ℝ) ≤ L := (hρ.support_subset hmem).2
    rw [continuousSIdeleQuotientNorm_mk_expLog_of_rightInverse τ hτ] at hle
    have hlt := Real.exp_lt_exp.mpr ht
    rw [Real.exp_log hL0] at hlt
    linarith
  obtain ⟨Mρ, hMρ⟩ := exists_l2Multiplier (volume : Measure ℝ) (fun t ↦ (ρf L t : ℂ))
    (Complex.measurable_ofReal.comp hρfm).aestronglyMeasurable 1 (fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hρfb t)
  let R0 : W(0) →L[ℂ] W(0) :=
    lpCutoffMultiplier ν(0) (ρ (path L)) hρ.measurable hρ.abs_le_one
  have hR0 : ∀ v, (R0 v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρf L (ℓ q) : ℂ) * v q := fun v ↦ by
    filter_upwards [lpCutoffMultiplier_apply ν(0) (ρ (path L)) hρ.measurable hρ.abs_le_one v]
      with q hq
    rw [hq, hρρf]
  have hFacL := hFac B hB χ hχ hsec T hGen hLine.1 (b (path L)) hbB M hM (ρf L)
    (Real.log L) hρfm hρfb hρfT R0 hR0 Mρ hMρ
  -- The operators, columns and rows.
  let X (j : Fin 2) : FlatL2 →L[ℂ] W(0) := Lf.toContinuousLinearMap.comp (Mρ.comp (CH j))
  let Y (j : Fin 2) : W(0) →L[ℂ] FlatL2 := (Cψ j).comp (M.comp T)
  let := hKc L
  let R' : W(s) →L[ℂ] W(s) := 1 - Pb L
  let Zc : FlatL2 →L[ℂ] W(s) := R'.comp ((Llift L).comp (Lf.toContinuousLinearMap.comp Mρ))
  let Zr : W(s) →L[ℂ] FlatL2 := M.comp (T.comp ((Jinc L).comp R'))
  let τH (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (H j)).toLp 2
  let ψb (j : Fin 2) (u : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ u (ψs j)).toLp 2
  have hv (j : Fin 2) (u : ℝ) :
      (Mρ (τH j u) : ℝ → ℂ) =ᵐ[volume] fun t ↦ (ρf L t : ℂ) * H j (t - u) := by
    filter_upwards [hMρ (τH j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (H j)) 2 (volume : Measure ℝ)] with t h1 h2
    rw [h1, h2, SchwartzMap.compSubConstCLM_apply]
  -- The row vectors are `R J* T* φ_u = R J* Lf (U* φ_u)`.
  let bb : ℝ → ℂ := fun y ↦ b (path L) (Real.exp (-y))
  have hbbS : ContDiff ℝ (∞ : ℕ∞ω) bb :=
    (hbs (path L)).comp (Real.contDiff_exp.comp contDiff_neg)
  have hbbC : Continuous bb := hbbS.continuous
  have hbbA : ∀ y, y < -(Real.log L / 2) → bb y = 0 := by
    intro y hy
    refine hbB _ ?_
    have h1 : Real.exp (Real.log B) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hB] at h1
  have hφ (j : Fin 2) (u : ℝ) := memLp_row hbbC (ψ j).continuous (hψc j) u 2
  have hMadj : M.adjoint = M :=
    adjoint_eq_self_of_ae_mul (g := fun x ↦ b (path L) (Real.exp (-x)))
      (fun x ↦ Complex.conj_ofReal _) M hM
  have hR'adj : R'.adjoint = R' :=
    ((IsSelfAdjoint.one (R := W(s) →L[ℂ] W(s))).sub (isSelfAdjoint_starProjection (Kb L))).adjoint_eq
  have hMψ (j : Fin 2) (u : ℝ) : M (ψb j u) = (hφ j u).toLp _ := by
    apply Lp.ext
    filter_upwards [hM (ψb j u), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ u (ψs j)) 2 (volume : Measure ℝ),
      (hφ j u).coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.compSubConstCLM_apply]
    change bb y * star (ψ j (-(y - u))) = bb y * star (ψ j (u - y))
    rw [neg_sub]
  have hvan (j : Fin 2) (u : ℝ) : ∀ᵐ x : ℝ ∂volume, x < -Real.log B →
      ((hφ j u).toLp _ : ℝ → ℂ) x = 0 := by
    filter_upwards [(hφ j u).coeFn_toLp] with x hx hlt
    rw [hx, hbbA x (by rw [← hlogB]; exact hlt), zero_mul]
  have hTadj := ((hr2 B hB).2 χ hχ hsec T hGen hLine.1).2
  have hrowEq (j : Fin 2) (u : ℝ) : Zr.adjoint (ψb j u) =
      R' ((Jinc L).adjoint (Lr (Ur.symm ((hφ j u).toLp _)))) := by
    simp only [Zr, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hMadj,
      hR'adj, hMψ, (hTadj _ (hvan j u)).2.1]
  refine ⟨X, Y, fun j u ↦ Zc (τH j u), fun j u ↦ Zr.adjoint (ψb j u),
    compactIntervalSobolev_inclusion_injective (Jinc L) (hJ L),
    (Kb L).isIdempotentElem_starProjection.eq,
    hOp.trans hFacL, fun j f ↦ adjoint_comp_l2Convolution_ae Zc (H j) (CH j) (hCH j) f,
    fun j f ↦ l2Convolution_comp_apply_ae Zr (ψ j) (ψs j) (fun x ↦ rfl) (Cψ j) (hCψ j) f,
    fun j ↦ ⟨Zc.continuous.comp (continuous_toLp_compSubConstCLM (H j)),
      Zr.adjoint.continuous.comp (continuous_toLp_compSubConstCLM (ψs j))⟩, ?_, ?_, ?_, ?_⟩
  · -- Columns: the masked energy.
    intro j u
    exact sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_indicator τ hτ χ₀ Lf
      hLf hL0 (Llift L) hLL (Kb L) (Mρ (τH j u)) (hv j u)
  · -- Columns on the plateau: the leakage.
    intro j u hu₁ _
    let rc : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ u (uu j)
    let Gc : FlatW(s) := (M(χ₀) rc).toLp 2 νR(s)
    have hGc9 : (Gc : ℝ → ℂ) =ᵐ[volume] M(χ₀) rc :=
      ae_volume_of_ae_intervalSobolevMeasure (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hGc : (Gc : ℝ → ℂ) =ᵐ[volume] fun t ↦ H j (t - u) := by
      refine hGc9.trans ?_
      rw [hHu j]
      exact fourierMultiplier_criticalPhase_compSub_ae χ₀ Ur hUr (uu j) u
    have hrcc : HasCompactSupport rc := by
      have hcomp : (rc : ℝ → ℂ) = uu j ∘ Homeomorph.subRight u := rfl
      rw [hcomp]
      exact (huuc j).comp_homeomorph _
    have hrcs : tsupport rc ⊆ Ici (-Real.log B) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      have hx' : uu j (x - u) ≠ 0 := hx
      have habs : |x - u| ≤ Msupp := by
        by_contra hlt
        exact hx' (huuz j _ (not_le.mp hlt))
      rw [mem_Ici, hlogB]
      linarith [neg_abs_le (x - u)]
    have hGcK : Ls Gc ∈ Kb L := (hBand B hB).2 rc hrcc hrcs Gc hGc9
    exact sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_of_mem_indicator τ hτ
      χ₀ Lf hLf hL0 (Llift L) hLL Ls hLs (Kb L) (Mρ (τH j u)) (hv j u) Gc hGc hGcK
  · -- Rows: the bound normalized at the centre.
    intro j u
    beta_reduce
    rw [hrowEq j u]
    have hcs : HasCompactSupport (fun y ↦ bb y * star (ψ j (u - y))) := by
      have h₁ : HasCompactSupport (fun y ↦ ψ j (u - y)) := by
        have hshift : (fun y : ℝ ↦ ψ j (u - y)) =
            ψ j ∘ ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft u)) := by
          funext y
          simp [sub_eq_add_neg]
        rw [hshift]
        exact (hψc j).comp_homeomorph _
      exact (h₁.comp_left (star_zero _)).mul_left
    have hsm : ContDiff ℝ (∞ : ℕ∞ω) (fun y ↦ bb y * star (ψ j (u - y))) :=
      hbbS.mul (Complex.conjCLE.contDiff.comp
        (((ψ j).smooth ⊤).comp (contDiff_const.sub contDiff_id)))
    let φS : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hsm
    let G : FlatW(s) := (M(χ₀) φS).toLp 2 νR(s)
    have hG9 : (G : ℝ → ℂ) =ᵐ[volume] M(χ₀) φS :=
      ae_volume_of_ae_intervalSobolevMeasure (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hφS : (hφ j u).toLp _ = φS.toLp 2 :=
      Lp.ext ((hφ j u).coeFn_toLp.trans (SchwartzMap.coeFn_toLp φS 2 volume).symm)
    have hG : (G : ℝ → ℂ) =ᵐ[volume] (Ur.symm ((hφ j u).toLp _) : ℝ → ℂ) := by
      rw [hφS, reflected_symm_toLp_schwartz χ₀ Ur hUr φS]
      exact hG9.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
    have hφSs : tsupport φS ⊆ Ici (-Real.log B) := by
      refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
      by_contra hxn
      have hlt : x < -Real.log B := not_le.mp hxn
      apply hx
      change bb x * _ = 0
      rw [hbbA x (by rw [← hlogB]; exact hlt), zero_mul]
    have hGK : Ls G ∈ Kb L := (hBand B hB).2 φS hcs hφSs G hG9
    obtain ⟨hbbI, hbbV⟩ := integrable_and_integral_norm_deriv_reflectedMask_le_one (γ (path L))
    have hbb1 : ∀ y, ‖bb y‖ ≤ 1 := fun y ↦ by
      change ‖(Isolated.avgCutoff (γ (path L)) (Real.exp (-y)) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Isolated.avgCutoff_nonneg _ _)]
      exact Isolated.avgCutoff_le_one _ _
    have hbound := hCrow j u bb (hbbS.differentiable (by simp)) hbb1 hbbI hbbV (hφ j u) G hG
    rw [← hJeq L] at hbound
    have hle := norm_one_sub_starProjection_apply_le (Kb L)
      ((Jinc L).adjoint (Lr (Ur.symm ((hφ j u).toLp _))))
      ((((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ) : ℂ) • Ls G) ((Kb L).smul_mem _ hGK)
    calc ‖R' ((Jinc L).adjoint (Lr (Ur.symm ((hφ j u).toLp _))))‖ ^ 2
        ≤ ‖(Jinc L).adjoint (Lr (Ur.symm ((hφ j u).toLp _))) -
            (((intervalSobolevDensity 0 0 s u)⁻¹ : ℝ) : ℂ) • Ls G‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ Crow j * (1 + u ^ 2) ^ (-(s + 2) / 2) := hbound
      _ ≤ Cr * (1 + u ^ 2) ^ (-(s + 2) / 2) :=
          mul_le_mul_of_nonneg_right (hCr j) (by positivity)
  · -- Rows vanish to the left of the frequency cutoff.
    intro j u hu
    beta_reduce
    rw [hrowEq j u, toLp_reflectedRow_eq_zero_of_lt hbbA
      (fun x hx ↦ hψz j x (by rw [abs_of_neg (by linarith)]; linarith)) hu (hφ j u),
      map_zero, map_zero, map_zero, map_zero]

end Concrete

end RiemannMasullo
