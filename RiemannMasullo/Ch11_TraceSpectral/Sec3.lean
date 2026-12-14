module

public import RiemannMasullo.Ch11_TraceSpectral.Sec3_HeckeMultipliers
public import RiemannMasullo.ForMathlib.Analysis.Complex.RectangleInterpolation
public import RiemannMasullo.AppC_LCTVS.Sec3a_part2
public import RiemannMasullo.Ch10_HardySobolev.Sec3
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import RiemannMasullo.Ch11_TraceSpectral.Sec1
import RiemannMasullo.Ch11_TraceSpectral.Sec3_MellinDecay
import RiemannMasullo.Ch11_TraceSpectral.Sec3_ArchimedeanFlows
import RiemannMasullo.ForMathlib.Analysis.Fourier.SmoothWindow
import Mathlib.Analysis.Complex.Schwarz
import RiemannMasullo.ForMathlib.Analysis.Complex.HorizontalWindow
import RiemannMasullo.ForMathlib.Analysis.Fourier.PaleyWienerStrip
import RiemannMasullo.Ch10_HardySobolev.Sec3_Adjoint
import RiemannMasullo.Ch10_HardySobolev.Sec3_AdjointSymbols
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Holomorphic
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup
import RiemannMasullo.ForMathlib.Topology.Algebra.InfiniteSum.PolynomialCount
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

import all RiemannMasullo.Ch10_HardySobolev.Sec3

/-!
# Spectral nuclearity

Masullo, §11.3, pp. 595–602. Convolution acts on the spectral Sobolev quotients
from §11.2. The trace formulas use the strict boundary multiplicity from that
section and the integrated left-translation action from §10.3.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped BigOperators NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

private theorem liftQL_mkQ_aux {M N : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N] (S : Submodule ℂ M) (f : M →L[ℂ] N)
    (h : S ≤ f.ker) (v : M) : S.liftQL f h (S.mkQ v) = f v := by
  rw [Submodule.liftQL_apply]; rfl


variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" =>
  (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "W(" l ", " r ", " s ")" =>
  CompactIntervalSobolev μ𝔽 (fun g : C𝔽 ↦ Real.log ((ideleClassNorm F g).val : ℝ)) l r s
local notation "Θ(" a ", " hI ", " hs ")" => globalThetaSobolev_prev F a hI hs
local notation "Q(" a ", " hI ", " hs ")" => spectralSobolevQuotient F a hI hs
local notation "Qω(" a ", " hI ", " hs ", " ω ")" =>
  spectralSobolevIsotypeQuotient F a hI hs ω
local notation "ρ(" l ", " r ", " s ", " hI ", " hs ")" =>
  (hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs).comp (ideleClassNorm F).ker.subtype
local notation "Wω(" hI ", " hs ", " ω ")" => actionIsotype (ρ(_, _, _, hI, hs)) ω
local notation "testAction(" l ", " r ", " s ", " hI ", " hs ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 l r s hI hs
local notation "h₀" => le_rfl (a := (0 : ℝ))
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "hs₀(" hs ")" => le_of_lt (zero_lt_one.trans hs)
local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "order(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "mult(" χ ", " z ")" => (order(χ, z)).untop₀.toNat
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ :
  IsModulation m𝔽)
local notation "M(" φ ", " χ ", " z ")" => nuclearityTestMellin χ φ z

local notation "moment(" k ", " χ ", " z ", " q ")" =>
  (fun g : C𝔽 ↦ (k) g * ideleClassNormTwist (χ) (z) g * (logIdeleClassNorm F g : ℂ) ^ (q))
local notation "weight(" α ", " s ")" =>
  (fun g : C𝔽 ↦ max (Real.exp (-(α) * logIdeleClassNorm F g)) (Real.exp ((α) * logIdeleClassNorm F g)) *
    (1 + |logIdeleClassNorm F g|) ^ ((s) / 2))

-- Select the norm topology directly when using the locally convex nuclear ideal.
local instance instSpectralQuotientPolynormableSec3 (a : ℝ) {l r s : ℝ}
    (hI : l ≤ r) (hs : 0 ≤ s) : PolynormableSpace ℂ Q(a, hI, hs) :=
  (norm_withSeminorms ℂ Q(a, hI, hs)).toPolynormableSpace

section Convolution

variable (a : ℝ) {l r s : ℝ} (hI : l ≤ r) (hs : 0 ≤ s)

/-- A Pettis integral of translates of a vector in a closed invariant subspace of a
Hilbert space stays in that subspace, since every vector orthogonal to it kills the integrand. -/
private theorem hardySobolevTestAction_preserves_globalTheta_aux {X V : Type*}
    [Group X] [MeasurableSpace X] (μ : Measure X) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (K : Submodule ℂ V) (hK : IsClosed (K : Set V))
    (τ : X →* (V →L[ℂ] V)) (hτ : ∀ g, ∀ v ∈ K, τ g v ∈ K) {ψ : X → ℂ} {u b : V}
    (hu : u ∈ K) (hb : HasPettisIntegral (.positive μ) (fun g ↦ ψ g • τ g u) b) : b ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  rw [← K.orthogonal_orthogonal]
  intro w hw
  have hδ := congrArg
    (fun z : PettisWeakCompletion V ↦ (show Module.Dual ℂ (StrongDual ℂ V) from z)
      (innerSL ℂ w)) hb.2
  change innerSL ℂ w b = ∫ g, innerSL ℂ w (ψ g • τ g u) ∂μ at hδ
  rw [innerSL_apply_apply] at hδ
  rw [hδ]
  refine integral_eq_zero_of_ae (.of_forall fun g ↦ ?_)
  change innerSL ℂ w (ψ g • τ g u) = 0
  rw [innerSL_apply_apply]
  exact (K.mem_orthogonal' w).mp hw _ (K.smul_mem _ (hτ g u hu))

/-- Paper: §11.3, p. 596. Convolution with a
test preserves the closed weighted theta subspace, so it descends to the quotient. -/
theorem hardySobolevTestAction_preserves_globalTheta (φ : BruhatCompactSupport C𝔽) :
    Θ(a, hI, hs) ≤ ((Θ(a, hI, hs)).mkQL.comp (testAction(l, r, s, hI, hs) φ)).ker := by
  intro v hv
  have hinv := globalThetaSobolev_prev_translation_mem (F := F) a hI hs
  have hmem := hardySobolevTestAction_preserves_globalTheta_aux μ𝔽 (Θ(a, hI, hs))
    (Submodule.isClosed_topologicalClosure _) (hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs)
    hinv hv (bruhatRegularizedAction_apply μ𝔽 (hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs)
      (exists_hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs).choose_spec.2 φ v)
  exact (Submodule.Quotient.mk_eq_zero (Θ(a, hI, hs))).mpr hmem

/-- Paper: §11.3, p. 596. The spectral convolution
operator is the descended Hardy–Sobolev test action. -/
def spectralConvolution (φ : BruhatCompactSupport C𝔽) : Q(a, hI, hs) →L[ℂ] Q(a, hI, hs) :=
  (Θ(a, hI, hs)).liftQL ((Θ(a, hI, hs)).mkQL.comp (testAction(l, r, s, hI, hs) φ))
    (hardySobolevTestAction_preserves_globalTheta (F := F) a hI hs φ)

/-- Paper: §11.3, p. 596. On a representative,
spectral convolution takes the quotient class of its ambient convolution. -/
theorem spectralConvolution_mkQ (φ : BruhatCompactSupport C𝔽) (v : W(l, r, s)) :
    spectralConvolution (F := F) a hI hs φ ((Θ(a, hI, hs)).mkQ v) =
      (Θ(a, hI, hs)).mkQ (testAction(l, r, s, hI, hs) φ v) := by
  unfold spectralConvolution
  have h := (liftQL_mkQ_aux (Θ(a, hI, hs))
    ((Θ(a, hI, hs)).mkQL.comp (testAction(l, r, s, hI, hs) φ))
    (hardySobolevTestAction_preserves_globalTheta (F := F) a hI hs φ) v)
  with_reducible_and_instances exact h.trans (Submodule.mkQL_apply _ _)

open scoped UniformConvergenceCLM in
/-- Descending a linear family of operators through a fixed quotient is linear. -/
private theorem spectralConvolution_isLinear_aux {P M : Type*} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℂ M] {𝔖 : Set (Set M)} (S : Submodule ℂ M)
    (T : P →ₗ[ℂ] (M →Lᵤ[ℂ, 𝔖] M)) (h : ∀ p, S ≤ (S.mkQL.comp (T p)).ker) :
    IsLinearMap ℂ (fun p ↦ S.liftQL (S.mkQL.comp (T p)) (h p)) := by
  constructor
  · intro p q
    refine ContinuousLinearMap.coe_injective (Submodule.linearMap_qext S (LinearMap.ext fun x ↦ ?_))
    change S.mkQ (T (p + q) x) = S.mkQ (T p x) + S.mkQ (T q x)
    rw [← map_add, T.map_add]
    rfl
  · intro c p
    refine ContinuousLinearMap.coe_injective (Submodule.linearMap_qext S (LinearMap.ext fun x ↦ ?_))
    change S.mkQ (T (c • p) x) = c • S.mkQ (T p x)
    rw [← map_smul, T.map_smul]
    rfl

/-- Paper: §11.3, p. 596. The descended action
is complex linear in the test. -/
theorem spectralConvolution_isLinear :
    IsLinearMap ℂ (spectralConvolution (F := F) a hI hs) :=
  spectralConvolution_isLinear_aux (Θ(a, hI, hs)) (testAction(l, r, s, hI, hs))
    (hardySobolevTestAction_preserves_globalTheta (F := F) a hI hs)

/-- A continuous endomorphism commuting with the translation action intertwines the
two regularized vectors obtained from Pettis integrals of the corresponding orbits. -/
private theorem hardySobolevTestAction_preserves_spectralIsotype_aux {X V : Type*}
    [CommGroup X] [MeasurableSpace X] (μ : Measure X) [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [SeparatingDual ℂ V]
    (τ : X →* (V →L[ℂ] V)) {ψ : X → ℂ} (k : X) (u w : V) (hk : τ k u = w) {a b : V}
    (ha : HasPettisIntegral (.positive μ) (fun g ↦ ψ g • τ g u) a)
    (hb : HasPettisIntegral (.positive μ) (fun g ↦ ψ g • τ g w) b) : τ k a = b := by
  have ev {f : X → V} {v : V} (h : HasPettisIntegral (.positive μ) f v) (δ : StrongDual ℂ V) :
      δ v = ∫ g, δ (f g) ∂μ :=
    congrArg (fun z : PettisWeakCompletion V ↦ (show Module.Dual ℂ (StrongDual ℂ V) from z) δ) h.2
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun δ ↦ ?_
  have hδ := ev ha (δ.comp (τ k))
  rw [ContinuousLinearMap.comp_apply] at hδ
  rw [hδ, ev hb]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  change δ (τ k (ψ g • τ g u)) = δ (ψ g • τ g w)
  congr 1
  rw [(τ k).map_smul, ← hk]
  congr 1
  exact congrArg (fun T : V →L[ℂ] V ↦ T u)
    (show τ k * τ g = τ g * τ k by rw [← map_mul, ← map_mul, mul_comm])

/-- The regularized action of a commutative group commutes with its translations, so it
preserves every isotype of a restricted translation action. -/
private theorem hardySobolevTestAction_preserves_spectralIsotype_aux₂ {X V : Type*}
    [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [μ.IsHaarMeasure] [AddCommGroup V] [Module ℂ V] [UniformSpace V]
    [IsUniformAddGroup V] [PolynormableSpace ℂ V] [T2Space V] [CompleteSpace V]
    [SeparatingDual ℂ V] (τ : X →* (V →L[ℂ] V)) (hτ : Continuous (fun p : X × V ↦ τ p.1 p.2))
    (φ : BruhatCompactSupport X) (K : Subgroup X) (ω : PontryaginDual K) :
    ∀ v ∈ actionIsotype (τ.comp K.subtype) ω,
      bruhatRegularizedAction μ τ hτ φ v ∈ actionIsotype (τ.comp K.subtype) ω := by
  intro v hv
  rw [mem_actionIsotype] at hv ⊢
  intro k
  have h := hardySobolevTestAction_preserves_spectralIsotype_aux μ τ k.val v ((ω k : ℂ) • v)
    (hv k) (bruhatRegularizedAction_apply μ τ hτ φ v)
    (bruhatRegularizedAction_apply μ τ hτ φ ((ω k : ℂ) • v))
  change τ k.val (bruhatRegularizedAction μ τ hτ φ v) = _
  exact h.trans (map_smul (bruhatRegularizedAction μ τ hτ φ) _ _)

/-- Paper: Theorem 11.3.1.1, p. 597.
Convolution preserves the ambient norm-one isotype. -/
theorem hardySobolevTestAction_preserves_spectralIsotype (ω : PontryaginDual C₁)
    (φ : BruhatCompactSupport C𝔽) :
    ∀ v ∈ Wω(hI, hs, ω), testAction(l, r, s, hI, hs) φ v ∈ Wω(hI, hs, ω) :=
  hardySobolevTestAction_preserves_spectralIsotype_aux₂ μ𝔽
    (hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs)
    (exists_hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs).choose_spec.2 φ C₁ ω

local notation "Nω(" ω ")" => (Θ(a, hI, hs)).comap (Wω(hI, hs, ω)).subtype
local notation "Aω(" ω ", " φ ")" =>
  (ContinuousLinearMap.restrict (testAction(l, r, s, hI, hs) φ)
    (hardySobolevTestAction_preserves_spectralIsotype (F := F) hI hs ω φ))

/-- Paper: Theorem 11.3.1.1, p. 597.
Convolution preserves the theta intersection in each norm-one isotype. -/
theorem hardySobolevTestAction_preserves_spectralIsotypeTheta (ω : PontryaginDual C₁)
    (φ : BruhatCompactSupport C𝔽) :
    Nω(ω) ≤ ((Nω(ω)).mkQL.comp Aω(ω, φ)).ker := by
  intro v hv
  have hz := hardySobolevTestAction_preserves_globalTheta (F := F) a hI hs φ
    (show v.val ∈ Θ(a, hI, hs) from hv)
  have hout : testAction(l, r, s, hI, hs) φ v.val ∈ Θ(a, hI, hs) :=
    (Submodule.Quotient.mk_eq_zero (Θ(a, hI, hs))).mp hz
  apply (Submodule.Quotient.mk_eq_zero (Nω(ω))).mpr
  exact hout

/-- Paper: Theorem 11.3.1.1, p. 597.
The isotype operator descends ambient convolution restricted to that isotype. -/
def spectralIsotypeConvolution (ω : PontryaginDual C₁) (φ : BruhatCompactSupport C𝔽) :
    Qω(a, hI, hs, ω) →L[ℂ] Qω(a, hI, hs, ω) :=
  (Nω(ω)).liftQL ((Nω(ω)).mkQL.comp Aω(ω, φ))
    (hardySobolevTestAction_preserves_spectralIsotypeTheta (F := F) a hI hs ω φ)

/-- Paper: Theorem 11.3.1.1, p. 597.
On an isotypic representative the restricted operator takes the class of its convolution. -/
theorem spectralIsotypeConvolution_mkQ (ω : PontryaginDual C₁) (φ : BruhatCompactSupport C𝔽)
    (v : Wω(hI, hs, ω)) :
    spectralIsotypeConvolution (F := F) a hI hs ω φ ((Nω(ω)).mkQ v) =
      (Nω(ω)).mkQ (Aω(ω, φ) v) :=
  rfl

end Convolution

section FiniteSums

variable {ι Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Form a finite section
by summing the rank-one contributions of all jets belonging to the selected zeros.
The cluster estimates use these coordinate sums, and so does `Sec4b_Isolated`. -/
def spectralConvolutionFiniteSum (A : E →L[ℂ] E) (x : ι → E) (Λ : ι → StrongDual ℂ E)
    (K : Finset Z) (N : Z → ℕ) (jet : (z : Z) → Fin (N z) → ι) : E →L[ℂ] E :=
  ∑ z ∈ K, ∑ m : Fin (N z), ((Λ (jet z m)).comp A).smulRight (x (jet z m))

end FiniteSums

section TraceNormLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Trace-norm Cauchy tails for a rectangular
family of finite-rank operators in Sec4b. A trace-class witness gives the difference
its actual trace norm. -/
def SpectralRectanglesTraceCauchy (B : ℕ × ℕ → H →L[ℂ] H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ i : ℕ × ℕ, ∀ j k, i ≤ j → i ≤ k →
    ∃ T : nuclearEndomorphisms H, T.val = B j - B k ∧ traceNorm T < ε

private theorem spectralConvolutionFiniteSum_limit_of_traceCauchy_nonneg
    (T : H →L[ℂ] H) (n : ℕ) : 0 ≤ approximationNumber T n :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

private theorem spectralConvolutionFiniteSum_limit_of_traceCauchy_bound
    (T : nuclearEndomorphisms H) (s : Finset ℕ) :
    ∑ n ∈ s, approximationNumber T.val n ≤ traceNorm T := by
  have hmem := (mem_traceClassOperators_iff_isNuclearOperator T.val).2 T.property
  have hsum : Summable (approximationNumber T.val) := by simpa using hmem.2
  have ht := schattenNorm_one_eq_traceNorm T
  simp only [schattenNorm, Real.rpow_one, div_one] at ht
  rw [← ht]
  exact hsum.sum_le_tsum s (fun n _ ↦ spectralConvolutionFiniteSum_limit_of_traceCauchy_nonneg T.val n)

end TraceNormLimits

/-- Paper: Notation 11.2.1.1, p. 592. Compactly supported Bruhat tests have
an integrable Fourier–Mellin pairing at every norm twist. The pairing is
the unweighted integral against the twisted base character. -/
theorem spectralConvolution_mellin_integrable (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C𝔽) (z : ℂ) :
    Integrable (fun g ↦ φ.val g * ideleClassNormTwist (F := F) χ z g) μ𝔽 ∧
      M(φ, χ, z) = ∫ g, φ.val g * ideleClassNormTwist (F := F) χ z g ∂μ𝔽 := by
  exact ⟨(nuclearityTestMellin_integrable χ φ).1 z, rfl⟩

section SobolevTwist

open scoped ENNReal

private theorem spectralSobolev_weightedLp_ext {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : X → ℝ≥0∞} {f g : Lp ℂ 2 (μ.withDensity d)} (h : (f : X → ℂ) =ᵐ[μ] g) :
    f = g :=
  Lp.ext ((withDensity_absolutelyContinuous μ d).ae_eq h)

/-- A positive multiplier that transfers the squared density transfers the weighted L² norm. -/
private theorem spectralSobolev_weightedLp_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q c : X → ℝ} (hp : Measurable p) (hq : Measurable q) (hc : Measurable c)
    (hp₀ : ∀ x, 0 < p x) (hq₀ : ∀ x, 0 < q x) (hc₀ : ∀ x, 0 < c x)
    (he : ∀ x, c x ^ 2 * q x = p x) :
    ∃ T : Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) →ₗᵢ[ℂ]
        Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (q x)),
      ∀ f, (T f : X → ℂ) =ᵐ[μ] fun x ↦ (c x : ℂ) * f x := by
  let νp := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  let νq := μ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hap : μ ≪ νp := withDensity_absolutelyContinuous' hp.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hp₀ x)).ne')
  have haq : μ ≪ νq := withDensity_absolutelyContinuous' hq.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hq₀ x)).ne')
  let u (f : Lp ℂ 2 νp) (x : X) := (c x : ℂ) * f x
  have hsq (f : Lp ℂ 2 νp) (x : X) : ‖u f x‖ ^ 2 * q x = ‖f x‖ ^ 2 * p x := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc₀ x).le, mul_pow,
      mul_comm (c x ^ 2), mul_assoc, he]
  have hmem (f : Lp ℂ 2 νp) : MemLp (u f) 2 νq := by
    have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    have hi := (integrable_withDensity_iff hp.ennreal_ofReal
      (.of_forall fun x ↦ ENNReal.ofReal_lt_top)).1 hf
    apply (memLp_two_iff_integrable_sq_norm
      ((Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).mono_ac
          (withDensity_absolutelyContinuous μ _ |>.trans hap)))).2
    apply (integrable_withDensity_iff hq.ennreal_ofReal
      (.of_forall fun x ↦ ENNReal.ofReal_lt_top)).2
    exact hi.congr (.of_forall fun x ↦ by
      simp only [ENNReal.toReal_ofReal (hp₀ x).le, ENNReal.toReal_ofReal (hq₀ x).le]
      exact (hsq f x).symm)
  let S (f : Lp ℂ 2 νp) := (hmem f).toLp (u f)
  have hS (f : Lp ℂ 2 νp) : (S f : X → ℂ) =ᵐ[μ] u f := haq.ae_eq (hmem f).coeFn_toLp
  have normFormula {d : X → ℝ} (hd : Measurable d) (hd₀ : ∀ x, 0 ≤ d x)
      (f : Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (d x))) :
      ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 * d x ∂μ) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (x := f)]
    refine congrArg Real.sqrt ?_
    rw [L2.inner_def (f := f) (g := f), ← integral_re (L2.integrable_inner f f)]
    simp_rw [inner_self_eq_norm_sq]
    rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hd₀ x), mul_comm])
  let T : Lp ℂ 2 νp →ₗᵢ[ℂ] Lp ℂ 2 νq :=
    { toFun := S
      map_add' := fun f g ↦ spectralSobolev_weightedLp_ext (by
        filter_upwards [hS (f + g), hS f, hS g, hap.ae_eq (Lp.coeFn_add f g),
          haq.ae_eq (Lp.coeFn_add (S f) (S g))] with x hfg hf hg hx hsum
        simp only [hfg, hsum, u, Pi.add_apply, hx, hf, hg, mul_add])
      map_smul' := fun z f ↦ spectralSobolev_weightedLp_ext (by
        filter_upwards [hS (z • f), hS f, hap.ae_eq (Lp.coeFn_smul z f),
          haq.ae_eq (Lp.coeFn_smul z (S f))] with x hzf hf hx hsmul
        simp only [RingHom.id_apply, hzf, hsmul, u, Pi.smul_apply, hx, hf, smul_eq_mul, mul_left_comm])
      norm_map' := fun f ↦ by
        rw [normFormula hq (fun x ↦ (hq₀ x).le), normFormula hp (fun x ↦ (hp₀ x).le)]
        apply congrArg Real.sqrt
        apply integral_congr_ae
        filter_upwards [hS f] with x hx
        change ‖S f x‖ ^ 2 * q x = ‖f x‖ ^ 2 * p x
        rw [hx, hsq] }
  exact ⟨T, hS⟩

private theorem spectralSobolev_twist_density (a l r s x : ℝ) :
    Real.exp (a * x) ^ 2 * intervalSobolevDensity l r s x =
      intervalSobolevDensity (a + l) (a + r) s x := by
  have h (b : ℝ) : Real.exp (a * x) ^ 2 * Real.exp (2 * b * x) =
      Real.exp (2 * (a + b) * x) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [intervalSobolevDensity, ← mul_assoc,
    mul_max_of_nonneg _ _ (sq_nonneg (Real.exp (a * x))), h]

private theorem spectralSobolev_twist_weight (a : ℝ) (f : C𝔽 → ℂ) (g : C𝔽) :
    modulationWeight m𝔽 a f g = (Real.exp (a * logIdeleClassNorm F g) : ℂ) * f g := by
  change ((((ideleClassNorm F g).val : ℝ) ^ a : ℝ) : ℂ) * f g = _
  rw [Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)), mul_comm _ a]

private theorem spectralSobolev_twist_log_mul (g x : C𝔽) :
    logIdeleClassNorm F (g * x) = logIdeleClassNorm F g + logIdeleClassNorm F x := by
  simp only [logIdeleClassNorm, map_mul, Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (NNReal.coe_ne_zero.2 (ideleClassNorm F g).ne_zero)
    (NNReal.coe_ne_zero.2 (ideleClassNorm F x).ne_zero)

/-- The exponential multiplier conjugates scalar convolution on representatives. -/
private theorem spectralSobolev_twist_convolution (a : ℝ) {f f' φ ψ : C𝔽 → ℂ}
    (hf : f' =ᵐ[μ𝔽] fun g ↦ (Real.exp (a * logIdeleClassNorm F g) : ℂ) * f g)
    (hψ : ∀ g, ψ g = (Real.exp (-a * logIdeleClassNorm F g) : ℂ) * φ g)
    (x : C𝔽) :
    lcaConvolution μ𝔽 φ f' x = (Real.exp (a * logIdeleClassNorm F x) : ℂ) *
      lcaConvolution μ𝔽 ψ f x := by
  let e (b : ℝ) (g : C𝔽) := (Real.exp (b * logIdeleClassNorm F g) : ℂ)
  change (∫ g, φ g * f' (g⁻¹ * x) ∂μ𝔽) =
    e a x * ∫ g, ψ g * f (g⁻¹ * x) ∂μ𝔽
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hp := (measurePreserving_mul_right μ𝔽 x).comp (Measure.measurePreserving_inv μ𝔽)
  filter_upwards [hp.quasiMeasurePreserving.ae_eq_comp hf] with g hg
  change f' (g⁻¹ * x) = e a (g⁻¹ * x) * f (g⁻¹ * x) at hg
  have hm : e a x * e (-a) g = e a (g⁻¹ * x) := by
    have hl := spectralSobolev_twist_log_mul g (g⁻¹ * x)
    rw [mul_inv_cancel_left] at hl
    dsimp only [e]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    rw [show logIdeleClassNorm F x = logIdeleClassNorm F g + logIdeleClassNorm F (g⁻¹ * x) from hl]
    ring
  rw [hg, hψ]
  linear_combination -(φ g * f (g⁻¹ * x)) * hm

/-- Transport the test action using its scalar convolution formula. -/
private theorem spectralSobolev_twist_action (a : ℝ) {l r s : ℝ}
    (hI : l ≤ r) (hJ : a + l ≤ a + r) (hs : 0 ≤ s)
    (T : W(a + l, a + r, s) ≃ₗᵢ[ℂ] W(l, r, s))
    (hT : ∀ f, (T f : C𝔽 → ℂ) =ᵐ[μ𝔽]
      fun g ↦ (Real.exp (a * logIdeleClassNorm F g) : ℂ) * f g)
    (φ ψ : BruhatCompactSupport C𝔽)
    (hψ : ∀ g, ψ.val g = (Real.exp (-a * logIdeleClassNorm F g) : ℂ) * φ.val g) :
    ∀ f, T.symm (testAction(l, r, s, hI, hs) φ (T f)) =
      testAction(a + l, a + r, s, hJ, hs) ψ f := by
  intro f
  let e (x : C𝔽) := (Real.exp (a * logIdeleClassNorm F x) : ℂ)
  apply T.injective
  rw [T.apply_symm_apply]
  apply spectralSobolev_weightedLp_ext
  filter_upwards [hardySobolevTestAction_apply μ𝔽 m𝔽 l r s hI hs φ (T f),
    hT (testAction(a + l, a + r, s, hJ, hs) ψ f),
    hardySobolevTestAction_apply μ𝔽 m𝔽 (a + l) (a + r) s hJ hs ψ f] with x hx hx' hy
  change (testAction(l, r, s, hI, hs) φ (T f)) x =
    (T (testAction(a + l, a + r, s, hJ, hs) ψ f)) x
  exact hx.trans ((spectralSobolev_twist_convolution a (hT f) hψ x).trans
    ((congrArg (e x * ·) hy.symm).trans hx'.symm))

/-- Paper: §11.3, p. 596. Multiplication by the norm to the power a carries the
shifted Hilbert weight and theta closure to the unshifted weight and twisted closure.
Conjugating convolution twists the test by the opposite power and shifts its Mellin argument. -/
theorem spectralSobolev_twist_isometry (a : ℝ) {l r s : ℝ} (hI : l ≤ r) (hs : 0 ≤ s) :
    let hJ : a + l ≤ a + r := add_le_add le_rfl hI
    ∃ T : W(a + l, a + r, s) ≃ₗᵢ[ℂ] W(l, r, s),
      (∀ f, ∀ᵐ g ∂μ𝔽, (T f) g = (Real.exp (a * logIdeleClassNorm F g) : ℂ) * f g) ∧
      (∀ f, f ∈ Θ(0, hJ, hs) ↔ T f ∈ Θ(a, hI, hs)) ∧
      ∀ φ : BruhatCompactSupport C𝔽, ∃ ψ : BruhatCompactSupport C𝔽,
        (∀ g, ψ.val g = (Real.exp (-a * logIdeleClassNorm F g) : ℂ) * φ.val g) ∧
        (∀ f, T.symm (testAction(l, r, s, hI, hs) φ (T f)) =
          testAction(a + l, a + r, s, hJ, hs) ψ f) ∧
        ∀ (χ : PontryaginDual C𝔽) (z : ℂ), M(ψ, χ, z) = M(φ, χ, z - (a : ℂ)) := by
  intro hJ
  let L := logIdeleClassNorm F
  let d (b c : ℝ) := fun g : C𝔽 ↦ intervalSobolevDensity b c s (L g)
  let e (b : ℝ) (g : C𝔽) := (Real.exp (b * L g) : ℂ)
  have hlog : Continuous L := continuous_logModule' m𝔽
  have hd (b c : ℝ) : Measurable (d b c) :=
    ((continuous_intervalSobolevDensity b c s).comp hlog).measurable
  have hd₀ (b c : ℝ) (g : C𝔽) : 0 < d b c g := intervalSobolevDensity_pos' b c s (L g)
  have he (b : ℝ) : Measurable (fun g : C𝔽 ↦ Real.exp (b * L g)) :=
    (Real.continuous_exp.comp (continuous_const.mul hlog)).measurable
  have hcancel (g : C𝔽) : e a g * e (-a) g = 1 := by
    dsimp only [e]
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one]
  obtain ⟨P, hP⟩ := spectralSobolev_weightedLp_mul μ𝔽
    (hd (a + l) (a + r)) (hd l r) (he a) (hd₀ _ _) (hd₀ _ _) (fun _ ↦ Real.exp_pos _)
    (fun g ↦ spectralSobolev_twist_density a l r s (L g))
  obtain ⟨R, hR⟩ := spectralSobolev_weightedLp_mul μ𝔽
    (hd l r) (hd (a + l) (a + r)) (he (-a)) (hd₀ _ _) (hd₀ _ _) (fun _ ↦ Real.exp_pos _)
    (fun g ↦ by
      dsimp only [d]
      rw [← spectralSobolev_twist_density a l r s, ← mul_assoc, ← mul_pow,
        ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_pow, one_mul])
  let T : W(a + l, a + r, s) ≃ₗᵢ[ℂ] W(l, r, s) := LinearIsometryEquiv.ofSurjective P (by
    intro f
    refine ⟨R f, spectralSobolev_weightedLp_ext ?_⟩
    filter_upwards [hP (R f), hR f] with g hg hg'
    change _ = e a g * R f g at hg
    change _ = e (-a) g * f g at hg'
    rw [hg, hg', ← mul_assoc, hcancel, one_mul])
  have hT (f : W(a + l, a + r, s)) : (T f : C𝔽 → ℂ) =ᵐ[μ𝔽] fun g ↦ e a g * f g := hP f
  refine ⟨T, hT, ?_, ?_⟩
  · let E₀ := (existsUnique_globalThetaSobolevEmbedding_prev (F := F)
      0 (a + l) (a + r) s hJ hs).exists
    let E₁ := (existsUnique_globalThetaSobolevEmbedding_prev (F := F) a l r s hI hs).exists
    have hE (f : GlobalPolarFreeThetaSpace F) : T (E₀.choose f) = E₁.choose f := by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ f
      apply spectralSobolev_weightedLp_ext
      filter_upwards [hT (E₀.choose (Submodule.Quotient.mk u)), E₀.choose_spec.2 u,
        E₁.choose_spec.2 u] with g hg hg₀ hg₁
      rw [hg, hg₀, hg₁, modulationWeight_zero, spectralSobolev_twist_weight]
    have himage : T '' range E₀.choose = range E₁.choose := by
      rw [← Set.range_comp]
      exact congrArg range (funext hE)
    intro f
    rw [mem_globalThetaSobolev_prev_iff, mem_globalThetaSobolev_prev_iff]
    change f ∈ closure (range E₀.choose) ↔ T f ∈ closure (range E₁.choose)
    have hc : T '' closure (range E₀.choose) = closure (T '' range E₀.choose) :=
      T.toHomeomorph.image_closure _
    rw [← himage, ← hc]
    exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨y, hy, hyf⟩ ↦ T.injective hyf ▸ hy⟩
  · intro φ
    let u := modulationWeight m𝔽 (-a) φ.val
    have hu : u ∈ schwartzBruhatSubmodule C𝔽 := by
      have h := bruhatCompactSupport_le_modulatedExponentialDecay m𝔽 univ hm𝔽
        (fun t ↦ ⟨QuotientGroup.mk (canonicalIdeleNormSection F t),
          canonicalIdeleNormSection_rightInverse F t⟩) φ.property
      exact modulationWeight_mem_schwartzBruhat m𝔽 univ ⟨-a, mem_univ _⟩ ⟨φ.val, h⟩
    let ψ : BruhatCompactSupport C𝔽 :=
      ⟨u, (mem_bruhatSmoothSubmodule_iff _).2 (schwartzBruhat_isBruhatSmooth ⟨u, hu⟩),
        show HasCompactSupport u from φ.property.2.mul_left⟩
    have hψ (g : C𝔽) : ψ.val g = e (-a) g * φ.val g :=
      spectralSobolev_twist_weight (-a) φ.val g
    refine ⟨ψ, hψ, ?_, ?_⟩
    · exact spectralSobolev_twist_action a hI hJ hs T hT φ ψ hψ
    · intro χ z
      rw [(spectralConvolution_mellin_integrable ψ χ z).2,
        (spectralConvolution_mellin_integrable φ χ (z - (a : ℂ))).2]
      apply integral_congr_ae (.of_forall fun g ↦ ?_)
      have hχ (w : ℂ) : ideleClassNormTwist χ w g =
          (χ g : ℂ) * Complex.exp (w * (L g : ℂ)) := by
        have hp : 0 < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
        change (χ g : ℂ) * (((ideleClassNorm F g).val : ℝ) : ℂ) ^ w = _
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hp.ne'),
          ← Complex.ofReal_log hp.le, mul_comm w]
      rw [hψ, hχ, hχ]
      dsimp only [e]
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
      rw [show Complex.exp ((z - (a : ℂ)) * (L g : ℂ)) =
          Complex.exp ((-a : ℂ) * (L g : ℂ)) * Complex.exp (z * (L g : ℂ)) by
        rw [← Complex.exp_add]
        congr 1
        ring]
      ring

end SobolevTwist

/-- Paper: Theorem 11.3.2.1, p. 599. The multiplier for one rectangle integrates
the test transform against the Gaussian times the divided difference of the finite
Hecke factor. The two vertical sides have original real parts −1/4 and 2. -/
def spectralStripRectangleMultiplier (a : ℝ) (χ : PontryaginDual C𝔽)
    (φ : BruhatCompactSupport C𝔽) (lo hi : ℝ) (z : ℂ) : ℂ :=
  rectInterpolant (fun v ↦ Complex.exp ((z - v) ^ 2) * M(φ, χ, v))
    (spectralFiniteHeckeFactor χ a) (-1 / 4 - a) (2 - a) lo hi z

section RectangleJets

open Complex
open scoped Interval Real

private theorem spectralStripRectangleMultiplier_mellin_entire (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C𝔽) : Differentiable ℂ (nuclearityTestMellin χ φ) := by
  let n (g : C𝔽) := ((ideleClassNorm F g).val : ℝ)
  let f (g : C𝔽) := φ.val g * (χ g : ℂ)
  have hn : Continuous n :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (m𝔽).continuous)
  have heq (z : ℂ) (g : C𝔽) :
      f g * (n g : ℂ) ^ z = φ.val g * ideleClassNormTwist χ z g :=
    mul_assoc _ _ _
  have ha := analyticOnNhd_integral_mul_cpow_of_integrable μ𝔽 f n hn.measurable
    (fun g ↦ NNReal.coe_pos.mpr (Units.zero_lt _)) isOpen_univ
    (fun z _ ↦ by simpa only [heq] using (spectralConvolution_mellin_integrable φ χ z).1)
  have hm : nuclearityTestMellin χ φ = fun z ↦ ∫ g, f g * (n g : ℂ) ^ z ∂μ𝔽 := by
    funext z
    rw [(spectralConvolution_mellin_integrable φ χ z).2]
    exact integral_congr_ae (.of_forall fun g ↦ (heq z g).symm)
  rw [hm]
  exact fun z ↦ (ha z (by simp)).differentiableAt

private theorem spectralStripRectangleMultiplier_factor_order (a : ℝ)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) (ω : PontryaginDual C₁) :
    let χ := spectralSectionLift τ hτ ω
    let D := spectralFiniteHeckeFactor χ a
    Differentiable ℂ D ∧ ∀ z : ℂ, (mult(χ, (a : ℂ) + z) : ℕ∞) ≤ analyticOrderAt D z := by
  classical
  intro χ D
  let U := spectralFiniteHeckeFactor χ 0
  let p (z : ℂ) := if ω = 1 then z - 1 else 1
  let A (z : ℂ) := p z * (heckeGammaFactor χ z)⁻¹
  let Λ := continuedCompletedHeckeL χ
  have hU : Differentiable ℂ U := by
    change Differentiable ℂ (fun z ↦ (archRegularizedFiniteHeckeL χ
      ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
      (canonicalIdeleNormSection_rightInverse F)).val (↑(0 : ℝ) + z))
    simp only [ofReal_zero, zero_add]
    exact (archRegularizedFiniteHeckeL χ _ _).property
  have hA : Differentiable ℂ A := by
    have hp : Differentiable ℂ p := by
      by_cases ho : ω = 1
      · simpa only [p, ite_eq_left ho, id_eq] using (differentiable_id.sub_const (1 : ℂ))
      · simpa only [p, ite_eq_right ho] using (differentiable_const (1 : ℂ))
    exact hp.mul (differentiable_inv_heckeGammaFactor χ)
  obtain ⟨hΛ, hseries⟩ := continuedCompletedHeckeL_spec χ
  have hm : MeromorphicOn (A * Λ) univ :=
    fun z hz ↦ (hA.analyticAt z).meromorphicAt.mul (hΛ hz).meromorphicAt
  have hnormal : MeromorphicNFOn U univ :=
    fun z _ ↦ (hU.analyticAt z).meromorphicNFAt
  have hEq : U = toMeromorphicNFOn (A * Λ) univ := by
    rw [← toMeromorphicNFOn_eq_self.mpr hnormal]
    apply heckeEulerProductOutside_eq_finite_nf_eq _ _ hnormal.meromorphicOn hm
    intro z hz
    have hu := spectralFiniteHeckeFactor_euler τ hτ ω 0 z (by simpa using hz)
    change U z = A z * Λ z
    rw [show U z = p z * finiteHeckeL χ ⟨z, hz⟩ by simpa only [χ, p, ofReal_zero, zero_add] using hu]
    rw [show Λ z = heckeGammaFactor χ z * finiteHeckeL χ ⟨z, hz⟩ from hseries ⟨z, hz⟩]
    dsimp only [A]
    rw [mul_assoc, inv_mul_cancel_left₀ (heckeGammaFactor_ne_zero_of_re_pos χ (zero_lt_one.trans hz))]
  have hD_eq : D = U ∘ (fun z : ℂ ↦ z + (a : ℂ)) := by
    funext z
    simp only [D, U, spectralFiniteHeckeFactor, Function.comp_apply, ofReal_zero, zero_add]
    rw [add_comm]
  refine ⟨hD_eq ▸ hU.comp (differentiable_id.add_const (a : ℂ)), fun z ↦ ?_⟩
  have hd : Differentiable ℂ D := hD_eq ▸ hU.comp (differentiable_id.add_const (a : ℂ))
  have horder : order(χ, (a : ℂ) + z) ≤ meromorphicOrderAt D z := by
    rw [hD_eq, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
      add_comm z, hEq, meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ _),
      meromorphicOrderAt_mul (hA.analyticAt _).meromorphicAt (hΛ (mem_univ _)).meromorphicAt]
    exact le_add_of_nonneg_left (hA.analyticAt _).meromorphicOrderAt_nonneg
  rw [(hd.analyticAt z).meromorphicOrderAt_eq] at horder
  generalize analyticOrderAt D z = m at horder ⊢
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    rw [ENat.map_natCast] at horder
    have h := WithTop.untop₀_le_untop₀ (WithTop.coe_ne_top : ((n : ℤ) : WithTop ℤ) ≠ ⊤) horder
    exact_mod_cast Int.toNat_le.mpr (show (order(χ, (a : ℂ) + z)).untop₀ ≤ (n : ℤ) by simpa using h)

private theorem spectralStripRectangleMultiplier_contour_differentiable
    {V : Set ℂ} (hV : IsOpen V) {P : ℂ → ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hc : ContinuousOn (Function.uncurry P) (V ×ˢ rectBoundary x₁ x₂ y₁ y₂))
    (hd : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, DifferentiableOn ℂ (fun u ↦ P u w) V) :
    DifferentiableOn ℂ (fun u ↦ (2 * π * I)⁻¹ *
      rectangleIntegral (P u) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) V := by
  have hside (γ : ℝ → ℂ) (hγ : Continuous γ) (a b : ℝ) (hab : a ≤ b)
      (hmem : ∀ t ∈ Icc a b, γ t ∈ rectBoundary x₁ x₂ y₁ y₂) :
      DifferentiableOn ℂ (fun u ↦ ∫ t in a..b, P u (γ t)) V :=
    differentiableOn_intervalIntegral_of_continuousOn hV (F := fun u t ↦ P u (γ t)) hab
      (hc.comp (continuous_fst.prodMk (hγ.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, hmem p.2 hp.2⟩)) (fun t ht ↦ hd _ (hmem t ht))
  have h1 := hside (fun x : ℝ ↦ (x : ℂ) + y₁ * I) (by fun_prop) x₁ x₂ hx fun t ht ↦
    mem_rectBoundary_horizontal ht (Or.inl rfl)
  have h2 := hside (fun x : ℝ ↦ (x : ℂ) + y₂ * I) (by fun_prop) x₁ x₂ hx fun t ht ↦
    mem_rectBoundary_horizontal ht (Or.inr rfl)
  have h3 := hside (fun y : ℝ ↦ (x₂ : ℂ) + y * I) (by fun_prop) y₁ y₂ hy fun t ht ↦
    mem_rectBoundary_vertical ht (Or.inr rfl)
  have h4 := hside (fun y : ℝ ↦ (x₁ : ℂ) + y * I) (by fun_prop) y₁ y₂ hy fun t ht ↦
    mem_rectBoundary_vertical ht (Or.inl rfl)
  simp only [rectangleIntegral_mk]
  exact (((h1.sub h2).add (h3.const_mul I)).sub (h4.const_mul I)).const_mul _

/-- Every point of the contour lies in the closed rectangle. -/
private theorem spectralRectangle_boundary_subset {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    rectBoundary x₁ x₂ y₁ y₂ ⊆ (re ⁻¹' Icc x₁ x₂ ∩ im ⁻¹' Icc y₁ y₂) := by
  intro u hu
  rcases mem_rectBoundary_iff.mp hu with ⟨h, h₁ | h₂⟩ | ⟨h, h₁ | h₂⟩
  · exact ⟨h, ⟨h₁.ge, h₁.le.trans hy⟩⟩
  · exact ⟨h, ⟨hy.trans h₂.ge, h₂.le⟩⟩
  · exact ⟨⟨h₁.ge, h₁.le.trans hx⟩, h⟩
  · exact ⟨⟨hx.trans h₂.ge, h₂.le⟩, h⟩

private theorem spectralRectangle_boundary_compact {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : IsCompact (rectBoundary x₁ x₂ y₁ y₂) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  exact ⟨isClosed_rectBoundary _ _ _ _,
    ((Metric.isBounded_Icc x₁ x₂).reProdIm (Metric.isBounded_Icc y₁ y₂)).subset
      (spectralRectangle_boundary_subset hx hy)⟩

private theorem spectralRectangle_explicitRemainder_differentiable
    {P : ℂ → ℂ → ℂ} {θ : ℂ → ℂ} (hθ : Continuous θ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hne : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, θ w ≠ 0)
    (hc : Continuous (Function.uncurry P)) (hd : ∀ w, Differentiable ℂ (fun u ↦ P u w)) :
    DifferentiableOn ℂ (fun u ↦ (2 * π * I)⁻¹ * rectangleIntegral
      (fun w ↦ P u w / (θ w * (w - u))) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) (rectBoundary x₁ x₂ y₁ y₂)ᶜ := by
  let B := rectBoundary x₁ x₂ y₁ y₂
  have hB : IsOpen Bᶜ := (isClosed_rectBoundary _ _ _ _).isOpen_compl
  have hden (u w : ℂ) (hu : u ∉ B) (hw : w ∈ B) : θ w * (w - u) ≠ 0 :=
    mul_ne_zero (hne w hw) (sub_ne_zero.mpr fun h ↦ hu (h ▸ hw))
  refine spectralStripRectangleMultiplier_contour_differentiable hB hx hy
    (P := fun u w ↦ P u w / (θ w * (w - u))) ?_ fun w hw ↦ ?_
  · exact hc.continuousOn.div
      (((hθ.comp continuous_snd).mul (continuous_snd.sub continuous_fst)).continuousOn)
      (fun p hp ↦ hden p.1 p.2 hp.1 hp.2)
  · have hsub : Differentiable ℂ (fun u : ℂ ↦ w - u) := (differentiable_const w).sub differentiable_id
    have hm := hsub.const_mul (θ w)
    exact (hd w).differentiableOn.div hm.differentiableOn fun u hu ↦ hden u w hu hw

/-- Off the contour the explicit divided difference splits into a Cauchy integral
and the divisor times the remainder integral. -/
private theorem spectralRectangle_dividedDifference_off_boundary {Φ θ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hθ : Differentiable ℂ θ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hne : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, θ w ≠ 0)
    {u : ℂ} (hu : u ∉ rectBoundary x₁ x₂ y₁ y₂) :
    (2 * π * I)⁻¹ *
      rectangleIntegral (fun w ↦ Φ w * dslope θ w u / θ w) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ =
      (2 * π * I)⁻¹ * (Φ u * rectangleIntegral (fun w ↦ (w - u)⁻¹) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) -
      θ u * ((2 * π * I)⁻¹ *
        rectangleIntegral (fun w ↦ Φ w / (θ w * (w - u))) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) := by
  have hwu (w : ℂ) (hw : w ∈ rectBoundary x₁ x₂ y₁ y₂) : w - u ≠ 0 := fun h0 ↦
    hu (sub_eq_zero.mp h0 ▸ hw)
  have hcongr : EqOn (fun w ↦ Φ w * dslope θ w u / θ w)
      (fun w ↦ Φ w / (w - u) - θ u * (Φ w / (θ w * (w - u)))) (rectBoundary x₁ x₂ y₁ y₂) := by
    intro w hw
    have h1 : u ≠ w := fun h ↦ hwu w hw (sub_eq_zero.mpr h.symm)
    have h2 := hwu w hw
    have h3 := hne w hw
    have h4 : u - w ≠ 0 := sub_ne_zero.mpr h1
    change Φ w * dslope θ w u / θ w = Φ w / (w - u) - θ u * (Φ w / (θ w * (w - u)))
    rw [dslope_of_ne _ h1, slope_def_field]
    field_simp
    ring
  have hc1 : ContinuousOn (fun w ↦ Φ w / (w - u)) (rectBoundary x₁ x₂ y₁ y₂) := fun w hw ↦
    (hΦ.continuous.continuousAt.div (continuousAt_id.sub continuousAt_const)
      (hwu w hw)).continuousWithinAt
  have hc2 : ContinuousOn (fun w ↦ Φ w / (θ w * (w - u))) (rectBoundary x₁ x₂ y₁ y₂) :=
    fun w hw ↦ (hΦ.continuous.continuousAt.div (hθ.continuous.continuousAt.mul
      (continuousAt_id.sub continuousAt_const)) (mul_ne_zero (hne w hw)
      (hwu w hw))).continuousWithinAt
  rw [rectangleIntegral_congr_of_eqOn_rectBoundary hx hy hcongr,
    rectangleIntegral_sub_const_mul hx hy hc1 hc2, rectangleIntegral_div_sub hΦ hx hy hu]
  ring

/-- The two Cauchy remainders tend to zero at infinity by the same boundary estimate. -/
private theorem spectralRectangle_remainders_tendsto {Φ θ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hθ : Differentiable ℂ θ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hne : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, θ w ≠ 0) :
    Tendsto (rectCauchyRemainder Φ θ x₁ x₂ y₁ y₂) (cocompact ℂ) (𝓝 0) ∧
    Tendsto (fun u ↦ (2 * π * I)⁻¹ * rectangleIntegral
      (fun w ↦ Φ w / (θ w * (w - u))) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩) (cocompact ℂ) (𝓝 0) := by
  let B := rectBoundary x₁ x₂ y₁ y₂
  have hc : IsCompact B := spectralRectangle_boundary_compact hx hy
  obtain ⟨M, hM₀, hM⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hΦ.continuous.continuousOn.div hθ.continuous.continuousOn hne)
  let L := (x₂ - x₁) + (y₂ - y₁)
  have hlim : Tendsto (fun u : ℂ ↦ ‖u‖⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  have hfar : ∀ᶠ u : ℂ in cocompact ℂ, 2 * M + 1 ≤ ‖u‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  have hkernel (u : ℂ) (hu : 2 * M + 1 ≤ ‖u‖) (w : ℂ) (hw : w ∈ B) :
      ‖Φ w / (θ w * (w - u))‖ ≤ 2 * max C 0 * ‖u‖⁻¹ := by
    have hp : 0 < ‖u‖ := by linarith
    have hden : ‖u‖ / 2 ≤ ‖w - u‖ := by
      have ht'' : ‖u‖ ≤ ‖w - u‖ + ‖w‖ := by
        simpa only [sub_add_cancel, norm_sub_rev u w] using norm_add_le (u - w) w
      linarith [hM w hw]
    rw [div_mul_eq_div_div, norm_div]
    calc
      _ ≤ max C 0 / ‖w - u‖ :=
        div_le_div_of_nonneg_right ((hC w hw).trans (le_max_left _ _)) (norm_nonneg _)
      _ ≤ max C 0 / (‖u‖ / 2) :=
        div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hden
      _ = _ := by ring
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun u : ℂ ↦ (L / π * (2 * max C 0)) * ‖u‖⁻¹)
      (.of_forall fun u ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [hfar] with u hu
      have h := norm_rectCauchyRemainder_le hx hy (u := u) (hkernel u hu)
      calc _ ≤ _ := h
           _ = (L / π * (2 * max C 0)) * ‖u‖⁻¹ := by dsimp [L]; ring
    · simpa only [mul_zero] using hlim.const_mul (L / π * (2 * max C 0))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun u : ℂ ↦
      (‖(2 * π * I : ℂ)⁻¹‖ * (2 * L) * (2 * max C 0)) * ‖u‖⁻¹)
      (.of_forall fun u ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [hfar] with u hu
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_rectangleIntegral_le hx hy (hkernel u hu))
        (norm_nonneg _)).trans_eq (by dsimp [L]; ring)
    · simpa only [mul_zero] using hlim.const_mul
        (‖(2 * π * I : ℂ)⁻¹‖ * (2 * L) * (2 * max C 0))

/-- Recover the explicit contour integral from the public characterization of
the interpolant. The difference, after division by the divisor, is entire and
tends to zero at infinity. -/
private theorem spectralRectangle_interpolant_eq_integral {Φ θ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hθ : Differentiable ℂ θ) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hne : ∀ w ∈ rectBoundary x₁ x₂ y₁ y₂, θ w ≠ 0) :
    rectInterpolant Φ θ x₁ x₂ y₁ y₂ = fun u ↦ (2 * π * I)⁻¹ *
      rectangleIntegral (fun w ↦ Φ w * dslope θ w u / θ w) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ := by
  classical
  let E := rectInterpolant Φ θ x₁ x₂ y₁ y₂
  let E' (u : ℂ) := (2 * π * I)⁻¹ *
    rectangleIntegral (fun w ↦ Φ w * dslope θ w u / θ w) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  let R := rectCauchyRemainder Φ θ x₁ x₂ y₁ y₂
  let R' (u : ℂ) := (2 * π * I)⁻¹ * rectangleIntegral
    (fun w ↦ Φ w / (θ w * (w - u))) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  let B := rectBoundary x₁ x₂ y₁ y₂
  have hB : IsOpen Bᶜ := (isClosed_rectBoundary x₁ x₂ y₁ y₂).isOpen_compl
  have hE := differentiable_rectInterpolant hΦ hθ hx hy hne
  have hE' : Differentiable ℂ E' := by
    refine differentiableOn_univ.mp (spectralStripRectangleMultiplier_contour_differentiable
      isOpen_univ hx hy ?_ fun w _ ↦ ?_)
    · exact (((hΦ.continuous.comp continuous_snd).mul ((continuous_dslope_uncurry hθ).comp
          (continuous_snd.prodMk continuous_fst))).continuousOn).div
        (hθ.continuous.comp continuous_snd).continuousOn (fun p hp ↦ hne _ hp.2)
    · exact (((differentiable_dslope_of_differentiable hθ w).const_mul _).div_const _).differentiableOn
  have hR := differentiableOn_rectCauchyRemainder hΦ hθ hx hy hne
  have hR' : DifferentiableOn ℂ R' Bᶜ :=
    spectralRectangle_explicitRemainder_differentiable (P := fun _ w ↦ Φ w)
      hθ.continuous hx hy hne (hΦ.continuous.comp continuous_snd) (fun _ ↦ differentiable_const _)
  have he (u : ℂ) (hu : u ∉ B) : E u - E' u = θ u * (R' u - R u) := by
    rw [show E u = _ from rectInterpolant_eq_of_notMem hΦ hθ hx hy hne hu,
      show E' u = _ from spectralRectangle_dividedDifference_off_boundary hΦ hθ hx hy hne hu]
    ring
  let K (u : ℂ) := if u ∈ B then (E u - E' u) / θ u else R' u - R u
  have hV : IsOpen {u | θ u ≠ 0} := isOpen_ne_fun hθ.continuous continuous_const
  have hK₁ (u : ℂ) (hu : θ u ≠ 0) : K u = (E u - E' u) / θ u := by
    by_cases h : u ∈ B
    · exact ite_eq_left h
    · change (if u ∈ B then _ else _) = _
      rw [ite_eq_right h, he u h, mul_comm, mul_div_cancel_right₀ _ hu]
  have hK : Differentiable ℂ K := by
    intro u
    by_cases h : u ∈ B
    · have hu := hne u h
      apply (((hE u).sub (hE' u)).div (hθ u) hu).congr_of_eventuallyEq
      have hn : ∀ᶠ v in 𝓝 u, θ v ≠ 0 := hV.mem_nhds hu
      exact hn.mono fun v hv ↦ hK₁ v hv
    · have hn := hB.mem_nhds h
      apply (((hR'.differentiableAt hn).sub (hR.differentiableAt hn))).congr_of_eventuallyEq
      exact (show ∀ᶠ v in 𝓝 u, v ∉ B from hn).mono fun v hv ↦ (ite_eq_right hv : K v = R' v - R v)
  have hBcompact : IsCompact B := spectralRectangle_boundary_compact hx hy
  obtain ⟨hRlim, hR'lim⟩ := spectralRectangle_remainders_tendsto hΦ hθ hx hy hne
  have hf : Tendsto K (cocompact ℂ) (𝓝 0) := by
    have h := (hR'lim.sub hRlim)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hBcompact.compl_mem_cocompact] with u hu
    exact (ite_eq_right hu).symm
  have hzero := hK.eq_const_of_tendsto_cocompact hf
  have hd (u : ℂ) : E u - E' u = θ u * K u := by
    by_cases h : u ∈ B
    · rw [hK₁ u (hne u h), mul_comm, div_mul_cancel₀ _ (hne u h)]
    · exact (he u h).trans (congrArg (θ u * ·) (ite_eq_right h).symm)
  funext u
  exact sub_eq_zero.mp (by simpa only [hzero, Function.const_apply, mul_zero] using hd u)

open Classical in
/-- Paper: Theorem 11.3.2.1, p. 599. The rectangular multiplier is entire.
At a spectral zero it reproduces the full jet inside the rectangle and vanishes
to that order outside. -/
theorem spectralStripRectangleMultiplier_jets (a : ℝ) (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) (ω : PontryaginDual C₁)
    (φ : BruhatCompactSupport C𝔽) {lo hi : ℝ} (h : lo < hi)
    (hc : ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) lo hi,
      spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω) a v ≠ 0) :
    let χ := spectralSectionLift τ hτ ω
    let m := spectralStripRectangleMultiplier a χ φ lo hi
    Differentiable ℂ m ∧ ∀ (z : ℂ) (j : ℕ), j < mult(χ, (a : ℂ) + z) →
      iteratedDeriv j m z = if z.re ∈ Ioo (-1 / 4 - a) (2 - a) ∧ z.im ∈ Ioo lo hi then
        iteratedDeriv j (fun v ↦ M(φ, χ, v)) z else 0 := by
  intro χ m
  let D := spectralFiniteHeckeFactor χ a
  let E (u w : ℂ) := Complex.exp ((u - w) ^ 2) * M(φ, χ, w)
  let x₁ : ℝ := -1 / 4 - a
  let x₂ : ℝ := 2 - a
  let B := rectBoundary x₁ x₂ lo hi
  have hx : x₁ ≤ x₂ := by dsimp [x₁, x₂]; linarith
  have hB : IsOpen Bᶜ := (isClosed_rectBoundary _ _ _ _).isOpen_compl
  obtain ⟨hD, horder⟩ := spectralStripRectangleMultiplier_factor_order a τ hτ ω
  have hM := spectralStripRectangleMultiplier_mellin_entire φ χ
  have hE : Continuous (Function.uncurry E) :=
    ((continuous_fst.sub continuous_snd).pow 2).cexp.mul (hM.continuous.comp continuous_snd)
  have hE₁ (w : ℂ) : Differentiable ℂ (fun u ↦ E u w) :=
    ((differentiable_id.sub_const w).pow 2).cexp.mul (differentiable_const _)
  have hE₂ (u : ℂ) : Differentiable ℂ (E u) :=
    ((differentiable_const u |>.sub differentiable_id).pow 2).cexp.mul hM
  have hformula (u : ℂ) : m u = (2 * π * I)⁻¹ *
      rectangleIntegral (fun w ↦ E u w * dslope D w u / D w) ⟨x₁, lo⟩ ⟨x₂, hi⟩ :=
    congrFun (spectralRectangle_interpolant_eq_integral (hE₂ u) hD hx h.le hc) u
  have hm : Differentiable ℂ m := by
    rw [funext hformula]
    refine differentiableOn_univ.mp (spectralStripRectangleMultiplier_contour_differentiable
      isOpen_univ hx h.le ?_ fun w _ ↦ ?_)
    · exact (hE.mul ((continuous_dslope_uncurry hD).comp
          (continuous_snd.prodMk continuous_fst))).continuousOn.div
        (hD.continuous.comp continuous_snd).continuousOn (fun p hp ↦ hc _ hp.2)
    · exact (((hE₁ w).mul (differentiable_dslope_of_differentiable hD w)).div_const _).differentiableOn
  let G (u : ℂ) := (2 * π * I)⁻¹ *
    rectangleIntegral (fun w ↦ E u w / (D w * (w - u))) ⟨x₁, lo⟩ ⟨x₂, hi⟩
  have hG : DifferentiableOn ℂ G Bᶜ :=
    spectralRectangle_explicitRemainder_differentiable hD.continuous hx h.le hc hE hE₁
  refine ⟨hm, fun z j hj ↦ ?_⟩
  have hDz := horder z
  have hzB : z ∉ B := fun hz ↦ by
    have hz₀ : D z = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hD.analyticAt z)).mp hDz 0
        ((Nat.zero_le j).trans_lt hj)
    exact hc z hz hz₀
  let R : Set ℂ := {u | u.re ∈ Ioo x₁ x₂ ∧ u.im ∈ Ioo lo hi}
  let C : Set ℂ := {u | u.re ∈ Icc x₁ x₂ ∧ u.im ∈ Icc lo hi}
  have hR : IsOpen R := (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hC : IsClosed C := (isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)
  have hRC (u : ℂ) (hu : u ∈ C) (hub : u ∉ B) : u ∈ R := by
    rw [mem_rectBoundary_iff] at hub
    rcases hu with ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩
    refine ⟨⟨lt_of_le_of_ne hl (fun he ↦ hub (Or.inr ⟨⟨hb, ht⟩, Or.inl he.symm⟩)),
      lt_of_le_of_ne hr (fun he ↦ hub (Or.inr ⟨⟨hb, ht⟩, Or.inr he⟩))⟩,
      ⟨lt_of_le_of_ne hb (fun he ↦ hub (Or.inl ⟨⟨hl, hr⟩, Or.inl he.symm⟩)),
      lt_of_le_of_ne ht (fun he ↦ hub (Or.inl ⟨⟨hl, hr⟩, Or.inr he⟩))⟩⟩
  have hregion : ∀ᶠ u in 𝓝 z, u ∈ R ↔ z ∈ R := by
    by_cases hz : z ∈ R
    · have he : ∀ᶠ u in 𝓝 z, u ∈ R := hR.mem_nhds hz
      exact he.mono fun _ hu ↦ iff_of_true hu hz
    · have hzC : z ∈ Cᶜ := fun h ↦ hz (hRC z h hzB)
      have he : ∀ᶠ u in 𝓝 z, u ∈ Cᶜ := hC.isOpen_compl.mem_nhds hzC
      exact he.mono fun u hu ↦
        iff_of_false (fun h ↦ hu ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩) hz
  let f (u : ℂ) := if z ∈ R then M(φ, χ, u) else 0
  have hEq : m =ᶠ[𝓝 z] fun u ↦ f u - D u * G u := by
    filter_upwards [hregion, hB.mem_nhds (show z ∈ Bᶜ from hzB)] with u hu hub
    rw [hformula, spectralRectangle_dividedDifference_off_boundary (hE₂ u) hD hx h.le hc hub]
    change _ - D u * G u = f u - D u * G u
    by_cases huR : u ∈ R
    · rw [show f u = M(φ, χ, u) from ite_eq_left (hu.mp huR)]
      rw [rectangleIntegral_sub_inv (z := ⟨x₁, lo⟩) (w := ⟨x₂, hi⟩) (ρ := u) huR]
      simp only [E, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), exp_zero, one_mul]
      have hn : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp
    · rw [show f u = 0 from ite_eq_right (hu.not.mp huR),
        rectangleIntegral_sub_inv_of_notMem hx h.le (fun h ↦ huR (hRC u h hub)), mul_zero,
        mul_zero]
  have haG : AnalyticAt ℂ G z := hG.analyticAt (hB.mem_nhds hzB)
  have ha : AnalyticAt ℂ (fun u ↦ D u * G u) z := (hD.analyticAt z).mul haG
  have ho : (mult(χ, (a : ℂ) + z) : ℕ∞) ≤ analyticOrderAt (fun u ↦ D u * G u) z := by
    rw [show (fun u ↦ D u * G u) = D * G from rfl,
      analyticOrderAt_mul (hD.analyticAt z) haG]
    exact hDz.trans le_self_add
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ho j hj
  have hdf : ContDiffAt ℂ (j : ℕ∞) f z := by
    by_cases hz : z ∈ R
    · simpa only [f, ite_eq_left hz] using (hM.analyticAt z).contDiffAt
    · simpa only [f, ite_eq_right hz] using (contDiffAt_const (c := (0 : ℂ)))
  rw [hEq.iteratedDeriv_eq j]
  change iteratedDeriv j (f - fun u ↦ D u * G u) z = _
  rw [iteratedDeriv_sub hdf ha.contDiffAt, hz, sub_zero]
  change iteratedDeriv j f z = if z ∈ R then _ else _
  by_cases hz : z ∈ R <;> simp [f, hz]

end RectangleJets

/-- Paper: Theorem 11.3.1.1, p. 597. The quotient block acts by integrating the
translates of a representative against its scalar convolution kernel. -/
def IsSpectralKernelBlock (a : ℝ) {l r s : ℝ} (hI : l ≤ r) (hs : 0 ≤ s)
    (k : C𝔽 → ℂ) (B : nuclearEndomorphisms Q(a, hI, hs)) : Prop :=
  ∀ v : W(l, r, s),
    let f := fun g : C𝔽 ↦ k g • hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs g v
    Integrable f μ𝔽 ∧ B.val ((Θ(a, hI, hs)).mkQ v) = (Θ(a, hI, hs)).mkQ (∫ g, f g ∂μ𝔽)

/-- A block induced by the zero kernel vanishes on every quotient vector. -/
theorem isSpectralKernelBlock_zero (a : ℝ) {l r s : ℝ} (hI : l ≤ r) (hs : 0 ≤ s)
    (B : nuclearEndomorphisms Q(a, hI, hs)) :
    IsSpectralKernelBlock a hI hs (fun _ ↦ 0) B ↔ ∀ x, B.val x = 0 := by
  constructor
  · intro h x
    obtain ⟨v, rfl⟩ := (Θ(a, hI, hs)).mkQ_surjective x
    simpa only [zero_smul, integral_zero, map_zero] using (h v).2
  · intro h v
    simpa only [zero_smul, integral_zero, map_zero] using
      (show Integrable (fun _ : C𝔽 ↦ (0 : W(l, r, s))) μ𝔽 ∧
        B.val ((Θ(a, hI, hs)).mkQ v) = 0 from
        ⟨integrable_zero _ _ _, h _⟩)

section TestLevels

open IsDedekindDomain
open scoped RestrictedProduct

/-- The finite integral adeles are the compact product of the local integer rings. -/
private theorem spectralTest_finiteIntegralAdeles_isCompact :
    IsCompact (finiteIntegralAdeles F : Set (FiniteAdeleRing (𝓞 F) F)) := by
  let integral (x : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :
      FiniteAdeleRing (𝓞 F) F :=
    ⟨fun v ↦ x v, Eventually.of_forall fun v ↦ (x v).property⟩
  have hc : Continuous integral := continuous_restrictedProduct_of_uniform
    (fun v ↦ continuous_subtype_val.comp (continuous_apply v))
    (Eventually.of_forall fun v x ↦ (x v).property)
  let (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : CompactSpace (v.adicCompletionIntegers F) :=
    compactSpace_adicCompletionIntegers v
  convert isCompact_range hc using 1
  ext x
  rw [SetLike.mem_coe, mem_finiteIntegralAdeles_iff]
  exact ⟨fun hx ↦ ⟨fun v ↦ ⟨x v, hx v⟩, by apply RestrictedProduct.ext; intro v; rfl⟩,
    fun ⟨y, hy⟩ v ↦ hy ▸ (y v).property⟩

/-- A continuous homomorphism from a locally profinite group into a locally Euclidean group
kills an open subgroup. -/
private theorem spectralTest_openSubgroup_ker {G H : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    (hH : IsLocallyEuclidean H) (f : G →ₜ* H) :
    ∃ V : OpenSubgroup G, V.toSubgroup ≤ f.toMonoidHom.ker := by
  obtain ⟨U, hU, hpow⟩ := exists_nhds_one_of_isLocallyEuclidean hH
  have hpre : f ⁻¹' U ∈ 𝓝 (1 : G) :=
    f.continuous.continuousAt.preimage_mem_nhds (by change U ∈ 𝓝 (f 1); rwa [map_one])
  obtain ⟨V, _, hv⟩ := exists_compact_openSubgroup_sub_mem_nhds hpre
  exact ⟨V, fun g hg ↦ hpow (f g) fun n ↦ (map_pow f g n) ▸ hv (V.toSubgroup.pow_mem hg n)⟩

/-- Finite integral units give a compact totally disconnected source for the
period group. Its idele class image lies in the norm-one classes. -/
private theorem spectralTest_finiteUnits_model :
    let U := (finiteIntegralAdeles F)ˣ
    ∃ j : U →ₜ* C₁,
      CompactSpace U ∧ TotallyDisconnectedSpace U ∧ T2Space U ∧
      ∀ (V : Subgroup U) (u : C₁), u ∈ V.map j.toMonoidHom ↔
        ∃ v ∈ V, ∃ g : IdeleGroup (𝓞 F) F,
          g.val.1 = 1 ∧ g.val.2 = v.val.val ∧ QuotientGroup.mk g = u.val := by
  intro U
  let : CompactSpace (finiteIntegralAdeles F) :=
    isCompact_iff_compactSpace.mp (spectralTest_finiteIntegralAdeles_isCompact (F := F))
  let : T2Space (𝔸ᶠ[F]) :=
    inferInstanceAs (T2Space (Πʳ v : HeightOneSpectrum (𝓞 F),
      [v.adicCompletion F, v.adicCompletionIntegers F]))
  let : T2Space (finiteIntegralAdeles F)ˣ := Units.isEmbedding_embedProduct.t2Space
  let vmap := Units.map (finiteIntegralAdeles F).subtype.toMonoidHom
  let j : (finiteIntegralAdeles F)ˣ →* IdeleGroup (𝓞 F) F :=
    MulEquiv.prodUnits.symm.toMonoidHom.comp ((1 : (finiteIntegralAdeles F)ˣ →* (InfiniteAdeleRing F)ˣ).prod vmap)
  have hj : Continuous j := Homeomorph.prodUnits.symm.continuous.comp
    (continuous_const.prodMk (continuous_subtype_val.units_map _))
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let f := q.comp (⟨j, hj⟩ : (finiteIntegralAdeles F)ˣ →ₜ* IdeleGroup (𝓞 F) F)
  let n := (positiveRealLogEquiv : ℝ≥0ˣ →ₜ* Multiplicative ℝ).comp ((m𝔽).comp f)
  have hc : Continuous (fun u ↦ (n u).toAdd) := continuous_toAdd.comp n.continuous
  obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp (isCompact_range hc).isBounded
  have hnorm (u : (finiteIntegralAdeles F)ˣ) : f u ∈ C₁ := by
    show ideleClassNorm F (f u) = 1
    apply positiveRealLogEquiv.injective
    rw [map_one]
    change n u = 1
    by_contra h
    have hp : 0 < |(n u).toAdd| := abs_pos.mpr (show (n u).toAdd ≠ 0 from h)
    obtain ⟨k, hk⟩ := exists_nat_gt (A / |(n u).toAdd|)
    have hh := hA _ (mem_range_self (u ^ k))
    change ‖(n (u ^ k)).toAdd‖ ≤ A at hh
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hh
    exact ((div_lt_iff₀ hp).mp hk).not_ge hh
  let J : (finiteIntegralAdeles F)ˣ →ₜ* C₁ :=
    ⟨f.toMonoidHom.codRestrict C₁ hnorm, f.continuous.subtype_mk _⟩
  let coord : (finiteIntegralAdeles F)ˣ → ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F :=
    fun u v ↦ u.val.val v
  have hval : Continuous (fun u : (finiteIntegralAdeles F)ˣ ↦ (u.val.val : 𝔸ᶠ[F])) :=
    continuous_subtype_val.comp Units.continuous_val
  have hcoord : Continuous coord := RestrictedProduct.continuous_coe.comp hval
  have hcinj : Injective coord :=
    fun _ _ h ↦ Units.ext (Subtype.ext (DFunLike.coe_injective h))
  let : TotallyDisconnectedSpace (finiteIntegralAdeles F)ˣ :=
    ⟨isTotallyDisconnected_of_image hcoord.continuousOn hcinj
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  refine ⟨J, inferInstance, inferInstance, inferInstance, fun V u ↦ ?_⟩
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, j v, rfl, rfl, congrArg Subtype.val h⟩
  · rintro ⟨v, hv, g, hg₁, hg₂, hgu⟩
    have hg : j v = g := Units.ext (Prod.ext hg₁.symm hg₂.symm)
    exact ⟨v, hv, Subtype.ext ((congrArg q hg).trans hgu)⟩

/-- A compact Bruhat test acquires a period after restricting a compact finite unit group
to an open subgroup. -/
private theorem spectralTest_exists_openPeriod {U : Type*} [CommGroup U] [TopologicalSpace U]
    [IsTopologicalGroup U] [T2Space U] [LocallyCompactSpace U] [TotallyDisconnectedSpace U]
    (j : U →ₜ* C𝔽) (φ : BruhatCompactSupport C𝔽) :
    ∃ V : OpenSubgroup U, ∀ u ∈ V, ∀ g : C𝔽, φ.val (j u * g) = φ.val g := by
  obtain ⟨K, hK, hi, -⟩ := (mem_bruhatSmoothSubmodule_iff φ.val).mp φ.property.1 0
  let p : C𝔽 →ₜ* C𝔽 ⧸ K := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let : T1Space (C𝔽 ⧸ K) := QuotientGroup.t1Space_iff.mpr hK.1
  obtain ⟨V, hV⟩ := spectralTest_openSubgroup_ker
    ((isBruhatGoodSubgroup_iff_compact_locallyEuclidean K).mp hK).2 (p.comp j)
  exact ⟨V, fun u hu g ↦ hi ⟨j u, (QuotientGroup.eq_one_iff (j u)).mp (hV hu)⟩ g⟩


/-- Paper: Theorem 11.3.2.1, p. 598. Every test is fixed at a level whose compact
character group is a finite extension of a free lattice. -/
theorem spectralTest_exists_levelLattice (φ : BruhatCompactSupport C𝔽) :
    ∃ L : SpectralLevelLattice F, ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g := by
  obtain ⟨j, hcomp, hdisc, hT2, hmap⟩ := spectralTest_finiteUnits_model (F := F)
  let : CompactSpace (finiteIntegralAdeles F)ˣ := hcomp
  let : TotallyDisconnectedSpace (finiteIntegralAdeles F)ˣ := hdisc
  let : T2Space (finiteIntegralAdeles F)ˣ := hT2
  let f := (⟨(C₁).subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽).comp j
  obtain ⟨V, hV⟩ := spectralTest_exists_openPeriod f φ
  obtain ⟨L, hL⟩ := exists_spectralLevelLattice_of_open_units V.toSubgroup V.isOpen
  refine ⟨L, fun u hu g ↦ ?_⟩
  obtain ⟨v, hv, h⟩ := (hmap _ u).mpr ((hL u).mp hu)
  exact (congrArg (fun x : C₁ ↦ φ.val (x.val * g)) h).symm.trans (hV v hv g)

end TestLevels

local notation "ambient(" a ", " hI ", " hs ", " φ ")" =>
  (testAction(_, _, _, hI, hs) φ).comp (Θ(a, hI, hs)).orthogonal.starProjection

section OrthogonalTrace

open scoped InnerProductSpace

/-- The orthogonal representative of a quotient class gives a factorization of the
output-compressed descended operator through the quotient. -/
private theorem spectralProjectedConvolution_output_factor {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Submodule ℂ H) [CompleteSpace N] (A : H →L[ℂ] H) (B : (H ⧸ N) →L[ℂ] (H ⧸ N))
    (hB : ∀ x, B (N.mkQ x) = N.mkQ (A x)) :
    N.orthogonal.starProjection.comp A = N.orthogonal.subtypeL.comp
      (N.quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.comp N.mkQL)) := by
  let e := N.quotientEquivOrthogonal
  have hrep (w : H) : N.orthogonal.starProjection w = (e (N.mkQ w) : H) := by
    let v := N.orthogonal.starProjection w
    have hsame : N.mkQ w = N.mkQ v := calc
      _ = N.mkQ (N.starProjection w + v) :=
        congrArg N.mkQ (N.starProjection_add_starProjection_orthogonal w).symm
      _ = _ := by
        have hzero : N.mkQ (N.starProjection w) = 0 :=
          (Submodule.Quotient.mk_eq_zero N).mpr (N.starProjection_apply_mem w)
        rw [map_add, hzero, zero_add]
    rw [hsame]
    exact (congrArg Subtype.val (N.quotientEquivOrthogonal_mk v
      (N.orthogonal.starProjection_apply_mem w))).symm
  apply ContinuousLinearMap.ext
  intro x
  exact (hrep (A x)).trans (congrArg (fun q ↦ (e q : H)) (hB x).symm)

/-- Combine Hilbert bases of the two orthogonal summands. -/
private theorem spectralProjectedConvolution_orthogonal_basis
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Submodule ℂ K) [CompleteSpace S] {α β : Type*}
    (b : HilbertBasis α ℂ S) (c : HilbertBasis β ℂ Sᗮ) :
    ∃ d : HilbertBasis (α ⊕ β) ℂ K,
      ⇑d = Sum.elim (fun j ↦ (b j : K)) (fun j ↦ (c j : K)) := by
  classical
  let v : α ⊕ β → K := Sum.elim (fun j ↦ (b j : K)) (fun j ↦ (c j : K))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro (j | j) (k | k)
    · simpa only [v, Sum.elim_inl, Sum.inl.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp b.orthonormal j k
    · simpa only [v, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ite_false] using
        Submodule.inner_right_of_mem_orthogonal (b j).property (c k).property
    · simpa only [v, Sum.elim_inl, Sum.elim_inr, Sum.inr_ne_inl, ite_false] using
        Submodule.inner_left_of_mem_orthogonal (b k).property (c j).property
    · simpa only [v, Sum.elim_inr, Sum.inr.injEq, Submodule.coe_inner] using
        orthonormal_iff_ite.mp c.orthonormal j k
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    -- Both projections of a vector orthogonal to the combined family vanish.
    have hvanish (j : α ⊕ β) : ⟪v j, x⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self j)) hx
    have hs := b.hasSum_orthogonalProjectionOnto x
    have ht := c.hasSum_orthogonalProjectionOnto x
    change HasSum (fun j ↦ ⟪v (Sum.inl j), x⟫_ℂ • b j) _ at hs
    change HasSum (fun j ↦ ⟪v (Sum.inr j), x⟫_ℂ • c j) _ at ht
    simp only [hvanish, zero_smul] at hs ht
    simpa only [Submodule.starProjection_apply, hs.unique hasSum_zero, ht.unique hasSum_zero,
      Submodule.coe_zero, add_zero, Submodule.mem_bot] using
      (S.starProjection_add_starProjection_orthogonal x).symm
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv hspan, HilbertBasis.coe_mkOfOrthogonalEqBot _ _⟩

/-- In the orthogonal decomposition of the domain, the diagonal of the input-projected
operator agrees with that of the descended operator on the quotient summand. -/
private theorem spectralProjectedConvolution_trace_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Submodule ℂ H) [IsClosed (N : Set H)] [CompleteSpace N] (A : H →L[ℂ] H)
    (B : nuclearEndomorphisms (H ⧸ N)) (S : nuclearEndomorphisms H)
    (hB : ∀ x, B.val (N.mkQ x) = N.mkQ (A x))
    (hS : S.val = A.comp N.orthogonal.starProjection) : hilbertTrace S = hilbertTrace B := by
  classical
  let e := N.quotientEquivOrthogonal
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (H ⧸ N)
  obtain ⟨κ, c, _⟩ := exists_hilbertBasis ℂ N.orthogonalᗮ
  let b' : HilbertBasis ι ℂ N.orthogonal := HilbertBasis.ofRepr (e.symm.trans b.repr)
  have hb (i : ι) : b' i = e (b i) := by
    rw [← b'.repr_symm_single i, ← b.repr_symm_single i]
    rfl
  obtain ⟨d, hd⟩ := spectralProjectedConvolution_orthogonal_basis N.orthogonal b' c
  let diag (j : ι ⊕ κ) := ⟪d j, S.val (d j)⟫_ℂ
  have hs : Summable diag := (summable_norm_hilbertDiagonal d S.val S.property).of_norm
  have h₁ (i : ι) : diag (Sum.inl i) = ⟪b i, B.val (b i)⟫_ℂ := by
    let v : H := (e (b i) : H)
    have hv : v ∈ N.orthogonal := (e (b i)).property
    have hq : N.mkQ v = b i := by
      change Submodule.Quotient.mk v = b i
      rw [← N.quotientEquivOrthogonal_symm_eq_mk v hv]
      exact e.symm_apply_apply _
    have hP : N.orthogonal.starProjection (A v) = (e (B.val (b i)) : H) := by
      have he := congrArg (fun T : H →L[ℂ] H ↦ T v)
        (spectralProjectedConvolution_output_factor N A B.val hB)
      change N.orthogonal.starProjection (A v) = (e (B.val (N.mkQ v)) : H) at he
      rwa [hq] at he
    simp only [diag, hd, Sum.elim_inl, hb, hS, ContinuousLinearMap.comp_apply]
    change ⟪v, A (N.orthogonal.starProjection v)⟫_ℂ = _
    have he := N.orthogonal.inner_starProjection_left_eq_right v (A v)
    rw [N.orthogonal.starProjection_eq_self_iff.mpr hv] at he ⊢
    rw [he, hP]
    exact (e.inner_map_map (b i) (B.val (b i))).symm
  have h₂ (j : κ) : diag (Sum.inr j) = 0 := by
    have hj : (c j : H) ∈ N := by
      exact (congrArg (fun V : Submodule ℂ H ↦ (c j : H) ∈ V) N.orthogonal_orthogonal).mp (c j).property
    simp only [diag, hd, Sum.elim_inr, hS, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_orthogonal_apply_eq_zero hj, map_zero, inner_zero_right]
  calc
    hilbertTrace S = ∑' j, diag j := tsum_hilbertDiagonal_eq _ d S.val S.property
    _ = ∑' i, ⟪b i, B.val (b i)⟫_ℂ := by
      rw [Summable.tsum_sum (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)]
      simp only [h₁, h₂, tsum_zero, add_zero]
    _ = hilbertTrace B := tsum_hilbertDiagonal_eq b _ B.val B.property

end OrthogonalTrace
/-- Translation of a compact Bruhat test is again a compact Bruhat test. -/
private theorem spectralProjectedConvolution_translate_test (v : C𝔽) (φ : BruhatCompactSupport C𝔽) :
    ∃ ψ : BruhatCompactSupport C𝔽, ∀ x, ψ.val x = φ.val (v * x) := by
  have hms : Surjective m𝔽 := fun t ↦ ⟨QuotientGroup.mk (canonicalIdeleNormSection F t),
    canonicalIdeleNormSection_rightInverse F t⟩
  have h := bruhatCompactSupport_le_modulatedExponentialDecay m𝔽 univ hm𝔽 hms φ.property
  have hφ : φ.val ∈ schwartzBruhatSubmodule C𝔽 := by
    simpa only [modulationWeight_zero] using
      modulationWeight_mem_schwartzBruhat m𝔽 univ ⟨0, mem_univ _⟩ ⟨φ.val, h⟩
  let ψ := schwartzBruhatTranslate v⁻¹ (⟨φ.val, hφ⟩ : SchwartzBruhat C𝔽)
  have hψ (x : C𝔽) : ψ.val x = φ.val (v * x) := by
    have h := schwartzBruhatTranslate_apply_mul v⁻¹ (v * x)
      (⟨φ.val, hφ⟩ : SchwartzBruhat C𝔽)
    rwa [inv_mul_cancel_left] at h
  have hcompact : HasCompactSupport ψ.val := by
    rw [funext hψ]
    exact φ.property.2.comp_homeomorph (Homeomorph.mulLeft v)
  exact ⟨⟨ψ.val, (mem_bruhatSmoothSubmodule_iff _).2 (schwartzBruhat_isBruhatSmooth ψ), hcompact⟩, hψ⟩

/-- The finite quotient average is invariant when the test is fixed by its kernel. -/
private theorem spectralProjectedConvolution_finite_avg {V : Type*} [CommGroup V]
    (K : Subgroup V) [Fintype (V ⧸ K)] (j : V →* C𝔽) (ψ : C𝔽 → ℂ)
    (hψ : ∀ v ∈ K, ∀ x, ψ (j v * x) = ψ x) (v : V) (x : C𝔽) :
    ∑ q : V ⧸ K, ψ (j q.out * (j v * x)) = ∑ q : V ⧸ K, ψ (j q.out * x) := by
  classical
  let e := Equiv.mulRight (QuotientGroup.mk v : V ⧸ K)
  apply Fintype.sum_equiv e
  intro q
  have he : QuotientGroup.mk (q.out * v) = e q := by
    rw [QuotientGroup.mk_mul]
    exact congrArg (· * _) (Quotient.out_eq' q)
  have hk : (e q).out⁻¹ * (q.out * v) ∈ K :=
    QuotientGroup.eq.mp ((Quotient.out_eq' (e q)).trans he.symm)
  have h := hψ _ hk (j (e q).out * x)
  have he' : j ((e q).out⁻¹ * (q.out * v)) * j (e q).out = j (q.out * v) := by
    rw [← map_mul]
    congr 1
    calc ((e q).out⁻¹ * (q.out * v)) * (e q).out =
        (q.out * v) * ((e q).out⁻¹ * (e q).out) := by ac_rfl
      _ = q.out * v := by rw [inv_mul_cancel, mul_one]
  rw [← mul_assoc, he'] at h
  simpa only [map_mul, mul_assoc] using h

/-- Haar translations by norm-one classes preserve the Sobolev measure. -/
private theorem spectralProjectedConvolution_measurePreserving_level (α s : ℝ) (v : C₁) :
    let ν := intervalSobolevMeasure μ𝔽 (logIdeleClassNorm F) (-α) α s
    MeasurePreserving (v.val * ·) ν ν := by
  intro ν
  let d (x : C𝔽) := ENNReal.ofReal (intervalSobolevDensity (-α) α s (logIdeleClassNorm F x))
  have hd : Measurable d :=
    ((continuous_intervalSobolevDensity (-α) α s).comp (continuous_logModule' m𝔽)).measurable.ennreal_ofReal
  have he (x : C𝔽) : d (v.val * x) = d x := by
    have hv : logIdeleClassNorm F v.val = 0 := by
      simp only [logIdeleClassNorm, MonoidHom.mem_ker.mp v.property, Units.val_one,
        NNReal.coe_one, Real.log_one]
    simp only [d, spectralSobolev_twist_log_mul, hv, zero_add]
  refine ⟨measurable_const.mul measurable_id, Measure.ext fun t ht ↦ ?_⟩
  let f : C𝔽 → C𝔽 := (v.val * ·)
  have h := measurePreserving_mul_left μ𝔽 v.val
  change (ν.map f) t = ν t
  rw [Measure.map_apply h.measurable ht]
  change ((μ𝔽).withDensity d) (f ⁻¹' t) = ((μ𝔽).withDensity d) t
  rw [withDensity_apply _ (h.measurable ht), withDensity_apply _ ht,
    ← h.setLIntegral_comp_preimage ht hd]
  exact lintegral_congr fun x ↦ (he x).symm

/-- Average the weighted adjoint identity over finitely many representatives of the
period modulo a common subgroup fixing the paired tests. -/
private theorem spectralProjectedConvolution_level_adjoint_data (L : SpectralLevelLattice F)
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g) :
    let x₀ := logIdeleClassNorm F
    let w := intervalSobolevDensity (-α) α s
    let ν := intervalSobolevMeasure μ𝔽 x₀ (-α) α s
    ∃ (J : Type) (_ : Fintype J) (c : Bool × Bool → C𝔽 → ℂ)
      (ψ : Bool × Bool → BruhatCompactSupport C𝔽)
      (M : Bool × Bool → Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
      (θ : J → BruhatCompactSupport C𝔽) (l r : J → C𝔽 → ℂ),
      (∀ i u, (M i u : C𝔽 → ℂ) =ᵐ[ν] fun x ↦ c i x * u x) ∧
      (∀ j, MemLp (l j) 2 ν ∧ MemLp (r j) 2 ν) ∧
      (∀ i u, u ∈ L.period → ∀ g : C𝔽, (ψ i).val (u.val * g) = (ψ i).val g) ∧
      ∀ x y, φ.val (x * y⁻¹) / (w (x₀ y) : ℂ) -
        ∑ i, c i x * star ((ψ i).val (y * x⁻¹)) / (w (x₀ x) : ℂ) =
        ∑ j, l j x * (θ j).val (x * y⁻¹) * star (r j y) := by
  classical
  intro x₀ w ν
  have hms : Surjective m𝔽 := fun t ↦ ⟨QuotientGroup.mk (canonicalIdeleNormSection F t),
    canonicalIdeleNormSection_rightInverse F t⟩
  have data := WeightedConvolution.exists_finite_weighted_adjoint_data μ𝔽 m𝔽 hm𝔽 hms α s hα φ
  obtain ⟨J, hJ, c, ψ, M, θ, l, r, hM, hLR, hid⟩ := data
  let : Fintype J := hJ
  obtain ⟨j, hcomp, hdisc, hT2, hmap⟩ := spectralTest_finiteUnits_model (F := F)
  let : CompactSpace (finiteIntegralAdeles F)ˣ := hcomp
  let : TotallyDisconnectedSpace (finiteIntegralAdeles F)ˣ := hdisc
  let : T2Space (finiteIntegralAdeles F)ˣ := hT2
  obtain ⟨V, hV, hperiod⟩ := L.finiteLevel
  let : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  let j₁ : V →ₜ* C₁ := j.comp ⟨V.subtype, continuous_subtype_val⟩
  let j₂ : V →ₜ* C𝔽 := (⟨(C₁).subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽).comp j₁
  have hL (u : C₁) : u ∈ L.period ↔ ∃ v : V, j₁ v = u := by
    rw [hperiod u, ← hmap V u]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h⟩, fun ⟨v, h⟩ ↦ ⟨v.val, v.property, h⟩⟩
  choose K₀ hK₀ using fun i ↦ spectralTest_exists_openPeriod j₂ (ψ i)
  let K : Subgroup V := ⨅ i, (K₀ i).toSubgroup
  have hK : IsOpen (K : Set V) := by
    change IsOpen (↑(⨅ i, (K₀ i).toSubgroup) : Set V)
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ (K₀ i).isOpen
  let : Finite (V ⧸ K) := K.quotient_finite_of_isOpen hK
  let : Fintype (V ⧸ K) := Fintype.ofFinite _
  let z : ℂ := (Fintype.card (V ⧸ K) : ℂ)⁻¹
  have hz : z * (Fintype.card (V ⧸ K) : ℂ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')
  let u (q : V ⧸ K) : C₁ := j₁ q.out
  choose ψ' hψ' using fun (i : Bool × Bool) (q : V ⧸ K) ↦
    spectralProjectedConvolution_translate_test (u q).val (ψ i)
  let P (i : Bool × Bool) := z • ∑ q, ψ' i q
  have hP (i : Bool × Bool) (x : C𝔽) : (P i).val x = z * ∑ q, (ψ i).val ((u q).val * x) := by
    let ev : BruhatCompactSupport C𝔽 →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f.val x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change ev (z • ∑ q, ψ' i q) = _
    rw [map_smul, map_sum, smul_eq_mul]
    exact congrArg (z * ·) (Finset.sum_congr rfl (fun q _ ↦ hψ' i q x))
  choose θ' hθ' using fun (q : V ⧸ K) (i : J) ↦
    spectralProjectedConvolution_translate_test (u q).val⁻¹ (θ i)
  let l' (a : (V ⧸ K) × J) (x : C𝔽) : ℂ := z * l a.2 x
  let r' (a : (V ⧸ K) × J) (y : C𝔽) : ℂ := r a.2 ((u a.1).val * y)
  let e := (Fintype.equivFin (V ⧸ K)).symm
  let k : Fin (Fintype.card (V ⧸ K)) × J → (V ⧸ K) × J :=
    fun a ↦ (e a.1, a.2)
  refine ⟨Fin (Fintype.card (V ⧸ K)) × J, inferInstance, c, P, M, fun a ↦ θ' (e a.1) a.2,
    l' ∘ k, r' ∘ k, hM, ?_, ?_, ?_⟩
  · rintro ⟨q, i⟩
    exact ⟨(hLR i).1.const_mul z, (hLR i).2.comp_measurePreserving
      (spectralProjectedConvolution_measurePreserving_level α s (u (e q)))⟩
  · intro i v hv x
    obtain ⟨v', rfl⟩ := (hL v).mp hv
    rw [hP, hP]
    exact congrArg (z * ·) (spectralProjectedConvolution_finite_avg K j₂.toMonoidHom (ψ i).val
      (fun v hv ↦ hK₀ i v ((Subgroup.mem_iInf.mp hv) i)) v' x)
  · intro x y
    have hφ' (q : V ⧸ K) : φ.val (x * ((u q).val * y)⁻¹) = φ.val (x * y⁻¹) := by
      rw [show x * ((u q).val * y)⁻¹ = (u q).val⁻¹ * (x * y⁻¹) by
        rw [mul_inv_rev]; ac_rfl]
      have hu : u q ∈ L.period := (hL _).mpr ⟨q.out, rfl⟩
      exact hφ (u q)⁻¹ (L.period.inv_mem hu) _
    have hw (q : V ⧸ K) : w (x₀ ((u q).val * y)) = w (x₀ y) := by
      apply congrArg w
      have hu : logIdeleClassNorm F (u q).val = 0 := by
        simp only [logIdeleClassNorm, MonoidHom.mem_ker.mp (u q).property, Units.val_one,
          NNReal.coe_one, Real.log_one]
      rw [show x₀ = logIdeleClassNorm F from rfl, spectralSobolev_twist_log_mul, hu, zero_add]
    have hθ (q : V ⧸ K) (i : J) :
        (θ i).val (x * ((u q).val * y)⁻¹) = (θ' q i).val (x * y⁻¹) := by
      rw [hθ', mul_inv_rev]
      ac_rfl
    let f := φ.val (x * y⁻¹) / (w (x₀ y) : ℂ)
    let p (q : V ⧸ K) (i : Bool × Bool) := (ψ i).val ((u q).val * (y * x⁻¹))
    let T (q : V ⧸ K) (i : J) := l i x * (θ' q i).val (x * y⁻¹) * star (r' (q, i) y)
    let A (q : V ⧸ K) (i : Bool × Bool) := c i x * star (p q i) / (w (x₀ x) : ℂ)
    have hid' (q : V ⧸ K) : f - ∑ i, A q i = ∑ i, T q i := by
      have h := hid x ((u q).val * y)
      change φ.val (x * ((u q).val * y)⁻¹) / (w (x₀ ((u q).val * y)) : ℂ) -
        ∑ i, c i x * star ((ψ i).val (((u q).val * y) * x⁻¹)) / (w (x₀ x) : ℂ) =
        ∑ i, l i x * (θ i).val (x * ((u q).val * y)⁻¹) * star (r i ((u q).val * y)) at h
      rw [hφ', hw] at h
      simpa only [f, A, p, T, hθ, r', mul_assoc] using h
    have hleft : z * (∑ q, ∑ i, A q i) =
        ∑ i, c i x * star ((P i).val (y * x⁻¹)) / (w (x₀ x) : ℂ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hzstar : star z = z := by simp [z]
      simp only [A, hP, p, star_mul, hzstar, star_sum, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q _
      ring
    have hright : z * (∑ q, ∑ i, T q i) =
        ∑ a : Fin (Fintype.card (V ⧸ K)) × J,
          (l' ∘ k) a x * (θ' (e a.1) a.2).val (x * y⁻¹) * star ((r' ∘ k) a y) := by
      rw [Fintype.sum_prod_type, ← e.sum_comp (fun q ↦ ∑ i, T q i), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change z * T (e q) i = (z * l i x) * (θ' (e q) i).val (x * y⁻¹) * star (r' (e q, i) y)
      simp only [T, mul_assoc]
    have h := congrArg (z * ·) (Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) ↦ hid' q))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, ← mul_assoc, hz, one_mul, hleft, hright] at h
    exact h

/-- Paper: Equation (11.3.0.1), p. 596. At a fixed test level, nuclearity of
every quotient convolution gives nuclearity after projecting the input in the
ambient Hilbert space, with the same trace. -/
theorem spectralConvolution_projected_trace_of_level (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (L : SpectralLevelLattice F)
    (hQ : ∀ ψ : BruhatCompactSupport C𝔽, (∀ u ∈ L.period, ∀ g : C𝔽, ψ.val (u.val * g) = ψ.val g) →
      IsNuclearOperator (spectralConvolution (F := F) a hStrip(hα) hs ψ))
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g) :
    ∃ S : nuclearEndomorphisms W(-α, α, s), S.val = ambient(a, hStrip(hα), hs, φ) ∧
      hilbertTrace S = hilbertTrace ⟨spectralConvolution (F := F) a hStrip(hα) hs φ,
        hQ φ hφ⟩ := by
  let I : -α ≤ α := hStrip(hα)
  let H := W(-α, α, s)
  let N : Submodule ℂ H := Θ(a, I, hs)
  let P := N.orthogonal.starProjection
  let A (ψ : BruhatCompactSupport C𝔽) : H →L[ℂ] H := testAction(-α, α, s, I, hs) ψ
  let B (ψ : BruhatCompactSupport C𝔽) : (H ⧸ N) →L[ℂ] (H ⧸ N) :=
    spectralConvolution (F := F) a I hs ψ
  have hb (ψ : BruhatCompactSupport C𝔽) (x : H) : B ψ (N.mkQ x) = N.mkQ (A ψ x) :=
    spectralConvolution_mkQ (F := F) a I hs ψ x
  have hn (ψ : BruhatCompactSupport C𝔽)
      (hψ : ∀ u ∈ L.period, ∀ g : C𝔽, ψ.val (u.val * g) = ψ.val g) :
      IsNuclearOperator ((A ψ).adjoint.comp P) := by
    have hB : IsNuclearOperator (B ψ) := hQ ψ hψ
    have hfactor := spectralProjectedConvolution_output_factor N (A ψ) (B ψ) (hb ψ)
    have hp : IsNuclearOperator (P.comp (A ψ)) := by
      rw [show P.comp (A ψ) = _ from hfactor]
      exact (traceNorm_sandwich_le (B ψ) hB N.mkQL
        (N.orthogonal.subtypeL.comp N.quotientEquivOrthogonal.toContinuousLinearEquiv.toContinuousLinearMap)).choose
    have hP : P.adjoint = P := isSelfAdjoint_starProjection _
    rw [← hP, ← ContinuousLinearMap.adjoint_comp]
    exact (traceNorm_adjoint_eq (P.comp (A ψ)) hp).choose
  have hms : Surjective m𝔽 := fun t ↦ ⟨QuotientGroup.mk (canonicalIdeleNormSection F t),
    canonicalIdeleNormSection_rightInverse F t⟩
  have data := spectralProjectedConvolution_level_adjoint_data (F := F) L hα s φ hφ
  obtain ⟨J, hJ, c, ψ, M, θ, l, r, hM, hLR, hψ, hid⟩ := data
  let : Fintype J := hJ
  let U (i : Bool × Bool) : H →L[ℂ] H := M i
  let R (i : Bool × Bool) : H →L[ℂ] H := (A (ψ i)).adjoint
  have hR : A φ - ∑ i, U i * R i ∈ nuclearEndomorphisms H :=
    WeightedConvolution.isNuclearOperator_sub_finite_masked_adjoints μ𝔽 m𝔽 hm𝔽 hms
      (-α) α s I hs φ c ψ U θ l r hM hLR hid
  have hsum : (∑ i, U i * R i) * P ∈ nuclearEndomorphisms H := by
    rw [Finset.sum_mul]
    apply (nuclearEndomorphisms _).sum_mem
    intro i _
    rw [mul_assoc]
    exact mul_mem_nuclearEndomorphisms_left (U i) ⟨R i * P, hn (ψ i) (hψ i)⟩
  have herr := mul_mem_nuclearEndomorphisms_right P
    (⟨A φ - ∑ i, U i * R i, hR⟩ : nuclearEndomorphisms H)
  change (A φ - ∑ i, U i * R i) * P ∈ nuclearEndomorphisms H at herr
  have h : IsNuclearOperator (A φ * P) := by
    change A φ * P ∈ nuclearEndomorphisms H
    simpa only [sub_mul, sub_add_cancel] using (nuclearEndomorphisms H).add_mem herr hsum
  let T : nuclearEndomorphisms (H ⧸ N) := ⟨B φ, hQ φ hφ⟩
  let S : nuclearEndomorphisms H := ⟨A φ * P, h⟩
  exact ⟨S, rfl, spectralProjectedConvolution_trace_eq N (A φ) T S (hb φ) rfl⟩

section Line

variable (a : ℝ)

local notation "Z(" χ ")" => {z : PontryaginDual C₁ × ℝ // 0 < order(χ z.1, shift(a, z.2))}
local notation "N(" χ ", " s ", " z ")" => spectralBoundaryMultiplicity s (mult(χ (z).val.1,
  shift(a, (z).val.2)))

namespace SpectralBlocks

/-- If each of finitely many nonnegative quantities, raised to the power `N`, times `g` is
bounded, and `g` is bounded, then one plus their sum, raised to the power `N`, times `g` is
bounded. -/
private theorem uniform_one_add_sum_pow_mul_le {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (N : ℕ) {g K₀ : ℝ} (K : ι → ℝ) (hg : 0 ≤ g) (h0 : g ≤ K₀)
    (hK : ∀ i, x i ^ N * g ≤ K i) :
    (1 + ∑ i, x i) ^ N * g ≤ ((Fintype.card ι : ℝ) + 1) ^ N * (K₀ + ∑ i, K i) := by
  have hK0 (i : ι) : 0 ≤ K i := (mul_nonneg (pow_nonneg (hx i) N) hg).trans (hK i)
  have hK₀ : 0 ≤ K₀ := hg.trans h0
  have hsumK : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ ↦ hK0 i
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hs : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ ↦ (hι.false i).elim
    rw [hs, add_zero, one_pow, one_mul]
    calc g ≤ K₀ := h0
      _ ≤ 1 * (K₀ + ∑ i, K i) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hcard) (by linarith)
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max x
    have hsum : ∑ i, x i ≤ Fintype.card ι * x i₀ := by
      calc ∑ i, x i ≤ ∑ _i : ι, x i₀ := Finset.sum_le_sum fun i _ ↦ hi₀ i
        _ = Fintype.card ι * x i₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases le_or_gt (x i₀) 1 with h1 | h1
    · have hbase : 1 + ∑ i, x i ≤ (Fintype.card ι : ℝ) + 1 := by
        have : (Fintype.card ι : ℝ) * x i₀ ≤ Fintype.card ι :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) h1
        linarith
      have hnn : 0 ≤ 1 + ∑ i, x i :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hx i)
      calc (1 + ∑ i, x i) ^ N * g ≤ ((Fintype.card ι : ℝ) + 1) ^ N * g :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hbase N) hg
        _ ≤ ((Fintype.card ι : ℝ) + 1) ^ N * (K₀ + ∑ i, K i) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have hbase : 1 + ∑ i, x i ≤ ((Fintype.card ι : ℝ) + 1) * x i₀ := by linarith
      have hnn : 0 ≤ 1 + ∑ i, x i :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hx i)
      have hKi : K i₀ ≤ K₀ + ∑ i, K i := by
        have := Finset.single_le_sum (f := K) (fun i _ ↦ hK0 i) (Finset.mem_univ i₀)
        linarith
      calc (1 + ∑ i, x i) ^ N * g ≤ (((Fintype.card ι : ℝ) + 1) * x i₀) ^ N * g :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hbase N) hg
        _ = ((Fintype.card ι : ℝ) + 1) ^ N * (x i₀ ^ N * g) := by rw [mul_pow, mul_assoc]
        _ ≤ ((Fintype.card ι : ℝ) + 1) ^ N * (K₀ + ∑ i, K i) :=
            mul_le_mul_of_nonneg_left ((hK i₀).trans hKi) (by positivity)

variable (τ : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F) (hτ : RightInverse τ (ideleClassNorm F))
    (a : ℝ) (L : SpectralLevelLattice F)
private theorem height_two_le (L : SpectralLevelLattice F) (ω : lcaAnnihilator L.period) (u : ℝ) :
    2 ≤ L.height ω u := by
  dsimp only [SpectralLevelLattice.height]
  linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
    abs_nonneg ((L.coord ω).toAdd i : ℝ)), abs_nonneg u]

private theorem height_one_le (L : SpectralLevelLattice F) (ω : lcaAnnihilator L.period) (u : ℝ) :
    1 ≤ L.height ω u :=
  (by norm_num : (1 : ℝ) ≤ 2).trans (height_two_le L ω u)

private theorem height_le_add_abs_sub (L : SpectralLevelLattice F) (ω : lcaAnnihilator L.period)
    (u v : ℝ) : L.height ω u ≤ L.height ω v + |u - v| := by
  have h := abs_add_le v (u - v)
  rw [show v + (u - v) = u by ring] at h
  dsimp only [SpectralLevelLattice.height]
  linarith
/-- Each free coordinate of the fixed level is a frequency of a norm-one flow.
Real-valued homomorphisms on the level's dual subgroup extend to the full
discrete dual, and dualizing the extension gives the flow. -/
private theorem exists_spectralLevel_coordinate_flow (i : Fin L.rank) :
    ∃ b : Multiplicative ℝ →ₜ* C𝔽,
      (∀ t, b t ∈ (ideleClassNorm F).ker) ∧
      ∀ ω : lcaAnnihilator L.period,
        ‖bruhatDirectionalDeriv b (fun g : C𝔽 ↦ (spectralSectionLift τ hτ ω.val g : ℂ)) 1‖ =
          |((L.coord ω).toAdd i : ℝ)| := by
  have : CompactSpace C₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_ideleClassNorm F).isCompact_preimage (isCompact_singleton (x := (1 : ℝ≥0ˣ))))
  have : LocallyCompactSpace C₁ := inferInstance
  let J := lcaAnnihilator L.period
  let g : J →* Multiplicative ℝ :=
    { toFun := fun ω ↦ Multiplicative.ofAdd (((L.coord ω).toAdd i : ℝ) / (2 * Real.pi))
      map_one' := by
        rw [map_one]
        change Multiplicative.ofAdd (((0 : ℤ) : ℝ) / (2 * Real.pi)) = 1
        simp
      map_mul' := fun ω η ↦ by
        simp only [map_mul, toAdd_mul, Pi.add_apply, Int.cast_add, add_div, ofAdd_add] }
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (MonoidHom.toAdditive J.subtype) Subtype.val_injective (MonoidHom.toAdditive g)
  let f : PontryaginDual C₁ →ₜ* Multiplicative ℝ :=
    ⟨AddMonoidHom.toMultiplicative v, continuous_of_discreteTopology⟩
  have hf (ω : J) : f ω.val = g ω := DFunLike.congr_fun hv (Additive.ofMul ω)
  let := oneParameterModule C₁
  obtain ⟨_, _, _, _, _, e, he⟩ := lcaTopologicalLie_dual (G := C₁)
  let b := e.symm (Additive.ofMul f)
  let b₁ : Multiplicative ℝ →ₜ* C₁ := b.toMul
  have hb₁ : e b = Additive.ofMul f := e.apply_symm_apply _
  let inc : C₁ →ₜ* C𝔽 := ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  refine ⟨inc.comp b₁, fun t ↦ (b₁ t).property, fun ω ↦ ?_⟩
  let x : ℝ := (L.coord ω).toAdd i
  have hval (t : ℝ) :
      spectralSectionLift τ hτ ω.val (inc (b₁ (Multiplicative.ofAdd t))) = Circle.exp (x * t) := by
    have h := he b ω.val t
    rw [hb₁] at h
    change Real.fourierChar ((f ω.val).toAdd * t) = ω.val (b₁ (Multiplicative.ofAdd t)) at h
    rw [hf, Real.fourierChar_apply'] at h
    have hx : 2 * Real.pi * ((g ω).toAdd * t) = x * t := by
      change 2 * Real.pi * (x / (2 * Real.pi) * t) = x * t
      field_simp [Real.pi_ne_zero]
    rw [hx] at h
    exact (DFunLike.congr_fun ((spectralSectionLift_spec τ hτ).2.1 ω.val) _).trans h.symm
  have hfun : (fun t : ℝ ↦
      (spectralSectionLift τ hτ ω.val (1 * (inc.comp b₁) (Multiplicative.ofAdd t)) : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((x : ℂ) * Complex.I)) := by
    funext t
    rw [one_mul]
    change (spectralSectionLift τ hτ ω.val (inc (b₁ (Multiplicative.ofAdd t))) : ℂ) = _
    rw [hval, Circle.coe_exp]
    push_cast
    congr 1
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((x : ℂ) * Complex.I)))
      ((x : ℂ) * Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const ((x : ℂ) * Complex.I)).cexp
  rw [bruhatDirectionalDeriv, hfun, hd.deriv, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Integration by parts along the norm section and the coordinate flows gives joint
decay on every fixed strip. -/
private theorem spectralLevel_mellin_decay (φ : BruhatCompactSupport C𝔽) (W : ℝ) (m : ℕ) :
    ∃ K : ℝ, ∀ (ω : lcaAnnihilator L.period) (v : ℂ), |v.re| ≤ W →
      (1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)|) ^ m *
        ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (spectralSectionLift τ hτ ω.val) v g ∂μ𝔽‖ ≤ K := by
  classical
  choose b hb hbder using exists_spectralLevel_coordinate_flow τ hτ L
  let rad := τ.comp (positiveRealLogEquiv.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  obtain ⟨K₀, hK₀⟩ := bruhatCompactSupport_mellin_frequency_pow_le φ rad W 0
  obtain ⟨Kr, hKr⟩ := bruhatCompactSupport_mellin_frequency_pow_le φ rad W m
  choose Ka hKa using fun i ↦ bruhatCompactSupport_mellin_frequency_pow_le φ (b i) W m
  let K : Option (Fin L.rank) → ℝ := fun o ↦ o.elim Kr Ka
  refine ⟨((Fintype.card (Option (Fin L.rank)) : ℝ) + 1) ^ m * (K₀ + ∑ o, K o),
    fun ω v hv ↦ ?_⟩
  let ψ := spectralSectionLift τ hτ ω.val
  let x : Option (Fin L.rank) → ℝ := fun o ↦ o.elim ‖v‖ (fun i ↦ |((L.coord ω).toAdd i : ℝ)|)
  rw [show 1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)| = 1 + ∑ o, x o by
    simp only [x, Fintype.sum_option, Option.elim_none, Option.elim_some, add_assoc]]
  refine uniform_one_add_sum_pow_mul_le x (fun o ↦ ?_) m K (norm_nonneg _)
    (by simpa only [pow_zero, one_mul] using hK₀ ψ v hv) (fun o ↦ ?_)
  · cases o
    · exact norm_nonneg _
    · exact abs_nonneg _
  · cases o with
    | none =>
      have h := hKr ψ v hv
      rwa [bruhatDirectionalDeriv_ideleClassNormTwist_normSection τ hτ ψ
        ((spectralSectionLift_spec τ hτ).2.2 ω.val) v] at h
    | some i =>
      have h := hKa i ψ v hv
      rwa [bruhatDirectionalDeriv_ideleClassNormTwist_of_mem_ker (b i) (hb i) ψ v, hbder i ω] at h

/-- The class measure pushes forward under the log norm to a positive constant
times Lebesgue measure. -/
private theorem spectral_logNorm_map :
    ∃ c : ℝ≥0, c ≠ 0 ∧ Measure.map (logIdeleClassNorm F) μ𝔽 = c • (volume : Measure ℝ) := by
  let μ := μ𝔽
  let ν : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let : ν.IsHaarMeasure := by
    have : IsFiniteMeasureOnCompacts ν :=
      inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
    have : Measure.IsOpenPosMeasure ν :=
      inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure ℝ))
    have : ν.IsMulLeftInvariant :=
      ⟨fun t ↦ (measurePreserving_add_left (volume : Measure ℝ) t.toAdd).map_eq⟩
    constructor
  let e : ℝ≥0ˣ →ₜ* Multiplicative ℝ := positiveRealLogEquiv
  let m := e.comp (continuousIdeleClassNorm F)
  have hm : IsProperMap m := positiveRealLogEquiv.toHomeomorph.isProperMap.comp
    (isProperMap_ideleClassNorm F)
  obtain ⟨_, _, _, _, _, _, _, _, _, hsurj, _⟩ := ideleGroup_quotient.{_, 0} F
  have hsurj' : Surjective m := positiveRealLogEquiv.surjective.comp hsurj
  let : (μ.map m).IsHaarMeasure :=
    Measure.isHaarMeasure_map μ m.toMonoidHom hm.continuous hsurj' (isProperMap_iff_tendsto_cocompact.mp hm).2
  have he : (m : C𝔽 → ℝ) = logIdeleClassNorm F := funext fun g ↦ positiveRealLogEquiv_apply (ideleClassNorm F g)
  refine ⟨Measure.haarScalarFactor (μ.map m) ν,
    (Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map m) ν).ne', ?_⟩
  rw [← he]
  exact Measure.isMulLeftInvariant_eq_smul (μ.map m) ν

private theorem spectral_logNorm_continuous : Continuous (logIdeleClassNorm F) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (isProperMap_ideleClassNorm F).continuous)).log
    fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F g))).ne'

open Classical in
/-- Multiplying a radial kernel by the inverse angular character selects its
single Fourier–Mellin component. -/
private theorem spectral_lift_kernel_moments
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice_prev χ)
    (ω : PontryaginDual C₁) (r : ℝ → ℂ) (hr : Continuous r) {c : ℝ≥0} (hc : c ≠ 0)
    (hmap : Measure.map (logIdeleClassNorm F) μ𝔽 = c • (volume : Measure ℝ))
    (z : ℂ) (q : ℕ)
    (hint : Integrable (fun y : ℝ ↦ r y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q))) :
    let k := fun g : C𝔽 ↦ ((((χ ω)⁻¹ g : Circle) : ℂ)) * (((c : ℝ) : ℂ)⁻¹ * r (logIdeleClassNorm F g))
    ∀ η : PontryaginDual C₁,
      let f := fun g : C𝔽 ↦ k g * ideleClassNormTwist (χ η) z g * (logIdeleClassNorm F g : ℂ) ^ q
      Integrable f μ𝔽 ∧ (∫ g, f g ∂μ𝔽) = if η = ω then
        ∫ y : ℝ, r y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q) else 0 := by
  classical
  intro k η f
  let ψ := (χ ω)⁻¹ * χ η
  let f₀ : ℝ → ℂ := fun y ↦ r y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)
  let h := fun y : ℝ ↦ (((c : ℝ) : ℂ)⁻¹) * f₀ y
  let log := logIdeleClassNorm F
  have hhc : Continuous h := by dsimp only [h, f₀]; fun_prop
  have hint' : Integrable h (Measure.map log μ𝔽) := by
    rw [hmap]
    exact Integrable.smul_measure_nnreal (hint.const_mul _)
  have he (g : C𝔽) : f g = (ψ g : ℂ) * h (log g) := by
    have htw : ideleClassNormTwist (χ η) z g = (χ η g : ℂ) * Complex.exp (z * (log g : ℂ)) := by
      have hp : 0 < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
      change (χ η g : ℂ) * ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ z) = _
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
        ← Complex.ofReal_log hp.le, mul_comm _ z]
    change k g * ideleClassNormTwist (χ η) z g * (log g : ℂ) ^ q = _
    rw [htw]
    change ((((χ ω)⁻¹ g : Circle) : ℂ)) * (((c : ℝ) : ℂ)⁻¹ * r (log g)) * _ * _ =
      (((χ ω)⁻¹ g * χ η g : Circle) : ℂ) * h (log g)
    rw [Circle.coe_mul]
    dsimp only [h, f₀]
    ring
  have hlog := spectral_logNorm_continuous (F := F)
  have hfun : Integrable (h ∘ log) μ𝔽 :=
    (integrable_map_measure hhc.aestronglyMeasurable hlog.aemeasurable).mp hint'
  refine ⟨hfun.norm.mono' ?_ (.of_forall fun g ↦ ?_), ?_⟩
  · rw [show f = _ from funext he]
    exact ((continuous_subtype_val.comp ψ.continuous).mul (hhc.comp hlog)).aestronglyMeasurable
  · simp only [he, norm_mul, Circle.norm_coe, one_mul, Function.comp_apply, le_refl]
  · by_cases hη : η = ω
    · subst η
      rw [ite_eq_left rfl]
      have hψ : ψ = 1 := inv_mul_cancel _
      rw [show f = h ∘ log from funext fun g ↦ by simp [he, hψ]]
      change (∫ g : C𝔽, h (logIdeleClassNorm F g) ∂μ𝔽) = _
      rw [← integral_map hlog.aemeasurable hhc.aestronglyMeasurable, hmap,
        integral_smul_nnreal_measure, integral_const_mul]
      have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc)
      change (c : ℝ) • (((c : ℝ) : ℂ)⁻¹ * ∫ y, f₀ y) = _
      rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hc', one_mul]
    · rw [ite_eq_right hη]
      obtain ⟨u, hu⟩ : ∃ u : C₁, ψ u.val ≠ 1 := by
        by_contra! hn
        apply hη
        ext u : 1
        have h₁ := DFunLike.congr_fun (hχ ω) u
        have h₂ := DFunLike.congr_fun (hχ η) u
        change χ ω u.val = ω u at h₁
        change χ η u.val = η u at h₂
        have h := hn u
        change (χ ω u.val)⁻¹ * χ η u.val = 1 at h
        rw [h₁, h₂] at h
        exact (inv_mul_eq_one.mp h).symm
      have hlogu (g : C𝔽) : log (u.val * g) = log g := by
        change Real.log ((ideleClassNorm F (u.val * g)).val : ℝ) = _
        rw [map_mul, u.property, one_mul]
      have hfg (g : C𝔽) : f (u.val * g) = (ψ u.val : ℂ) * f g := by
        rw [he, he, hlogu, map_mul, Circle.coe_mul, mul_assoc]
      have h := integral_mul_left_eq_self (μ := μ𝔽) f u.val
      simp_rw [hfg, integral_const_mul] at h
      by_contra hn
      exact hu (Circle.ext ((mul_eq_right₀ hn).mp h))

/-- Bochner integration of a strongly continuous action descends through a closed
invariant subspace and has the same norm bound on the quotient. -/
private theorem exists_quotient_convolution_of_integrable {G E : Type*}
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    (ρ : G → E →L[ℂ] E) (hρ : ∀ v, Continuous (fun g ↦ ρ g v))
    (hpres : ∀ g v, v ∈ S → ρ g v ∈ S)
    (κ : G → ℂ) (hκ : AEStronglyMeasurable κ μ)
    (w : G → ℝ) (hw : ∀ g, ‖ρ g‖ ≤ w g)
    (hi : Integrable (fun g ↦ ‖κ g‖ * w g) μ) :
    ∃ A : (E ⧸ S) →L[ℂ] (E ⧸ S), ‖A‖ ≤ ∫ g, ‖κ g‖ * w g ∂μ ∧
      ∀ v, Integrable (fun g ↦ κ g • ρ g v) μ ∧
        A (S.mkQ v) = S.mkQ (∫ g, κ g • ρ g v ∂μ) := by
  let K := ∫ g, ‖κ g‖ * w g ∂μ
  have hK : 0 ≤ K := integral_nonneg fun g ↦ mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hw g))
  have hle (v : E) (g : G) : ‖κ g • ρ g v‖ ≤ ‖κ g‖ * w g * ‖v‖ := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((ρ g).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hw g) (norm_nonneg v))) (norm_nonneg _)
  have hI (v : E) : Integrable (fun g ↦ κ g • ρ g v) μ :=
    (hi.mul_const ‖v‖).mono' (hκ.smul (hρ v).aestronglyMeasurable) (.of_forall (hle v))
  have hlin : IsLinearMap ℂ (fun v : E ↦ ∫ g, κ g • ρ g v ∂μ) := by
    constructor
    · intro u v
      simp only [map_add, smul_add]
      exact integral_add (hI u) (hI v)
    · intro b u
      simp only [map_smul]
      rw [← integral_smul]
      exact integral_congr_ae (.of_forall fun g ↦ smul_comm _ _ _)
  let L : E →ₗ[ℂ] E := hlin.mk' _
  have hbound (v : E) : ‖L v‖ ≤ K * ‖v‖ := by
    change ‖L v‖ ≤ (∫ g, ‖κ g‖ * w g ∂μ) * ‖v‖
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hi.mul_const ‖v‖) (.of_forall (hle v))
  let B := L.mkContinuous K hbound
  have hker : S ≤ (S.mkQL.comp B).ker := by
    intro v hv
    apply (Submodule.Quotient.mk_eq_zero S).2
    have : CompleteSpace S := hS.completeSpace_coe
    change (∫ g, κ g • ρ g v ∂μ) ∈ S
    rw [← S.orthogonal_orthogonal]
    intro z hz
    change innerSL ℂ z (∫ g, κ g • ρ g v ∂μ) = 0
    rw [← (innerSL ℂ z).integral_comp_comm (hI v)]
    apply integral_eq_zero_of_ae
    exact .of_forall fun g ↦ (S.mem_orthogonal' z).mp hz _ (S.smul_mem _ (hpres g v hv))
  let A := S.liftQL (S.mkQL.comp B) hker
  have hA (v : E) : A (S.mkQ v) = S.mkQ (∫ g, κ g • ρ g v ∂μ) := by
    change S.liftQL (S.mkQL.comp B) hker (S.mkQ v) = _
    rw [Submodule.liftQL_apply]
    rfl
  refine ⟨A, A.opNorm_le_bound hK (fun v ↦ ?_), fun v ↦ ⟨hI v, hA v⟩⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hnorm⟩ := Submodule.Quotient.norm_mk_lt (S := S) v
    (div_pos hε (show 0 < K + 1 by positivity))
  calc
    ‖A v‖ = ‖S.mkQ (L u)‖ := by rw [← hu]; exact congrArg norm (hA u)
    _ ≤ ‖L u‖ := Submodule.Quotient.norm_mk_le S _
    _ ≤ K * (‖v‖ + ε / (K + 1)) :=
      (hbound u).trans (mul_le_mul_of_nonneg_left hnorm.le hK)
    _ = K * ‖v‖ + ε * (K / (K + 1)) := by ring
    _ ≤ _ := by
      have hscale : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith [mul_le_of_le_one_right hε.le hscale]

/-- A family of total functionals supported on a finite set of indices on the range
of an operator bounds its rank by the size of that set. -/
private theorem finite_rank_of_supported_coordinates {E J I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype I] (A : E →L[ℂ] E) (Λ : J → StrongDual ℂ E)
    (hΛ : Dense (Submodule.span ℂ (range Λ) : Set (StrongDual ℂ E))) (i : I → J)
    (hout : ∀ j ∉ range i, ∀ v, Λ j (A v) = 0) :
    FiniteDimensional ℂ A.toLinearMap.range ∧ Module.finrank ℂ A.toLinearMap.range ≤ Fintype.card I := by
  let P : A.toLinearMap.range →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi fun k ↦ (Λ (i k)).toLinearMap.comp (Submodule.subtype _)
  have hP : Injective P := by
    intro u v huv
    apply Subtype.ext
    have he : ContinuousLinearMap.apply ℂ ℂ (u : E) = ContinuousLinearMap.apply ℂ ℂ (v : E) := by
      apply ContinuousLinearMap.ext_on hΛ
      rintro _ ⟨j, rfl⟩
      change Λ j u.val = Λ j v.val
      by_cases h : j ∈ range i
      · obtain ⟨k, rfl⟩ := h
        exact congrFun huv k
      · obtain ⟨x, hx⟩ := u.property
        obtain ⟨y, hy⟩ := v.property
        rw [← hx, ← hy]
        exact (hout j h x).trans (hout j h y).symm
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun f ↦ DFunLike.congr_fun he f
  exact ⟨FiniteDimensional.of_injective P hP, (LinearMap.finrank_le_finrank_of_injective hP).trans_eq
    (Module.finrank_fintype_fun_eq_card ℂ)⟩

/-- The trace norm of a finite-rank operator is bounded by its rank times its
operator norm. The approximation numbers vanish from the rank onward. -/
private theorem traceNorm_le_finrank_mul_opNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : nuclearEndomorphisms E)
    (hd : FiniteDimensional ℂ T.val.toLinearMap.range) :
    0 ≤ traceNorm T ∧ traceNorm T ≤ (Module.finrank ℂ T.val.toLinearMap.range : ℝ) * ‖T.val‖ := by
  have ht := schattenNorm_one_eq_traceNorm T
  simp only [schattenNorm, Real.rpow_one, div_one] at ht
  have hlow (k : ℕ) : ∀ r ∈ {r | ∃ S : E →L[ℂ] E,
      Module.rank ℂ S.toLinearMap.range ≤ (k : Cardinal) ∧ r = ‖S - T.val‖}, 0 ≤ r :=
    fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hpos (k : ℕ) : 0 ≤ approximationNumber T.val k := by
    exact le_csInf ⟨‖T.val‖, 0, by simp⟩ (hlow k)
  have hle (k : ℕ) : approximationNumber T.val k ≤ ‖T.val‖ :=
    (csInf_le ⟨0, hlow k⟩ ⟨0, by simp, rfl⟩).trans_eq (by simp)
  let n := Module.finrank ℂ T.val.toLinearMap.range
  have hz (k : ℕ) (hk : k ∉ Finset.range n) : approximationNumber T.val k = 0 := by
    have hnk : n ≤ k := Nat.le_of_not_gt (Finset.mem_range.not.mp hk)
    have hr : Module.rank ℂ T.val.toLinearMap.range ≤ (k : Cardinal) := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hnk
    exact le_antisymm ((csInf_le ⟨0, hlow k⟩ ⟨T.val, hr, rfl⟩).trans_eq (by simp)) (hpos k)
  rw [← ht, tsum_eq_sum hz]
  exact ⟨Finset.sum_nonneg (fun k _ ↦ hpos k), (Finset.sum_le_sum fun k _ ↦ hle k).trans_eq (by simp [n])⟩

section KernelJets

variable {α s : ℝ}

local notation "W" =>
  CompactIntervalSobolev μ𝔽 (fun g : C𝔽 ↦ Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s
local notation "stripI(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "logNorm" => logIdeleClassNorm F
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2

-- Translation gives the binomial formula for logarithmic Mellin moments.
private theorem spectral_kernel_translated_moments (η : PontryaginDual C𝔽) (b t : ℝ)
    (m : ℕ) (v : W)
    (hint : ∀ i ≤ m, Integrable (fun x ↦ v x * spectralZeroJet (F := F) η b t i x) μ𝔽)
    (g : C𝔽) :
    ∫ y : C𝔽, (v : C𝔽 → ℂ) (g⁻¹ * y) * spectralZeroJet (F := F) η b t m y ∂μ𝔽 =
      ∑ i : Fin (m + 1), (ideleClassNormTwist (F := F) η (shift(b, t)) g *
        (logNorm g : ℂ) ^ (m - i.val) * (m.choose i.val : ℂ)) *
        ∫ y, v y * spectralZeroJet (F := F) η b t i.val y ∂μ𝔽 := by
  let T := ideleClassNormTwist (F := F) η ((b : ℂ) + (t : ℂ) * Complex.I)
  let L (y : C𝔽) : ℂ := logNorm y
  let c (i : ℕ) := T g * L g ^ (m - i) * (m.choose i : ℂ)
  have hlog (y : C𝔽) : L (g * y) = L y + L g := by
    dsimp only [L, logIdeleClassNorm]
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.2 (ideleClassNorm F g).ne_zero)
      (NNReal.coe_ne_zero.2 (ideleClassNorm F y).ne_zero), Complex.ofReal_add, add_comm]
  have hsum (y : C𝔽) : v y * spectralZeroJet (F := F) η b t m (g * y) =
      ∑ i ∈ Finset.range (m + 1), c i * (v y * spectralZeroJet (F := F) η b t i y) := by
    change v y * (T (g * y) * L (g * y) ^ m) = _
    rw [map_mul, hlog, add_pow]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v y * (T g * T y * (L y ^ i * L g ^ (m - i) * (m.choose i : ℂ))) =
      (T g * L g ^ (m - i) * (m.choose i : ℂ)) * (v y * (T y * L y ^ i))
    ring
  let J := spectralZeroJet (F := F) η b t m
  let H (y : C𝔽) := v (g⁻¹ * y) * J y
  calc
    _ = ∫ y, H y ∂μ𝔽 := rfl
    _ = ∫ y, H (g * y) ∂μ𝔽 := (integral_mul_left_eq_self H g).symm
    _ = ∫ y, v y * J (g * y) ∂μ𝔽 := by simp only [H, inv_mul_cancel_left]
    _ = _ := by
      simp_rw [show ∀ y, v y * J (g * y) = _ from hsum]
      rw [integral_finsetSum _ fun i hi ↦ (hint i (Finset.mem_range_succ_iff.mp hi)).const_mul (c i)]
      simp_rw [integral_const_mul]
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ c i * ∫ y, v y * spectralZeroJet (F := F) η b t i y ∂μ𝔽) _).symm

-- A retained quotient jet evaluates by the corresponding unweighted Mellin moment.
private theorem spectral_kernel_jet_eval (a : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a α s) (f : StrongDual ℂ Q(a, stripI(hα), hs))
    (hf : spectralSobolevDualEmbedding F a (stripI(hα)) hs f = (spectralStripJet_memLp χ hα hs j).toLp (raw(χ, j))) (v : W) :
    Integrable (fun y ↦ v y * raw(χ, j) y) μ𝔽 ∧
      f ((Θ(a, stripI(hα), hs)).mkQL v) = ∫ y, v y * raw(χ, j) y ∂μ𝔽 := by
  let w (g : C𝔽) := intervalSobolevDensity (-α) α s (logNorm g)
  have hw : Measurable w := by
    have hD : Continuous (intervalSobolevDensity (-α) α s) := by
      unfold intervalSobolevDensity
      fun_prop
    exact hD.measurable.comp (spectral_logNorm_continuous (F := F)).measurable
  have habs : μ𝔽 ≪ (μ𝔽).withDensity (fun g ↦ ENNReal.ofReal (w g)⁻¹) := by
    refine withDensity_absolutelyContinuous' hw.inv.ennreal_ofReal.aemeasurable
      (.of_forall fun g ↦ ?_)
    refine ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ?_)
    exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hae : (spectralSobolevDualEmbedding F a (stripI(hα)) hs f : C𝔽 → ℂ) =ᵐ[μ𝔽] raw(χ, j) := by
    rw [hf]
    exact habs.ae_le (MemLp.coeFn_toLp _)
  let D := spectralSobolevDualEmbedding F a (stripI(hα)) hs f
  have he := spectralSobolevPairing_dual (stripI(hα)) hs (f.comp ((Θ(a, stripI(hα), hs)).mkQL)) v
  change Integrable (fun y ↦ v y * D y) μ𝔽 ∧
      f ((Θ(a, stripI(hα), hs)).mkQL v) = ∫ y, v y * spectralSobolevDualEmbedding F a (stripI(hα)) hs f y ∂μ𝔽 at he
  have hEq := hae.mono fun y hy ↦ congrArg (v y * ·) hy
  exact ⟨he.1.congr hEq, he.2.trans (integral_congr_ae hEq)⟩

/-- Each retained jet evaluates a kernel block by a finite sum of its Mellin moments. -/
private theorem spectral_kernel_jet_coefficients (a : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (Λ : SpectralStripJetIndex χ a α s → StrongDual ℂ Q(a, stripI(hα), hs))
    (hΛ : ∀ j, spectralSobolevDualEmbedding F a (stripI(hα)) hs (Λ j) =
      (spectralStripJet_memLp χ hα hs j).toLp (raw(χ, j)))
    (κ : C𝔽 → ℂ) (A : Q(a, stripI(hα), hs) →L[ℂ] Q(a, stripI(hα), hs))
    (hA : ∀ v : W,
      let S := Θ(a, stripI(hα), hs)
      let f := fun g : C𝔽 ↦ κ g • hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs g v
      Integrable f μ𝔽 ∧ A (S.mkQ v) = S.mkQ (∫ g, f g ∂μ𝔽))
    (j : SpectralStripJetIndex χ a α s)
    (hm : ∀ q ≤ j.val.2.2.2, Integrable (fun g : C𝔽 ↦ κ g *
      ideleClassNormTwist (χ j.val.1) (shift(j.val.2.1, j.val.2.2.1)) g *
      (logNorm g : ℂ) ^ q) μ𝔽) (v : W) :
    let m := j.val.2.2.2
    Λ j (A ((Θ(a, stripI(hα), hs)).mkQ v)) =
      ∑ i : Fin (m + 1), (∫ g : C𝔽, κ g *
        ideleClassNormTwist (χ j.val.1) (shift(j.val.2.1, j.val.2.2.1)) g *
        (logNorm g : ℂ) ^ (m - i.val) ∂μ𝔽) *
        ((m.choose i.val : ℂ) * ∫ y : C𝔽, v y *
          spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 i.val y ∂μ𝔽) := by
  let S := Θ(a, stripI(hα), hs)
  let ρ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs
  let m := j.val.2.2.2
  let J (i : ℕ) := spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 i
  let η := ideleClassNormTwist (χ j.val.1) (shift(j.val.2.1, j.val.2.2.1))
  let ℓ := (Λ j).comp S.mkQL
  have heval (k : SpectralStripJetIndex χ a α s) (v' : W) :=
    spectral_kernel_jet_eval a hα hs χ k (Λ k) (hΛ k) v'
  have hint (i : ℕ) (hi : i ≤ m) : Integrable (fun y ↦ v y * J i y) μ𝔽 := by
    let k : SpectralStripJetIndex χ a α s :=
      ⟨(j.val.1, j.val.2.1, j.val.2.2.1, i), hi.trans_lt j.property⟩
    exact (heval k v).1
  let Y (i : Fin (m + 1)) : ℂ := (m.choose i.val : ℂ) * ∫ y : C𝔽, v y * J i.val y ∂μ𝔽
  let M (i : Fin (m + 1)) (g : C𝔽) := κ g * η g * (logNorm g : ℂ) ^ (m - i.val)
  have hpoint (g : C𝔽) : ℓ (κ g • ρ g v) = ∑ i : Fin (m + 1), M i g * Y i := by
    have hρ := hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs g v
    have heq := integral_congr_ae (hρ.mono fun y hy ↦ congrArg (· * J m y) hy)
    have htrans := spectral_kernel_translated_moments (α := α) (s := s)
      (χ j.val.1) j.val.2.1 j.val.2.2.1 m v hint g
    rw [map_smul, smul_eq_mul]
    change κ g * Λ j (S.mkQL (ρ g v)) = _
    have he := (heval j (ρ g v)).2
    rw [he, heq, htrans, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [M, Y, η, J]
    ring
  rw [(hA v).2]
  change ℓ (∫ g, κ g • ρ g v ∂μ𝔽) = _
  rw [← ℓ.integral_comp_comm (hA v).1, integral_congr_ae (.of_forall hpoint),
    integral_finsetSum _ (fun i _ ↦ (hm (m - i.val) (Nat.sub_le _ _)).mul_const _)]
  simp only [integral_mul_const]
  rfl

end KernelJets
/-- The completed Hecke zeros lie strictly between the real parts of the two
contour sides in the original Mellin coordinate. -/
private theorem completedHeckeL_zero_re_mem (ψ : PontryaginDual C𝔽) {w : ℂ}
    (hw : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) w) :
    w.re ∈ Ioo (-1 / 4) 2 := by
  obtain ⟨hψ, heψ⟩ := continuedCompletedHeckeL_spec ψ
  have hr : w.re < 2 := by
    by_contra! h
    have h' := completedHeckeL_continuation_zeros ψ _ hψ heψ (by linarith) hw
    linarith
  refine ⟨?_, hr⟩
  by_contra! h
  obtain ⟨hψ', heψ'⟩ := continuedCompletedHeckeL_spec ψ⁻¹
  obtain ⟨ε, hε, hε₀, heq⟩ := completedHeckeL_continuation_functionalEquation ψ _ _
    hψ heψ hψ' heψ'
  let reff : ℂ → ℂ := fun z ↦ 1 - z
  have hd : HasDerivAt reff (-1) w := by
    exact (hasDerivAt_id w).const_sub (1 : ℂ)
  have ha : Differentiable ℂ reff := (differentiable_const (1 : ℂ)).sub differentiable_id
  have hreflect : meromorphicOrderAt (continuedCompletedHeckeL ψ⁻¹) (1 - w) =
      meromorphicOrderAt (continuedCompletedHeckeL ψ) w := by
    change meromorphicOrderAt (continuedCompletedHeckeL ψ⁻¹) (reff w) = _
    rw [← meromorphicOrderAt_comp_of_deriv_ne_zero (g := reff) (ha.analyticAt w)
      (by rw [hd.deriv]; exact neg_ne_zero.mpr one_ne_zero)]
    rw [show continuedCompletedHeckeL ψ⁻¹ ∘ reff = ε * continuedCompletedHeckeL ψ from funext heq]
    exact meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt w) (hε₀ w)
  have hh : 1 < (1 - w).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h' := completedHeckeL_continuation_zeros ψ⁻¹ _ hψ' heψ'
    ((zero_lt_one : (0 : ℝ) < 1).trans hh) (hreflect.symm ▸ hw)
  exact hh.not_gt h'

/-- A bounded window in a fixed mode contains finitely many completed zeros. -/
private theorem finite_spectralWindow_zeros (a α : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (ω : PontryaginDual C₁) (lo hi : ℝ) :
    {z : ℂ | z.re ∈ Icc (-α) α ∧ z.im ∈ Ioo lo hi ∧ 0 < order(χ ω, (a : ℂ) + z)}.Finite := by
  let K := Icc (a - α) (a + α) ×ℂ Icc lo hi
  let f := continuedCompletedHeckeL (F := F) (χ ω)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hf := (continuedCompletedHeckeL_spec (χ ω)).1.meromorphicOn
  have hfK : MeromorphicOn f K := fun w _ ↦ hf w (mem_univ w)
  have h₂ : meromorphicOrderAt f 2 ≠ ⊤ := by
    intro he
    have hp : 0 < meromorphicOrderAt f 2 := he ▸ WithTop.coe_lt_top (0 : ℤ)
    have h := (completedHeckeL_zero_re_mem (χ ω) hp).2
    norm_num at h
  refine Set.Finite.of_injOn (f := fun z : ℂ ↦ (a : ℂ) + z) (fun z hz ↦ ?_)
    (fun _ _ _ _ h ↦ add_left_cancel h) ((MeromorphicOn.divisor f K).finiteSupport hK)
  obtain ⟨hr,ht,hp⟩ := hz
  have hzK : (a : ℂ) + z ∈ K := by
    change (a : ℝ) + z.re ∈ Icc (a - α) (a + α) ∧ (0 : ℝ) + z.im ∈ Icc lo hi
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, by simpa only [zero_add] using Ioo_subset_Icc_self ht⟩
  change (MeromorphicOn.divisor f K) ((a : ℂ) + z) ≠ 0
  rw [hfK.divisor_apply hzK]
  have hfin := hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ _) (mem_univ ((a : ℂ) + z)) h₂
  change 0 < meromorphicOrderAt f ((a : ℂ) + z) at hp
  cases he : meromorphicOrderAt f ((a : ℂ) + z) with
  | top => exact (hfin he).elim
  | coe d =>
    rw [he] at hp
    simpa only [WithTop.untop₀_coe] using (WithTop.coe_lt_coe.mp hp).ne'

private theorem spectralStripMultiplicity_le_order (α s x : ℝ) (r : ℕ) :
    spectralStripMultiplicity α s x r ≤ r := by
  unfold spectralStripMultiplicity spectralBoundaryMultiplicity
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
  · exact Nat.zero_le _

/-- At a fixed level there are polynomially many characters of bounded lattice
norm. Each coordinate lies in an integer interval and each fiber has the size
of the finite kernel. -/
private theorem spectralLevel_coord_count (L : SpectralLevelLattice F) :
    ∃ C : ℕ, ∀ T : ℕ, {ω ∈ (univ : Set (lcaAnnihilator L.period)) |
      1 + ∑ i, |((L.coord ω).toAdd i : ℝ)| ≤ (T : ℝ)}.encard ≤
        ((C * (T + 1) ^ L.rank : ℕ) : ℕ∞) := by
  classical
  let := L.finiteKer
  let : Fintype L.coord.ker := Fintype.ofFinite _
  refine ⟨Fintype.card L.coord.ker * 2 ^ L.rank, fun T ↦ ?_⟩
  let S := {ω ∈ (univ : Set (lcaAnnihilator L.period)) |
      1 + ∑ i, |((L.coord ω).toAdd i : ℝ)| ≤ (T : ℝ)}
  let V := Finset.Icc (-(T : ℤ)) T
  let pick := Function.surjInv L.onto
  have hp (x) : L.coord (pick x) = x := Function.rightInverse_surjInv L.onto x
  let coordBox : S → L.coord.ker × (Fin L.rank → V) := fun ω ↦
    ⟨⟨ω.val / pick (L.coord ω.val), by rw [MonoidHom.mem_ker, map_div, hp, div_self']⟩,
      fun i ↦ ⟨(L.coord ω.val).toAdd i, by
        have h1 := Finset.single_le_sum (f := fun i ↦ |((L.coord ω.val).toAdd i : ℝ)|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h2 : 1 + ∑ i, |((L.coord ω.val).toAdd i : ℝ)| ≤ T := ω.property.2
        have h3 : |((L.coord ω.val).toAdd i : ℝ)| ≤ T := by linarith
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast (abs_le.mp h3).1, by exact_mod_cast (abs_le.mp h3).2⟩⟩⟩
  have hinj : Injective coordBox := by
    intro u v h
    have hco : L.coord u.val = L.coord v.val := by
      exact congrArg Multiplicative.ofAdd (funext fun i ↦
        congrArg (fun e : L.coord.ker × (Fin L.rank → V) ↦ (e.2 i).val) h)
    have hker := congrArg (fun e : L.coord.ker × (Fin L.rank → V) ↦ e.1.val) h
    change u.val / pick (L.coord u.val) = v.val / pick (L.coord v.val) at hker
    rw [hco] at hker
    exact Subtype.ext (div_left_injective hker)
  have hV : V.card = 2 * T + 1 := by dsimp [V]; rw [Int.card_Icc]; omega
  have h := ENat.card_le_card_of_injective hinj
  have hcard : ENat.card (L.coord.ker × (Fin L.rank → V)) =
      (Fintype.card (L.coord.ker × (Fin L.rank → V)) : ℕ∞) := ENat.card_eq_coe_fintype_card
  rw [hcard, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, hV] at h
  apply h.trans
  apply Nat.cast_le.mpr
  calc
    _ ≤ Fintype.card L.coord.ker * (2 * (T + 1)) ^ L.rank := by gcongr; omega
    _ = _ := by rw [mul_pow, mul_assoc]

section RectangleBlocks

variable {α s : ℝ}

local notation "W" =>
  CompactIntervalSobolev μ𝔽 (fun g : C𝔽 ↦ Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s
local notation "stripI(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "logNorm" => logIdeleClassNorm F

private theorem exists_spectral_rectangle_operator (a : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s) (κ : C𝔽 → ℂ)
    (hκ : AEStronglyMeasurable κ μ𝔽)
    (hi : Integrable (fun g : C𝔽 ↦ ‖κ g‖ *
      (max (Real.exp (-α * logNorm g)) (Real.exp (α * logNorm g)) * (1 + |logNorm g|) ^ (s / 2))) μ𝔽) :
    ∃ A : Q(a, stripI(hα), hs) →L[ℂ] Q(a, stripI(hα), hs),
      ‖A‖ ≤ (∫ g : C𝔽, ‖κ g‖ *
        (max (Real.exp (-α * logNorm g)) (Real.exp (α * logNorm g)) * (1 + |logNorm g|) ^ (s / 2)) ∂μ𝔽) ∧
      ∀ v : W,
        let S := Θ(a, stripI(hα), hs)
        let f := fun g : C𝔽 ↦ κ g • hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs g v
        Integrable f μ𝔽 ∧ A (S.mkQ v) = S.mkQ (∫ g, f g ∂μ𝔽) := by
  let S := Θ(a, stripI(hα), hs)
  let ρ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs
  have hρ (v : W) : Continuous (fun g ↦ ρ g v) :=
    (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs).choose_spec.2.comp
      (Continuous.prodMk_left v)
  exact exists_quotient_convolution_of_integrable μ𝔽 S (Submodule.isClosed_topologicalClosure _)
    (fun g ↦ ρ g) hρ (globalThetaSobolev_prev_translation_mem a (stripI(hα)) hs) κ hκ _
    (norm_hardySobolevTranslation_le μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs) hi


end RectangleBlocks

/-- At fixed level, a logarithmic factor times an inverse power of the joint
height is summable once the power exceeds the lattice counting exponent. -/
private theorem spectralLevel_summable_of_log_decay (L : SpectralLevelLattice F)
    (g : lcaAnnihilator L.period × ℤ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (hdec : ∃ K : ℝ, 0 ≤ K ∧ ∀ j, L.height j.1 j.2 ^ (L.rank + 4) * g j ≤
      K * Real.log (L.height j.1 j.2)) : Summable g := by
  obtain ⟨D, hD⟩ := spectralLevel_coord_count L
  obtain ⟨K, hK, hd⟩ := hdec
  let h (ω : lcaAnnihilator L.period) := 1 + ∑ i, |((L.coord ω).toAdd i : ℝ)|
  refine summable_prod_int_of_encard_le_of_norm_le univ h
    (fun ω _ ↦ by dsimp [h]; positivity) D L.rank K hD g (fun ω _ n ↦ ?_)
    (fun ω hn ↦ (hn (mem_univ ω)).elim)
  let q := L.height ω (n : ℝ)
  have hq : 0 < q := zero_lt_one.trans_le (height_one_le L ω (n : ℝ))
  have hQ : 1 + h ω + |(n : ℝ)| = q := by dsimp only [h, q, SpectralLevelLattice.height]; ring
  rw [hQ, Real.norm_of_nonneg (hg (ω, n))]
  apply (le_div_iff₀ (pow_pos hq _)).2
  apply (mul_le_mul_iff_of_pos_right hq).1
  rw [mul_assoc, ← pow_succ, mul_comm]
  exact (hd (ω, n)).trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hq).trans (sub_le_self _ zero_le_one)) hK)

private theorem trace_limit_of_jet_sums {H J I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Λ : J → StrongDual ℂ H)
    (hd : Dense (Submodule.span ℂ (range Λ) : Set (StrongDual ℂ H)))
    (A : H →L[ℂ] H) (B : I → nuclearEndomorphisms H)
    (hn : Summable fun i ↦ traceNorm (B i))
    (hjets : ∀ j v, HasSum (fun i ↦ Λ j ((B i).val v)) (Λ j (A v))) :
    ∃ T : nuclearEndomorphisms H, T.val = A ∧
      Tendsto (fun S : Finset I ↦ traceNorm ((∑ i ∈ S, B i) - T)) atTop (𝓝 0) := by
  classical
  have hle (T : nuclearEndomorphisms H) : ‖T.val‖ ≤ traceNorm T := by
    have hmem := (mem_traceClassOperators_iff_isNuclearOperator T.val).2 T.property
    have hsum : Summable (approximationNumber T.val) := by simpa using hmem.2
    have ht := schattenNorm_one_eq_traceNorm T
    simp only [schattenNorm, Real.rpow_one, div_one] at ht
    rw [← ht, ← approximationNumber_zero_eq_opNorm T.val hmem.1]
    exact hsum.le_tsum 0 fun n _ ↦ Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  obtain ⟨C, hC⟩ : Summable (fun i ↦ (B i).val) := Summable.of_norm_bounded hn fun i ↦ hle (B i)
  have heq : C = A := by
    ext v
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    have he : ContinuousLinearMap.apply ℂ ℂ (C v) = ContinuousLinearMap.apply ℂ ℂ (A v) := by
      apply ContinuousLinearMap.ext_on hd
      rintro _ ⟨j, rfl⟩
      exact ((Λ j).hasSum ((ContinuousLinearMap.apply ℂ H v).hasSum hC)).unique (hjets j v)
    exact fun ℓ ↦ DFunLike.congr_fun he ℓ
  subst C
  obtain ⟨hA, hK, _, hlim⟩ := traceNorm_tendsto_of_hasSum_subseries B A hC
    (fun i ↦ traceNorm (B i)) hn (fun _ ↦ le_rfl) (fun S : Finset I ↦ (S : Set I)) atTop
    (fun i ↦ (eventually_ge_atTop ({i} : Finset I)).mono fun S h ↦ h (Finset.mem_singleton_self i))
  let T : nuclearEndomorphisms H := ⟨A, hA⟩
  refine ⟨T, rfl, hlim.congr (fun S ↦ ?_)⟩
  have he : (⟨_, hK S⟩ : nuclearEndomorphisms H) = ∑ i ∈ S, B i := by
    apply Subtype.ext
    simp only [tsum_fintype, Submodule.coe_sum]
    exact Finset.sum_attach S (fun i ↦ (B i).val)
  rw [he]
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  have h := (traceNorm_normedSpaceCore (H := H)).norm_smul (-1 : ℂ) ((∑ i ∈ S, B i) - T)
  change traceNorm ((-1 : ℂ) • _) = ‖(-1 : ℂ)‖ * traceNorm _ at h
  simpa only [neg_one_smul, neg_sub, norm_neg, norm_one, one_mul] using h

private theorem test_kernel_action (a : ℝ) {l r s : ℝ} (hI : l ≤ r) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (v : W(l,r,s)) :
    let f := fun g : C𝔽 ↦ φ.val g • hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs g v
    Integrable f μ𝔽 ∧ spectralConvolution (F := F) a hI hs φ ((Θ(a,hI,hs)).mkQ v) =
      (Θ(a,hI,hs)).mkQ (∫ g, f g ∂μ𝔽) := by
  intro f
  have hc := continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hρ := (exists_hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs).choose_spec.2.comp
    (Continuous.prodMk_left v)
  have hcompact : HasCompactSupport f :=
    (show HasCompactSupport φ.val from φ.property.2).smul_right
  have hi := (hc.smul hρ).integrable_of_hasCompactSupport (μ := μ𝔽) hcompact
  refine ⟨hi, (spectralConvolution_mkQ a hI hs φ v).trans (congrArg _ ?_)⟩
  exact (bruhatRegularizedAction_apply μ𝔽 _ (exists_hardySobolevTranslation μ𝔽 m𝔽 l r s hI hs).choose_spec.2 φ v).unique (Integrable.hasPettisIntegral hi)

private theorem test_moment_integrable (φ : BruhatCompactSupport C𝔽) (χ : PontryaginDual C𝔽)
    (z : ℂ) (q : ℕ) :
    Integrable (fun g : C𝔽 ↦ φ.val g * ideleClassNormTwist χ z g * (logIdeleClassNorm F g : ℂ) ^ q) μ𝔽 :=
  (((continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)).mul
    (ideleClassNormTwist χ z).continuous).mul ((Complex.continuous_ofReal.comp
      spectral_logNorm_continuous).pow _)).integrable_of_hasCompactSupport
    ((show HasCompactSupport φ.val from φ.property.2).mul_right.mul_right)

private theorem test_moment_off_level (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g)
    (η : PontryaginDual C₁) (hη : η ∉ lcaAnnihilator L.period) (z : ℂ) (q : ℕ) :
    (∫ g : C𝔽, φ.val g * ideleClassNormTwist (spectralSectionLift τ hτ η) z g *
      (logIdeleClassNorm F g : ℂ) ^ q ∂μ𝔽) = 0 := by
  let χ := spectralSectionLift τ hτ η
  let f (g : C𝔽) := φ.val g * ideleClassNormTwist χ z g * (logIdeleClassNorm F g : ℂ) ^ q
  by_contra hn
  apply hη
  have : CompactSpace C₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_ideleClassNorm F).isCompact_preimage (isCompact_singleton (x := (1 : ℝ≥0ˣ))))
  have : LocallyCompactSpace C₁ := inferInstance
  apply (mem_lcaAnnihilator_iff _ _).mpr
  intro u
  have hu := u.property
  let v := u.val
  have hval : χ v.val = η v := DFunLike.congr_fun ((spectralSectionLift_spec τ hτ).2.1 η) v
  have htw : ideleClassNormTwist χ z v.val = (η v : ℂ) := by
    change (χ v.val : ℂ) * ((((ideleClassNorm F v.val).val : ℝ) : ℂ) ^ z) = _
    rw [hval, v.property]
    simp
  have he (g : C𝔽) : f (v.val * g) = (η v : ℂ) * f g := by
    have hl : logIdeleClassNorm F (v.val * g) = logIdeleClassNorm F g := by
      change Real.log ((ideleClassNorm F (v.val * g)).val : ℝ) = _
      rw [map_mul, v.property, one_mul]
    dsimp only [f]
    rw [hφ v hu, map_mul, htw, hl]
    ring
  have h := integral_mul_left_eq_self (μ := μ𝔽) f v.val
  simp_rw [he, integral_const_mul] at h
  exact Circle.ext ((mul_eq_right₀ hn).mp h)

private theorem spectral_window_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : lcaAnnihilator L.period) (n : ℤ) (Z : Finset ℂ) (α s : ℝ),
      (∀ z ∈ Z, |z.im - n| ≤ 2 ∧ 0 < order(spectralSectionLift τ hτ ω.val, (a : ℂ) + z)) →
      (↑(∑ z ∈ Z, spectralStripMultiplicity α s z.re
        (mult(spectralSectionLift τ hτ ω.val, (a : ℂ) + z))) : ℝ) ≤ C * Real.log (L.height ω n) := by
  classical
  obtain ⟨C, hC, hcount⟩ := continuedCompletedHeckeL_closedBall_zeros_le_log_uniform τ hτ L
  obtain ⟨U, m, _, hD⟩ := exists_uniform_heckeMultiplier τ hτ L 0 0
  refine ⟨C, hC, fun ω n Z α s hZ ↦ ?_⟩
  let χ := spectralSectionLift τ hτ ω.val
  let p (z : ℂ) := (a : ℂ) + z
  have hinj : Injective p := fun _ _ h ↦ add_left_cancel h
  have hball : ∀ z ∈ Z.image p, z ∈ Metric.closedBall (⟨2, n + 1 / 4⟩ : ℂ) 6 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hi, hzero⟩ := hZ z hz
    have hr := completedHeckeL_zero_re_mem χ hzero
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |(p z).re - 2| + |(p z).im - (n + 1/4)| ≤ 6
    have him : (p z).im = z.im := by simp [p]
    rw [him]
    have hre : |(p z).re - 2| ≤ 9 / 4 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hhi : |z.im - (n + 1/4)| ≤ 9/4 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
    linarith
  have htop (w : ℂ) : analyticOrderAt (spectralFiniteHeckeFactor χ 0) w ≠ ⊤ := by
    intro ht
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w ((hD ω).1.analyticAt)).mp ht
    have h := (hD ω).2.2.2 (2 : ℂ) (Or.inr (by norm_num))
    rw [show spectralFiniteHeckeFactor _ 0 2 = 0 from congrFun hz 2, norm_zero, mul_zero] at h
    norm_num at h
  push_cast
  refine (Finset.sum_le_sum (g := fun z ↦ ((analyticOrderAt (spectralFiniteHeckeFactor χ 0) (p z)).toNat : ℝ))
    fun z _ ↦ Nat.cast_le.mpr ((spectralStripMultiplicity_le_order ..).trans ?_)).trans ?_
  · simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat ((hD ω).2.1 (p z)) (htop _)
  · exact (Finset.sum_image (f := fun w : ℂ ↦ ((analyticOrderAt (spectralFiniteHeckeFactor χ 0) w).toNat : ℝ))
      hinj.injOn).symm.le.trans (hcount ω n _ hball)

/-- Killing the jets outside one compact mode and bounded height window bounds
the rank by the sum of the retained multiplicities there. -/
private theorem block_window_rank (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (Λ : SpectralStripJetIndex χ a α s → StrongDual ℂ Q(a,hStrip(hα),hs))
    (hd : Dense (Submodule.span ℂ (range Λ) : Set (StrongDual ℂ Q(a,hStrip(hα),hs))))
    (hΛ : ∀ j, spectralSobolevDualEmbedding F a (hStrip(hα)) hs (Λ j) =
      (spectralStripJet_memLp χ hα hs j).toLp (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (ω : PontryaginDual C₁) (n : ℤ) (κ : C𝔽 → ℂ) (A : Q(a,hStrip(hα),hs) →L[ℂ] Q(a,hStrip(hα),hs))
    (hA : ∀ v : W(-α,α,s), let f := fun g : C𝔽 ↦ κ g • hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs g v
      Integrable f μ𝔽 ∧ A ((Θ(a,hStrip(hα),hs)).mkQ v) = (Θ(a,hStrip(hα),hs)).mkQ (∫ g, f g ∂μ𝔽))
    (hz : ∀ (η : PontryaginDual C₁) (z : ℂ), z.re ∈ Icc (-α) α →
      ∀ q < mult(χ η, (a : ℂ) + z), (η ≠ ω ∨ 2 ≤ |z.im - n|) →
      Integrable (moment(κ, χ η, z, q)) μ𝔽 ∧ (∫ g : C𝔽, moment(κ, χ η, z, q) g ∂μ𝔽) = 0) :
    ∃ Z : Finset ℂ, (∀ z ∈ Z, |z.im - n| ≤ 2 ∧ 0 < order(χ ω, (a : ℂ) + z)) ∧
      FiniteDimensional ℂ A.toLinearMap.range ∧ Module.finrank ℂ A.toLinearMap.range ≤
        ∑ z ∈ Z, spectralStripMultiplicity α s z.re (mult(χ ω, (a : ℂ) + z)) := by
  classical
  let Z := (finite_spectralWindow_zeros a α χ ω (n - 2) (n + 2)).toFinset
  have hZ (z : ℂ) : z ∈ Z ↔ z.re ∈ Icc (-α) α ∧ z.im ∈ Ioo ((n : ℝ) - 2) ((n : ℝ) + 2) ∧
      0 < order(χ ω, (a : ℂ) + z) := Set.Finite.mem_toFinset _
  let N (z : ℂ) := spectralStripMultiplicity α s z.re (mult(χ ω, (a : ℂ) + z))
  let I := (z : ↥Z) × Fin (N z.val)
  have hshift (z : ℂ) : shift(a + z.re, z.im) = (a : ℂ) + z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  let ii (p : I) : SpectralStripJetIndex χ a α s :=
    ⟨(ω, p.1.val.re, p.1.val.im, p.2.val), by simpa only [hshift] using p.2.isLt⟩
  have hout (j : SpectralStripJetIndex χ a α s) (hj : j ∉ range ii) : ∀ u, Λ j (A u) = 0 := by
    let z := shift(j.val.2.1, j.val.2.2.1)
    have hre : z.re = j.val.2.1 := by simp [z, Complex.mul_re]
    have him : z.im = j.val.2.2.1 := by simp [z, Complex.mul_im]
    have hsz : shift(a + j.val.2.1, j.val.2.2.1) = (a : ℂ) + z := by rw [← hshift z, hre, him]
    obtain ⟨hi, hzero⟩ := j.mem_strip_order_pos hα
    rw [hsz] at hzero
    have hm := j.property
    change j.val.2.2.2 < spectralStripMultiplicity α s j.val.2.1 (mult(χ j.val.1, shift(a+j.val.2.1,j.val.2.2.1))) at hm
    rw [hsz] at hm
    have houtside : j.val.1 ≠ ω ∨ 2 ≤ |z.im - n| := by
      by_contra! hin
      have hzZ : z ∈ Z := (hZ z).mpr ⟨hre ▸ hi, ⟨by linarith [(abs_lt.mp hin.2).1], by linarith [(abs_lt.mp hin.2).2]⟩, hin.1 ▸ hzero⟩
      have hi' : j.val.2.2.2 < N z := by simpa only [N, hre, hin.1] using hm
      exact hj ⟨⟨⟨z, hzZ⟩, ⟨j.val.2.2.2, hi'⟩⟩, Subtype.ext (by
        change (ω, z.re, z.im, j.val.2.2.2) = j.val
        rw [hre, him, ← hin.1])⟩
    have hkill (q : ℕ) (hq : q ≤ j.val.2.2.2) := hz j.val.1 z (hre ▸ hi) q
      ((hq.trans_lt hm).trans_le (spectralStripMultiplicity_le_order ..)) houtside
    intro u
    obtain ⟨v, rfl⟩ := (Θ(a,hStrip(hα),hs)).mkQ_surjective u
    rw [spectral_kernel_jet_coefficients a hα hs χ Λ hΛ κ A hA j (fun q hq ↦ (hkill q hq).1)]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_left (hkill _ (Nat.sub_le _ _)).2 _
  obtain ⟨hfin, hcard⟩ := finite_rank_of_supported_coordinates A Λ hd ii hout
  refine ⟨Z, fun z h ↦ ?_, hfin, hcard.trans_eq ?_⟩
  · obtain ⟨_, h, he⟩ := (hZ z).mp h
    exact ⟨abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩, he⟩
  · change Fintype.card ((z : ↥Z) × Fin (N z.val)) = ∑ z ∈ Z, N z
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach Z N

private theorem jet_hasSum {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (k : lcaAnnihilator L.period × ℤ → C𝔽 → ℂ)
    (B : lcaAnnihilator L.period × ℤ → nuclearEndomorphisms Q(a,hStrip(hα),hs))
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (Λ : SpectralStripJetIndex χ a α s → StrongDual ℂ Q(a,hStrip(hα),hs))
    (hΛ : ∀ j, spectralSobolevDualEmbedding F a (hStrip(hα)) hs (Λ j) =
      (spectralStripJet_memLp χ hα hs j).toLp (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hA : ∀ j, IsSpectralKernelBlock a (hStrip(hα)) hs (k j) (B j))
    (hm : ∀ (η : PontryaginDual C₁) (z : ℂ), z.re ∈ Icc (-α) α →
      ∀ q < mult(χ η, (a : ℂ) + z),
        (∀ j, Integrable (moment(k j, χ η, z, q)) μ𝔽) ∧
        HasSum (fun j ↦ ∫ g, moment(k j, χ η, z, q) g ∂μ𝔽) (∫ g, moment(φ.val, χ η, z, q) g ∂μ𝔽))
    (i : SpectralStripJetIndex χ a α s) (v : Q(a,hStrip(hα),hs)) :
    HasSum (fun j ↦ Λ i ((B j).val v)) (Λ i (spectralConvolution (F := F) a (hStrip(hα)) hs φ v)) := by
  let T₀ := spectralConvolution (F := F) a (hStrip(hα)) hs φ
  obtain ⟨w, rfl⟩ := (Θ(a,hStrip(hα),hs)).mkQ_surjective v
  let z := shift(i.val.2.1, i.val.2.2.1)
  let m := i.val.2.2.2
  have hz : z.re ∈ Icc (-α) α := by simpa [z, Complex.mul_re] using (i.mem_strip_order_pos hα).1
  have hshift : (a : ℂ) + z = shift(a+i.val.2.1,i.val.2.2.1) := by dsimp [z]; push_cast; ring
  have horder : m < mult(χ i.val.1, (a : ℂ) + z) := by
    rw [hshift]
    exact i.property.trans_le (spectralStripMultiplicity_le_order ..)
  have hcoeff := spectral_kernel_jet_coefficients a hα hs (fun η ↦ χ η) Λ hΛ
  have hk j := hcoeff (k j) ((B j).val) (hA j) i (fun q hq ↦ (hm _ z hz q (hq.trans_lt horder)).1 j) w
  have hp := hcoeff φ.val T₀ (test_kernel_action a (hStrip(hα)) hs φ) i (fun q _ ↦ test_moment_integrable φ _ _ q) w
  change HasSum (fun j ↦ Λ i ((B j).val _)) (Λ i (T₀ _))
  simp_rw [hk, hp]
  exact hasSum_sum fun p _ ↦ ((hm _ z hz _ ((Nat.sub_le m p.val).trans_lt horder)).2).mul_right _

private theorem block_trace_summable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : lcaAnnihilator L.period × ℤ → nuclearEndomorphisms H) {C : ℝ} (hC : 0 < C)
    (hr : ∀ j, FiniteDimensional ℂ (B j).val.toLinearMap.range ∧
      (Module.finrank ℂ (B j).val.toLinearMap.range : ℝ) ≤ C * Real.log (L.height j.1 j.2))
    (hdec : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j, L.height j.1 j.2 ^ m * ‖(B j).val‖ ≤ K) :
    Summable (fun j ↦ traceNorm (B j)) := by
  have ht j := traceNorm_le_finrank_mul_opNorm (B j) (hr j).1
  obtain ⟨K, hK, hbound⟩ := hdec (L.rank + 4)
  refine spectralLevel_summable_of_log_decay L _ (fun j ↦ (ht j).1) ⟨C*K, mul_nonneg hC.le hK, fun j ↦ ?_⟩
  let q := L.height j.1 j.2
  let d : ℝ := Module.finrank ℂ ((B j).val).toLinearMap.range
  have hq : 1 ≤ q := height_one_le L j.1 j.2
  calc q ^ (L.rank + 4) * traceNorm (B j) ≤ q ^ (L.rank + 4) * (d * ‖(B j).val‖) :=
        mul_le_mul_of_nonneg_left (ht j).2 (pow_nonneg (zero_le_one.trans hq) _)
    _ = d * (q ^ (L.rank + 4) * ‖(B j).val‖) := by ring
    _ ≤ (C * Real.log q) * K := mul_le_mul (hr j).2 (hbound j) (by positivity)
        (mul_nonneg hC.le (Real.log_nonneg hq))
    _ = (C*K) * Real.log q := by ring

private theorem block_of_localized_kernel {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (ω : lcaAnnihilator L.period) (n : ℤ) (k : C𝔽 → ℂ) (hc : Continuous k)
    (hi : Integrable (fun g ↦ ‖k g‖ * weight(α,s) g) μ𝔽)
    (hm : ∀ η (z : ℂ), z.re ∈ Icc (-α) α → ∀ q < mult(spectralSectionLift τ hτ η,(a : ℂ)+z),
      (η ≠ ω.val ∨ 2 ≤ |z.im - n|) →
      Integrable (moment(k,spectralSectionLift τ hτ η,z,q)) μ𝔽 ∧
        (∫ g, moment(k,spectralSectionLift τ hτ η,z,q) g ∂μ𝔽) = 0) :
    ∃ B : nuclearEndomorphisms Q(a,hStrip(hα),hs), IsSpectralKernelBlock a (hStrip(hα)) hs k B ∧
      FiniteDimensional ℂ B.val.toLinearMap.range ∧
      (Module.finrank ℂ B.val.toLinearMap.range : ℝ) ≤
        (spectral_window_count τ hτ a L).choose * Real.log (L.height ω n) ∧
      ‖B.val‖ ≤ ∫ g, ‖k g‖ * weight(α,s) g ∂μ𝔽 := by
  obtain ⟨A,hn,hA⟩ := exists_spectral_rectangle_operator a hα hs k hc.aestronglyMeasurable hi
  let χ := spectralSectionLift τ hτ
  obtain ⟨_,x,Λ,hb,hΛ⟩ := spectralStripMarkushevichBasis_prev (a := a) (fun η ↦ χ η)
    (spectralSectionLift_spec τ hτ) hα hs
  obtain ⟨Z, hZ, hd, hR⟩ := block_window_rank a hα hs (fun η ↦ χ η) Λ hb.2.2.2 hΛ
    ω.val n k A hA hm
  have hnuc : A ∈ nuclearEndomorphisms Q(a,hStrip(hα),hs) := by
    obtain ⟨_,u,v,he⟩ := finiteRank_exists_nuclearSum A hd
    rw [he]
    exact (nuclearEndomorphisms _).sum_mem fun i _ ↦ smulRight_mem_nuclearEndomorphisms (u i) (v i)
  exact ⟨⟨A,hnuc⟩, hA, hd, (Nat.cast_le.mpr hR).trans
    ((spectral_window_count τ hτ a L).choose_spec.2 ω n Z α s hZ), hn⟩

private theorem trace_limit_of_window_moments {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (k : lcaAnnihilator L.period × ℤ → C𝔽 → ℂ)
    (B : lcaAnnihilator L.period × ℤ → nuclearEndomorphisms Q(a,hStrip(hα),hs))
    (hB : ∀ j, IsSpectralKernelBlock a (hStrip(hα)) hs (k j) (B j))
    (hS : Summable (fun j ↦ traceNorm (B j)))
    (hm : ∀ η (z : ℂ), z.re ∈ Icc (-α) α → ∀ q < mult(spectralSectionLift τ hτ η, (a : ℂ)+z),
      let χ := spectralSectionLift τ hτ η
      (∀ j, Integrable (moment(k j,χ,z,q)) μ𝔽) ∧
        HasSum (fun j ↦ ∫ g, moment(k j,χ,z,q) g ∂μ𝔽) (∫ g, moment(φ.val,χ,z,q) g ∂μ𝔽)) :
    ∃ T : nuclearEndomorphisms Q(a,hStrip(hα),hs), T.val = spectralConvolution (F := F) a (hStrip(hα)) hs φ ∧
      Tendsto (fun S : Finset (lcaAnnihilator L.period × ℤ) ↦ traceNorm ((∑ j ∈ S, B j) - T)) atTop (𝓝 0) := by
  let χ := spectralSectionLift τ hτ
  obtain ⟨_, x, Λ, hb, hΛ⟩ := spectralStripMarkushevichBasis_prev (a := a) (fun η ↦ χ η)
    (spectralSectionLift_spec τ hτ) hα hs
  exact trace_limit_of_jet_sums Λ hb.2.2.2 _ B hS (jet_hasSum a L hα hs φ k B (fun η ↦ χ η) Λ hΛ hB hm)

/-- Summation of a family of kernel blocks can be checked separately on the
logarithmic moments at each retained zero. -/
private theorem blocks_of_window_moments {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (k : lcaAnnihilator L.period × ℤ → C𝔽 → ℂ)
    (hc : ∀ j, Continuous (k j))
    (hw : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, Integrable (fun g ↦ ‖k j g‖ * weight(α,s) g) μ𝔽 ∧
      L.height j.1 j.2 ^ m * (∫ g, ‖k j g‖ * weight(α,s) g ∂μ𝔽) ≤ C)
    (hm : ∀ (η : PontryaginDual C₁) (z : ℂ), z.re ∈ Icc (-α) α →
      ∀ q < mult(spectralSectionLift τ hτ η, (a : ℂ) + z),
        let χ := spectralSectionLift τ hτ η
        (∀ j, Integrable (moment(k j, χ, z, q)) μ𝔽) ∧
        (∀ j, (η ≠ j.1.val ∨ 2 ≤ |z.im - j.2|) → (∫ g, moment(k j, χ, z, q) g ∂μ𝔽) = 0) ∧
        HasSum (fun j ↦ ∫ g, moment(k j, χ, z, q) g ∂μ𝔽) (∫ g, moment(φ.val, χ, z, q) g ∂μ𝔽)) :
    let H := Q(a,hStrip(hα),hs)
    let J := lcaAnnihilator L.period × ℤ
    ∃ T : nuclearEndomorphisms H, T.val = spectralConvolution (F := F) a (hStrip(hα)) hs φ ∧
      ∃ B : J → nuclearEndomorphisms H, (∀ j, IsSpectralKernelBlock a (hStrip(hα)) hs (k j) (B j)) ∧
        (∀ j, FiniteDimensional ℂ (B j).val.toLinearMap.range) ∧
        (∃ C : ℝ, ∀ j, (Module.finrank ℂ (B j).val.toLinearMap.range : ℝ) ≤ C * Real.log (L.height j.1 j.2)) ∧
        (∀ m : ℕ, ∃ C : ℝ, ∀ j, L.height j.1 j.2 ^ m * ‖(B j).val‖ ≤ C) ∧
        Summable (fun j ↦ traceNorm (B j)) ∧
        Tendsto (fun S : Finset J ↦ traceNorm ((∑ j ∈ S, B j) - T)) atTop (𝓝 0) := by
  classical
  intro H J
  have hex (j : J) := block_of_localized_kernel τ hτ a L hα hs j.1 j.2 (k j)
    (hc j) (((hw 0).choose_spec.2 j).1) fun η z hz q hq hout ↦
      ⟨(hm η z hz q hq).1 j, (hm η z hz q hq).2.1 j hout⟩
  let B (j : J) : nuclearEndomorphisms H := (hex j).choose
  have hB (j : J) : IsSpectralKernelBlock a (hStrip(hα)) hs (k j) (B j) := (hex j).choose_spec.1
  let C := (spectral_window_count τ hτ a L).choose
  have hR (j : J) : FiniteDimensional ℂ (B j).val.toLinearMap.range ∧
      (Module.finrank ℂ (B j).val.toLinearMap.range : ℝ) ≤ C * Real.log (L.height j.1 j.2) :=
    ⟨(hex j).choose_spec.2.1,(hex j).choose_spec.2.2.1⟩
  have hdec (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : J, L.height j.1 j.2 ^ m * ‖(B j).val‖ ≤ K := by
    refine ⟨(hw m).choose,(hw m).choose_spec.1,fun j ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (hex j).choose_spec.2.2.2 (pow_nonneg
      (zero_le_one.trans (height_one_le L j.1 j.2)) m)).trans ((hw m).choose_spec.2 j).2
  have hsum := block_trace_summable L B (spectral_window_count τ hτ a L).choose_spec.1 hR hdec
  have hL := trace_limit_of_window_moments τ hτ a L hα hs φ k B hB hsum
    (fun η z hz q hq ↦ ⟨(hm η z hz q hq).1, (hm η z hz q hq).2.2⟩)
  exact ⟨hL.choose,hL.choose_spec.1,B,hB,fun j ↦ (hR j).1,⟨C,fun j ↦ (hR j).2⟩,
    fun m ↦ ⟨(hdec m).choose,(hdec m).choose_spec.2⟩,hsum,hL.choose_spec.2⟩

private theorem phase_lift_weight (ψ : PontryaginDual C𝔽) (r : ℝ → ℂ) (hr : Continuous r)
    {c : ℝ≥0} (hc : c ≠ 0) (hmap : Measure.map (logIdeleClassNorm F) μ𝔽 = c • (volume : Measure ℝ))
    (w : ℝ → ℝ) (hw : Continuous w) (hi : Integrable (fun y ↦ ‖r y‖ * w y)) :
    let k := fun g : C𝔽 ↦ ((ψ⁻¹ g : Circle) : ℂ) * (((c : ℝ) : ℂ)⁻¹ * r (logIdeleClassNorm F g))
    let f := fun g : C𝔽 ↦ ‖k g‖ * w (logIdeleClassNorm F g)
    Integrable f μ𝔽 ∧ (∫ g, f g ∂μ𝔽) = ∫ y, ‖r y‖ * w y := by
  intro k f
  have hlog := spectral_logNorm_continuous (F := F)
  have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  let R := fun y : ℝ ↦ (c : ℝ)⁻¹ * (‖r y‖ * w y)
  have hRc : Continuous R := continuous_const.mul (hr.norm.mul hw)
  have he : f = R ∘ logIdeleClassNorm F := by
    funext g
    dsimp only [f, k, R, Function.comp_apply]
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcpos.le, mul_assoc]
  rw [he]
  refine ⟨(integrable_map_measure hRc.aestronglyMeasurable hlog.aemeasurable).mp ?_, ?_⟩
  · rw [hmap]
    exact Integrable.smul_measure_nnreal (hi.const_mul _)
  · change (∫ g, R (logIdeleClassNorm F g) ∂μ𝔽) = _
    rw [← integral_map hlog.aemeasurable hRc.aestronglyMeasurable, hmap,
      integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

private theorem line_test_moments (χ : PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽) (t : ℝ) (q : ℕ) :
    (∫ g, moment(φ.val, χ, (t : ℂ) * Complex.I, q) g ∂μ𝔽) =
      (Complex.I ^ q)⁻¹ * iteratedDeriv q (fun x : ℝ ↦ M(φ,χ,(x : ℂ) * Complex.I)) t := by
  let f (g : C𝔽) := φ.val g * (χ g : ℂ)
  let log := logIdeleClassNorm F
  have hp (v : ℝ) (g : C𝔽) : ideleClassNormTwist χ ((v : ℂ) * Complex.I) g =
      (χ g : ℂ) * Complex.exp (((v * log g : ℝ) : ℂ) * Complex.I) := by
    have hpos := NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F g))
    change (χ g : ℂ) * ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ ((v : ℂ) * Complex.I)) = _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), ← Complex.ofReal_log hpos.le]
    congr 2
    change (log g : ℂ) * (v * Complex.I) = _
    push_cast; ring
  have e (v : ℝ) : M(φ,χ,(v : ℂ) * Complex.I) =
      ∫ g, f g * Complex.exp (((v * log g : ℝ) : ℂ) * Complex.I) ∂μ𝔽 := by
    rw [(spectralConvolution_mellin_integrable ..).2]
    simp only [hp, f, mul_assoc]
  have h := iteratedDeriv_integral_exp_mul_I μ𝔽 log spectral_logNorm_continuous.measurable f q
    (fun p _ ↦ by
      have he (g : C𝔽) : ideleClassNormTwist χ 0 g = (χ g : ℂ) := by
        change (χ g : ℂ) * ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ (0 : ℂ)) = _
        simp
      simpa only [he, f, log] using test_moment_integrable φ χ 0 p) t
  rw [funext e, h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_mul]
  apply integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only [f]
  rw [hp]
  ring

open Classical in
open scoped Real FourierTransform in
private theorem line_kernels (φ : BruhatCompactSupport C𝔽) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hS : tsupport θ ⊆ Icc (-1) 1) (s : ℝ) :
    let χ := spectralSectionLift τ hτ
    let J := lcaAnnihilator L.period × ℤ
    ∃ k : J → C𝔽 → ℂ, (∀ j, Continuous (k j)) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, Integrable (fun g ↦ ‖k j g‖ * weight(0,s) g) μ𝔽 ∧
        L.height j.1 j.2 ^ m * (∫ g, ‖k j g‖ * weight(0,s) g ∂μ𝔽) ≤ C) ∧
      ∀ (j : J) (η : PontryaginDual C₁) (t : ℝ) (q : ℕ),
        let z := (t : ℂ) * Complex.I
        Integrable (moment(k j,χ η,z,q)) μ𝔽 ∧ (∫ g, moment(k j,χ η,z,q) g ∂μ𝔽) =
          if η = j.1.val then (Complex.I ^ q)⁻¹ * iteratedDeriv q
            (fun u : ℝ ↦ (θ (u - j.2) : ℂ) * M(φ,χ η,(u : ℂ) * Complex.I)) t else 0 := by
  classical
  intro χ J
  let d : ℝ := 2 * π
  have hd : 1 ≤ d := by dsimp [d]; linarith [Real.two_le_pi]
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let Q (j : J) := L.height j.1 j.2
  let center (j : J) : ℝ := (j.2 : ℝ) / d
  let ψ (x : ℝ) := (θ (d*x) : ℂ)
  let V (z : ℂ) := (d : ℂ) * z * Complex.I
  let G (j : J) (z : ℂ) := M(φ, χ j.1.val, V z)
  let f (j : J) (x : ℝ) := ψ (x - center j) * G j x
  have hQ (j : J) : 0 < Q j := zero_lt_one.trans_le (height_one_le L j.1 j.2)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp (hθ.comp (contDiff_const.mul contDiff_id))
  have hsψ : tsupport ψ ⊆ Icc (-1) 1 := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hx' : θ (d*x) ≠ 0 := fun h ↦ hx (by simp [ψ,h])
    have h := abs_le.mpr (hS (subset_closure hx'))
    rw [abs_mul, abs_of_pos hd₀] at h
    exact abs_le.mp ((le_mul_of_one_le_left (abs_nonneg x) hd).trans h)
  have hΦ (η : PontryaginDual C₁) : Differentiable ℂ (nuclearityTestMellin (χ η) φ) := by
    exact spectralStripRectangleMultiplier_mellin_entire φ (χ η)
  have hG (j : J) : Differentiable ℂ (G j) := (hΦ _).comp (by dsimp [V]; fun_prop)
  have hf (j : J) : ContDiff ℝ (⊤ : ℕ∞) (f j) := (hψ.comp (contDiff_id.sub contDiff_const)).mul
    (((hG j).contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  have hsup (j : J) : tsupport (f j) ⊆ Icc (center j - 1) (center j + 1) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    obtain ⟨hl,hr⟩ := hsψ (subset_closure (left_ne_zero_of_mul (a := ψ (x - center j)) hx))
    exact ⟨by linarith, by linarith⟩
  have hlocal (m : ℕ) : ∃ K : ℝ, ∀ j (x : ℝ), |x - center j| ≤ 1 →
      ∀ z ∈ Metric.sphere (x : ℂ) 1, Q j ^ m * ‖G j z‖ ≤ K := by
    obtain ⟨K, hK⟩ := spectralLevel_mellin_decay τ hτ L φ d m
    refine ⟨(2+2*d)^m * K, fun j x hx z hz ↦ ?_⟩
    have hdist := mem_sphere_iff_norm.mp hz
    have him := Complex.abs_im_le_norm (z - (x : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, hdist] at him
    have hreal : |(V z).re| ≤ d := by
      simpa [V, Complex.mul_re, Complex.mul_im, abs_mul, abs_of_pos hd₀] using
        mul_le_mul_of_nonneg_left him hd₀.le
    have hzn : ‖V z‖ = d * ‖z‖ := by simp [V, Real.norm_of_nonneg hd₀.le]
    have hcx : |center j| ≤ |x| + 1 := by
      have h := abs_add_le (center j - x) x
      rw [sub_add_cancel, abs_sub_comm] at h
      linarith
    have hxz : |x| ≤ ‖z‖ + 1 := by
      have h := norm_sub_norm_le (x : ℂ) z
      rwa [norm_sub_rev, hdist, Complex.norm_real, Real.norm_eq_abs, sub_le_iff_le_add'] at h
    have hn : |(j.2 : ℝ)| ≤ d * (‖z‖ + 2) := by
      have he : |(j.2 : ℝ)| = d * |center j| := by
        dsimp only [center]; rw [abs_div, abs_of_pos hd₀]; field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left (by linarith) hd₀.le
    let A := ∑ i, |((L.coord j.1).toAdd i : ℝ)|
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hcmp : Q j ≤ (2+2*d) * (1 + ‖V z‖ + A) := by
      change 2 + A + |(j.2 : ℝ)| ≤ _
      rw [mul_add, ← hzn] at hn
      nlinarith [norm_nonneg (V z), mul_nonneg hd₀.le (norm_nonneg (V z)), mul_nonneg hd₀.le hA]
    calc
      _ ≤ ((2+2*d) * (1 + ‖V z‖ + A))^m * ‖G j z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hQ j).le hcmp m) (norm_nonneg _)
      _ ≤ _ := by rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left (hK _ _ hreal) (by positivity)
  have hder := Real.iteratedDeriv_window_mul_entire Q center hQ ψ hψ hsψ G hG hlocal
  let r (j : J) := 𝓕 (f j)
  have hcomp (j : J) : HasCompactSupport (f j) := isCompact_Icc.of_isClosed_subset isClosed_closure (hsup j)
  have hrc (j : J) : Continuous (r j) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ ((hf j).continuous.integrable_of_hasCompactSupport (hcomp j))
  obtain ⟨c,hc,hmap⟩ := spectral_logNorm_map (F := F)
  let k (j : J) (g : C𝔽) := ((((χ j.1.val)⁻¹ g : Circle) : ℂ)) * (((c : ℝ) : ℂ)⁻¹ * r j (logIdeleClassNorm F g))
  refine ⟨k, fun j ↦ (continuous_subtype_val.comp ((χ j.1.val)⁻¹).continuous).mul
    (continuous_const.mul ((hrc j).comp spectral_logNorm_continuous)), fun m ↦ ?_, fun j η t q ↦ ?_⟩
  · obtain ⟨K,hK,h⟩ := Real.fourier_window_weighted_integral Q center hQ f hf hsup hder (s/2) m
    refine ⟨K,hK,fun j ↦ ?_⟩
    have hw := phase_lift_weight (χ j.1.val) (r j) (hrc j) hc hmap (fun y ↦ (1+|y|)^(s/2))
      ((continuous_const.add continuous_abs).rpow_const fun y ↦ Or.inl (show 1+|y| ≠ 0 by positivity)) (h j).1
    simpa only [neg_zero, zero_mul, Real.exp_zero, max_self, one_mul] using
      And.intro hw.1 (show Q j^m * _ ≤ K from (congrArg (Q j^m * ·) hw.2).le.trans (h j).2)
  · have hr := Real.fourier_window_moments (f j) (hf j) (hcomp j) q t
    have h := spectral_lift_kernel_moments (fun η ↦ χ η) (spectralSectionLift_spec τ hτ).2.1
      j.1.val (r j) (hrc j) hc hmap ((t : ℂ)*Complex.I) q hr.1 η
    refine ⟨h.1, h.2.trans ?_⟩
    split_ifs with he
    · subst η
      rw [hr.2]
      congr 2
      funext y
      have he₁ : d * (y / d - center j) = y - (j.2 : ℝ) := by dsimp only [center]; field_simp
      have he₂ : V ((y / d : ℝ) : ℂ) = (y : ℂ) * Complex.I := by
        dsimp only [V]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hd₀.ne']
      change (θ (d * (y / d - center j)) : ℂ) * M(φ, χ j.1.val, V ((y/d : ℝ) : ℂ)) = _
      rw [he₁, he₂]
    · rfl

private theorem window_derivative_eq_zero (θ : ℝ → ℝ) (hs : tsupport θ ⊆ Icc (-1) 1)
    (f : ℝ → ℂ) (t n : ℝ) (hout : 2 ≤ |t - n|) (q : ℕ) :
    iteratedDeriv q (fun x : ℝ ↦ (θ (x - n) : ℂ) * f x) t = 0 := by
  have h : (fun x : ℝ ↦ (θ (x - n) : ℂ) * f x) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    have he : ∀ᶠ x in 𝓝 t, 1 < |x - n| :=
      Filter.Tendsto.eventually_const_lt (by linarith : 1 < |t - n|) (show Continuous (fun x : ℝ ↦ |x - n|) from (continuous_id.sub continuous_const).abs).continuousAt
    filter_upwards [he] with x hx
    have hzero : θ (x - n) = 0 := notMem_support.mp (fun hh ↦ hx.not_ge (abs_le.mpr (hs (subset_closure hh))))
    simp [hzero]
  simpa using h.iteratedDeriv_eq q

end SpectralBlocks

open SpectralBlocks in
open Classical in
/-- Paper: Theorem 11.3.1.1, p. 597. The translates of a nonnegative smooth window partition the Mellin frequency line.
The finite-rank quotient blocks are absolutely summable in trace norm and sum to convolution. -/
theorem spectralLineConvolution_schatten_tendsto
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    {s : ℝ} (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (L : SpectralLevelLattice F) (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g) :
    let H := Q(a, h₀, hs₀(hs))
    let χ := spectralSectionLift τ hτ
    let J := lcaAnnihilator L.period × ℤ
    ∃ T : nuclearEndomorphisms H, T.val = spectralConvolution (F := F) a h₀ hs₀(hs) φ ∧
      ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ tsupport θ ⊆ Ioo (-1) 1 ∧ (∀ t, 0 ≤ θ t) ∧
        (∀ t : ℝ, HasSum (fun n : ℤ ↦ θ (t - n)) 1) ∧
        ∃ (k : J → C𝔽 → ℂ) (B : J → nuclearEndomorphisms H),
          (∀ j : J, IsSpectralKernelBlock a h₀ hs₀(hs) (k j) (B j)) ∧
          (∀ j : J, FiniteDimensional ℂ (LinearMap.range (B j).val.toLinearMap)) ∧
          (∃ C : ℝ, ∀ j : J, (Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) : ℝ) ≤
            C * Real.log (L.height j.1 j.2)) ∧
          (∀ m : ℕ, ∃ C : ℝ, ∀ j : J, L.height j.1 j.2 ^ m * ‖(B j).val‖ ≤ C) ∧
          (∀ (j : J) (η : PontryaginDual C₁) (t : ℝ),
            let f := fun g : C𝔽 ↦ k j g * ideleClassNormTwist (χ η) (shift(0, t)) g
            Integrable f μ𝔽 ∧ ∫ g, f g ∂μ𝔽 =
              if η = j.1.val then (θ (t - j.2) : ℂ) * M(φ, χ η, shift(0, t)) else 0) ∧
          Summable (fun j ↦ traceNorm (B j)) ∧
          Tendsto (fun S : Finset J ↦ traceNorm ((∑ j ∈ S, B j) - T)) atTop (𝓝 0) := by
  classical
  let χ := spectralSectionLift τ hτ
  let J := lcaAnnihilator L.period × ℤ
  obtain ⟨θ,hθ,hsupp,hnon,hpart⟩ := Real.exists_smooth_window_partition
  have hS : tsupport θ ⊆ Ioo (-1) 1 := hsupp.trans (Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨k, hc, hw, hmom⟩ := line_kernels τ hτ L φ θ hθ (hS.trans Ioo_subset_Icc_self) s
  have hblocks := blocks_of_window_moments τ hτ a L (α := 0) h₀ hs₀(hs) φ k hc hw
  have hm (η : PontryaginDual C₁) (z : ℂ) (hz : z.re ∈ Icc (-(0 : ℝ)) 0)
      (q : ℕ) (_ : q < mult(χ η, (a : ℂ) + z)) :
      (∀ j, Integrable (moment(k j, χ η, z, q)) μ𝔽) ∧
      (∀ j : J, (η ≠ j.1.val ∨ 2 ≤ |z.im - j.2|) → (∫ g, moment(k j, χ η, z, q) g ∂μ𝔽) = 0) ∧
      HasSum (fun j ↦ ∫ g, moment(k j, χ η, z, q) g ∂μ𝔽) (∫ g, moment(φ.val, χ η, z, q) g ∂μ𝔽) := by
    let t := z.im
    have hz₀ : z = (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [t, Complex.mul_re, Complex.mul_im]
      exact le_antisymm hz.2 (by simpa only [neg_zero] using hz.1)
    let f (x : ℝ) := M(φ,χ η,(x : ℂ) * Complex.I)
    have h (j : J) := hmom j η t q
    rw [hz₀]
    refine ⟨fun j ↦ (h j).1, fun j hout ↦ ?_, ?_⟩
    · rw [(h j).2]
      split_ifs with hj
      · obtain hfar := hout.resolve_left (not_not.mpr hj)
        have ht : 2 ≤ |t - (j.2 : ℝ)| := by simpa [Complex.mul_im] using hfar
        rw [window_derivative_eq_zero θ (hS.trans Ioo_subset_Icc_self) f t _ ht, mul_zero]
      · rfl
    · by_cases hη : η ∈ lcaAnnihilator L.period
      · let ω : lcaAnnihilator L.period := ⟨η, hη⟩
        let row (n : ℤ) : J := (ω,n)
        have hinj : Injective row := fun _ _ e ↦ congrArg Prod.snd e
        have hoff (j : J) (hj : j ∉ range row) :
            (∫ g, moment(k j, χ η,(t : ℂ)*Complex.I,q) g ∂μ𝔽) = 0 := by
          rw [(h j).2, ite_eq_right]
          intro e
          exact hj ⟨j.2, Prod.ext (Subtype.ext e) rfl⟩
        apply (hinj.hasSum_iff hoff).mp
        have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
            (((spectralStripRectangleMultiplier_mellin_entire φ (χ η)).contDiff.restrict_scalars ℝ).comp
              (Complex.ofRealCLM.contDiff.mul contDiff_const))
        rw [line_test_moments]
        apply ((Real.hasSum_iteratedDeriv_window_mul θ (hS.trans Ioo_subset_Icc_self) hθ hpart f hf t q).mul_left _).congr_fun
        intro n
        simpa [row, ω, f] using (h (row n)).2
      · rw [test_moment_off_level τ hτ L φ hφ η hη]
        apply hasSum_zero.congr_fun
        intro j
        have hne : η ≠ j.1.val := fun e ↦ hη (e ▸ j.1.property)
        simpa only [ite_eq_right hne] using (h j).2
  let claim (l : ℝ) (hI : l ≤ 0) : Prop :=
    let H := Q(a, hI, hs₀(hs))
    let χ := spectralSectionLift τ hτ
    let J := lcaAnnihilator L.period × ℤ
    ∃ T : nuclearEndomorphisms H, T.val = spectralConvolution (F := F) a hI hs₀(hs) φ ∧
      ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ tsupport θ ⊆ Ioo (-1) 1 ∧ (∀ t, 0 ≤ θ t) ∧
        (∀ t : ℝ, HasSum (fun n : ℤ ↦ θ (t - n)) 1) ∧
        ∃ (k : J → C𝔽 → ℂ) (B : J → nuclearEndomorphisms H),
          (∀ j : J, IsSpectralKernelBlock a hI hs₀(hs) (k j) (B j)) ∧
          (∀ j : J, FiniteDimensional ℂ (LinearMap.range (B j).val.toLinearMap)) ∧
          (∃ C : ℝ, ∀ j : J, (Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) : ℝ) ≤
            C * Real.log (L.height j.1 j.2)) ∧
          (∀ m : ℕ, ∃ C : ℝ, ∀ j : J, L.height j.1 j.2 ^ m * ‖(B j).val‖ ≤ C) ∧
          (∀ (j : J) (η : PontryaginDual C₁) (t : ℝ),
            let f := fun g : C𝔽 ↦ k j g * ideleClassNormTwist (χ η) (shift(0, t)) g
            Integrable f μ𝔽 ∧ ∫ g, f g ∂μ𝔽 =
              if η = j.1.val then (θ (t - j.2) : ℂ) * M(φ, χ η, shift(0, t)) else 0) ∧
          Summable (fun j ↦ traceNorm (B j)) ∧
          Tendsto (fun S : Finset J ↦ traceNorm ((∑ j ∈ S, B j) - T)) atTop (𝓝 0)
  change claim 0 h₀
  suffices claim (-0) hStrip(h₀) by simpa only [neg_zero] using this
  have hex := hblocks hm
  obtain ⟨T,hT,B,hB,hfd,hrank,hnorm,hsum,hlim⟩ := hex
  refine ⟨T,hT,θ,hθ,hS,hnon,hpart,k,B,hB,hfd,hrank,hnorm,?_,hsum,hlim⟩
  intro j η t
  simpa only [Complex.ofReal_zero, zero_add, pow_zero, mul_one, inv_one, one_mul, iteratedDeriv_zero] using hmom j η t 0

/-- Number the norm-one characters and, within each row, the selected zeros. -/
private theorem spectralLineConvolution_nuclear_indices {Z : Type*}
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (row : Z → PontryaginDual C₁) (point : Z → ℂ)
    (hinj : Injective (fun z ↦ (row z, point z))) (hz : ∀ z, 0 < order(χ (row z), point z)) :
    ∃ (r : PontryaginDual C₁ ↪ ℕ) (e : Z ↪ ℕ × ℕ), ∀ z, (e z).1 = r (row z) := by
  have hK := IsModulation.isCompact_ker (m := m𝔽) hm𝔽
  let : CompactSpace C₁ := isCompact_iff_compactSpace.mp hK
  let : LocallyCompactSpace C₁ := hK.isClosed.locallyCompactSpace
  let : SecondCountableTopology C₁ := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual C₁) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap C₁ Circle).secondCountableTopology
  let : Countable (PontryaginDual C₁) := countable_of_Lindelof_of_discrete
  let zeros (ω : PontryaginDual C₁) := {z : ℂ | 0 < order(χ ω, z)}
  have hc (ω) : (zeros ω).Countable := by
    obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec (χ ω)
    have hfinite : order(χ ω, (2 : ℂ)) ≠ ⊤ := by
      intro h
      have hp : 0 < order(χ ω, (2 : ℂ)) := by rw [h]; exact WithTop.coe_lt_top (0 : ℤ)
      have := completedHeckeL_continuation_zeros (χ ω) _ hL heq (by norm_num : 0 < (2 : ℂ).re) hp
      norm_num at this
    have hd : (zeros ω)ᶜ ∈ codiscrete ℂ := by
      filter_upwards [hL.meromorphicOn.codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top] with z hz'
      rcases hz'.2 with h | h
      · simp [zeros, h]
      · exact (hL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
          isPreconnected_univ (mem_univ _) (mem_univ z) hfinite h).elim
    let : DiscreteTopology (zeros ω) := isDiscrete_iff_discreteTopology.mp
      (compl_mem_codiscrete_iff.mp hd).2
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  let : Countable (⋃ ω, zeros ω) := (Set.countable_iUnion hc).to_subtype
  obtain ⟨r⟩ := nonempty_embedding_nat (PontryaginDual C₁)
  obtain ⟨c⟩ := nonempty_embedding_nat (⋃ ω, zeros ω)
  let pt (z : Z) : ⋃ ω, zeros ω := ⟨point z, mem_iUnion.mpr ⟨row z, hz z⟩⟩
  refine ⟨r, ⟨fun z ↦ (r (row z), c (pt z)), ?_⟩, fun _ ↦ rfl⟩
  intro i j hij
  exact hinj (Prod.ext (r.injective (congrArg Prod.fst hij))
    (congrArg Subtype.val (c.injective (congrArg Prod.snd hij))))

/-- Paper: Theorem 11.3.1.1, p. 597. Convolution on the line quotient is nuclear. -/
theorem spectralLineConvolution_nuclear {s : ℝ} (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) :
    let H := Q(a, h₀, hs₀(hs))
    IsNuclearOperator (E := H) (F := H) (spectralConvolution (F := F) a h₀ hs₀(hs) φ) := by
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ := q.comp ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  obtain ⟨L, hL⟩ := spectralTest_exists_levelLattice φ
  obtain ⟨T, hT, _⟩ := spectralLineConvolution_schatten_tendsto (F := F) a τ hτ hs φ L hL
  exact hT ▸ T.property

/-- A descended endomorphism has operator norm bounded by the ambient operator norm. -/
private theorem spectralConvolution_norm_le_of_quotient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : Submodule ℂ E) (A : E →L[ℂ] E) (B : (E ⧸ S) →L[ℂ] (E ⧸ S))
    (h : ∀ x, B (S.mkQ x) = S.mkQ (A x)) : ‖B‖ ≤ ‖A‖ := by
  refine B.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hnorm⟩ := Submodule.Quotient.norm_mk_lt (S := S) x
    (div_pos hε (show 0 < ‖A‖ + 1 by positivity))
  calc
    ‖B x‖ = ‖S.mkQ (A u)‖ := by rw [← hu]; exact congrArg norm (h u)
    _ ≤ ‖A u‖ := Submodule.Quotient.norm_mk_le S _
    _ ≤ ‖A‖ * (‖x‖ + ε / (‖A‖ + 1)) :=
      (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hnorm.le (norm_nonneg A))
    _ = ‖A‖ * ‖x‖ + ε * (‖A‖ / (‖A‖ + 1)) := by ring
    _ ≤ ‖A‖ * ‖x‖ + ε := by
      have hscale : ‖A‖ / (‖A‖ + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
      exact add_le_add_right (mul_le_of_le_one_right hε.le hscale) _

/-- The Hardy–Sobolev action is continuous in operator norm, and passing to
the quotient can only decrease the norm. -/
private theorem spectralConvolution_opNorm_continuous {l r s : ℝ} (hI : l ≤ r) (hs : 0 ≤ s) :
    Continuous (spectralConvolution (F := F) a hI hs) := by
  let A := (spectralConvolution_isLinear (F := F) a hI hs).mk' (spectralConvolution (F := F) a hI hs)
  let B (φ : BruhatCompactSupport C𝔽) : W(l, r, s) →L[ℂ] W(l, r, s) :=
    (testAction(l, r, s, hI, hs) φ : W(l, r, s) →L[ℂ] W(l, r, s))
  have htest : Continuous B := continuous_hardySobolevTestAction μ𝔽 m𝔽 l r s hI hs
  have hn (φ : BruhatCompactSupport C𝔽) : ‖A φ‖ ≤ ‖B φ‖ :=
    spectralConvolution_norm_le_of_quotient (Θ(a, hI, hs)) _ _
      (spectralConvolution_mkQ (F := F) a hI hs φ)
  have hB0 : B 0 = 0 := map_zero (testAction(l, r, s, hI, hs))
  change Continuous A
  apply continuous_of_tendsto_nhds_zero A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hn ?_
  have hc : Tendsto (fun φ ↦ ‖B φ‖) (𝓝 0) (𝓝 ‖B 0‖) := htest.norm.continuousAt
  rwa [hB0, norm_zero] at hc

/-- The trace norm is a supremum of continuous finite sums of approximation numbers
on any operator-norm continuous family of trace-class operators. -/
private theorem spectralConvolution_traceNorm_lowerSemicontinuous {X H : Type*}
    [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : X → nuclearEndomorphisms H) (hT : Continuous (fun x ↦ (T x).val)) :
    LowerSemicontinuous (fun x ↦ traceNorm (T x)) := by
  let p (I : Finset ℕ) (x : X) := ∑ n ∈ I, approximationNumber (T x).val n
  have hbound (x : X) : BddAbove (range (fun I ↦ p I x)) :=
    ⟨traceNorm (T x), fun _ ⟨I, h⟩ ↦ h ▸
      spectralConvolutionFiniteSum_limit_of_traceCauchy_bound (T x) I⟩
  have hsum (x : X) : traceNorm (T x) = ⨆ I, p I x := by
    apply le_antisymm ?_ (ciSup_le fun I ↦ spectralConvolutionFiniteSum_limit_of_traceCauchy_bound (T x) I)
    have he := schattenNorm_one_eq_traceNorm (T x)
    simp only [schattenNorm, Real.rpow_one, div_one] at he
    rw [← he]
    exact Real.tsum_le_of_sum_le (spectralConvolutionFiniteSum_limit_of_traceCauchy_nonneg _)
      (fun I ↦ le_ciSup (hbound x) I)
  simp_rw [hsum]
  refine lowerSemicontinuous_ciSup hbound fun I ↦ Continuous.lowerSemicontinuous ?_
  apply continuous_finsetSum _ fun n _ ↦ ?_
  have hcont : Continuous (fun D : H →L[ℂ] H ↦ approximationNumber D n) :=
    (LipschitzWith.of_dist_le' (K := 1) (fun D E ↦ by
      simpa only [dist_eq_norm, Real.norm_eq_abs, one_mul] using abs_approximationNumber_sub_le D E n)).continuous
  exact hcont.comp hT

/-- A lower semicontinuous seminorm restricts continuously to each Fréchet stage of a
strict LF-space, whose topology is final locally convex. This is the Fréchet-stage
argument of `IsLFSpace.barrelled` from Appendix C. -/
private theorem spectralConvolution_continuous_of_lsc_seminorm {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (hE : IsStrictLFSpace E) (p : Seminorm ℂ E)
    (hp : LowerSemicontinuous p) : Continuous p := by
  obtain ⟨_, S, _, hS, _, htop⟩ := hE
  have hP : WithSeminorms
      (Subtype.val : {q : Seminorm ℂ E // ∀ k, Continuous (q ∘ (S k).subtype)} → Seminorm ℂ E) :=
    ⟨htop⟩
  apply hP.continuous_seminorm (i := ⟨p, ?_⟩)
  intro k
  obtain ⟨hadd, hpoly, hmetric, hcomplete⟩ := hS k
  let : UniformSpace (S k) := IsTopologicalAddGroup.rightUniformSpace (S k)
  let : IsUniformAddGroup (S k) := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace (S k) := hcomplete
  let : ContinuousSMul ℂ (S k) := PolynormableSpace.continuousSMul ℂ (S k)
  have : (uniformity (S k)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero (S k)]
    infer_instance
  have : BaireSpace (S k) := by
    let := UniformSpace.metricSpace (S k)
    infer_instance
  exact (p.comp (S k).subtype).continuous_of_lowerSemicontinuous (hp.comp continuous_subtype_val)

/-- A linear operator-norm continuous family of nuclear endomorphisms has a
trace-norm continuous lift when its domain is a strict LF-space. -/
private theorem spectralConvolution_traceNorm_lift {E H : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hE : IsStrictLFSpace E) (A : E →ₗ[ℂ] (H →L[ℂ] H)) (hA : Continuous A)
    (hn : ∀ x, IsNuclearOperator (A x)) :
    ∃ T : E →ₗ[ℂ] nuclearEndomorphisms H,
      (∀ x, (T x).val = A x) ∧ Tendsto (fun x ↦ traceNorm (T x)) (𝓝 0) (𝓝 0) := by
  let T := A.codRestrict (nuclearEndomorphisms H) hn
  refine ⟨T, fun _ ↦ rfl, ?_⟩
  let : Norm (nuclearEndomorphisms H) := ⟨traceNorm⟩
  let hcore := traceNorm_normedSpaceCore (H := H)
  let p : Seminorm ℂ E :=
    { toFun := fun x ↦ traceNorm (T x)
      map_zero' := by rw [map_zero]; exact (hcore.norm_eq_zero_iff _).mpr rfl
      add_le' := fun x y ↦ by rw [map_add]; exact hcore.norm_triangle _ _
      neg' := fun x ↦ by
        rw [map_neg, ← neg_one_smul ℂ (T x)]
        have h := hcore.norm_smul (-1 : ℂ) (T x)
        simpa only [norm_neg, norm_one, one_mul] using h
      smul' := fun c x ↦ by rw [map_smul]; exact hcore.norm_smul _ _ }
  have hp : LowerSemicontinuous p := spectralConvolution_traceNorm_lowerSemicontinuous T hA
  have hc := spectralConvolution_continuous_of_lsc_seminorm hE p hp
  change Tendsto p (𝓝 0) (𝓝 0)
  exact hc.tendsto' 0 0 p.map_zero'

/-- Paper: Theorem 11.3.1.1, p. 597. The convolution
action lifts to a linear map into the trace class, continuous at zero in trace norm. -/
theorem spectralLineConvolution_traceNorm_continuous {s : ℝ} (hs : 1 < s) :
    let H := Q(a, h₀, hs₀(hs))
    ∃ T : BruhatCompactSupport C𝔽 →ₗ[ℂ] nuclearEndomorphisms H,
      (∀ φ, (T φ).val = spectralConvolution (F := F) a h₀ hs₀(hs) φ) ∧
      Tendsto (fun φ : BruhatCompactSupport C𝔽 ↦ traceNorm (H := H) (T φ)) (𝓝 0) (𝓝 0) := by
  intro H
  let A : BruhatCompactSupport C𝔽 →ₗ[ℂ] (H →L[ℂ] H) :=
    (spectralConvolution_isLinear (F := F) a h₀ hs₀(hs)).mk'
      (spectralConvolution (F := F) a h₀ hs₀(hs))
  exact spectralConvolution_traceNorm_lift bruhatCompactSupport_strictLF A
    (spectralConvolution_opNorm_continuous (F := F) a h₀ hs₀(hs))
    (spectralLineConvolution_nuclear (F := F) a hs)

/-- Composition with the fixed input projection preserves operator-norm continuity.
Pointwise nuclearity then gives trace-norm continuity by the strict LF argument. -/
private theorem spectralProjectedConvolution_traceNorm_lift {l r s : ℝ}
    (hI : l ≤ r) (hs : 0 ≤ s)
    (hn : ∀ φ : BruhatCompactSupport C𝔽, IsNuclearOperator (ambient(a, hI, hs, φ))) :
    ∃ T : BruhatCompactSupport C𝔽 →ₗ[ℂ] nuclearEndomorphisms W(l, r, s),
      (∀ φ, (T φ).val = ambient(a, hI, hs, φ)) ∧
      Tendsto (fun φ ↦ traceNorm (T φ)) (𝓝 0) (𝓝 0) := by
  let H := W(l, r, s)
  let P : H →L[ℂ] H := (Θ(a, hI, hs)).orthogonal.starProjection
  let R := (ContinuousLinearMap.compL ℂ H H H).flip P
  let B : BruhatCompactSupport C𝔽 →ₗ[ℂ] (H →L[ℂ] H) := testAction(l, r, s, hI, hs)
  let A := R.toLinearMap.comp B
  have hB : Continuous B := continuous_hardySobolevTestAction μ𝔽 m𝔽 l r s hI hs
  exact spectralConvolution_traceNorm_lift bruhatCompactSupport_strictLF A
    (R.continuous.comp hB) hn

/-- The fixed-level projection argument includes the singleton interval. -/
private theorem spectralLineConvolution_projected_trace {s : ℝ} (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) :
    let T : nuclearEndomorphisms Q(a, h₀, hs₀(hs)) :=
      ⟨spectralConvolution (F := F) a h₀ hs₀(hs) φ, spectralLineConvolution_nuclear (F := F) a hs φ⟩
    ∃ S : nuclearEndomorphisms W(0, 0, s), S.val = ambient(a, h₀, hs₀(hs), φ) ∧
      hilbertTrace S = hilbertTrace T := by
  let statement (l : ℝ) (hl : l ≤ 0) :=
    ∀ hB : ∀ ψ : BruhatCompactSupport C𝔽,
        IsNuclearOperator (spectralConvolution (F := F) a hl hs₀(hs) ψ),
      let T : nuclearEndomorphisms Q(a, hl, hs₀(hs)) :=
        ⟨spectralConvolution (F := F) a hl hs₀(hs) φ, hB φ⟩
      ∃ S : nuclearEndomorphisms W(l, 0, s), S.val = ambient(a, hl, hs₀(hs), φ) ∧
        hilbertTrace S = hilbertTrace T
  have htransport (l : ℝ) (hl : l ≤ 0) (he : l = 0) : statement l hl → statement 0 h₀ := by
    subst l
    exact id
  have hstrip : statement (-0) (hStrip(h₀)) := by
    intro hB T
    have hL := spectralTest_exists_levelLattice (F := F) φ
    exact spectralConvolution_projected_trace_of_level (F := F) a h₀ hs₀(hs) hL.choose
      (fun ψ _ ↦ hB ψ) φ hL.choose_spec
  exact htransport (-0) (hStrip(h₀)) neg_zero hstrip (spectralLineConvolution_nuclear (F := F) a hs)

/-- Paper: Theorem 11.3.1.1, p. 597. Convolution after orthogonal projection
of the input depends continuously on the test in trace norm. -/
theorem spectralLineProjectedConvolution_traceNorm_continuous {s : ℝ} (hs : 1 < s) :
    ∃ T : BruhatCompactSupport C𝔽 →ₗ[ℂ] nuclearEndomorphisms W(0, 0, s),
      (∀ φ, (T φ).val = ambient(a, h₀, hs₀(hs), φ)) ∧
      Tendsto (fun φ ↦ traceNorm (T φ)) (𝓝 0) (𝓝 0) := by
  exact spectralProjectedConvolution_traceNorm_lift (F := F) a h₀ hs₀(hs) fun φ ↦ by
    obtain ⟨S, hS, _⟩ := spectralLineConvolution_projected_trace (F := F) a hs φ
    exact hS ▸ S.property

section StripTraceFormula

open InnerProductSpace
open scoped InnerProductSpace

local notation "Z(" χ ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
local notation "N(" χ ", " α ", " s ", " z ")" => spectralStripMultiplicity α s (z).val.2.1
  (mult(χ (z).val.1, shift(a + (z).val.2.1, (z).val.2.2)))

section InvariantBlockTrace

/-- Along a countably generated filter, strong convergence to the identity suffices for
convergence of the traces of left products with a fixed nuclear operator. -/
private theorem stripTrace_tendsto_strong {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter I} [l.IsCountablyGenerated]
    (P : I → H →L[ℂ] H) (hP : ∀ y, Tendsto (fun i ↦ P i y) l (𝓝 y))
    (T : nuclearEndomorphisms H) :
    Tendsto (fun i ↦ hilbertTrace ⟨P i * T.val, mul_mem_nuclearEndomorphisms_left (P i) T⟩)
      l (𝓝 (hilbertTrace T)) := by
  apply tendsto_iff_seq_tendsto.2
  intro u hu
  let A : traceClassOperators H H := ⟨T.val, (mem_traceClassOperators_iff_isNuclearOperator _).2 T.property⟩
  let B (n : ℕ) : nuclearEndomorphisms H :=
    ⟨P (u n) * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩
  obtain ⟨hm, hI, hlim⟩ := tendsto_schattenNorm_comp_left A (P ∘ u) (ContinuousLinearMap.id ℂ H)
    (fun y ↦ (hP y).comp hu)
  have hn : Tendsto (fun n ↦ traceNorm (B n - T)) atTop (𝓝 0) := by
    refine hlim.congr fun n ↦ ?_
    rw [← schattenNorm_one_eq_traceNorm]
    congr 1
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n ↦ ‖hilbertTrace (B n) - hilbertTrace T‖) atTop (𝓝 0)
  have hdiff (n : ℕ) : hilbertTrace (B n) - hilbertTrace T = hilbertTrace (B n - T) :=
    ((congrArg₂ (· - ·) (htr (B n)).symm (htr T).symm).trans (tr.map_sub _ _).symm).trans (htr _)
  simp only [hdiff]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_hilbertTrace_le (B n - T)) hn

/-- Finite independent moment functionals have biorthogonal vectors in their Riesz span. -/
private theorem stripDualTrace_finiteCoordinates {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype I] [DecidableEq I]
    (u : I → H) (hu : LinearIndependent ℂ u) :
    let V := Submodule.span ℂ (range u)
    let _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range u)
    ∃ y : I → H, (∀ i j, ⟪u j, y i⟫_ℂ = if i = j then 1 else 0) ∧
      ∀ v, V.starProjection v = ∑ i, ⟪u i, v⟫_ℂ • y i := by
  classical
  intro V hdim
  let ev : V →ₗ[ℂ] I → ℂ := LinearMap.pi fun i ↦ (innerSL ℂ (u i)).toLinearMap.comp V.subtype
  have hi : Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    have vanish (i : I) : ⟪u i, (v : H)⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    have hV : V ≤ (innerSL ℂ (v : H)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact inner_eq_zero_symm.mp (vanish i)
    exact Subtype.ext (inner_self_eq_zero.mp (hV v.property))
  have hs : Surjective ev := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ V = Module.finrank ℂ (I → ℂ) from
      (finrank_span_eq_card hu).trans (Module.finrank_fintype_fun_eq_card ℂ).symm)).mp hi
  let e := LinearEquiv.ofBijective ev ⟨hi, hs⟩
  let b := (Pi.basisFun ℂ I).map e.symm
  refine ⟨fun i ↦ (b i : H), fun i j ↦ ?_, fun v ↦ ?_⟩
  · change e (b i) j = _
    simp [b, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  · let w : V := ⟨V.starProjection v, V.starProjection_apply_mem v⟩
    have hc (i : I) : b.repr w i = ⟪u i, v⟫_ℂ := by
      change (Pi.basisFun ℂ I).repr (e w) i = _
      rw [Pi.basisFun_repr]
      change ⟪u i, V.starProjection v⟫_ℂ = _
      rw [← V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
        (show u i ∈ V from Submodule.subset_span (mem_range_self i))]
    have he := congrArg (fun z : V ↦ (z : H)) (b.sum_repr w).symm
    simpa only [Submodule.coe_sum, Submodule.coe_smul, hc] using he

/-- A total family of independent moment functionals computes a nuclear trace if the
operator acts diagonally modulo the earlier moments of each finite block. -/
private theorem stripDualTrace_hasSum {H Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Countable Z] (N : Z → ℕ)
    (u : (z : Z) → Fin (N z) → H)
    (hu : LinearIndependent ℂ (fun i : (z : Z) × Fin (N z) ↦ u i.1 i.2))
    (hsep : ∀ v : H, (∀ z m, ⟪u z m, v⟫_ℂ = 0) → v = 0)
    (T : nuclearEndomorphisms H) (t : Z → ℂ)
    (hflag : ∀ z m v, (∀ k : Fin (N z), k < m → ⟪u z k, v⟫_ℂ = 0) →
      ⟪u z m, T.val v⟫_ℂ = t z * ⟪u z m, v⟫_ℂ) :
    HasSum (fun z ↦ (N z : ℂ) * t z) (hilbertTrace T) := by
  classical
  let I (K : Finset Z) := (z : ↥K) × Fin (N z.val)
  let b (K : Finset Z) (i : I K) := u i.1.val i.2
  let V (K : Finset Z) := Submodule.span ℂ (range (b K))
  let fi (K : Finset Z) : Fintype (I K) := inferInstanceAs (Fintype ((z : ↥K) × Fin (N z.val)))
  let dim (K : Finset Z) : FiniteDimensional ℂ (V K) := FiniteDimensional.span_of_finite ℂ (finite_range (b K))
  let P (K : Finset Z) := (V K).starProjection
  have mono : Monotone V := by
    intro K L h
    apply Submodule.span_mono
    rintro _ ⟨⟨z, m⟩, rfl⟩
    exact ⟨⟨⟨z.val, h z.property⟩, m⟩, rfl⟩
  have hd : ⊤ ≤ (⨆ K, V K).topologicalClosure := by
    apply (Submodule.topologicalClosure_eq_top_iff.mpr ?_).ge
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hsep
    intro z m
    have hmem : u z m ∈ V {z} :=
      Submodule.subset_span (show b {z} ⟨⟨z, Finset.mem_singleton_self z⟩, m⟩ ∈ range (b {z}) from mem_range_self _)
    exact (Submodule.mem_orthogonal _ _).mp hv _ ((le_iSup V {z}) hmem)
  have hsot (v : H) := Submodule.starProjection_tendsto_self V mono v hd
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  have hfin (K : Finset Z) :
      hilbertTrace ⟨P K * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩ =
        ∑ z ∈ K, (N z : ℂ) * t z := by
    have hi : Injective (fun i : I K ↦ (⟨i.1.val, i.2⟩ : (z : Z) × Fin (N z))) := by
      rintro ⟨⟨z, hz⟩, m⟩ ⟨⟨w, hw⟩, n⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      cases eq_of_heq h
      rfl
    obtain ⟨y, hy, hP⟩ := stripDualTrace_finiteCoordinates (b K) (hu.comp _ hi)
    let r (i : I K) : nuclearEndomorphisms H :=
      ⟨((innerSL ℂ (b K i)).comp T.val).smulRight (y i), smulRight_mem_nuclearEndomorphisms _ _⟩
    have heq : (⟨P K * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩ : nuclearEndomorphisms H) =
        ∑ i, r i := by
      apply Subtype.ext
      ext v
      simpa [P, V, r, ContinuousLinearMap.mul_def, Submodule.coe_sum] using hP (T.val v)
    rw [heq, ← htr, map_sum]
    calc
      _ = ∑ i : I K, t i.1.val := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htr, hilbertTrace_smulRight]
        change ⟪u i.1.val i.2, T.val (y i)⟫_ℂ = _
        have hlower (k : Fin (N i.1.val)) (hk : k < i.2) : ⟪u i.1.val k, y i⟫_ℂ = 0 := by
          have hne : i ≠ (⟨i.1, k⟩ : I K) := by
            intro h
            exact hk.ne (eq_of_heq (Sigma.mk.inj h.symm).2)
          exact (hy i ⟨i.1, k⟩).trans (ite_eq_right hne)
        rw [hflag i.1.val i.2 _ hlower]
        have hone : ⟪u i.1.val i.2, y i⟫_ℂ = 1 := (hy i i).trans (ite_eq_left rfl)
        rw [hone, mul_one]
      _ = _ := by
        change (∑ i : (z : ↥K) × Fin (N z.val), t i.1.val) = _
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact Finset.sum_attach K (fun z ↦ (N z : ℂ) * t z)
  exact (stripTrace_tendsto_strong P hsot T).congr hfin

end InvariantBlockTrace

section StripConvolutionCoefficients

variable {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)

local notation "logNorm" => (logIdeleClassNorm F)
local notation "D" => spectralSobolevDualEmbedding F a (hStrip(hα)) hs₀(hs)
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "jet(" z ", " m ")" => ⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩
local notation "J(" χ ")" => SpectralStripJetIndex (F := F) χ a α s

/-- A quotient jet functional evaluates on a representative by its explicit Haar moment. -/
private theorem spectralStripConvolution_jet_eval
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a α s) (f : StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hf : D f = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))) (v : W(-α, α, s)) :
    Integrable (fun y ↦ v y * raw(χ, j) y) μ𝔽 ∧
      f ((Θ(a, hStrip(hα), hs₀(hs))).mkQL v) = ∫ y, v y * raw(χ, j) y ∂μ𝔽 := by
  let w (g : C𝔽) := intervalSobolevDensity (-α) α s (logNorm g)
  have hw : Measurable w := by
    have hD : Continuous (intervalSobolevDensity (-α) α s) := by
      unfold intervalSobolevDensity
      fun_prop
    exact hD.measurable.comp ((NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).measurable.log)
  have habs : μ𝔽 ≪ (μ𝔽).withDensity (fun g ↦ ENNReal.ofReal (w g)⁻¹) := by
    refine withDensity_absolutelyContinuous' hw.inv.ennreal_ofReal.aemeasurable (.of_forall fun g ↦ ?_)
    refine ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ?_)
    exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hae : (D f : C𝔽 → ℂ) =ᵐ[μ𝔽] raw(χ, j) := by
    rw [hf]
    exact habs.ae_le (MemLp.coeFn_toLp _)
  have he := spectralSobolevPairing_dual (hStrip(hα)) hs₀(hs) (f.comp ((Θ(a, hStrip(hα), hs₀(hs))).mkQL)) v
  change Integrable (fun y ↦ v y * D f y) μ𝔽 ∧
      f ((Θ(a, hStrip(hα), hs₀(hs))).mkQL v) = ∫ y, v y * D f y ∂μ𝔽 at he
  have hEq := hae.mono fun y hy ↦ congrArg (v y * ·) hy
  exact ⟨he.1.congr hEq, he.2.trans (integral_congr_ae hEq)⟩

/-- If the lower moments vanish, translation multiplies the top moment by the norm twist. -/
private theorem spectralStripConvolution_jet_translate (η : PontryaginDual C𝔽) (b t : ℝ)
    (m : ℕ) (v : W(-α, α, s))
    (hint : ∀ i ≤ m, Integrable (fun x ↦ v x * spectralZeroJet η b t i x) μ𝔽)
    (hzero : ∀ i < m, ∫ x, v x * spectralZeroJet η b t i x ∂μ𝔽 = 0) (g : C𝔽) :
    let τ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs)
    ∫ y, τ g v y * spectralZeroJet η b t m y ∂μ𝔽 =
      ideleClassNormTwist η (shift(b, t)) g * ∫ y, v y * spectralZeroJet η b t m y ∂μ𝔽 := by
  intro τ
  let T := ideleClassNormTwist η ((b : ℂ) + (t : ℂ) * Complex.I)
  let L (y : C𝔽) : ℂ := logNorm y
  let c (i : ℕ) := T g * L g ^ (m - i) * (m.choose i : ℂ)
  have hlog (y : C𝔽) : L (g * y) = L y + L g := by
    dsimp only [L, logIdeleClassNorm]
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.2 (ideleClassNorm F g).ne_zero)
      (NNReal.coe_ne_zero.2 (ideleClassNorm F y).ne_zero), Complex.ofReal_add, add_comm]
  have hsum (y : C𝔽) : v y * spectralZeroJet η b t m (g * y) =
      ∑ i ∈ Finset.range (m + 1), c i * (v y * spectralZeroJet η b t i y) := by
    change v y * (T (g * y) * L (g * y) ^ m) = _
    rw [map_mul, hlog, add_pow]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v y * (T g * T y * (L y ^ i * L g ^ (m - i) * (m.choose i : ℂ))) =
      (T g * L g ^ (m - i) * (m.choose i : ℂ)) * (v y * (T y * L y ^ i))
    ring
  let J := spectralZeroJet η b t m
  let H (y : C𝔽) := v (g⁻¹ * y) * J y
  calc
    _ = ∫ y, H y ∂μ𝔽 := integral_congr_ae
      ((hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs) g v).mono
        fun y hy ↦ congrArg (· * J y) hy)
    _ = ∫ y, H (g * y) ∂μ𝔽 := (integral_mul_left_eq_self H g).symm
    _ = ∫ y, v y * J (g * y) ∂μ𝔽 := by simp only [H, inv_mul_cancel_left]
    _ = _ := by
      simp_rw [show ∀ y, v y * J (g * y) = _ from hsum]
      rw [integral_finsetSum _ fun i hi ↦ (hint i (Finset.mem_range_succ_iff.mp hi)).const_mul (c i)]
      simp_rw [integral_const_mul]
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_range_succ_iff.mpr le_rfl)]
      · simp [c, T]
      · intro i hi hne
        rw [hzero i (lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne), mul_zero]

/-- On the common kernel of all lower moments at this zero, the selected jet coordinate
of the convolution is the Mellin value times the same coordinate of the input. -/
private theorem spectralStripConvolution_jet_top
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (f : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hj : ∀ j, D (f j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽) (z : Z(χ, α)) (m : Fin (N(χ, α, s, z)))
    (u : Q(a, hStrip(hα), hs₀(hs)))
    (hlower : ∀ k : Fin (N(χ, α, s, z)), k < m → f (jet(z, k)) u = 0) :
    f (jet(z, m)) (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ u) =
      M(φ, χ z.val.1, shift(z.val.2.1, z.val.2.2)) * f (jet(z, m)) u := by
  let θ := globalThetaSobolev_prev F a (hStrip(hα)) hs₀(hs)
  obtain ⟨v, hv⟩ := θ.mkQ_surjective u
  let J (i : ℕ) := spectralZeroJet (χ z.val.1) z.val.2.1 z.val.2.2 i
  let j : J(χ) := jet(z, m)
  let τ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs)
  let ℓ := (f j).comp θ.mkQL
  let η := ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2))
  have heval (j : J(χ)) (w : W(-α, α, s)) :=
    spectralStripConvolution_jet_eval (a := a) hα hs χ j (f j) (hj j) w
  have hint (i : ℕ) (hi : i ≤ m.val) : Integrable (fun y ↦ v y * J i y) μ𝔽 := by
    let k : Fin (N(χ, α, s, z)) := ⟨i, hi.trans_lt m.isLt⟩
    exact (heval (jet(z, k)) v).1
  have hzero (i : ℕ) (hi : i < m.val) : ∫ y, v y * J i y ∂μ𝔽 = 0 := by
    let k : Fin (N(χ, α, s, z)) := ⟨i, hi.trans m.isLt⟩
    refine (heval (jet(z, k)) v).2.symm.trans ?_
    change f (jet(z, k)) (θ.mkQ v) = 0
    exact (congrArg (f (jet(z, k))) hv).trans (hlower k hi)
  have htop : ∫ y, v y * J m.val y ∂μ𝔽 = f j u :=
    (heval j v).2.symm.trans (congrArg (f j) hv)
  have hτ (g : C𝔽) : ℓ (τ g v) = η g * f j u :=
    (heval j (τ g v)).2.trans ((spectralStripConvolution_jet_translate hα hs
      (χ z.val.1) z.val.2.1 z.val.2.2 m.val v hint hzero g).trans (congrArg (η g * ·) htop))
  have hP := bruhatRegularizedAction_apply μ𝔽 τ
    (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs)).choose_spec.2 φ v
  have he := congrArg (fun p : PettisWeakCompletion W(-α, α, s) ↦
    (show Module.Dual ℂ (StrongDual ℂ W(-α, α, s)) from p) ℓ) hP.2
  change ℓ (hardySobolevTestAction μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs) φ v) =
    ∫ g, ℓ (φ.val g • τ g v) ∂μ𝔽 at he
  have hM := (spectralConvolution_mellin_integrable φ (χ z.val.1) (shift(z.val.2.1, z.val.2.2))).2
  calc
    _ = ℓ (hardySobolevTestAction μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs) φ v) :=
      (congrArg (fun w ↦ f j (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ w)) hv.symm).trans
        (congrArg (f j) (spectralConvolution_mkQ a (hStrip(hα)) hs₀(hs) φ v))
    _ = ∫ g, ℓ (φ.val g • τ g v) ∂μ𝔽 := he
    _ = ∫ g, (φ.val g * η g) * f j u ∂μ𝔽 := integral_congr_ae (.of_forall fun g ↦ by
      exact (map_smul ℓ _ _).trans ((congrArg (φ.val g * ·) (hτ g)).trans (mul_assoc _ _ _).symm))
    _ = _ := (integral_mul_const _ _).trans (congrArg (· * f j u) hM.symm)

/-- Paper: Theorem 11.3.2.1, p. 602. In a basis realizing the strip jets, the
convolution matrix has no coefficients between distinct zeros. Each diagonal coefficient
is the Mellin value at the unshifted exponent of its zero. -/
theorem spectralStripConvolution_jetCoefficients
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (f : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x f)
    (hj : ∀ j, D (f j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽) :
    (∀ (z z' : Z(χ, α)), z ≠ z' → ∀ (m : Fin (N(χ, α, s, z))) (n : Fin (N(χ, α, s, z'))),
      f (jet(z, m)) (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ (x (jet(z', n)))) = 0) ∧
    (∀ (z : Z(χ, α)) (m : Fin (N(χ, α, s, z))),
      f (jet(z, m)) (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ (x (jet(z, m)))) =
        M(φ, χ z.val.1, shift(z.val.2.1, z.val.2.2))) := by
  have coeff := spectralStripConvolution_jet_top a hα hs χ f hj φ
  constructor
  · intro z z' hzz m n
    have hindex (k : Fin (N(χ, α, s, z))) : (jet(z', n) : J(χ)) ≠ jet(z, k) := by
      intro h
      exact hzz (Subtype.ext (congrArg (fun u : J(χ) ↦ (u.val.1, u.val.2.1, u.val.2.2.1)) h).symm)
    exact (coeff z m _ (fun k _ ↦ hb.2.1 _ _ (hindex k))).trans
      ((congrArg (_ * ·) (hb.2.1 _ _ (hindex m))).trans (mul_zero _))
  · intro z m
    have hindex (k : Fin (N(χ, α, s, z))) (hk : k < m) : (jet(z, m) : J(χ)) ≠ jet(z, k) := by
      intro h
      exact (ne_of_lt hk) (Fin.ext (congrArg (fun u : J(χ) ↦ u.val.2.2.2) h).symm)
    exact (coeff z m _ (fun k hk ↦ hb.2.1 _ _ (hindex k hk))).trans
      ((congrArg (_ * ·) (hb.1 _)).trans (mul_one _))

end StripConvolutionCoefficients

/-- Linear independence passes to the conjugate Riesz representatives. -/
private theorem stripDualTrace_riesz_independent {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : J → StrongDual ℂ H)
    (hf : LinearIndependent ℂ f) :
    LinearIndependent ℂ (fun j ↦ (toDual ℂ H).symm (f j)) := by
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  have h' := congrArg (toDual ℂ H) h
  simp only [map_sum, map_smulₛₗ, LinearIsometryEquiv.apply_symm_apply, map_zero] at h'
  have hz := linearIndependent_iff'.mp hf s _ h' i hi
  simpa using hz

/-- The common-kernel identity lifts the strip moments to a separating family on the quotient. -/
private theorem stripDualTrace_separating (a : ℝ) (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) :
    let J := SpectralStripJetIndex χ a α s
    let H := Q(a, hStrip(hα), hs)
    let D := spectralSobolevDualEmbedding F a (hStrip(hα)) hs
    let raw (j : J) := spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2
    (∀ v, v ∈ Θ(a, hStrip(hα), hs) ↔
      ∀ j, spectralSobolevPairing v ((spectralStripJet_memLp χ hα hs j).toLp (raw j)) = 0) →
    ∃ f : J → StrongDual ℂ H,
      (∀ j, D (f j) = (spectralStripJet_memLp χ hα hs j).toLp (raw j)) ∧
      ∀ v : H, (∀ j, f j v = 0) → v = 0 := by
  classical
  intro J H D raw hK
  let θ := Θ(a, hStrip(hα), hs)
  let w (j : J) := (spectralStripJet_memLp χ hα hs j).toLp (raw j)
  have hr (j : J) : w j ∈ Set.range D := by
    rw [(spectralSobolevDualEmbedding_isometry_range (F := F) a (hStrip(hα)) hs).2]
    exact fun v hv ↦ (hK v).mp hv j
  choose f hf using hr
  refine ⟨f, hf, ?_⟩
  intro v hv
  obtain ⟨y, hy⟩ := θ.mkQ_surjective v
  rw [← hy]
  apply (spectralSobolevQuotient_eq_zero a (hStrip(hα)) hs y).mpr
  apply (hK y).mpr
  intro j
  have hp : f j (θ.mkQ y) = spectralSobolevPairing y (D (f j)) :=
    (spectralSobolevPairing_dual (hStrip(hα)) hs ((f j).comp θ.mkQL) y).2
  rw [hy, hv, hf] at hp
  exact hp.symm

/-- Quotient trace formula under the Hilbert common-kernel description of the retained jets.
This supplies the scalar sum in the common trace formula. -/
theorem spectralStripConvolution_trace_of_commonKernel (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {τ : ℝ≥0ˣ →ₜ* C𝔽} (_hχ : IsSpectralBasepointChoice τ χ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (hk : ∀ v, v ∈ Θ(a, hStrip(hα), hs₀(hs)) ↔ ∀ j : SpectralStripJetIndex χ a α s,
      spectralSobolevPairing v ((spectralStripJet_memLp χ hα hs₀(hs) j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) = 0) :
    let H := Q(a, hStrip(hα), hs₀(hs))
    let term (z : Z(χ, α)) := (N(χ, α, s, z) : ℂ) * M(φ, χ z.val.1, shift(z.val.2.1, z.val.2.2))
    ∀ (T : nuclearEndomorphisms H),
      T.val = spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ →
      Summable (fun z ↦ ‖term z‖) ∧ HasSum term (hilbertTrace (H := H) T) := by
  intro H term T hT
  classical
  obtain ⟨_, e, _⟩ := spectralLineConvolution_nuclear_indices χ
    (fun z : Z(χ, α) ↦ z.val.1) (fun z ↦ shift(a + z.val.2.1, z.val.2.2)) (by
      intro i j h
      have hrow := congrArg Prod.fst h
      have hre := congrArg (fun p ↦ (p.2 : ℂ).re) h
      have him := congrArg (fun p ↦ (p.2 : ℂ).im) h
      exact Subtype.ext (Prod.ext hrow
        (Prod.ext (by simpa using hre) (by simpa using him)))) (fun z ↦ z.property.2)
  let : Countable (Z(χ, α)) := e.injective.countable
  let count (z : Z(χ, α)) := N(χ, α, s, z)
  let jet (z : Z(χ, α)) (m : Fin (count z)) : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s :=
    ⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩
  let index (j : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s) : (z : Z(χ, α)) × Fin (count z) :=
    ⟨⟨(j.val.1, j.val.2.1, j.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα j⟩, ⟨j.val.2.2.2, j.property⟩⟩
  let equiv : ((z : Z(χ, α)) × Fin (count z)) ≃ SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s :=
    ⟨fun zm ↦ jet zm.1 zm.2, index, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨f, hf, hsep⟩ := stripDualTrace_separating a χ hα hs₀(hs) hk
  let D := spectralSobolevDualEmbedding F a (hStrip(hα)) hs₀(hs)
  have hli : LinearIndependent ℂ f := LinearIndependent.of_comp D (by
    have eqw : D ∘ f = _ := funext hf
    rw [eqw]
    exact spectralStripJet_toLp_linearIndependent χ _hχ a hα hs₀(hs))
  let u (z : Z(χ, α)) (m : Fin (count z)) := (toDual ℂ H).symm (f (jet z m))
  have hu : LinearIndependent ℂ (fun i : (z : Z(χ, α)) × Fin (count z) ↦ u i.1 i.2) :=
    (stripDualTrace_riesz_independent f hli).comp equiv equiv.injective
  have heval (z : Z(χ, α)) (m : Fin (count z)) (v : H) :
      ⟪u z m, v⟫_ℂ = f (jet z m) v := toDual_symm_apply
  have htotal (v : H) (hv : ∀ z m, ⟪u z m, v⟫_ℂ = 0) : v = 0 := by
    apply hsep v
    intro i
    obtain ⟨⟨z, m⟩, rfl⟩ := equiv.surjective i
    exact (heval z m v).symm.trans (hv z m)
  have ht : HasSum term (hilbertTrace T) := stripDualTrace_hasSum count u hu htotal T
    (fun z ↦ M(φ, χ z.val.1, shift(z.val.2.1, z.val.2.2))) (by
      intro z m v hlow
      simp only [heval] at hlow ⊢
      rw [hT]
      exact spectralStripConvolution_jet_top a hα hs χ f hf φ z m v hlow)
  exact ⟨ht.summable.norm, ht⟩

/-- The strict-boundary line zero sum is the width-zero strip zero sum. -/
private theorem spectralLineConvolution_trace_sum
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    {s : ℝ} (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) :
    let χ := spectralSectionLift τ hτ
    let term (z : Z(χ)) := (N(χ, s, z) : ℂ) * M(φ, χ z.val.1, shift(0, z.val.2))
    ∀ T : nuclearEndomorphisms Q(a, h₀, hs₀(hs)),
      T.val = spectralConvolution (F := F) a h₀ hs₀(hs) φ → HasSum term (hilbertTrace T) := by
  intro χ term
  let claim (l : ℝ) (hl : l ≤ 0) := ∀ T : nuclearEndomorphisms Q(a, hl, hs₀(hs)),
    T.val = spectralConvolution (F := F) a hl hs₀(hs) φ → HasSum term (hilbertTrace T)
  have transport (l : ℝ) (hl : l ≤ 0) (he : l = 0) : claim l hl → claim 0 h₀ := by
    subst l
    exact id
  have hsum : claim (-0) (hStrip(h₀)) := by
    intro U hU
    let Z₀ := {z : PontryaginDual C₁ × ℝ × ℝ //
      z.2.1 ∈ Icc (-(0 : ℝ)) 0 ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
    have hoff (z : Z₀) : z.val.2.1 = 0 := by simpa using z.property.1
    let e : Z(χ) ≃ Z₀ :=
      { toFun := fun z ↦ ⟨(z.val.1, 0, z.val.2), by simp, by simpa only [add_zero] using z.property⟩
        invFun := fun z ↦ ⟨(z.val.1, z.val.2.2), by simpa only [hoff z, add_zero] using z.property.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun z ↦ Subtype.ext (Prod.ext rfl (Prod.ext (hoff z).symm rfl)) }
    let t (z : Z₀) := (spectralStripMultiplicity 0 s z.val.2.1
      (mult(χ z.val.1, shift(a + z.val.2.1, z.val.2.2))) : ℂ) *
      M(φ, χ z.val.1, shift(z.val.2.1, z.val.2.2))
    have hχ := spectralSectionLift_spec τ hτ
    have h : HasSum t (hilbertTrace U) :=
      (spectralStripConvolution_trace_of_commonKernel (F := F) a (fun ω ↦ χ ω) hχ h₀ hs φ
        (spectralStripJet_commonKernel (a := a) (fun ω ↦ χ ω) hχ h₀ hs₀(hs)) U hU).2
    have he (z : Z(χ)) : t (e z) = term z := by
      simp only [t, e, Equiv.coe_fn_mk, term, add_zero, spectralStripMultiplicity_boundary
        (le_refl (0 : ℝ)) (Or.inr rfl)]
    exact (e.hasSum_iff.mpr h).congr_fun fun z ↦ (he z).symm
  exact transport (-0) (hStrip(h₀)) neg_zero hsum

/-- Paper: Theorem 11.3.1.1, p. 597. The projected ambient convolution and the
quotient convolution have the same trace. The absolutely convergent sum uses the
section-trivial lifts and the strict boundary multiplicity at the zeros on the translated line. -/
theorem spectralLineConvolution_trace (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    {s : ℝ} (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) :
    let χ := spectralSectionLift τ hτ
    let term (z : Z(χ)) := (N(χ, s, z) : ℂ) * M(φ, χ z.val.1, shift(0, z.val.2))
    ∃ (T : nuclearEndomorphisms Q(a, h₀, hs₀(hs))) (S : nuclearEndomorphisms W(0, 0, s)),
      T.val = spectralConvolution (F := F) a h₀ hs₀(hs) φ ∧
      S.val = ambient(a, h₀, hs₀(hs), φ) ∧ Summable (fun z ↦ ‖term z‖) ∧
      HasSum term (hilbertTrace T) ∧ hilbertTrace S = hilbertTrace T := by
  intro χ term
  let T : nuclearEndomorphisms Q(a, h₀, hs₀(hs)) :=
    ⟨spectralConvolution (F := F) a h₀ hs₀(hs) φ, spectralLineConvolution_nuclear (F := F) a hs φ⟩
  have hproj := spectralLineConvolution_projected_trace (F := F) a hs φ
  have ht := spectralLineConvolution_trace_sum (F := F) a τ hτ hs φ T rfl
  exact ⟨T, hproj.choose, rfl, hproj.choose_spec.1, ht.summable.norm, ht, hproj.choose_spec.2⟩

end StripTraceFormula

section ApproximationDecay

/-- Freeness in the level coordinates and the finite kernel bound the number
of pairs of a compact character and an integer up to a given height. -/
private theorem spectralLevelLattice_height_finset (L : SpectralLevelLattice F) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ S : Finset (lcaAnnihilator L.period × ℤ),
      (∀ j, j ∈ S ↔ L.height j.1 j.2 ≤ N) ∧ S.card ≤ C * (N + 1) ^ (L.rank + 1) := by
  classical
  let : Finite L.coord.ker := L.finiteKer
  let : Fintype L.coord.ker := Fintype.ofFinite _
  obtain ⟨r, hr⟩ := L.onto.hasRightInverse
  refine ⟨Fintype.card L.coord.ker * 2 ^ (L.rank + 1), fun N ↦ ?_⟩
  let J := lcaAnnihilator L.period × ℤ
  let K : Set J := {j | L.height j.1 j.2 ≤ N}
  let I := Finset.Icc (-(N : ℤ)) N
  have hI (n : ℤ) (hn : |(n : ℝ)| ≤ N) : n ∈ I := by
    rw [abs_le] at hn
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast hn.1
    · exact_mod_cast hn.2
  have hcoord (j : K) (i : Fin L.rank) : (L.coord j.val.1).toAdd i ∈ I := by
    apply hI
    have hle := Finset.single_le_sum (f := fun i ↦ |((L.coord j.val.1).toAdd i : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hj := j.property
    change 2 + (∑ i, |((L.coord j.val.1).toAdd i : ℝ)|) + |(j.val.2 : ℝ)| ≤ N at hj
    linarith [abs_nonneg (j.val.2 : ℝ)]
  have hn (j : K) : j.val.2 ∈ I := by
    apply hI
    have hj := j.property
    change 2 + (∑ i, |((L.coord j.val.1).toAdd i : ℝ)|) + |(j.val.2 : ℝ)| ≤ N at hj
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i ↦ |((L.coord j.val.1).toAdd i : ℝ)|)
      (fun _ _ ↦ abs_nonneg _)]
  let p (j : K) : L.coord.ker × (Fin L.rank → I) × I :=
    (⟨j.val.1 / r (L.coord j.val.1), by
      rw [MonoidHom.mem_ker, map_div, hr, div_self']⟩,
      fun i ↦ ⟨(L.coord j.val.1).toAdd i, hcoord j i⟩, ⟨j.val.2, hn j⟩)
  have hp : Injective p := by
    intro j k h
    have hc : L.coord j.val.1 = L.coord k.val.1 := by
      apply Multiplicative.toAdd.injective
      funext i
      exact congrArg (fun x : L.coord.ker × (Fin L.rank → I) × I ↦ (x.2.1 i).val) h
    have hq := congrArg (fun x : L.coord.ker × (Fin L.rank → I) × I ↦ x.1.val) h
    change j.val.1 / r (L.coord j.val.1) = k.val.1 / r (L.coord k.val.1) at hq
    rw [hc] at hq
    exact Subtype.ext (Prod.ext (div_left_inj.mp hq) (congrArg (fun x ↦ x.2.2.val) h))
  let : Finite K := Finite.of_injective p hp
  let S := K.toFinite.toFinset
  refine ⟨S, fun j ↦ Set.Finite.mem_toFinset _, ?_⟩
  have hcard : I.card = 2 * N + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  let : Fintype K := K.toFinite.fintype
  have h := Fintype.card_le_of_injective p hp
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hcard] at h
  have hle : 2 * N + 1 ≤ 2 * (N + 1) := by omega
  calc S.card = Fintype.card K := Set.Finite.card_toFinset _
    _ ≤ Fintype.card L.coord.ker * ((2 * N + 1) ^ L.rank * (2 * N + 1)) := h
    _ ≤ Fintype.card L.coord.ker * ((2 * (N + 1)) ^ L.rank * (2 * (N + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hle _) hle)
    _ = _ := by rw [← pow_succ, mul_pow]; ring

/-- The zeroth approximation number measures the error of the only rank-zero map. -/
private theorem spectralApproximationNumber_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) :
    approximationNumber T 0 = ‖T‖ := by
  have he : {r | ∃ S : H →L[ℂ] H, S.toLinearMap.rank ≤ ((0 : ℕ) : Cardinal) ∧ r = ‖S - T‖} =
      {‖T‖} := by
    ext r
    constructor
    · rintro ⟨S, hS, rfl⟩
      have h : S.toLinearMap.rank = 0 := le_zero_iff.mp (by simpa using hS)
      rw [LinearMap.rank, Submodule.rank_eq_zero, LinearMap.range_eq_bot] at h
      have hzero : S = 0 := ContinuousLinearMap.coe_injective (by
        simpa only [ContinuousLinearMap.toLinearMap_zero] using h)
      simp [hzero]
    · rintro rfl
      exact ⟨0, by simp, by simp⟩
  unfold approximationNumber
  rw [he, csInf_singleton]

/-- Approximation numbers are bounded by the error of any competitor of the allowed rank. -/
private theorem spectralApproximationNumber_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : H →L[ℂ] H) {n : ℕ}
    (hB : B.toLinearMap.rank ≤ (n : Cardinal)) : approximationNumber A n ≤ ‖B - A‖ := by
  unfold approximationNumber
  exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨B, hB, rfl⟩

/-- Polynomial rank and errors of arbitrary polynomial order imply rapid approximation decay. -/
private theorem spectralApproximationNumber_rapid_of_approximants {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (T : ℕ → H →L[ℂ] H) {C d : ℕ} (hC : 0 < C) (hd : 0 < d)
    (hrank : ∀ N, (T N).toLinearMap.rank ≤ (↑(C * (N + 1) ^ d) : Cardinal))
    (herror : ∀ m : ℕ, ∃ K : ℝ, ∀ N : ℕ, ‖T N - A‖ ≤ K / ((N : ℝ) + 1) ^ m) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * approximationNumber A n) atTop (𝓝 0) := by
  intro k
  let D := d * k
  obtain ⟨K, hK⟩ := herror (D + 1)
  let M := (C : ℝ) ^ k * 2 ^ D * max K 0
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (M / ε)
  filter_upwards [eventually_ge_atTop (C * (R + 1) ^ d)] with n hn
  have hempty : ∃ N : ℕ, n < C * (N + 2) ^ d := by
    refine ⟨n, lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) ?_⟩
    calc n + 2 ≤ (n + 2) ^ d := Nat.le_self_pow hd.ne' _
      _ ≤ C * (n + 2) ^ d := le_mul_of_one_le_left (by positivity) hC
  let N := Nat.find hempty
  have hupper : n < C * (N + 2) ^ d := Nat.find_spec hempty
  have hlower : C * (N + 1) ^ d ≤ n := by
    cases hN : N with
    | zero => simpa only [hN, zero_add, one_pow, mul_one] using
        (le_trans (show C ≤ C * (R + 1) ^ d from le_mul_of_one_le_right
          (by positivity) (one_le_pow₀ (by omega))) hn)
    | succ j =>
      have hmin := Nat.find_min hempty (show j < Nat.find hempty by change j < N; omega)
      exact Nat.le_of_not_gt hmin
  have hRN : R ≤ N := by
    by_contra! h
    have hle : C * (N + 2) ^ d ≤ C * (R + 1) ^ d :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
    exact hupper.not_ge (hle.trans hn)
  have ht : approximationNumber A n ≤ ‖T N - A‖ :=
    spectralApproximationNumber_le A (T N) ((hrank N).trans (Nat.cast_le.mpr hlower))
  have hpow : (n : ℝ) ^ k ≤ (C : ℝ) ^ k * 2 ^ D * ((N : ℝ) + 1) ^ D := by
    have hreal : (n : ℝ) ≤ (C : ℝ) * ((N : ℝ) + 2) ^ d := by exact_mod_cast hupper.le
    calc (n : ℝ) ^ k ≤ ((C : ℝ) * ((N : ℝ) + 2) ^ d) ^ k :=
          pow_le_pow_left₀ (by positivity) hreal _
      _ = (C : ℝ) ^ k * ((N : ℝ) + 2) ^ D := by rw [mul_pow, pow_mul]
      _ ≤ (C : ℝ) ^ k * 2 ^ D * ((N : ℝ) + 1) ^ D := by
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (by positivity)
  have hp : 0 < (N : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (spectralConvolutionFiniteSum_limit_of_traceCauchy_nonneg A n))]
  calc
    _ ≤ ((C : ℝ) ^ k * 2 ^ D * ((N : ℝ) + 1) ^ D) *
        (max K 0 / ((N : ℝ) + 1) ^ (D + 1)) :=
      mul_le_mul hpow (ht.trans ((hK N).trans (div_le_div_of_nonneg_right (le_max_left _ _)
        (pow_pos hp _).le))) (spectralConvolutionFiniteSum_limit_of_traceCauchy_nonneg A n)
        (by positivity)
    _ = M / ((N : ℝ) + 1) := by dsimp only [M]; rw [pow_succ]; field_simp
    _ < ε := by
      apply (div_lt_iff₀ hp).2
      have h := (div_lt_iff₀ hε).1 hR
      have hrn : (R : ℝ) ≤ N := by exact_mod_cast hRN
      nlinarith

/-- Summing the height-truncated blocks gives the approximants specified by the
polynomial-count and rapid-decay estimates of the two block decompositions. -/
private theorem spectralConvolution_rapid_of_blocks {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L : SpectralLevelLattice F)
    (T : nuclearEndomorphisms H) (B : (lcaAnnihilator L.period × ℤ) → nuclearEndomorphisms H)
    (hf : ∀ j, FiniteDimensional ℂ (LinearMap.range (B j).val.toLinearMap))
    (hr : ∃ C : ℝ, ∀ j, (Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) : ℝ) ≤
      C * Real.log (L.height j.1 j.2))
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ j, L.height j.1 j.2 ^ m * ‖(B j).val‖ ≤ C)
    (ht : Tendsto (fun S : Finset (lcaAnnihilator L.period × ℤ) ↦
      traceNorm ((∑ j ∈ S, B j) - T)) atTop (𝓝 0)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * approximationNumber T.val n) atTop (𝓝 0) := by
  classical
  let J := lcaAnnihilator L.period × ℤ
  let h (j : J) := L.height j.1 j.2
  have hh (j : J) : 1 ≤ h j := by
    change 1 ≤ 2 + (∑ i, |((L.coord j.1).toAdd i : ℝ)|) + |(j.2 : ℝ)|
    linarith [abs_nonneg (j.2 : ℝ), Finset.sum_nonneg (s := Finset.univ)
      (f := fun i ↦ |((L.coord j.1).toAdd i : ℝ)|) (fun _ _ ↦ abs_nonneg _)]
  obtain ⟨C, hC⟩ := spectralLevelLattice_height_finset L
  choose S hS hSc using hC
  let d := L.rank + 1
  have hcount (N : ℕ) : {j ∈ (univ : Set J) | h j ≤ (N : ℝ)}.encard ≤
      ((C * (N + 1) ^ d : ℕ) : ℕ∞) := by
    have he : {j ∈ (univ : Set J) | h j ≤ (N : ℝ)} = (S N : Set J) := by
      ext j
      exact (and_iff_right (mem_univ j)).trans (hS N j).symm
    rw [he, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (hSc N)
  let A (N : ℕ) : H →L[ℂ] H := ∑ j ∈ S (N + 1), (B j).val
  obtain ⟨Cr, hCr⟩ := hr
  obtain ⟨Cr', hCr'⟩ := exists_nat_gt (max Cr 0)
  have hRank (N : ℕ) : (A N).toLinearMap.rank ≤
      (↑((C * 2 ^ d * Cr' + 1) * (N + 1) ^ (d + 1)) : Cardinal) := by
    have hdim (j : J) (hj : j ∈ S (N + 1)) :
        Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) ≤ Cr' * (N + 1) := by
      have hCnonneg : 0 ≤ (Cr' : ℝ) := by positivity
      have hlog : 0 ≤ Real.log (h j) := Real.log_nonneg (hh j)
      have hbound : Real.log (h j) ≤ (N : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (hh j))).trans (by
          have hjle := (hS (N + 1) j).mp hj
          change h j ≤ ↑(N + 1) at hjle
          push_cast at hjle
          linarith)
      exact_mod_cast (hCr j).trans (mul_le_mul ((le_max_left _ _).trans hCr'.le)
        hbound hlog hCnonneg)
    have hs : (S (N + 1)).card ≤ C * 2 ^ d * (N + 1) ^ d := by
      refine (hSc (N + 1)).trans ?_
      change C * (N + 1 + 1) ^ d ≤ C * 2 ^ d * (N + 1) ^ d
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
    have hsum : ∑ j ∈ S (N + 1), Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) ≤
        ((C * 2 ^ d * Cr' + 1) * (N + 1) ^ (d + 1)) := by
      calc
        _ ≤ ∑ _j ∈ S (N + 1), Cr' * (N + 1) := Finset.sum_le_sum hdim
        _ = (S (N + 1)).card * (Cr' * (N + 1)) := by simp
        _ ≤ (C * 2 ^ d * (N + 1) ^ d) * (Cr' * (N + 1)) := Nat.mul_le_mul_right _ hs
        _ = (C * 2 ^ d * Cr') * (N + 1) ^ (d + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hfin (j : J) : (B j).val.toLinearMap.rank =
        (Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) : Cardinal) := by
      let := hf j
      exact (Module.finrank_eq_rank ℂ _).symm
    unfold A
    rw [ContinuousLinearMap.toLinearMap_sum]
    exact (LinearMap.rank_finsetSum_le _ _).trans (by
      simp_rw [hfin]
      exact_mod_cast hsum)
  have hop : Tendsto (fun U : Finset J ↦ ∑ j ∈ U, (B j).val) atTop (𝓝 T.val) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun U ↦ norm_nonneg _) (fun U ↦ ?_) ht
    let V : nuclearEndomorphisms H := (∑ j ∈ U, B j) - T
    have hh := spectralConvolutionFiniteSum_limit_of_traceCauchy_bound V {0}
    simpa only [V, Finset.sum_singleton, spectralApproximationNumber_zero,
      Submodule.coe_sub, Submodule.coe_sum] using hh
  apply spectralApproximationNumber_rapid_of_approximants T.val A (Nat.succ_pos _) (by dsimp [d]; omega) hRank
  intro m
  let g (j : J) := h j ^ m * ‖(B j).val‖
  have hg₀ (j : J) : 0 ≤ g j :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (hh j)) _) (norm_nonneg _)
  obtain ⟨K, hK⟩ := hb (m + (d + 2))
  have hg : Summable g := by
    refine summable_of_encard_le_of_norm_le univ h (fun j _ ↦ zero_le_one.trans (hh j))
      C d (max K 0 * 2 ^ (d + 2)) g hcount (fun j _ ↦ ?_) (by simp)
    rw [Real.norm_of_nonneg (hg₀ j)]
    have hp : 0 < h j := zero_lt_one.trans_le (hh j)
    have hK' := hK j
    change h j ^ (m + (d + 2)) * ‖(B j).val‖ ≤ K at hK'
    rw [pow_add, mul_right_comm] at hK'
    have hd : g j ≤ max K 0 / h j ^ (d + 2) :=
      (le_div_iff₀ (pow_pos hp _)).mpr (hK'.trans (le_max_left _ _))
    refine hd.trans ?_
    rw [div_le_div_iff₀ (pow_pos hp _) (by positivity), mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hh j]) _)
      (le_max_right _ _)
  refine ⟨∑' j, g j, fun N ↦ ?_⟩
  have hp : 0 < (N : ℝ) + 1 := by positivity
  rw [norm_sub_rev]
  apply le_of_tendsto ((hop.sub_const (A N)).norm)
  filter_upwards [eventually_ge_atTop (S (N + 1))] with U hU
  change ‖(∑ j ∈ U, (B j).val) - ∑ j ∈ S (N + 1), (B j).val‖ ≤ _
  rw [← Finset.sum_sdiff_eq_sub hU]
  refine (norm_sum_le _ _).trans ?_
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (hg.sum_le_tsum _ fun j _ ↦ hg₀ j)
  have hjh : (N : ℝ) + 1 ≤ h j := by
    have he := (hS (N + 1) j).not.mp (Finset.mem_sdiff.mp hj).2
    push_cast at he
    exact le_of_lt (not_le.mp he)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hjh _) (norm_nonneg _)

/-- Composition on both sides by bounded maps preserves rapid approximation decay. -/
private theorem spectralApproximationNumber_rapid_comp {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] H) (J : K →L[ℂ] H) (P : H →L[ℂ] K)
    (hA : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * approximationNumber A n) atTop (𝓝 0)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k *
      approximationNumber (P.comp (A.comp J)) n) atTop (𝓝 0) := by
  have hbound (n : ℕ) : approximationNumber (P.comp (A.comp J)) n ≤
      (‖P‖ * ‖J‖) * approximationNumber A n := by
    apply le_mul_of_forall_lt₀
    intro a ha b hb
    have hzero : (0 : H →L[ℂ] H).toLinearMap.rank ≤ (n : Cardinal) := by simp
    unfold approximationNumber at hb
    obtain ⟨_, ⟨S, hS, rfl⟩, herr⟩ := exists_lt_of_csInf_lt (by exact ⟨_, 0, hzero, rfl⟩) hb
    have hpre : (S.comp J).toLinearMap.rank ≤ (n : Cardinal) :=
      (LinearMap.rank_comp_le_left J.toLinearMap S.toLinearMap).trans hS
    have hpost : (P.comp (S.comp J)).toLinearMap.rank ≤ (n : Cardinal) := by
      apply Cardinal.lift_le.mp
      exact (LinearMap.lift_rank_comp_le_right (S.comp J).toLinearMap P.toLinearMap).trans
        (by simpa only [Cardinal.lift_natCast] using Cardinal.lift_le.mpr hpre)
    calc
      _ ≤ ‖P.comp (S.comp J) - P.comp (A.comp J)‖ := spectralApproximationNumber_le _ _ hpost
      _ = ‖P.comp ((S - A).comp J)‖ := by
        rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      _ ≤ ‖P‖ * (‖S - A‖ * ‖J‖) :=
        (P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((S - A).opNorm_comp_le J) (norm_nonneg _))
      _ = (‖P‖ * ‖J‖) * ‖S - A‖ := by ring
      _ ≤ a * b := mul_le_mul ha.le herr.le (norm_nonneg _) (by
        exact (mul_nonneg (norm_nonneg P) (norm_nonneg J)).trans ha.le)
  intro k
  have ht := (hA k).const_mul (‖P‖ * ‖J‖)
  rw [mul_zero] at ht
  refine squeeze_zero (fun n ↦ mul_nonneg (by positivity)
    (spectralConvolutionFiniteSum_limit_of_traceCauchy_nonneg (P.comp (A.comp J)) n)) (fun n ↦ ?_) ht
  calc
    _ ≤ (n : ℝ) ^ k * ((‖P‖ * ‖J‖) * approximationNumber A n) :=
      mul_le_mul_of_nonneg_left (hbound n) (by positivity)
    _ = _ := by ring

/-- Verify the factorization on representatives, keeping the two quotient types abstract. -/
private theorem spectralIsotypeConvolution_compression {H K V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] H) (D : K →L[ℂ] K)
    (S : Submodule ℂ H) [CompleteSpace S] (U : K ≃ₗᵢ[ℂ] S)
    (q : V → K) (π : W → H) (i : V → W) (B : V → V) (C : W → W)
    (hq : Surjective q) (hU : ∀ v, (U (q v) : H) = π (i v))
    (hD : ∀ v, D (q v) = q (B v))
    (hA : ∀ w, A (π w) = π (C w)) (hB : ∀ v, C (i v) = i (B v)) :
    ∃ (J : K →L[ℂ] H) (P : H →L[ℂ] K), D = P.comp (A.comp J) := by
  let J := S.subtypeL.comp U.toContinuousLinearEquiv.toContinuousLinearMap
  let P := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp S.orthogonalProjectionOnto
  have hPJ : LeftInverse P J := fun x ↦ by
    change U.symm (S.orthogonalProjectionOnto (U x : H)) = x
    rw [S.orthogonalProjectionOnto_mem_subspace_eq_self, U.symm_apply_apply]
  refine ⟨J, P, ContinuousLinearMap.ext fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hq x
  symm
  apply Eq.trans _ (hPJ (D (q v)))
  apply congrArg P
  change A (U (q v) : H) = (U (D (q v)) : H)
  rw [hU, hA, hB, hD, hU]

private theorem spectralIsotypeConvolution_rapid_of_quotient (a : ℝ) {l r s : ℝ} (hI : l ≤ r) (hs : 0 ≤ s)
    (ω : PontryaginDual C₁) (φ : BruhatCompactSupport C𝔽)
    (hA : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k *
      approximationNumber (spectralConvolution (F := F) a hI hs φ) n) atTop (𝓝 0)) :
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k *
      approximationNumber (spectralIsotypeConvolution (F := F) a hI hs ω φ) n) atTop (𝓝 0) := by
  have hiso := spectralSobolevIsotypeQuotient_isometry (F := F) a hI hs ω
  with_reducible obtain ⟨ρ, _, _, U, hU⟩ := hiso
  let S := actionIsotype (ρ.comp (ideleClassNorm F).ker.subtype) ω
  let _ : CompleteSpace S := (isClosed_actionIsotype _ _).completeSpace_coe
  let N := Θ(a, hI, hs)
  let B := (testAction(l, r, s, hI, hs) φ).restrict
    (hardySobolevTestAction_preserves_spectralIsotype (F := F) hI hs ω φ)
  have hfactor := spectralIsotypeConvolution_compression
    (spectralConvolution (F := F) a hI hs φ) (spectralIsotypeConvolution (F := F) a hI hs ω φ) S U
    (spectralSobolevIsotypeQuotient_mk a hI hs ω) N.mkQ Subtype.val B
    (testAction(l, r, s, hI, hs) φ) (spectralSobolevIsotypeQuotient_mk_surjective a hI hs ω) hU
    (spectralIsotypeConvolution_mkQ (F := F) a hI hs ω φ)
    (spectralConvolution_mkQ (F := F) a hI hs φ) (fun _ ↦ rfl)
  obtain ⟨J, P, hJP⟩ := hfactor
  rw [hJP]
  exact spectralApproximationNumber_rapid_comp _ J P hA

end ApproximationDecay

/-- Paper: Theorem 11.3.1.1, p. 597. On each quotient isotype the singular values
of convolution by every test decay faster than every inverse power. -/
theorem spectralLineIsotypeConvolution_rapid_approximationNumbers
    {s : ℝ} (hs : 1 < s) (ω : PontryaginDual C₁) (φ : BruhatCompactSupport C𝔽) :
    let A := spectralIsotypeConvolution (F := F) a h₀ hs₀(hs) ω φ
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * approximationNumber A n) atTop (𝓝 0) := by
  intro A
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ := q.comp ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  have hL := spectralTest_exists_levelLattice (F := F) φ
  obtain ⟨T, hT, _, _, _, _, _, _, B, _, hf, hr, hn, _, _, ht⟩ :=
    spectralLineConvolution_schatten_tendsto (F := F) a τ hτ hs φ hL.choose hL.choose_spec
  apply spectralIsotypeConvolution_rapid_of_quotient (F := F) a h₀ hs₀(hs) ω φ
  rw [← hT]
  exact spectralConvolution_rapid_of_blocks hL.choose T B hf hr hn ht

end Line

section Strip

variable (a : ℝ)

local notation "Z(" χ ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
local notation "N(" χ ", " α ", " s ", " z ")" => spectralStripMultiplicity α s (z).val.2.1
  (mult(χ (z).val.1, shift(a + (z).val.2.1, (z).val.2.2)))

section StripJetConvolutionBounds

section

open Metric

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] (μ : Measure G) [IsLocallyFiniteMeasure μ]
    (l : G → ℝ) (φ : G → ℂ)

private def stripMellinMoment (z : ℂ) (q : ℕ) :=
  ∫ g, φ g * Complex.exp (z * (l g : ℂ)) * (l g : ℂ) ^ q ∂μ

private theorem stripMellinMoment_hasDerivAt (hl : Continuous l) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (z : ℂ) (q : ℕ) :
    HasDerivAt (fun w ↦ stripMellinMoment μ l φ w q) (stripMellinMoment μ l φ z (q + 1)) z := by
  let K := tsupport φ
  let F (w : ℂ) (g : G) := φ g * Complex.exp (w * (l g : ℂ)) * (l g : ℂ) ^ q
  let D (w : ℂ) (g : G) := φ g * Complex.exp (w * (l g : ℂ)) * (l g : ℂ) ^ (q + 1)
  have hF (w) : Continuous (F w) := by dsimp [F]; fun_prop
  have hD : Continuous (fun p : ℂ × G ↦ D p.1 p.2) := by dsimp [D]; fun_prop
  obtain ⟨B, hB⟩ := ((isCompact_closedBall z 1).prod hc).exists_bound_of_continuousOn hD.continuousOn
  let bound := K.indicator (fun _ ↦ B)
  have hbound : Integrable bound μ :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D)
    (bound := bound) (Metric.closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun w ↦ (hF w).aestronglyMeasurable))
    ((hF z).integrable_of_hasCompactSupport (hc.mul_right.mul_right))
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall (fun g w hw ↦ ?_)) hbound (Eventually.of_forall (fun g w _ ↦ ?_))).2
  · by_cases hg : g ∈ K
    · rw [show bound g = B from indicator_of_mem hg _]
      exact hB (w, g) ⟨hw, hg⟩
    · simp [bound, D, hg, image_eq_zero_of_notMem_tsupport hg]
  · simpa only [F, D, pow_succ, id_eq] using
      (((((hasDerivAt_id w).mul_const (l g : ℂ)).cexp).const_mul (φ g)).mul_const ((l g : ℂ) ^ q) |>.congr_deriv
        (by simp; ring))

end

variable {α s : ℝ} (hα : 0 ≤ α)

local notation "logNorm" => (logIdeleClassNorm F)
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "jet(" z ", " m ")" => ⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩
local notation "J(" χ ")" => SpectralStripJetIndex (F := F) χ a α s

section

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [μ.IsHaarMeasure] (n : G →* ℝ≥0ˣ) (hn : Continuous n)
    (l r s₀ : ℝ) (hl : l ≤ r) (hs₀ : 0 ≤ s₀)
local notation "Uraw" => CompactIntervalSobolev μ (fun g : G ↦ Real.log ((n g).val:ℝ)) l r s₀
local notation "ncont" => (⟨n, hn⟩ : G →ₜ* ℝ≥0ˣ)

private abbrev stripJetTranslation : G →* (Uraw →L[ℂ] Uraw) :=
  hardySobolevTranslation μ ncont l r s₀ hl hs₀

private theorem stripJetTranslation_apply (g : G) (v : Uraw) :
    (stripJetTranslation μ n hn l r s₀ hl hs₀ g v : G → ℂ) =ᵐ[μ] (fun x ↦ v (g⁻¹ * x)) :=
  hardySobolevTranslation_apply μ ncont l r s₀ hl hs₀ g v

private abbrev stripJetTestAction (φ : BruhatCompactSupport G) : Uraw →L[ℂ] Uraw :=
  hardySobolevTestAction μ ncont l r s₀ hl hs₀ φ

private theorem stripJetTranslation_pettis (φ : BruhatCompactSupport G)
    (v : Uraw) (ℓ : StrongDual ℂ Uraw) :
    ℓ (stripJetTestAction μ n hn l r s₀ hl hs₀ φ v) =
      ∫ g, ℓ (φ.val g • stripJetTranslation μ n hn l r s₀ hl hs₀ g v) ∂μ := by
  let τ := stripJetTranslation μ n hn l r s₀ hl hs₀
  have hP := bruhatRegularizedAction_apply μ τ
    (exists_hardySobolevTranslation μ ncont l r s₀ hl hs₀).choose_spec.2 φ v
  exact congrArg (fun p : PettisWeakCompletion Uraw ↦
    (show Module.Dual ℂ (StrongDual ℂ Uraw) from p) ℓ) hP.2

end

private theorem stripJet_scalar_integral {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (u v w : G → ℂ) (c y : ℂ) :
    (∫ g, u g * ((v g * w g * c) * y) ∂μ) = c * (∫ g, u g * v g * w g ∂μ) * y := by
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae (.of_forall fun g ↦ ?_)
  ring

private theorem stripJet_integrated_product_congr {G : Type*} [MeasurableSpace G] (μ : Measure G)
    {u v : G → ℂ} (j : G → ℂ) (h : u =ᵐ[μ] v) :
    (∫ x, u x * j x ∂μ) = ∫ x, v x * j x ∂μ :=
  integral_congr_ae (h.mono fun x hx ↦ congrArg (· * j x) hx)

private theorem stripJet_all_translated_moments (η : PontryaginDual C𝔽) (b t : ℝ)
    (m : ℕ) (v : W(-α, α, s))
    (hint : ∀ i ≤ m, Integrable (fun x ↦ v x * spectralZeroJet (F := F) η b t i x) μ𝔽)
    (g : C𝔽) :
    ∫ y : C𝔽, (v : C𝔽 → ℂ) (g⁻¹ * y) * spectralZeroJet (F := F) η b t m y ∂μ𝔽 =
      ∑ i : Fin (m + 1), (ideleClassNormTwist (F := F) η (shift(b, t)) g *
        (logNorm g : ℂ) ^ (m - i.val) * (m.choose i.val : ℂ)) *
        ∫ y, v y * spectralZeroJet (F := F) η b t i.val y ∂μ𝔽 := by
  let T := ideleClassNormTwist (F := F) η ((b : ℂ) + (t : ℂ) * Complex.I)
  let L (y : C𝔽) : ℂ := logNorm y
  let c (i : ℕ) := T g * L g ^ (m - i) * (m.choose i : ℂ)
  have hlog (y : C𝔽) : L (g * y) = L y + L g := by
    dsimp only [L, logIdeleClassNorm]
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.2 (ideleClassNorm F g).ne_zero)
      (NNReal.coe_ne_zero.2 (ideleClassNorm F y).ne_zero), Complex.ofReal_add, add_comm]
  have hsum (y : C𝔽) : v y * spectralZeroJet (F := F) η b t m (g * y) =
      ∑ i ∈ Finset.range (m + 1), c i * (v y * spectralZeroJet (F := F) η b t i y) := by
    change v y * (T (g * y) * L (g * y) ^ m) = _
    rw [map_mul, hlog, add_pow]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v y * (T g * T y * (L y ^ i * L g ^ (m - i) * (m.choose i : ℂ))) =
      (T g * L g ^ (m - i) * (m.choose i : ℂ)) * (v y * (T y * L y ^ i))
    ring
  let J := spectralZeroJet (F := F) η b t m
  let H (y : C𝔽) := v (g⁻¹ * y) * J y
  calc
    _ = ∫ y, H y ∂μ𝔽 := rfl
    _ = ∫ y, H (g * y) ∂μ𝔽 := (integral_mul_left_eq_self H g).symm
    _ = ∫ y, v y * J (g * y) ∂μ𝔽 := by simp only [H, inv_mul_cancel_left]
    _ = _ := by
      simp_rw [show ∀ y, v y * J (g * y) = _ from hsum]
      rw [integral_finsetSum _ fun i hi ↦ (hint i (Finset.mem_range_succ_iff.mp hi)).const_mul (c i)]
      simp_rw [integral_const_mul]
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ c i * ∫ y, v y * spectralZeroJet (F := F) η b t i y ∂μ𝔽) _).symm

/-- A kernel that is integrable against a bound for the norms of a strongly continuous family of
operators defines a bounded operator, by the Bochner integral of its orbit maps. -/
private theorem exists_spectralStripKernelOperator_bochner {G E : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G] (μ : Measure G)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (ρ : G → E →L[ℂ] E) (hρ : ∀ u, Continuous (fun g ↦ ρ g u))
    (κ : G → ℂ) (hκ : AEStronglyMeasurable κ μ) (c : G → ℝ) (hc : ∀ g, ‖ρ g‖ ≤ c g)
    (hint : Integrable (fun g ↦ ‖κ g‖ * c g) μ) :
    ∃ Ψ : E →L[ℂ] E, ‖Ψ‖ ≤ ∫ g, ‖κ g‖ * c g ∂μ ∧
      ∀ u, Integrable (fun g ↦ κ g • ρ g u) μ ∧ Ψ u = ∫ g, κ g • ρ g u ∂μ := by
  have hle (u : E) (g : G) : ‖κ g • ρ g u‖ ≤ ‖κ g‖ * c g * ‖u‖ := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((ρ g).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hc g) (norm_nonneg u))) (norm_nonneg _)
  have hI (u : E) : Integrable (fun g ↦ κ g • ρ g u) μ :=
    (hint.mul_const ‖u‖).mono' (hκ.smul (hρ u).aestronglyMeasurable) (.of_forall (hle u))
  have hlin : IsLinearMap ℂ (fun u : E ↦ ∫ g, κ g • ρ g u ∂μ) := by
    constructor
    · intro u v
      simp only [map_add, smul_add]
      exact integral_add (hI u) (hI v)
    · intro b u
      simp only [map_smul]
      rw [← integral_smul]
      exact integral_congr_ae (.of_forall fun g ↦ smul_comm _ _ _)
  let L : E →ₗ[ℂ] E := hlin.mk' _
  have hbound (u : E) : ‖L u‖ ≤ (∫ g, ‖κ g‖ * c g ∂μ) * ‖u‖ := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hint.mul_const ‖u‖) (.of_forall (hle u))
  have hnonneg : 0 ≤ ∫ g, ‖κ g‖ * c g ∂μ :=
    integral_nonneg fun g ↦ mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hc g))
  exact ⟨L.mkContinuous _ hbound, L.mkContinuous_norm_le hnonneg hbound, fun u ↦ ⟨hI u, rfl⟩⟩

section NonnegativeOrder

/-! The kernel operator below holds for every Sobolev order `s ≥ 0`. Its two helpers are copies,
for `0 ≤ s`, of private theorems of this file stated under the section hypothesis `1 < s`. -/

variable (hs : 0 ≤ s)

local notation "hs₀(" h ")" => h
local notation "D₀" => spectralSobolevDualEmbedding F a (hStrip(hα)) hs

/-- A quotient jet functional evaluates on a representative by its explicit Haar moment.
This is `spectralStripConvolution_jet_eval` (in the section `StripConvolutionCoefficients` of this
file) for `0 ≤ s`. That theorem is stated under the section hypothesis `1 < s`, but its proof uses
only `0 ≤ s`; stating it for `0 ≤ s` in place would make this copy unnecessary. -/
private theorem exists_spectralStripKernelOperator_jet_eval
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a α s) (f : StrongDual ℂ Q(a, hStrip(hα), hs))
    (hf : D₀ f = (spectralStripJet_memLp χ hα hs j).toLp (raw(χ, j))) (v : W(-α, α, s)) :
    Integrable (fun y ↦ v y * raw(χ, j) y) μ𝔽 ∧
      f ((Θ(a, hStrip(hα), hs)).mkQL v) = ∫ y, v y * raw(χ, j) y ∂μ𝔽 := by
  let w (g : C𝔽) := intervalSobolevDensity (-α) α s (logNorm g)
  have hw : Measurable w := by
    have hD : Continuous (intervalSobolevDensity (-α) α s) := by
      unfold intervalSobolevDensity
      fun_prop
    exact hD.measurable.comp ((NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).measurable.log)
  have habs : μ𝔽 ≪ (μ𝔽).withDensity (fun g ↦ ENNReal.ofReal (w g)⁻¹) := by
    refine withDensity_absolutelyContinuous' hw.inv.ennreal_ofReal.aemeasurable
      (.of_forall fun g ↦ ?_)
    refine ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ?_)
    exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hae : (D₀ f : C𝔽 → ℂ) =ᵐ[μ𝔽] raw(χ, j) := by
    rw [hf]
    exact habs.ae_le (MemLp.coeFn_toLp _)
  have he := spectralSobolevPairing_dual (hStrip(hα)) hs (f.comp ((Θ(a, hStrip(hα), hs)).mkQL)) v
  change Integrable (fun y ↦ v y * D₀ f y) μ𝔽 ∧
      f ((Θ(a, hStrip(hα), hs)).mkQL v) = ∫ y, v y * D₀ f y ∂μ𝔽 at he
  have hEq := hae.mono fun y hy ↦ congrArg (v y * ·) hy
  exact ⟨he.1.congr hEq, he.2.trans (integral_congr_ae hEq)⟩

/-- The transpose convolution acts by the complete triangular matrix of logarithmic Mellin
moments, before passing to the kernel of the lower coordinates.
It is stated for `0 ≤ s`. -/
private theorem exists_spectralStripKernelOperator_all_jet_coefficients
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (f : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs))
    (hj : ∀ j, D₀ (f j) = (spectralStripJet_memLp χ hα hs j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽) (z : Z(χ, α)) (m : Fin (N(χ, α, s, z)))
    (u : Q(a, hStrip(hα), hs)) :
    f (jet(z, m)) (spectralConvolution (F := F) a (hStrip(hα)) hs φ u) =
      ∑ i : Fin (m.val + 1), (m.val.choose i.val : ℂ) *
        (∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2)) g *
           (logNorm g : ℂ) ^ (m.val - i.val) ∂μ𝔽) *
        f (jet(z, (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ :
          Fin (N(χ, α, s, z))))) u := by
  let θ : Submodule ℂ W(-α, α, s) :=
    globalThetaSobolev_prev F (α := -α) (β := α) (s := s) a (hStrip(hα)) hs
  obtain ⟨v, hv⟩ := θ.mkQ_surjective u
  let J (i : ℕ) := spectralZeroJet (χ z.val.1) z.val.2.1 z.val.2.2 i
  let j : J(χ) := jet(z, m)
  have hnorm : Continuous (ideleClassNorm F) := (isProperMap_ideleClassNorm F).continuous
  let mod : C𝔽 →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm F, hnorm⟩
  let τ := stripJetTranslation (G := C𝔽) μ𝔽 (ideleClassNorm F) hnorm (-α) α s (hStrip(hα)) hs
  let ℓ := (f j).comp θ.mkQL
  let η := ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2))
  have heval (j : J(χ)) (w : W(-α, α, s)) :=
    exists_spectralStripKernelOperator_jet_eval (a := a) hα hs χ j (f j) (hj j) w
  have hint (i : ℕ) (hi : i ≤ m.val) : Integrable (fun y ↦ v y * J i y) μ𝔽 := by
    let k : Fin (N(χ, α, s, z)) := ⟨i, hi.trans_lt m.isLt⟩
    exact (heval (jet(z, k)) v).1
  let idx (i : Fin (m.val + 1)) : Fin (N(χ, α, s, z)) :=
    ⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩
  let y (i : Fin (m.val + 1)) := f (jet(z, idx i)) u
  let h (i : Fin (m.val + 1)) (g : C𝔽) :=
    (η g * (logNorm g : ℂ) ^ (m.val - i.val) * (m.val.choose i.val : ℂ)) * y i
  have hi (i : Fin (m.val + 1)) : (∫ x, v x * J i.val x ∂μ𝔽) = y i :=
    (heval (jet(z, idx i)) v).2.symm.trans (congrArg (f (jet(z, idx i))) hv)
  have hτ (g : C𝔽) : ℓ (τ g v) = ∑ i : Fin (m.val + 1), h i g := by
    have haeFormula := stripJetTranslation_apply (G := C𝔽) μ𝔽 (ideleClassNorm F) hnorm (-α) α s
      (hStrip(hα)) hs g
    have hae := haeFormula v
    have hshift := stripJet_integrated_product_congr μ𝔽 (J m.val) hae
    have ht := stripJet_all_translated_moments (F := F) (α := α) (s := s) (χ z.val.1) z.val.2.1
      z.val.2.2 m.val v hint g
    refine (heval j (τ g v)).2.trans (hshift.trans (ht.trans ?_))
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((η g * (logNorm g : ℂ) ^ (m.val - i.val) * (m.val.choose i.val : ℂ)) * ·)
      (hi i)
  have hφ : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hg (i : Fin (m.val + 1)) : Integrable (fun g : C𝔽 ↦ φ.val g * h i g) μ𝔽 := by
    have hl : Continuous (fun g : C𝔽 ↦ (logNorm g : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_logModule' (G := C𝔽) mod)
    exact (hφ.mul (((η.continuous.mul (hl.pow _)).mul continuous_const).mul
      continuous_const)).integrable_of_hasCompactSupport
      (show HasCompactSupport φ.val from φ.property.2).mul_right
  have pettis := stripJetTranslation_pettis (G := C𝔽) μ𝔽 (ideleClassNorm F) hnorm (-α) α s
    (hStrip(hα)) hs φ
  have he := pettis v ℓ
  have conv := spectralConvolution_mkQ (F := F) a (hStrip(hα)) hs φ
  simp only at conv
  calc
    _ = ℓ (stripJetTestAction (G := C𝔽) μ𝔽 (ideleClassNorm F) hnorm (-α) α s (hStrip(hα)) hs
          φ v) :=
      (congrArg (fun w ↦ f j (spectralConvolution (F := F) a (hStrip(hα)) hs φ w)) hv.symm).trans
        (congrArg (f j) (conv v))
    _ = ∫ g, ℓ (φ.val g • τ g v) ∂μ𝔽 := he
    _ = ∫ g, ∑ i : Fin (m.val + 1), φ.val g * h i g ∂μ𝔽 := integral_congr_ae (.of_forall fun g ↦ by
      exact (map_smul ℓ (φ.val g) (τ g v)).trans
        ((congrArg (φ.val g * ·) (hτ g)).trans (Finset.mul_sum ..)))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hg i)]
      apply Finset.sum_congr rfl
      intro i _
      change (∫ g : C𝔽, φ.val g * ((η g * (logNorm g : ℂ) ^ (m.val - i.val) *
          (m.val.choose i.val : ℂ)) * y i) ∂μ𝔽) =
        (m.val.choose i.val : ℂ) * (∫ g : C𝔽, φ.val g * η g * (logNorm g : ℂ) ^ (m.val - i.val) ∂μ𝔽) *
          y i
      exact stripJet_scalar_integral μ𝔽 φ.val η (fun g ↦ (logNorm g : ℂ) ^ (m.val - i.val)) _ _

/-- Paper: Theorem 11.3.2.1, p. 600. A kernel integrable against the translation bound
induces an operator on the strip quotient. Its action on each retained jet is determined
by its logarithmic Mellin moments.
Deviation: This kernel criterion in Sec3_Clusters also applies at nonnegative Sobolev orders. -/
theorem exists_spectralStripKernelOperator
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (f : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hj : ∀ j, D₀ (f j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽) (κ : C𝔽 → ℂ) (hκ : AEStronglyMeasurable κ μ𝔽)
    (hint : Integrable (fun g : C𝔽 ↦ ‖κ g‖ *
      (max (Real.exp (-α * logNorm g)) (Real.exp (α * logNorm g)) *
        (1 + |logNorm g|) ^ (s / 2))) μ𝔽) :
    ∃ Ψ : Q(a, hStrip(hα), hs₀(hs)) →L[ℂ] Q(a, hStrip(hα), hs₀(hs)),
      ‖Ψ‖ ≤ ∫ g : C𝔽, ‖κ g‖ * (max (Real.exp (-α * logNorm g)) (Real.exp (α * logNorm g)) *
        (1 + |logNorm g|) ^ (s / 2)) ∂μ𝔽 ∧
      ∀ z : Z(χ, α),
        (∀ q < N(χ, α, s, z), Integrable (fun g : C𝔽 ↦ κ g *
          ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2)) g *
            (logNorm g : ℂ) ^ q) μ𝔽) →
        ((∀ q < N(χ, α, s, z),
            ∫ g : C𝔽, κ g * ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2)) g *
              (logNorm g : ℂ) ^ q ∂μ𝔽 =
            ∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2)) g *
              (logNorm g : ℂ) ^ q ∂μ𝔽) →
          ∀ (m : Fin (N(χ, α, s, z))) (u : Q(a, hStrip(hα), hs₀(hs))),
            f (jet(z, m)) (Ψ u) =
              f (jet(z, m)) (spectralConvolution (F := F) a (hStrip(hα)) hs₀(hs) φ u)) ∧
        ((∀ q < N(χ, α, s, z),
            ∫ g : C𝔽, κ g * ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2)) g *
              (logNorm g : ℂ) ^ q ∂μ𝔽 = 0) →
          ∀ (m : Fin (N(χ, α, s, z))) (u : Q(a, hStrip(hα), hs₀(hs))),
            f (jet(z, m)) (Ψ u) = 0) := by
  let θ : Submodule ℂ W(-α, α, s) :=
    globalThetaSobolev_prev F (α := -α) (β := α) (s := s) a (hStrip(hα)) hs₀(hs)
  have hnorm : Continuous (ideleClassNorm F) := (isProperMap_ideleClassNorm F).continuous
  let mod : C𝔽 →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm F, hnorm⟩
  let τ := stripJetTranslation (G := C𝔽) μ𝔽 (ideleClassNorm F) hnorm (-α) α s (hStrip(hα)) hs₀(hs)
  let c (g : C𝔽) : ℝ := max (Real.exp (-α * logNorm g)) (Real.exp (α * logNorm g)) *
    (1 + |logNorm g|) ^ (s / 2)
  have hτc (u : W(-α, α, s)) : Continuous (fun g ↦ τ g u) :=
    (exists_hardySobolevTranslation μ𝔽 mod (-α) α s (hStrip(hα)) hs₀(hs)).choose_spec.2.comp
      (Continuous.prodMk_left u)
  have hτn (g : C𝔽) : ‖τ g‖ ≤ c g :=
    norm_hardySobolevTranslation_le μ𝔽 mod (-α) α s (hStrip(hα)) hs₀(hs) g
  obtain ⟨Ψ₀, hΨ₀n, hΨ₀⟩ := exists_spectralStripKernelOperator_bochner μ𝔽 (fun g ↦ τ g) hτc κ hκ c
    hτn hint
  have hker : θ ≤ (θ.mkQL.comp Ψ₀).ker := by
    intro v hv
    have hinv (g : C𝔽) : τ g v ∈ θ :=
      globalThetaSobolev_prev_translation_mem a (hStrip(hα)) hs₀(hs) g v hv
    have hclosed : IsClosed (θ : Set W(-α, α, s)) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace θ := hclosed.completeSpace_coe
    have hmem : Ψ₀ v ∈ θ := by
      rw [← θ.orthogonal_orthogonal]
      intro w hw
      have hcomm := (innerSL ℂ w).integral_comp_comm (hΨ₀ v).1
      rw [(hΨ₀ v).2]
      change innerSL ℂ w (∫ g, κ g • τ g v ∂μ𝔽) = 0
      rw [← hcomm]
      refine integral_eq_zero_of_ae (.of_forall fun g ↦ ?_)
      change innerSL ℂ w (κ g • τ g v) = 0
      rw [innerSL_apply_apply]
      exact (θ.mem_orthogonal' w).mp hw _ (θ.smul_mem _ (hinv g))
    exact (Submodule.Quotient.mk_eq_zero θ).mpr hmem
  let ΨQ : Q(a, hStrip(hα), hs₀(hs)) →L[ℂ] Q(a, hStrip(hα), hs₀(hs)) :=
    θ.liftQL (θ.mkQL.comp Ψ₀) hker
  have hmk (v : W(-α, α, s)) : ΨQ (θ.mkQ v) = θ.mkQ (Ψ₀ v) := by
    have h := liftQL_mkQ_aux θ (θ.mkQL.comp Ψ₀) hker v
    with_reducible_and_instances exact h.trans (Submodule.mkQL_apply _ _)
  refine ⟨ΨQ, (spectralConvolution_norm_le_of_quotient θ Ψ₀ ΨQ hmk).trans hΨ₀n, fun z hmom ↦ ?_⟩
  have key (m : Fin (N(χ, α, s, z))) (u : Q(a, hStrip(hα), hs₀(hs))) :
      f (jet(z, m)) (ΨQ u) = ∑ i : Fin (m.val + 1), (m.val.choose i.val : ℂ) *
        (∫ g : C𝔽, κ g * ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2)) g *
           (logNorm g : ℂ) ^ (m.val - i.val) ∂μ𝔽) *
        f (jet(z, (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ :
          Fin (N(χ, α, s, z))))) u := by
    obtain ⟨v, hv⟩ := θ.mkQ_surjective u
    let J (i : ℕ) := spectralZeroJet (χ z.val.1) z.val.2.1 z.val.2.2 i
    let j : J(χ) := jet(z, m)
    let ℓ := (f j).comp θ.mkQL
    let η := ideleClassNormTwist (χ z.val.1) (shift(z.val.2.1, z.val.2.2))
    have heval (j : J(χ)) (w : W(-α, α, s)) :=
      exists_spectralStripKernelOperator_jet_eval (a := a) hα hs χ j (f j) (hj j) w
    have hintv (i : ℕ) (hi : i ≤ m.val) : Integrable (fun y ↦ v y * J i y) μ𝔽 := by
      let k : Fin (N(χ, α, s, z)) := ⟨i, hi.trans_lt m.isLt⟩
      exact (heval (jet(z, k)) v).1
    let idx (i : Fin (m.val + 1)) : Fin (N(χ, α, s, z)) :=
      ⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩
    let y (i : Fin (m.val + 1)) := f (jet(z, idx i)) u
    let h (i : Fin (m.val + 1)) (g : C𝔽) :=
      (η g * (logNorm g : ℂ) ^ (m.val - i.val) * (m.val.choose i.val : ℂ)) * y i
    have hi (i : Fin (m.val + 1)) : (∫ x, v x * J i.val x ∂μ𝔽) = y i :=
      (heval (jet(z, idx i)) v).2.symm.trans (congrArg (f (jet(z, idx i))) hv)
    have hτ (g : C𝔽) : ℓ (τ g v) = ∑ i : Fin (m.val + 1), h i g := by
      have haeFormula := stripJetTranslation_apply (G := C𝔽) μ𝔽 (ideleClassNorm F) hnorm (-α) α s
        (hStrip(hα)) hs₀(hs) g
      have hae := haeFormula v
      have hshift := stripJet_integrated_product_congr μ𝔽 (J m.val) hae
      have ht := stripJet_all_translated_moments (F := F) (α := α) (s := s) (χ z.val.1) z.val.2.1
        z.val.2.2 m.val v hintv g
      refine (heval j (τ g v)).2.trans (hshift.trans (ht.trans ?_))
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg ((η g * (logNorm g : ℂ) ^ (m.val - i.val) * (m.val.choose i.val : ℂ)) * ·)
        (hi i)
    have hg (i : Fin (m.val + 1)) : Integrable (fun g : C𝔽 ↦ κ g * h i g) μ𝔽 := by
      have hq := (hmom (m.val - i.val) ((Nat.sub_le _ _).trans_lt m.isLt)).mul_const
        ((m.val.choose i.val : ℂ) * y i)
      refine hq.congr (.of_forall fun g ↦ ?_)
      change κ g * η g * (logNorm g : ℂ) ^ (m.val - i.val) * ((m.val.choose i.val : ℂ) * y i) =
        κ g * ((η g * (logNorm g : ℂ) ^ (m.val - i.val) * (m.val.choose i.val : ℂ)) * y i)
      ring
    calc
      f (jet(z, m)) (ΨQ u) = ℓ (Ψ₀ v) :=
        (congrArg (fun w ↦ f j (ΨQ w)) hv.symm).trans (congrArg (f j) (hmk v))
      _ = ∫ g, ℓ (κ g • τ g v) ∂μ𝔽 := by
        rw [(hΨ₀ v).2]
        exact (ContinuousLinearMap.integral_comp_comm ℓ (hΨ₀ v).1).symm
      _ = ∫ g, ∑ i : Fin (m.val + 1), κ g * h i g ∂μ𝔽 :=
        integral_congr_ae (.of_forall fun g ↦ by
          exact (map_smul ℓ (κ g) (τ g v)).trans
            ((congrArg (κ g * ·) (hτ g)).trans (Finset.mul_sum ..)))
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ ↦ hg i)]
        apply Finset.sum_congr rfl
        intro i _
        change (∫ g : C𝔽, κ g * ((η g * (logNorm g : ℂ) ^ (m.val - i.val) *
            (m.val.choose i.val : ℂ)) * y i) ∂μ𝔽) =
          (m.val.choose i.val : ℂ) * (∫ g : C𝔽, κ g * η g * (logNorm g : ℂ) ^ (m.val - i.val) ∂μ𝔽) *
            y i
        exact stripJet_scalar_integral μ𝔽 κ η (fun g ↦ (logNorm g : ℂ) ^ (m.val - i.val)) _ _
  refine ⟨fun heq m u ↦ ?_, fun hzero m u ↦ ?_⟩
  · rw [key m u, exists_spectralStripKernelOperator_all_jet_coefficients a hα hs χ f hj φ z m u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (fun t : ℂ ↦ (m.val.choose i.val : ℂ) * t *
      f (jet(z, (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ : Fin (N(χ, α, s, z))))) u)
      (heq (m.val - i.val) ((Nat.sub_le _ _).trans_lt m.isLt))
  · rw [key m u]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact (congrArg (fun t : ℂ ↦ (m.val.choose i.val : ℂ) * t *
      f (jet(z, (⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt m.isLt⟩ : Fin (N(χ, α, s, z))))) u)
      (hzero (m.val - i.val) ((Nat.sub_le _ _).trans_lt m.isLt))).trans
      (mul_eq_zero_of_left (mul_zero _) _)

end NonnegativeOrder

private theorem stripMellinMoment_eq_twisted_integral (χ : PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽)
    (w : ℂ) (q : ℕ) :
    (∫ g : C𝔽, φ.val g * ideleClassNormTwist χ w g * (logNorm g : ℂ) ^ q ∂μ𝔽) =
      stripMellinMoment μ𝔽 logNorm (fun g ↦ φ.val g * (χ g : ℂ)) w q := by
  apply integral_congr_ae (.of_forall fun g ↦ ?_)
  have hp : 0 < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have he : ideleClassNormTwist χ w g = (χ g : ℂ) * Complex.exp (w * (logNorm g : ℂ)) := by
    change (χ g : ℂ) * ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ w) = _
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le]
    exact congrArg ((χ g : ℂ) * ·) (congrArg Complex.exp (mul_comm _ _))
  rw [he]; ring

/-- Paper: Theorem 11.3.2.1, p. 602. The Mellin transform of a test twisted by a unitary
character is an entire function of the exponent, and its derivatives are the logarithmic Mellin
moments of the test. -/
theorem spectralStripTest_mellin_iteratedDeriv (χ : PontryaginDual C𝔽)
    (φ : BruhatCompactSupport C𝔽) :
    Differentiable ℂ (fun w : ℂ ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist χ w g ∂μ𝔽) ∧
      ∀ (q : ℕ) (w : ℂ),
        iteratedDeriv q (fun w : ℂ ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist χ w g ∂μ𝔽) w =
          ∫ g : C𝔽, φ.val g * ideleClassNormTwist χ w g * (logNorm g : ℂ) ^ q ∂μ𝔽 := by
  let ψ : C𝔽 → ℂ := fun g ↦ φ.val g * (χ g : ℂ)
  have hφ : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hl : Continuous logNorm :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous)).log
      fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  have hψ : Continuous ψ := hφ.mul (continuous_subtype_val.comp χ.continuous)
  have hc : HasCompactSupport ψ := (show HasCompactSupport φ.val from φ.property.2).mul_right
  have hfun : (fun w : ℂ ↦ ∫ g : C𝔽, φ.val g * ideleClassNormTwist χ w g ∂μ𝔽) =
      fun w ↦ stripMellinMoment μ𝔽 logNorm ψ w 0 := by
    funext w
    have h := stripMellinMoment_eq_twisted_integral χ φ w 0
    simpa using h
  have hder (n : ℕ) : iteratedDeriv n (fun w ↦ stripMellinMoment μ𝔽 logNorm ψ w 0) =
      fun w ↦ stripMellinMoment μ𝔽 logNorm ψ w n := by
    induction n with
    | zero => simp
    | succ n ih =>
      funext w
      rw [iteratedDeriv_succ, ih, (stripMellinMoment_hasDerivAt μ𝔽 logNorm ψ hl hψ hc w n).deriv]
  rw [hfun]
  refine ⟨fun w ↦ (stripMellinMoment_hasDerivAt μ𝔽 logNorm ψ hl hψ hc w 0).differentiableAt,
    fun q w ↦ ?_⟩
  rw [hder q]
  exact (stripMellinMoment_eq_twisted_integral χ φ w q).symm

end StripJetConvolutionBounds

namespace SpectralBlocks

variable (τ : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F) (hτ : RightInverse τ (ideleClassNorm F)) (a : ℝ) (L : SpectralLevelLattice F)

/-- A weaker lower bound: a smaller constant and a larger exponent over a base at least one. -/
private theorem uniform_div_pow_le_div_pow {c c' b : ℝ} {n n' : ℕ} (hc : 0 ≤ c) (hcc : c ≤ c')
    (hb : 1 ≤ b) (hn : n' ≤ n) : c / b ^ n ≤ c' / b ^ n' := by
  have hb0 : 0 < b := by linarith
  exact div_le_div₀ (hc.trans hcc) hcc (pow_pos hb0 n') (pow_le_pow_right₀ hb hn)


/-- Paper: Theorem 11.3.2.1, p. 599. At fixed level there is a polynomial lower
bound for the finite Hecke factor on every side of the consecutive rectangles. -/
private theorem strip_good_heights :
    let D (ω : lcaAnnihilator L.period) := spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a
    ∃ (t : lcaAnnihilator L.period → ℤ → ℝ) (c : ℝ) (b : ℕ), 0 < c ∧
      (∀ (ω : lcaAnnihilator L.period) (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) ∧
      ∀ (ω : lcaAnnihilator L.period) (n : ℤ),
        ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
          c ≤ L.height ω n ^ b * ‖D ω v‖ := by
  intro D
  let x : ℝ := 2 - a
  obtain ⟨C, m, hC, hD⟩ := exists_uniform_heckeMultiplier_strip_of_line τ hτ L a (x - 6) (x + 6)
  let A := max C 1
  have hA : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hQ (ω : lcaAnnihilator L.period) (n : ℤ) : 1 ≤ L.height ω n := height_one_le L ω _
  have hvertical (ω : lcaAnnihilator L.period) (v : ℂ)
      (hv : v.re = -1 / 4 - a ∨ v.re = 2 - a) :
      1 ≤ A * L.height ω v.im ^ m * ‖D ω v‖ :=
    ((hD ω).2.2.2 v hv).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C (1 : ℝ))
        (pow_nonneg (le_trans zero_le_one (height_one_le L ω _)) m)) (norm_nonneg _))
  obtain ⟨c, b, hc, hchoose⟩ := Complex.exists_horizontal_segment_of_polynomial_growth hA m
  have hex (ω : lcaAnnihilator L.period) (n : ℤ) :
      ∃ t ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2), ∀ σ ∈ Icc (x - 9 / 4) x,
        c / L.height ω n ^ b ≤ ‖D ω ⟨σ, t⟩‖ := by
    apply hchoose (D ω) x n (L.height ω n) (hQ ω n) (hD ω).1
    · intro v hv
      refine ((hD ω).2.2.1 v hv).trans ?_
      exact mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (le_trans zero_le_one (height_one_le L ω _))
          (height_le_add_abs_sub L ω _ _) m) (pow_nonneg (le_trans zero_le_one (height_one_le L ω _)) m) hA0.le
    · exact hvertical ω ⟨x, n⟩ (Or.inr rfl)
  choose t ht hhorizontal using hex
  let c' := min (c / 2 ^ b) (1 / (A * 2 ^ m))
  have hc' : 0 < c' := lt_min (by positivity) (by positivity)
  refine ⟨t, c', b + m, hc', ht, fun ω n v hv ↦ ?_⟩
  let Q := L.height ω n
  have hQ0 : 0 < Q := zero_lt_one.trans_le (hQ ω n)
  change c' ≤ Q ^ (b + m) * ‖D ω v‖
  rw [mul_comm]
  apply (div_le_iff₀ (pow_pos hQ0 (b + m))).mp
  have hhor (j : ℤ) (hj : |(j : ℝ) - (n : ℝ)| ≤ 1)
      (hr : v.re ∈ Icc (-1 / 4 - a) (2 - a)) (hi : v.im = t ω j) :
      c' / Q ^ (b + m) ≤ ‖D ω v‖ := by
    have hre : v.re ∈ Icc (x - 9 / 4) x := ⟨by dsimp [x]; linarith [hr.1], hr.2⟩
    have hv' : v = ⟨v.re, t ω j⟩ := Complex.ext rfl hi
    have hbase : L.height ω j ≤ 2 * Q := by
      have hh := height_le_add_abs_sub L ω (j : ℝ) (n : ℝ)
      linarith [hQ ω n]
    calc
      _ ≤ (c / 2 ^ b) / Q ^ b :=
        uniform_div_pow_le_div_pow hc'.le (min_le_left _ _) (hQ ω n) (Nat.le_add_right _ _)
      _ = c / (2 * Q) ^ b := by rw [div_div, mul_pow]
      _ ≤ c / L.height ω j ^ b :=
        div_le_div_of_nonneg_left hc.le (pow_pos (zero_lt_one.trans_le (hQ ω j)) _)
          (pow_le_pow_left₀ (le_trans zero_le_one (hQ ω j)) hbase b)
      _ ≤ ‖D ω v‖ := by simpa only [← hv'] using hhorizontal ω j v.re hre
  rcases mem_rectBoundary_iff.mp hv with ⟨hr, hi | hi⟩ | ⟨hi, hr⟩
  · exact hhor n (by simp) hr hi
  · exact hhor (n + 1) (by push_cast; simp) hr hi
  have hi' : |v.im - (n : ℝ)| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [(ht ω n).1, hi.1],
    by have h := (ht ω (n + 1)).2; push_cast at h; linarith [hi.2]⟩
  have hbase : L.height ω v.im ≤ 2 * Q := by
    have hh := height_le_add_abs_sub L ω v.im (n : ℝ)
    linarith [height_two_le L ω (n : ℝ)]
  have hpos : 0 < L.height ω v.im := zero_lt_one.trans_le (height_one_le L ω _)
  calc
    _ ≤ (1 / (A * 2 ^ m)) / Q ^ m :=
      uniform_div_pow_le_div_pow hc'.le (min_le_right _ _) (hQ ω n) (Nat.le_add_left _ _)
    _ = 1 / (A * (2 * Q) ^ m) := by rw [div_div, mul_pow, mul_assoc]
    _ ≤ 1 / (A * L.height ω v.im ^ m) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hbase m) hA0.le)
    _ ≤ ‖D ω v‖ := by rw [div_le_iff₀ (by positivity), mul_comm]; exact hvertical ω v hr

/-- Points on the rectangle boundary lie in both closed coordinate intervals. -/
private theorem rectBoundary_mem_intervals {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {v : ℂ} (hv : v ∈ rectBoundary x₁ x₂ y₁ y₂) :
    v.re ∈ Icc x₁ x₂ ∧ v.im ∈ Icc y₁ y₂ := by
  rcases mem_rectBoundary_iff.mp hv with ⟨hr, hi | hi⟩ | ⟨hi, hr | hr⟩
  · exact ⟨hr, by rw [hi]; exact left_mem_Icc.mpr hy⟩
  · exact ⟨hr, by rw [hi]; exact right_mem_Icc.mpr hy⟩
  · exact ⟨by rw [hr]; exact left_mem_Icc.mpr hx, hi⟩
  · exact ⟨by rw [hr]; exact right_mem_Icc.mpr hx, hi⟩

private theorem spectralWindow_bounds {t : ℤ → ℝ}
    (ht : ∀ n : ℤ, t n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) (n : ℤ) :
    (n : ℝ) ≤ t n ∧ t n < t (n + 1) ∧ t (n + 1) ≤ (n : ℝ) + 3 / 2 := by
  have hlo := (ht (n + 1)).1
  have hhi := (ht (n + 1)).2
  push_cast at hlo hhi
  exact ⟨(ht n).1, by linarith [(ht n).2], by linarith⟩

/-- Paper: Theorem 11.3.2.1, p. 599. On the same rectangles the reciprocal grows polynomially, and the test transform
decreases faster than every inverse power of the joint character and height parameter. -/
private theorem strip_boundary_data (φ : BruhatCompactSupport C𝔽) :
    let D (ω : lcaAnnihilator L.period) := spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a
    ∃ (t : lcaAnnihilator L.period → ℤ → ℝ) (C : ℝ) (b : ℕ), 0 < C ∧
      (∀ (ω : lcaAnnihilator L.period) (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) ∧
      (∀ (ω : lcaAnnihilator L.period) (n : ℤ),
        ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
          1 ≤ C * L.height ω n ^ b * ‖D ω v‖) ∧
      ∀ m : ℕ, ∃ K : ℝ, ∀ (ω : lcaAnnihilator L.period) (n : ℤ),
        ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
        L.height ω n ^ m * ‖∫ g : C𝔽, φ.val g *
          ideleClassNormTwist (spectralSectionLift τ hτ ω.val) v g ∂μ𝔽‖ ≤ K := by
  intro D
  obtain ⟨t, c, b, hc, ht, hlow⟩ := strip_good_heights τ hτ a L
  let C := c⁻¹
  have hC : 0 < C := inv_pos.mpr hc
  refine ⟨t, C, b, hC, ht, ?_, ?_⟩
  · intro ω n v hv
    calc
      1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ c⁻¹ * (L.height ω n ^ b * ‖D ω v‖) :=
        mul_le_mul_of_nonneg_left (hlow ω n v hv) (inv_nonneg.mpr hc.le)
      _ = C * L.height ω n ^ b * ‖D ω v‖ := (mul_assoc ..).symm
  · intro m
    let W : ℝ := |a| + 2
    obtain ⟨K, hK⟩ := spectralLevel_mellin_decay τ hτ L φ W m
    refine ⟨4 ^ m * K, fun ω n v hv ↦ ?_⟩
    have hb := spectralWindow_bounds (ht ω) n
    obtain ⟨hre, him⟩ := rectBoundary_mem_intervals (by linarith) hb.2.1.le hv
    have hW : |v.re| ≤ W :=
      abs_le.mpr ⟨by dsimp [W]; linarith [hre.1, le_abs_self a],
        by dsimp [W]; linarith [hre.2, neg_abs_le a]⟩
    have hi : |(n : ℝ) - v.im| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith [him.2, hb.2.2], by linarith [him.1, hb.1]⟩
    have hq : L.height ω n ≤ 4 * (1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)|) := by
      have hh := height_le_add_abs_sub L ω (n : ℝ) v.im
      dsimp only [SpectralLevelLattice.height] at hh ⊢
      linarith [Complex.abs_im_le_norm v, norm_nonneg v,
        Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg ((L.coord ω).toAdd i : ℝ))]
    calc
      _ ≤ (4 * (1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)|)) ^ m * _ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (height_one_le L ω _)) hq m)
          (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK ω v hW) (by positivity)

/-- A fixed-strip polynomial bound gives a divided-difference bound with one
additional polynomial in the vertical separation from the contour. -/
private theorem spectralFiniteFactor_dslope_bound {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {C Q W : ℝ} (hC : 0 ≤ C) (hQ : 1 ≤ Q) (p : ℕ) {v z : ℂ}
    (hv : |v.re| ≤ W) (hz : |z.re| ≤ W)
    (hup : ∀ w : ℂ, |w.re| ≤ W + 1 → ‖D w‖ ≤ C * (2 * Q + |w.im - v.im|) ^ p) :
    ‖dslope D v z‖ ≤ (2 * C * 3 ^ p) * Q ^ p * (1 + |z.im - v.im|) ^ p := by
  let R := 2 * C * (3 * Q) ^ p
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hvD : ‖D v‖ ≤ C * (2 * Q) ^ p := by simpa using hup v (by linarith)
  have hbound (y : ℂ) (habs : |y.re| ≤ W + 1) :
      ‖D y - D v‖ ≤ R * (1 + |y.im - v.im|) ^ p := by
    have hbase : 2 * Q + |y.im - v.im| ≤ (3 * Q) * (1 + |y.im - v.im|) := by
      nlinarith [abs_nonneg (y.im - v.im), mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg (y.im - v.im))]
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase p) hC
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Q)
        (by linarith [abs_nonneg (y.im - v.im), mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg (y.im - v.im))] :
          2 * Q ≤ 3 * Q * (1 + |y.im - v.im|)) p) hC
    dsimp only [R]
    calc
      _ ≤ C * (3 * Q * (1 + |y.im - v.im|)) ^ p + C * (3 * Q * (1 + |y.im - v.im|)) ^ p :=
        (norm_sub_le _ _).trans (add_le_add ((hup y habs).trans h₁) (hvD.trans h₂))
      _ = _ := by rw [mul_pow]; ring
  have hmain : ‖dslope D v z‖ ≤ R * (1 + |z.im - v.im|) ^ p := by
    by_cases h : z ∈ Metric.ball v 1
    · have hmap : MapsTo D (Metric.ball v 1) (Metric.closedBall (D v) R) := by
        intro y hy
        have hd : ‖y - v‖ < 1 := by simpa [dist_eq_norm] using hy
        have hre := (Complex.abs_re_le_norm (y - v)).trans_lt hd
        have him := (Complex.abs_im_le_norm (y - v)).trans_lt hd
        rw [Complex.sub_re] at hre
        rw [Complex.sub_im] at him
        have hW : |y.re| ≤ W + 1 := by
          have := (abs_sub_abs_le_abs_sub y.re v.re).trans hre.le
          linarith
        have hyD := hup y hW
        have h₁ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Q + |y.im - v.im|)
            (show 2 * Q + |y.im - v.im| ≤ 3 * Q by linarith) p) hC
        have h₂ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Q) (show 2 * Q ≤ 3 * Q by linarith) p) hC
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (hyD.trans h₁) (hvD.trans h₂)).trans_eq (by
          dsimp only [R]; ring))
      have h₁ := Complex.norm_dslope_le_div_of_mapsTo_ball hD.differentiableOn hmap h
      exact (by simpa only [div_one] using h₁ : ‖dslope D v z‖ ≤ R).trans
        (le_mul_of_one_le_right hR (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
    · have hdist : 1 ≤ ‖z - v‖ := by simpa [Metric.mem_ball, dist_eq_norm] using h
      have hne : z ≠ v := fun he ↦ by rw [he, sub_self, norm_zero] at hdist; norm_num at hdist
      rw [dslope_of_ne D hne, slope_def_field, norm_div]
      exact (div_le_self (norm_nonneg _) hdist).trans (hbound z (by linarith))
  simpa only [R, mul_pow, mul_assoc] using hmain

/-- On every vertical strip the edition's multiplier has a bound by an inverse
quadratic in the Mellin variable, with arbitrarily rapid decay in the joint height. -/
private theorem spectralRectangleMultiplier_strip_bound (φ : BruhatCompactSupport C𝔽)
    (t : lcaAnnihilator L.period → ℤ → ℝ)
    (ht : ∀ (ω : lcaAnnihilator L.period) (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2))
    {B : ℝ} (hB : 0 < B) (b : ℕ)
    (hlow : ∀ ω (n : ℤ), ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
      1 ≤ B * L.height ω n ^ b * ‖spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a v‖)
    (hdec : ∀ m : ℕ, ∃ K : ℝ, ∀ ω (n : ℤ),
      ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
        L.height ω n ^ m * ‖nuclearityTestMellin (spectralSectionLift τ hτ ω.val) φ v‖ ≤ K)
    (β : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : lcaAnnihilator L.period) (n : ℤ) (z : ℂ), |z.re| ≤ β →
      ‖spectralStripRectangleMultiplier a (spectralSectionLift τ hτ ω.val) φ
        (t ω n) (t ω (n + 1)) z‖ ≤ C / (L.height ω n ^ m * (1 + z.im ^ 2)) := by
  let W := max (|a| + 2) β
  obtain ⟨A, p, hA, hD⟩ := exists_uniform_heckeMultiplier_strip_of_line τ hτ L a (-(W + 1)) (W + 1)
  obtain ⟨K, hK⟩ := hdec (m + b + p + 2)
  let G : ℝ := Real.exp ((2 * W) ^ 2) * (Real.exp 2 * ((p + 2).factorial : ℝ))
  let E : ℝ := G * (max K 1) * (2 * A * 3 ^ p) * B * 4
  have hE : 0 < E := by dsimp only [E, G]; positivity [le_max_right K (1 : ℝ)]
  refine ⟨((9 / 4 + 3 / 2) / Real.pi) * E, by positivity, fun ω n z hz ↦ ?_⟩
  let Q := L.height ω n
  have hQ := height_one_le L ω (n : ℝ)
  have hQ0 := zero_lt_one.trans_le hQ
  let ψ := spectralSectionLift τ hτ ω.val
  let D := spectralFiniteHeckeFactor ψ a
  let Φ := nuclearityTestMellin ψ φ
  let U : ℂ → ℂ := fun v ↦ Complex.exp ((z - v) ^ 2) * Φ v
  let x₁ := (-1 / 4 : ℝ) - a
  let x₂ := (2 : ℝ) - a
  have hx : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; linarith
  have ht' := spectralWindow_bounds (ht ω) n
  have hBw : ∀ v ∈ rectBoundary x₁ x₂ (t ω n) (t ω (n + 1)),
      ‖U v * dslope D v z / D v‖ ≤ E / (Q ^ m * (1 + z.im ^ 2)) := by
    intro v hv
    obtain ⟨hr, hi⟩ := rectBoundary_mem_intervals hx ht'.2.1.le hv
    have hvW : |v.re| ≤ W := (abs_le.mpr ⟨by dsimp only [x₁] at hr; linarith [hr.1, le_abs_self a],
      by dsimp only [x₂] at hr; linarith [hr.2, neg_abs_le a]⟩ : |v.re| ≤ |a| + 2).trans (le_max_left _ _)
    have hzW : |z.re| ≤ W := hz.trans (le_max_right _ _)
    have hvin : |v.im - (n : ℝ)| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith [hi.1, ht'.1], by linarith [hi.2, ht'.2.2]⟩
    have hvQ : L.height ω v.im ≤ 2 * Q := by
      have hh := height_le_add_abs_sub L ω v.im (n : ℝ)
      change L.height ω v.im ≤ 2 * L.height ω n
      linarith [height_two_le L ω (n : ℝ)]
    have hds := spectralFiniteFactor_dslope_bound (hD ω).1 hA.le hQ p hvW hzW fun w hw ↦ by
      have hwQ := (height_le_add_abs_sub L ω w.im v.im).trans (add_le_add_left hvQ _)
      exact ((hD ω).2.2.1 w (abs_le.mp hw)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((height_one_le L ω _).trans' zero_le_one) hwQ p) hA.le)
    have hPhi : ‖Φ v‖ ≤ max K 1 / Q ^ (m + b + p + 2) := by
      apply (le_div_iff₀ (pow_pos hQ0 _)).mpr
      rw [mul_comm]
      exact (hK ω n v hv).trans (le_max_left _ _)
    have hlow' := hlow ω n v hv
    have hDv : 0 < ‖D v‖ := by
      change 1 ≤ B * Q ^ b * ‖D v‖ at hlow'
      by_contra! h
      rw [le_antisymm h (norm_nonneg _), mul_zero] at hlow'
      norm_num at hlow'
    have hinv : ‖D v‖⁻¹ ≤ B * Q ^ b := by
      rw [inv_eq_one_div, div_le_iff₀ hDv]
      exact hlow'
    let r := |z.im - v.im|
    have hgauss :
        ‖Complex.exp ((z - v) ^ 2)‖ * (1 + r) ^ (p + 2) ≤ G := by
      have hxv : |z.re - v.re| ≤ 2 * W := by
        exact (abs_sub z.re v.re).trans ((add_le_add hzW hvW).trans_eq (two_mul W).symm)
      have hrsq := pow_le_pow_left₀ (abs_nonneg _) hxv 2
      have hexp : ‖Complex.exp ((z - v) ^ 2)‖ ≤ Real.exp ((2 * W) ^ 2) * Real.exp (-(z.im - v.im) ^ 2) := by
        rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
        simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
        have hsq : (z.re - v.re) ^ 2 ≤ (2 * W) ^ 2 := by simpa only [sq_abs] using hrsq
        nlinarith only [hsq]
      have hg := one_add_abs_pow_mul_exp_neg_sq_le (p + 2) (z.im - v.im) 0
      simp only [sub_zero, abs_zero, add_zero, one_pow, mul_one] at hg
      calc
        _ ≤ (Real.exp ((2 * W) ^ 2) * Real.exp (-(z.im - v.im) ^ 2)) * (1 + r) ^ (p + 2) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
        _ ≤ G := by
          dsimp only [G, r]
          rw [mul_assoc, mul_comm (Real.exp (-(z.im - v.im) ^ 2))]
          exact mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)
    have himv : 1 + |v.im| ≤ 2 * Q := by
      have h2 : 2 + |v.im| ≤ L.height ω v.im := by
        dsimp only [SpectralLevelLattice.height]
        linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
          abs_nonneg ((L.coord ω).toAdd i : ℝ))]
      linarith
    have hz2 : 1 + z.im ^ 2 ≤ (2 * Q) ^ 2 * (1 + r) ^ 2 := by
      have ht1 : 1 + |z.im| ≤ (2 * Q) * (1 + r) := by
        have ha := abs_add_le v.im (z.im - v.im)
        rw [show v.im + (z.im - v.im) = z.im by ring] at ha
        nlinarith [abs_nonneg (z.im - v.im), mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg (z.im - v.im))]
      rw [← mul_pow]
      refine (show 1 + z.im ^ 2 ≤ (1 + |z.im|) ^ 2 by nlinarith [sq_abs z.im, abs_nonneg z.im]).trans
        (pow_le_pow_left₀ (by positivity) ht1 2)
    rw [le_div_iff₀ (mul_pos (pow_pos hQ0 _) (by positivity)), show U v = _ from rfl, norm_div, norm_mul, norm_mul,
      div_eq_mul_inv, mul_left_comm _ (Q ^ m)]
    calc
      _ ≤ (‖Complex.exp ((z - v) ^ 2)‖ * (max K 1 / Q ^ (m + b + p + 2)) *
          ((2 * A * 3 ^ p) * Q ^ p * (1 + r) ^ p) * (B * Q ^ b)) *
            (Q ^ m * ((2 * Q) ^ 2 * (1 + r) ^ 2)) := by
        rw [mul_left_comm]
        gcongr
      _ = (‖Complex.exp ((z - v) ^ 2)‖ * (1 + r) ^ (p + 2)) *
          (max K 1 * (2 * A * 3 ^ p) * B * 4) := by
        have hpow : Q ^ (m + b + p + 2) = Q ^ m * Q ^ b * Q ^ p * Q ^ 2 := by
          simp only [pow_add]
        have hcancel : max K 1 / Q ^ (m + b + p + 2) *
            (Q ^ m * Q ^ b * Q ^ p * Q ^ 2) = max K 1 := by
          rw [← hpow, div_mul_cancel₀ _ (pow_ne_zero _ hQ0.ne')]
        calc
          _ = ‖Complex.exp ((z - v) ^ 2)‖ * (1 + r) ^ (p + 2) *
              (2 * A * 3 ^ p * B * 4) *
              (max K 1 / Q ^ (m + b + p + 2) * (Q ^ m * Q ^ b * Q ^ p * Q ^ 2)) := by
            rw [pow_add (1 + r), mul_pow 2 Q]
            ring
          _ = _ := by rw [hcancel]; ring
      _ ≤ G * (max K 1 * (2 * A * 3 ^ p) * B * 4) := by
        refine mul_le_mul_of_nonneg_right hgauss ?_
        have : 0 ≤ max K (1 : ℝ) := zero_le_one.trans (le_max_right _ _)
        positivity
      _ = E := by dsimp only [E]; ring
  have h := norm_rectInterpolant_le (u := z) hx ht'.2.1.le hBw
  change ‖rectInterpolant U D x₁ x₂ (t ω n) (t ω (n + 1)) z‖ ≤ _
  refine h.trans ?_
  have hlen : (x₂ - x₁ + (t ω (n + 1) - t ω n)) / Real.pi ≤ (9 / 4 + 3 / 2) / Real.pi :=
    div_le_div_of_nonneg_right (by dsimp only [x₂, x₁]; linarith [ht'.1, ht'.2.2]) Real.pi_pos.le
  have hden : 0 ≤ Q ^ m * (1 + z.im ^ 2) :=
    mul_nonneg (pow_nonneg hQ0.le _) (by positivity)
  calc
    _ ≤ ((9 / 4 + 3 / 2) / Real.pi) * (E / (Q ^ m * (1 + z.im ^ 2))) :=
      mul_le_mul_of_nonneg_right hlen (div_nonneg hE.le hden)
    _ = _ := (mul_div_assoc ..).symm

open scoped FourierTransform in
/-- Strip inversion yields one kernel for all strips. Fourier inversion on the
imaginary axis identifies the continuous kernels obtained at different widths. -/
private theorem exists_laplaceKernel_of_all_strip_bounds {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ β > (0 : ℝ), ∃ B : ℝ, ∀ z : ℂ, |z.re| ≤ β → ‖f z‖ ≤ B / (1 + z.im ^ 2)) :
    ∃ k : ℝ → ℂ, Continuous k ∧
      (∀ β > (0 : ℝ), ∀ B : ℝ, (∀ z : ℂ, |z.re| ≤ β → ‖f z‖ ≤ B / (1 + z.im ^ 2)) →
        ∀ y, ‖k y‖ ≤ B / 2 * Real.exp (-β * |y|)) ∧
      ∀ (z : ℂ) (q : ℕ),
        Integrable (fun y : ℝ ↦ k y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)) ∧
        (∫ y : ℝ, k y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)) = iteratedDeriv q f z := by
  obtain ⟨B₀, hB₀⟩ := hb 1 one_pos
  obtain ⟨k, hkc, hkb, hkm⟩ := exists_laplaceKernel_of_strip_bound hf one_pos hB₀
  have hline : Integrable (fun t : ℝ ↦ f ((t : ℂ) * Complex.I)) := by
    refine (integrable_inv_one_add_sq.const_mul B₀).mono'
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    simpa [div_eq_mul_inv, Complex.mul_re, Complex.mul_im] using
      hB₀ ((t : ℂ) * Complex.I) (by simp [Complex.mul_re])
  have hscale : -2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hcommon : Integrable (fun t : ℝ ↦ f (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) :=
    (integrable_comp_mul_left_iff (fun t : ℝ ↦ f ((t : ℂ) * Complex.I)) hscale).2 hline
  have hUnique (k₁ k₂ : ℝ → ℂ)
      (hc₁ : Continuous k₁) (hc₂ : Continuous k₂)
      (hi₁ : Integrable k₁) (hi₂ : Integrable k₂)
      (h₁ : ∀ t : ℝ, (∫ y : ℝ, k₁ y * Complex.exp (((t : ℂ) * Complex.I) * y)) = f ((t : ℂ) * Complex.I))
      (h₂ : ∀ t : ℝ, (∫ y : ℝ, k₂ y * Complex.exp (((t : ℂ) * Complex.I) * y)) = f ((t : ℂ) * Complex.I)) :
      k₁ = k₂ := by
    have hFT (u : ℝ → ℂ)
        (h : ∀ t : ℝ, (∫ y : ℝ, u y * Complex.exp (((t : ℂ) * Complex.I) * y)) =
          f ((t : ℂ) * Complex.I)) :
        𝓕 u = fun t : ℝ ↦ f (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      funext t
      rw [Real.fourier_real_eq_integral_exp_smul, ← h]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
      congr 2
      push_cast
      ring
    have e₁ := hFT k₁ h₁
    have e₂ := hFT k₂ h₂
    exact (hc₁.fourierInv_fourier_eq hi₁ (e₁ ▸ hcommon)).symm.trans
      ((congrArg _ (e₁.trans e₂.symm)).trans (hc₂.fourierInv_fourier_eq hi₂ (e₂ ▸ hcommon)))
  have hint (u : ℝ → ℂ) (huc : Continuous u) {β B : ℝ}
      (hβ : 0 < β) (hbound : ∀ y, ‖u y‖ ≤ B / 2 * Real.exp (-β * |y|)) :
      Integrable u := by
    have h := (integrable_abs_pow_mul_exp_neg_mul_abs hβ 0).const_mul (B / 2)
    refine h.mono' huc.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    simpa only [pow_zero, one_mul] using hbound y
  have hsame (β : ℝ) (hβ : 0 < β) (B : ℝ)
      (hB : ∀ z : ℂ, |z.re| ≤ β → ‖f z‖ ≤ B / (1 + z.im ^ 2)) :
      (∀ y, ‖k y‖ ≤ B / 2 * Real.exp (-β * |y|)) ∧ ∀ z : ℂ, |z.re| < β → ∀ q : ℕ,
        (∫ y : ℝ, k y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)) = iteratedDeriv q f z := by
    obtain ⟨j, hjc, hjb, hjm⟩ := exists_laplaceKernel_of_strip_bound hf hβ hB
    have he : k = j := hUnique k j hkc hjc (hint k hkc one_pos hkb) (hint j hjc hβ hjb)
      (fun t ↦ by
        have h := hkm ((t : ℂ) * Complex.I) (by simp [Complex.mul_re]) 0
        simpa only [pow_zero, mul_one, iteratedDeriv_zero] using h)
      (fun t ↦ by
        have h := hjm ((t : ℂ) * Complex.I) (by simpa [Complex.mul_re] using hβ) 0
        simpa only [pow_zero, mul_one, iteratedDeriv_zero] using h)
    exact he.symm ▸ ⟨hjb, hjm⟩
  refine ⟨k, hkc, fun β hβ B hB ↦ (hsame β hβ B hB).1, fun z q ↦ ?_⟩
  let β := |z.re| + 1
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨B, hB⟩ := hb β hβ
  obtain ⟨hkb', hkm'⟩ := hsame β hβ B hB
  have hmargin : 0 < β - |z.re| := by dsimp only [β]; linarith
  have hBnn : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hB 0 (by simpa using hβ.le))
    simpa using h
  refine ⟨((integrable_abs_pow_mul_exp_neg_mul_abs hmargin q).const_mul (B / 2)).mono'
    (by fun_prop) (.of_forall fun y ↦ ?_), hkm' z (by dsimp only [β]; linarith) q⟩
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have he : Real.exp (z.re * y) ≤ Real.exp (|z.re| * |y|) := by
    apply Real.exp_le_exp.mpr
    rw [← abs_mul]
    exact le_abs_self _
  calc
    _ ≤ (B / 2 * Real.exp (-β * |y|)) * (Real.exp (|z.re| * |y|) * |y| ^ q) :=
      mul_le_mul (hkb' y) (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [show -(β - |z.re|) * |y| = -β * |y| + |z.re| * |y| by ring, Real.exp_add]
      ring

/-- Exponential radial decay bounds the weighted integral that controls the
quotient operator norm. -/
private theorem spectral_lift_kernel_weight {α s : ℝ} (hα : 0 ≤ α)
    (ψ : PontryaginDual C𝔽) (r : ℝ → ℂ) (hr : Continuous r) {c : ℝ≥0} (hc : c ≠ 0)
    (hmap : Measure.map (logIdeleClassNorm F) μ𝔽 = c • (volume : Measure ℝ))
    {B : ℝ} (hb : ∀ y, ‖r y‖ ≤ B * Real.exp (-(α + 1) * |y|)) :
    let log := logIdeleClassNorm F
    let k := fun g : C𝔽 ↦ ((ψ⁻¹ g : Circle) : ℂ) * (((c : ℝ) : ℂ)⁻¹ * r (log g))
    let w := fun g : C𝔽 ↦ max (Real.exp (-α * log g)) (Real.exp (α * log g)) * (1 + |log g|) ^ (s / 2)
    Integrable (fun g ↦ ‖k g‖ * w g) μ𝔽 ∧
      (∫ g, ‖k g‖ * w g ∂μ𝔽) ≤ B * ∫ y : ℝ, (1 + |y|) ^ (s / 2) * Real.exp (-1 * |y|) := by
  intro log k w
  let W (y : ℝ) := max (Real.exp (-α * y)) (Real.exp (α * y)) * (1 + |y|) ^ (s / 2)
  let R (y : ℝ) := ‖r y‖ * W y
  let E : ℝ → ℝ := fun y ↦ (1 + |y|) ^ (s / 2) * Real.exp (-1 * |y|)
  have hW : Continuous W := (Continuous.max (by fun_prop) (by fun_prop)).mul
    ((continuous_const.add continuous_abs).rpow_const fun y ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |y|).ne')
  have hRc : Continuous R := hr.norm.mul hW
  have hR0 (y : ℝ) : 0 ≤ R y := by dsimp only [R, W]; positivity
  have hE : Integrable E := integrable_one_add_abs_rpow_mul_exp_neg_mul_abs zero_lt_one _
  have hdom (y : ℝ) : R y ≤ B * E y := by
    have ha : max (Real.exp (-α * y)) (Real.exp (α * y)) = Real.exp (α * |y|) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy, max_eq_right (Real.exp_le_exp.mpr (by nlinarith))]
      · rw [abs_of_nonpos hy, max_eq_left (Real.exp_le_exp.mpr (by nlinarith))]
        congr 1
        ring
    dsimp only [R, W, E]
    rw [ha]
    calc
      _ ≤ (B * Real.exp (-(α + 1) * |y|)) * (Real.exp (α * |y|) * (1 + |y|) ^ (s / 2)) :=
        mul_le_mul_of_nonneg_right (hb y) (by positivity)
      _ = B * ((1 + |y|) ^ (s / 2) *
          (Real.exp (-(α + 1) * |y|) * Real.exp (α * |y|))) := by ring
      _ = _ := by
        rw [← Real.exp_add, show -(α + 1) * |y| + α * |y| = -1 * |y| by ring]
  have hRi : Integrable R := (hE.const_mul B).mono' hRc.aestronglyMeasurable (.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (hR0 y)]
    exact hdom y)
  have h := phase_lift_weight ψ r hr hc hmap W hW hRi
  exact ⟨h.1,h.2.le.trans ((integral_mono hRi (hE.const_mul B) hdom).trans_eq (integral_const_mul ..))⟩

open Classical in
/-- Strip estimates for an indexed family of multipliers give single-character
kernels with the corresponding moments and rapid decay in the weighted norm. -/
private theorem exists_spectral_kernels_of_strip_bounds {I : Type*} {α s : ℝ} (hα : 0 ≤ α)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice_prev χ)
    (ω : I → PontryaginDual C₁) (Q : I → ℝ) (hQ : ∀ i, 1 ≤ Q i)
    (f : I → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hstrip : ∀ (β : ℝ) (m : ℕ), ∃ K : ℝ, 0 < K ∧ ∀ (j : I) (z : ℂ),
      |z.re| ≤ β → ‖f j z‖ ≤ K / (Q j ^ m * (1 + z.im ^ 2))) :
    let log := logIdeleClassNorm F
    let w := fun g : C𝔽 ↦ max (Real.exp (-α * log g)) (Real.exp (α * log g)) *
      (1 + |log g|) ^ (s / 2)
    ∃ k : I → C𝔽 → ℂ, (∀ j, Continuous (k j)) ∧
      (∀ (j : I) (η : PontryaginDual C₁) (z : ℂ) (p : ℕ),
        let u := fun g : C𝔽 ↦ k j g * ideleClassNormTwist (χ η) z g * (log g : ℂ) ^ p
        Integrable u μ𝔽 ∧ (∫ g, u g ∂μ𝔽) = if η = ω j then iteratedDeriv p (f j) z else 0) ∧
      ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j : I,
        Integrable (fun g : C𝔽 ↦ ‖k j g‖ * w g) μ𝔽 ∧
          Q j ^ m * (∫ g : C𝔽, ‖k j g‖ * w g ∂μ𝔽) ≤ K := by
  intro log w
  choose r hrc hrb hrmom using fun j : I ↦ exists_laplaceKernel_of_all_strip_bounds (hf j)
    (fun β _ ↦ by
      obtain ⟨K, _, hK⟩ := hstrip β 0
      exact ⟨K, by simpa only [pow_zero, one_mul] using hK j⟩)
  obtain ⟨c, hc, hmap⟩ := spectral_logNorm_map (F := F)
  let k (j : I) (g : C𝔽) := (((χ (ω j))⁻¹ g : Circle) : ℂ) *
    (((c : ℝ) : ℂ)⁻¹ * r j (log g))
  refine ⟨k, fun j ↦ ?_, fun j η z p ↦ ?_, fun m ↦ ?_⟩
  · exact (continuous_subtype_val.comp ((χ (ω j))⁻¹).continuous).mul
      (continuous_const.mul ((hrc j).comp spectral_logNorm_continuous))
  · have h := spectral_lift_kernel_moments χ hχ (ω j) (r j) (hrc j) hc hmap z p
        (hrmom j z p).1 η
    exact ⟨h.1, (by simpa only [(hrmom j z p).2] using h.2)⟩
  · have hβ : 0 < α + 1 := by linarith
    obtain ⟨K, hK, hbound⟩ := hstrip (α + 1) m
    let E := ∫ y : ℝ, (1 + |y|) ^ (s / 2) * Real.exp (-1 * |y|)
    have hE : 0 ≤ E := integral_nonneg fun y ↦ by positivity
    refine ⟨K / 2 * E, by positivity, fun j ↦ ?_⟩
    have hq : 0 < Q j := zero_lt_one.trans_le (hQ j)
    have hb' : ∀ y, ‖r j y‖ ≤ (K / (2 * Q j ^ m)) * Real.exp (-(α + 1) * |y|) := by
      have hh := hrb j (α + 1) hβ (K / Q j ^ m) (fun z hz ↦ by
        rw [div_div]
        exact hbound j z hz)
      simpa only [div_div, mul_comm (Q j ^ m) 2] using hh
    have hw := spectral_lift_kernel_weight (s := s) hα (χ (ω j)) (r j) (hrc j) hc hmap hb'
    refine ⟨hw.1, (mul_le_mul_of_nonneg_left hw.2 (pow_nonneg hq.le _)).trans_eq ?_⟩
    change Q j ^ m * (K / (2 * Q j ^ m) * E) = _
    rw [← div_div, ← mul_assoc, mul_comm (Q j ^ m), div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]

private theorem existsUnique_consecutive_window (t : ℤ → ℝ)
    (ht : ∀ n : ℤ, t n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2))
    (x : ℝ) (hne : ∀ n, x ≠ t n) : ∃! n, x ∈ Ioo (t n) (t (n + 1)) := by
  have hmono : StrictMono t := strictMono_int_of_lt_succ (fun n ↦ (spectralWindow_bounds ht n).2.1)
  let m := ⌊x⌋
  have h₁ : (m : ℝ) ≤ x := Int.floor_le x
  have h₂ : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hex : ∃ n, x ∈ Ioo (t n) (t (n + 1)) := by
    by_cases h : t m < x
    · refine ⟨m,h,?_⟩
      have hh := (ht (m + 1)).1
      push_cast at hh
      exact h₂.trans_le hh
    · refine ⟨m-1, ?_, ?_⟩
      · have hh := (ht (m-1)).2
        push_cast at hh
        linarith
      · simpa only [sub_add_cancel] using lt_of_le_of_ne (le_of_not_gt h) (hne m)
  obtain ⟨n,hn⟩ := hex
  refine ⟨n,hn,fun j hj ↦ ?_⟩
  rcases lt_trichotomy j n with h | h | h
  · exact False.elim ((hj.2.trans_le (hmono.monotone (by omega : j+1 ≤ n))).not_ge hn.1.le)
  · exact h
  · exact False.elim ((hn.2.trans_le (hmono.monotone (by omega : n+1 ≤ j))).not_ge hj.1.le)

open Classical in
private theorem strip_moment_sums (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g)
    (t : lcaAnnihilator L.period → ℤ → ℝ)
    (ht : ∀ ω (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1/2))
    (hne : ∀ ω n, ∀ z ∈ rectBoundary (-1/4-a) (2-a) (t ω n) (t ω (n+1)),
      spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a z ≠ 0)
    (k : lcaAnnihilator L.period × ℤ → C𝔽 → ℂ)
    (hm : ∀ j (η : PontryaginDual C₁) (z : ℂ) (q : ℕ),
      let χ := spectralSectionLift τ hτ
      (∫ g, moment(k j,χ η,z,q) g ∂μ𝔽) =
        if η = j.1.val then iteratedDeriv q (spectralStripRectangleMultiplier a (χ j.1.val) φ
          (t j.1 j.2) (t j.1 (j.2+1))) z else 0)
    (η : PontryaginDual C₁) (z : ℂ) (q : ℕ) (hq : q < mult(spectralSectionLift τ hτ η, (a : ℂ)+z)) :
    let χ := spectralSectionLift τ hτ η
    (∀ j, (η ≠ j.1.val ∨ 2 ≤ |z.im - j.2|) → (∫ g, moment(k j,χ,z,q) g ∂μ𝔽) = 0) ∧
      HasSum (fun j ↦ ∫ g, moment(k j,χ,z,q) g ∂μ𝔽) (∫ g, moment(φ.val,χ,z,q) g ∂μ𝔽) := by
  intro χ
  let J := lcaAnnihilator L.period × ℤ
  let A (j : J) := ∫ g, moment(k j,χ,z,q) g ∂μ𝔽
  let p := ∫ g, moment(φ.val,χ,z,q) g ∂μ𝔽
  have hM : iteratedDeriv q (nuclearityTestMellin χ φ) z = p := by
    rw [show nuclearityTestMellin χ φ = _ from funext fun w ↦ (spectralConvolution_mellin_integrable φ χ w).2]
    exact (spectralStripTest_mellin_iteratedDeriv χ φ).2 q z
  have hpos : 0 < order(χ,(a : ℂ) + z) := by
    cases h : order(χ,(a : ℂ) + z) with
    | top => exact WithTop.coe_lt_top (0 : ℤ)
    | coe d =>
      change q < (order(χ,(a : ℂ) + z)).untop₀.toNat at hq
      rw [h, WithTop.untop₀_coe] at hq
      exact WithTop.coe_lt_coe.mpr (by omega)
  obtain ⟨hl,hr⟩ := completedHeckeL_zero_re_mem χ hpos
  simp only [Complex.add_re, Complex.ofReal_re] at hl hr
  have hre : z.re ∈ Ioo (-1/4-a) (2-a) := ⟨by linarith, by linarith⟩
  have he (j : J) : A j = if η = j.1.val ∧ z.im ∈ Ioo (t j.1 j.2) (t j.1 (j.2+1)) then p else 0 := by
    change (∫ g, moment(k j,χ,z,q) g ∂μ𝔽) = _
    rw [hm j η z q]
    by_cases hj : η = j.1.val
    · subst η
      have hh := (spectralStripRectangleMultiplier_jets a τ hτ j.1.val φ
        (spectralWindow_bounds (ht j.1) _).2.1 (hne j.1 j.2)).2 z q hq
      simp only [ite_true, true_and, hh, hre]
      split_ifs <;> first | exact hM | rfl
    · simp [hj]
  change (∀ j, _ → A j = 0) ∧ HasSum A p
  refine ⟨fun j hout ↦ (he j).trans (ite_eq_right ?_), ?_⟩
  · rintro ⟨heq,hin⟩
    have hh := spectralWindow_bounds (ht j.1) j.2
    have habs : |z.im - (j.2 : ℝ)| < 2 := abs_lt.mpr
      ⟨by linarith [hin.1, hh.1], by linarith [hin.2, hh.2.2]⟩
    exact hout.elim (fun h ↦ h heq) habs.not_ge
  · by_cases hη : η ∈ lcaAnnihilator L.period
    · let ω : lcaAnnihilator L.period := ⟨η,hη⟩
      have hboundary (n : ℤ) : z.im ≠ t ω n := by
        intro hi
        have hn := hne ω n z (mem_rectBoundary_iff.mpr (Or.inl ⟨Ioo_subset_Icc_self hre, Or.inl hi⟩))
        have hD := (exists_uniform_heckeMultiplier_strip_of_line τ hτ L a 0 0).choose_spec.choose_spec.2 ω
        have hord := hD.2.1 z
        rw [analyticOrderAt_eq_zero.mpr (.inr hn)] at hord
        have : mult(χ,(a : ℂ)+z) = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hord
        exact (Nat.not_lt_zero q) (this ▸ (show q < mult(χ,(a : ℂ)+z) from hq))
      obtain ⟨n, hn, huniq⟩ := existsUnique_consecutive_window (t ω) (ht ω) z.im hboundary
      apply (hasSum_ite_eq (ω,n) p).congr_fun
      intro j
      rw [he]
      apply if_congr <;> try rfl
      constructor
      · rintro ⟨hω, hw⟩
        have hω' : j.1 = ω := Subtype.ext hω.symm
        exact Prod.ext hω' (huniq _ (hω' ▸ hw))
      · rintro rfl
        exact ⟨rfl,hn⟩
    · have hp : p = 0 := test_moment_off_level τ hτ L φ hφ η hη z q
      rw [hp]
      apply hasSum_zero.congr_fun
      intro j
      have hj : η ≠ j.1.val := fun h ↦ hη (h ▸ j.1.property)
      simpa only [hj, false_and, ite_false] using he j

end SpectralBlocks

open SpectralBlocks in
open Classical in
/-- Paper: Theorem 11.3.2.1, p. 600. Consecutive zero-free contour heights determine the Gaussian divided-difference multipliers.
The finite-rank quotient blocks are absolutely summable in trace norm and sum to convolution. -/
theorem spectralStripConvolution_schatten_tendsto
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    {α s : ℝ} (hα : 0 < α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (L : SpectralLevelLattice F) (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g) :
    let H := Q(a, hStrip(hα.le), hs₀(hs))
    let χ := spectralSectionLift τ hτ
    let J := lcaAnnihilator L.period × ℤ
    ∃ T : nuclearEndomorphisms H, T.val = spectralConvolution (F := F) a hStrip(hα.le) hs₀(hs) φ ∧
      ∃ (t : lcaAnnihilator L.period → ℤ → ℝ),
        (∀ ω (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) ∧
        (∀ ω n, ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
          spectralFiniteHeckeFactor (χ ω.val) a v ≠ 0) ∧
        ∃ (k : J → C𝔽 → ℂ) (B : J → nuclearEndomorphisms H),
          (∀ j : J, IsSpectralKernelBlock a hStrip(hα.le) hs₀(hs) (k j) (B j)) ∧
          (∀ j : J, FiniteDimensional ℂ (LinearMap.range (B j).val.toLinearMap)) ∧
          (∃ C : ℝ, ∀ j : J, (Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) : ℝ) ≤
            C * Real.log (L.height j.1 j.2)) ∧
          (∀ m : ℕ, ∃ C : ℝ, ∀ j : J, L.height j.1 j.2 ^ m * ‖(B j).val‖ ≤ C) ∧
          (∀ (j : J) (η : PontryaginDual C₁) (z : ℂ),
            let f := fun g : C𝔽 ↦ k j g * ideleClassNormTwist (χ η) z g
            Integrable f μ𝔽 ∧ ∫ g, f g ∂μ𝔽 = if η = j.1.val then
              spectralStripRectangleMultiplier a (χ η) φ (t j.1 j.2) (t j.1 (j.2 + 1)) z else 0) ∧
          Summable (fun j ↦ traceNorm (B j)) ∧
          Tendsto (fun S : Finset J ↦ traceNorm ((∑ j ∈ S, B j) - T)) atTop (𝓝 0) := by
  classical
  intro H χ J
  obtain ⟨t, C, b, hC, ht, hlow, hdec⟩ :=
    strip_boundary_data τ hτ a L φ
  have hne (ω : lcaAnnihilator L.period) (n : ℤ) :
      ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
        spectralFiniteHeckeFactor (χ ω.val) a v ≠ 0 := fun v hv h ↦ by
    have hh := hlow ω n v hv
    change 1 ≤ C * L.height ω n ^ b * ‖spectralFiniteHeckeFactor (χ ω.val) a v‖ at hh
    rw [h, norm_zero, mul_zero] at hh
    norm_num at hh
  have hχ : IsSpectralBasepointChoice τ (fun ω ↦ χ ω) := spectralSectionLift_spec τ hτ
  let f (j : J) := spectralStripRectangleMultiplier a (χ j.1.val) φ (t j.1 j.2) (t j.1 (j.2 + 1))
  let Q (j : J) := L.height j.1 j.2
  have hjets (j : J) := spectralStripRectangleMultiplier_jets a τ hτ j.1.val φ
    (spectralWindow_bounds (ht j.1) j.2).2.1 (hne j.1 j.2)
  have hstrip (β : ℝ) (m : ℕ) :
      ∃ K : ℝ, 0 < K ∧ ∀ (j : J) (z : ℂ), |z.re| ≤ β → ‖f j z‖ ≤ K / (Q j ^ m * (1 + z.im ^ 2)) := by
    obtain ⟨K, hK, hb⟩ := spectralRectangleMultiplier_strip_bound τ hτ a L φ t ht hC b hlow hdec β m
    exact ⟨K, hK, fun j ↦ hb j.1 j.2⟩
  obtain ⟨k, hkc, hmoment, hweight⟩ := exists_spectral_kernels_of_strip_bounds (s := s) hα.le
    (fun η ↦ χ η) hχ.2.1 (fun j : J ↦ j.1.val) Q (fun j ↦ height_one_le L j.1 j.2)
    f (fun j ↦ (hjets j).1) hstrip
  have hm (η : PontryaginDual C₁) (z : ℂ) (_ : z.re ∈ Icc (-α) α) (q : ℕ)
      (hq : q < mult(χ η, (a : ℂ) + z)) :=
    And.intro (fun j : J ↦ (hmoment j η z q).1)
      (strip_moment_sums τ hτ a L φ hφ t ht hne k (fun j ξ v p ↦ (hmoment j ξ v p).2) η z q hq)
  have hblocks := blocks_of_window_moments τ hτ a L hα.le hs₀(hs) φ k hkc hweight hm
  obtain ⟨T,hT,B,hB,hfd,hrank,hnorm,hsum,hlim⟩ := hblocks
  refine ⟨T,hT,t,ht,hne,k,B,hB,hfd,hrank,hnorm,?_,hsum,hlim⟩
  intro j η z
  have hh := hmoment j η z 0
  simp only [pow_zero, mul_one, iteratedDeriv_zero] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  split_ifs with h
  · subst η
    rfl
  · rfl

/-- Paper: Theorem 11.3.2.1, p. 598. Convolution on the symmetric strip quotient is nuclear.
The width-zero case is Theorem 11.3.1.1. -/
theorem spectralStripConvolution_nuclear {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) :
    let H := Q(a, hStrip(hα), hs₀(hs))
    IsNuclearOperator (E := H) (F := H) (spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ) := by
  rcases hα.eq_or_lt with rfl | hp
  · have line (l : ℝ) (hl : l ≤ 0) (e : l = 0) :
          IsNuclearOperator (spectralConvolution (F := F) a hl hs₀(hs) φ) := by
        subst l
        exact spectralLineConvolution_nuclear (F := F) a hs φ
    exact line (-0) (hStrip(le_refl (0 : ℝ))) neg_zero
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ := q.comp ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  obtain ⟨L, hL⟩ := spectralTest_exists_levelLattice φ
  obtain ⟨T, hT, _⟩ := spectralStripConvolution_schatten_tendsto (F := F) a τ hτ hp hs φ L hL
  exact hT ▸ T.property

/-- Paper: Theorem 11.3.2.1, p. 598. The convolution
action lifts to a linear map into the trace class, continuous at zero in trace norm.
The width-zero case is Theorem 11.3.1.1. -/
theorem spectralStripConvolution_traceNorm_continuous {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) :
    let H := Q(a, hStrip(hα), hs₀(hs))
    ∃ T : BruhatCompactSupport C𝔽 →ₗ[ℂ] nuclearEndomorphisms H,
      (∀ φ, (T φ).val = spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ) ∧
      Tendsto (fun φ : BruhatCompactSupport C𝔽 ↦ traceNorm (H := H) (T φ)) (𝓝 0) (𝓝 0) := by
  intro H
  let A : BruhatCompactSupport C𝔽 →ₗ[ℂ] (H →L[ℂ] H) :=
    (spectralConvolution_isLinear (F := F) a hStrip(hα) hs₀(hs)).mk'
      (spectralConvolution (F := F) a hStrip(hα) hs₀(hs))
  exact spectralConvolution_traceNorm_lift bruhatCompactSupport_strictLF A
    (spectralConvolution_opNorm_continuous (F := F) a hStrip(hα) hs₀(hs))
    (spectralStripConvolution_nuclear (F := F) a hα hs)

/-- Paper: Theorem 11.3.2.1, p. 598. Convolution after orthogonal projection
of the input depends continuously on the test in trace norm. -/
theorem spectralStripProjectedConvolution_traceNorm_continuous {α s : ℝ} (hα : 0 < α) (hs : 1 < s) :
    ∃ T : BruhatCompactSupport C𝔽 →ₗ[ℂ] nuclearEndomorphisms W(-α, α, s),
      (∀ φ, (T φ).val = ambient(a, hStrip(hα.le), hs₀(hs), φ)) ∧
      Tendsto (fun φ ↦ traceNorm (T φ)) (𝓝 0) (𝓝 0) := by
  exact spectralProjectedConvolution_traceNorm_lift (F := F) a (hStrip(hα.le)) hs₀(hs) fun φ ↦ by
    have hL := spectralTest_exists_levelLattice (F := F) φ
    have hS := spectralConvolution_projected_trace_of_level (F := F) a hα.le hs₀(hs) hL.choose
      (fun ψ _ ↦ spectralStripConvolution_nuclear (F := F) a hα.le hs ψ) φ hL.choose_spec
    exact hS.choose_spec.1 ▸ hS.choose.property

/-- Paper: Theorem 11.3.2.1, p. 598. The projected ambient convolution and the
quotient convolution have the same trace. The absolutely convergent sum uses the
section-trivial lifts and full interior multiplicity and the strict cutoff on both edges. -/
theorem spectralStripConvolution_trace (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    {α s : ℝ} (hα : 0 < α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) :
    let χ := spectralSectionLift τ hτ
    let term (z : Z(χ, α)) := (N(χ, α, s, z) : ℂ) * M(φ, χ z.val.1, shift(z.val.2.1, z.val.2.2))
    ∃ (T : nuclearEndomorphisms Q(a, hStrip(hα.le), hs₀(hs))) (S : nuclearEndomorphisms W(-α, α, s)),
      T.val = spectralConvolution (F := F) a hStrip(hα.le) hs₀(hs) φ ∧
      S.val = ambient(a, hStrip(hα.le), hs₀(hs), φ) ∧ Summable (fun z ↦ ‖term z‖) ∧
      HasSum term (hilbertTrace T) ∧ hilbertTrace S = hilbertTrace T := by
  intro χ term
  let T : nuclearEndomorphisms Q(a, hStrip(hα.le), hs₀(hs)) :=
    ⟨spectralConvolution (F := F) a hStrip(hα.le) hs₀(hs) φ,
      spectralStripConvolution_nuclear (F := F) a hα.le hs φ⟩
  have hL := spectralTest_exists_levelLattice (F := F) φ
  have hS := spectralConvolution_projected_trace_of_level (F := F) a hα.le hs₀(hs) hL.choose
    (fun ψ _ ↦ spectralStripConvolution_nuclear (F := F) a hα.le hs ψ) φ hL.choose_spec
  have hχ := spectralSectionLift_spec τ hτ
  have hsum := spectralStripConvolution_trace_of_commonKernel (F := F) a (fun ω ↦ χ ω) hχ hα.le hs φ
    (spectralStripJet_commonKernel (a := a) (fun ω ↦ χ ω) hχ hα.le hs₀(hs)) T rfl
  exact ⟨T, hS.choose, rfl, hS.choose_spec.1, hsum.1, hsum.2, hS.choose_spec.2⟩

/-- Paper: Theorem 11.3.2.1, p. 598. On each quotient isotype the singular values
of convolution by every test decay faster than every inverse power. -/
theorem spectralStripIsotypeConvolution_rapid_approximationNumbers
    {α s : ℝ} (hα : 0 < α) (hs : 1 < s) (ω : PontryaginDual C₁) (φ : BruhatCompactSupport C𝔽) :
    let A := spectralIsotypeConvolution (F := F) a hStrip(hα.le) hs₀(hs) ω φ
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * approximationNumber A n) atTop (𝓝 0) := by
  intro A
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ := q.comp ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  have hL := spectralTest_exists_levelLattice (F := F) φ
  obtain ⟨T, hT, _, _, _, _, B, _, hf, hr, hn, _, _, ht⟩ :=
    spectralStripConvolution_schatten_tendsto (F := F) a τ hτ hα hs φ hL.choose hL.choose_spec
  apply spectralIsotypeConvolution_rapid_of_quotient (F := F) a (hStrip(hα.le)) hs₀(hs) ω φ
  rw [← hT]
  exact spectralConvolution_rapid_of_blocks hL.choose T B hf hr hn ht

end Strip

end RiemannMasullo
