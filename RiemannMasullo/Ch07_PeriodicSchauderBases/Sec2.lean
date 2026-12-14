module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec1
public import RiemannMasullo.AppD_SchwartzBruhat.Sec3a
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import RiemannMasullo.External.GaussianField.HermiteFunctions
import all RiemannMasullo.Ch07_PeriodicSchauderBases.Sec1
import RiemannMasullo.AppC_LCTVS.Sec1
import all RiemannMasullo.Ch02_AdelicTheta.Sec1
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.ChangeVariables
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.TranslationDifference
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Baire.CompleteMetrizable
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Complete
import RiemannMasullo.ForMathlib.Analysis.Fourier.PaleyWiener
import RiemannMasullo.ForMathlib.Analysis.Fourier.PoissonSummation
import RiemannMasullo.ForMathlib.Topology.Algebra.Module.OpenMapping
import RiemannMasullo.ForMathlib.Topology.MetricSpace.CompactQuotient
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Periodization and Schauder bases on the positive real axis

Masullo, §7.2, p. 313. The logarithmic coordinate is (x = log t).
The circle coordinate is (x / log γ) modulo one.
-/

@[expose] public noncomputable section

open Bornology Function MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff Distributions SchwartzMap

namespace RiemannMasullo

local notation "E" => PositiveRealExponentialDecay (Set.univ : Set ℝ)
local notation "S" => ElementarySchwartz 0 1 0 (PUnit : Type)
local notation "G" => ElementaryLieGroup 0 1 0 (PUnit : Type)
local notation "T" => AddCircle (1 : ℝ)
local notation "point" z => ((0, fun _ : Fin 1 ↦ z, 0, PUnit.unit) : G)
local notation "freq" => Equiv.intEquivNat.symm
local notation "phase[" γ ", " m "]" => (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (Real.log γ : ℂ))

section Periodization

variable (γ : ℝ) (hγ : 1 < γ)

/-- Paper: Definition 7.2.1.1, p. 314. Sum the translates of a logarithmic profile
at a representative of the unit-circle coordinate.
Deviation: The same formula is used on ordinary Schwartz profiles, as in Remark 7.2.2.6. -/
def cyclicPeriodizationValue (_hγ : 1 < γ) (f : 𝓢(ℝ, ℂ)) (g : G) : ℂ :=
  ∑' k : ℤ, f (Real.log γ * ((AddCircle.equivIco 1 0 (g.2.1 0)).val + k))

/-- Paper: Definition 7.2.1.1, p. 314. The sum converges and can be computed at
any real lift of the circle coordinate.
Deviation: This also checks the formula on the ordinary Schwartz space. -/
theorem cyclicPeriodizationValue_hasSum (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasSum (fun k : ℤ ↦ f (x + (k : ℝ) * Real.log γ))
      (cyclicPeriodizationValue γ hγ f (point ((x / Real.log γ : ℝ) : T))) := by
  let L := Real.log γ
  have hL : L ≠ 0 := (Real.log_pos hγ).ne'
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 L hL)
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (f.compSubConstCLM ℂ (-x))
  have hs : Summable (fun k : ℤ ↦ F (k : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((F.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  let a (k : ℤ) := f (x + (k : ℝ) * L)
  have ha : Summable a := by
    simpa [a, F, e, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, add_comm] using hs
  let r := ((AddCircle.equivIco (1 : ℝ) 0) ((x / L : ℝ) : T)).val
  change HasSum a (∑' k : ℤ, f (L * (r + k)))
  have hr : r = x / L - ⌊x / L⌋ := by
    dsimp only [r]
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, ← Int.self_sub_floor]
  convert ha.hasSum using 1
  calc
    (∑' k : ℤ, f (L * (r + k))) = ∑' k : ℤ, a ((Equiv.subRight ⌊x / L⌋) k) := by
      apply tsum_congr
      intro k
      simp only [a, Equiv.subRight_apply, Int.cast_sub, hr]
      congr 1
      field_simp
      ring
    _ = ∑' k : ℤ, a k := (Equiv.subRight ⌊x / L⌋).tsum_eq a

/-- A smooth periodic lift gives an elementary Schwartz function on the circle. -/
private theorem mem_elementarySchwartz_circle_of_contDiff {h : T → ℂ}
    (hs : ContDiff ℝ ∞ (fun x : ℝ ↦ h (x : T))) :
    (fun g : G ↦ h (g.2.1 0)) ∈ elementarySchwartzSubmodule 0 1 0 PUnit.{1} := by
  let X := EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)
  let φ : G → ℂ := fun g ↦ h (g.2.1 0)
  let L : X →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  have hφ (a : Fin 0 → ℤ) (b : PUnit) :
      ContDiff ℝ ∞ (fun xt ↦ φ (elementaryCover xt a b)) := hs.comp L.contDiff
  refine ⟨hφ, fun i ↦ ?_⟩
  let s (x : ℝ) : X := (0, x • EuclideanSpace.single 0 1)
  have hsc : Continuous s := continuous_const.prodMk (continuous_id.smul continuous_const)
  let D := elementaryPartial φ i.2.1 i.2.2.1
  have hD := elementaryPartial_descends φ i.2.1 i.2.2.1 0 PUnit.unit (hφ 0 PUnit.unit)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hD.1.continuous.comp hsc).continuousOn
  apply lt_of_le_of_lt (b := ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
  refine iSup_le fun xt ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = PUnit.unit := Subsingleton.elim _ _
  subst a b
  let r := (AddCircle.equivIco (1 : ℝ) 0) (xt.2 0 : T)
  have hr : (r : ℝ) ∈ Icc 0 1 := Ico_subset_Icc_self (by simpa using r.property)
  have he : elementaryCover (s r) (0 : Fin 0 → ℤ) PUnit.unit =
      elementaryCover xt 0 PUnit.unit := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ rfl)
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (↑((r.val • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) : T) = _
    trans (r.val : T)
    · simp [PiLp.smul_apply]
    · exact AddCircle.coe_equivIco
  have hbound : ‖D xt 0 PUnit.unit‖ ≤ C := by
    dsimp only [D]
    rw [← hD.2 (s r) xt he]
    exact hC r hr
  simp only [Fin.prod_univ_zero, one_mul, ENNReal.coe_nnreal_eq, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Paper: Lemma 7.2.1.5(1), p. 318. The orbit sum gives a smooth function
on the circle.
Deviation: Smoothness also holds on the ordinary Schwartz source. -/
theorem cyclicPeriodizationValue_mem (f : 𝓢(ℝ, ℂ)) :
    cyclicPeriodizationValue γ hγ f ∈ elementarySchwartzSubmodule 0 1 0 PUnit.{1} := by
  let h (z : T) := cyclicPeriodizationValue γ hγ f (point z)
  change (fun g : G ↦ h (g.2.1 0)) ∈ _
  apply mem_elementarySchwartz_circle_of_contDiff
  let L := Real.log γ
  have hL : L ≠ 0 := (Real.log_pos hγ).ne'
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 L hL)
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
  have he : (fun x : ℝ ↦ h (x : T)) = fun x : ℝ ↦ ∑' n : ℤ, F (x + n) := by
    funext x
    simpa [h, F, e, L, hL, (Real.log_pos hγ).ne', add_mul] using
      (cyclicPeriodizationValue_hasSum γ hγ f (x * L)).tsum_eq.symm
  rw [he]
  exact schwartz_contDiff_periodization F

/-- Paper: Lemma 7.2.1.5(2), p. 318. The orbit sum is linear and continuous
in the Schwartz profile.
Deviation: The bundled properties also hold on the ordinary Schwartz source. -/
theorem cyclicPeriodizationValue_spec :
    (∀ f g, cyclicPeriodizationValue γ hγ (f + g) =
      cyclicPeriodizationValue γ hγ f + cyclicPeriodizationValue γ hγ g) ∧
    (∀ (c : ℂ) f, cyclicPeriodizationValue γ hγ (c • f) = c • cyclicPeriodizationValue γ hγ f) ∧
    Continuous (Y := S) (fun f ↦ (⟨cyclicPeriodizationValue γ hγ f,
      cyclicPeriodizationValue_mem γ hγ f⟩ : S)) := by
  have : CompleteSpace 𝓢(ℝ, ℂ) := completeSpace_schwartzMap
  have : (uniformity 𝓢(ℝ, ℂ)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero 𝓢(ℝ, ℂ)]
    infer_instance
  have he (g : G) : ∃ L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ, ∀ f, L f = cyclicPeriodizationValue γ hγ f g := by
    let r := ((AddCircle.equivIco (1 : ℝ) 0) (g.2.1 0)).val
    let t (k : ℤ) := Real.log γ * (r + k)
    have ht (k : ℤ) : t k = Real.log γ * r + (k : ℝ) * Real.log γ := by dsimp [t]; ring
    let ev (k : ℤ) := (BoundedContinuousFunction.evalCLM ℂ (t k)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)
    let P (s : Finset ℤ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := ∑ k ∈ s, ev k
    have hlim : Filter.Tendsto (fun s f ↦ P s f) Filter.atTop
        (𝓝 (fun f ↦ cyclicPeriodizationValue γ hγ f g)) := by
      rw [tendsto_pi_nhds]
      intro f
      have hs : Summable fun k : ℤ ↦ f (t k) := by
        simpa only [ht] using (cyclicPeriodizationValue_hasSum γ hγ f (Real.log γ * r)).summable
      have hP (s : Finset ℤ) : P s f = ∑ k ∈ s, f (t k) := by
        simp only [P, sum_apply]
        rfl
      simp_rw [hP]
      exact hs.hasSum
    exact ⟨continuousLinearMapOfTendsto P hlim, fun _ ↦ rfl⟩
  choose L hL using he
  have hadd (f g : 𝓢(ℝ, ℂ)) : cyclicPeriodizationValue γ hγ (f + g) =
      cyclicPeriodizationValue γ hγ f + cyclicPeriodizationValue γ hγ g := by
    funext x
    simpa only [Pi.add_apply, ← hL] using (L x).map_add f g
  have hsmul (c : ℂ) (f : 𝓢(ℝ, ℂ)) : cyclicPeriodizationValue γ hγ (c • f) =
      c • cyclicPeriodizationValue γ hγ f := by
    funext x
    simpa only [Pi.smul_apply, ← hL] using (L x).map_smul c f
  let A : 𝓢(ℝ, ℂ) →ₗ[ℂ] S :=
    { toFun f := ⟨_, cyclicPeriodizationValue_mem γ hγ f⟩
      map_add' f g := Subtype.ext (hadd f g)
      map_smul' c f := Subtype.ext (hsmul c f) }
  exact ⟨hadd, hsmul, continuous_toElementarySchwartz_of_eval A (fun g ↦ ⟨L g, hL g⟩)⟩

/-- Paper: Remark 7.2.2.6, p. 325. The cyclic orbit sum is a continuous linear
map from ordinary Schwartz profiles to smooth functions on the circle. -/
def cyclicSchwartzPeriodization : 𝓢(ℝ, ℂ) →L[ℂ] S where
  toFun f := ⟨cyclicPeriodizationValue γ hγ f, cyclicPeriodizationValue_mem γ hγ f⟩
  map_add' f g := Subtype.ext ((cyclicPeriodizationValue_spec γ hγ).1 f g)
  map_smul' c f := Subtype.ext ((cyclicPeriodizationValue_spec γ hγ).2.1 c f)
  cont := (cyclicPeriodizationValue_spec γ hγ).2.2

/-- Paper: Remark 7.2.2.6, p. 325. On the ordinary Schwartz space, periodization
has the same absolutely convergent orbit sum on a logarithmic lift. -/
theorem cyclicSchwartzPeriodization_hasSum (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasSum (fun k : ℤ ↦ f (x + (k : ℝ) * Real.log γ))
      (cyclicSchwartzPeriodization γ hγ f (point ((x / Real.log γ : ℝ) : T))) := by
  exact cyclicPeriodizationValue_hasSum γ hγ f x

/-- Paper: Definition 7.2.1.1, p. 314. Periodization of an exponentially
decaying Schwartz function sums its translates by integer powers of γ.
Deviation: The source is represented by logarithmic profiles and the target
by the elementary Schwartz space on the unit circle. -/
def cyclicPeriodization : E →ₗ[ℂ] S :=
  (cyclicSchwartzPeriodization γ hγ).toLinearMap.comp
    (logExponentialDecayTwist univ ⟨0, mem_univ _⟩)

/-- Paper: (7.2.1.2), p. 314. The periodized value is the sum over the orbit
of any logarithmic lift. The statement records convergence of the series. -/
theorem cyclicPeriodization_hasSum (f : E) (x : ℝ) :
    HasSum (fun k : ℤ ↦ f.val (x + (k : ℝ) * Real.log γ))
      (cyclicPeriodization γ hγ f (point ((x / Real.log γ : ℝ) : T))) := by
  refine (cyclicSchwartzPeriodization_hasSum γ hγ
    (logExponentialDecayTwist univ ⟨0, mem_univ _⟩ f) x).congr_fun fun k ↦ ?_
  simpa only [Subtype.coe_mk, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using
    (logExponentialDecayTwist_apply univ ⟨0, mem_univ _⟩ f
      (x + (k : ℝ) * Real.log γ)).symm

end Periodization

section Fourier

/-- Paper: (7.2.1.3), p. 314. The circle Fourier monomial is smooth and
belongs to the elementary Schwartz space. -/
theorem cyclicExponential_mem (m : ℤ) :
    (fun g : G ↦ fourier m (g.2.1 0)) ∈ elementarySchwartzSubmodule 0 1 0 PUnit.{1} := by
  apply mem_elementarySchwartz_circle_of_contDiff
  have hcoe : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  simp only [fourier_coe_apply]
  fun_prop

/-- Paper: (7.2.1.3), p. 314. The exponential system consists of the usual
Fourier monomials in the normalized circle coordinate. -/
def cyclicExponential (m : ℤ) : S :=
  ⟨fun g ↦ fourier m (g.2.1 0), cyclicExponential_mem m⟩

/-- Paper: (7.2.1.3), p. 314. The monomial pulled back to the positive real
axis at logarithmic coordinate x is exp(2πimx / log γ). -/
theorem cyclicExponential_apply (γ : ℝ) (hγ : 1 < γ) (m : ℤ) (x : ℝ) :
    cyclicExponential m (point ((x / Real.log γ : ℝ) : T)) =
      Complex.exp (phase[γ, m] * (x : ℂ)) := by
  change fourier m ((x / Real.log γ : ℝ) : T) = _
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [ne_of_gt (Real.log_pos hγ)]

/-- Paper: (7.2.1.4), p. 314. The normalized circle Fourier coefficient is
linear and continuous for the smooth topology. -/
theorem cyclicFourierCoeff_spec (m : ℤ) :
    (∀ f g : S, fourierCoeff (fun z : T ↦ (f + g) (point z)) m =
      fourierCoeff (fun z : T ↦ f (point z)) m + fourierCoeff (fun z : T ↦ g (point z)) m) ∧
    (∀ (c : ℂ) (f : S), fourierCoeff (fun z : T ↦ (c • f) (point z)) m =
      c * fourierCoeff (fun z : T ↦ f (point z)) m) ∧
    Continuous (fun f : S ↦ fourierCoeff (fun z : T ↦ f (point z)) m) := by
  let ev (f : S) (z : T) := f (point z)
  have hc (f : S) : Continuous (ev f) := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
    let s (x : ℝ) := ((0, x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))
    have hs : Continuous s := continuous_const.prodMk (continuous_id.smul continuous_const)
    have he (x : ℝ) : elementaryCover (s x) (0 : Fin 0 → ℤ) PUnit.unit = point (x : T) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [elementaryCover, s, PiLp.smul_apply]
    simpa only [Function.comp_def, ev, he] using ((f.property.1 0 PUnit.unit).continuous.comp hs)
  have hInt (f : S) : Integrable (ev f) AddCircle.haarAddCircle :=
    (hc f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hadd (f g : S) : fourierCoeff (ev (f + g)) m = fourierCoeff (ev f) m + fourierCoeff (ev g) m :=
    congrFun (fourierCoeff.add (hInt f) (hInt g)) m
  have hsmul (c : ℂ) (f : S) : fourierCoeff (ev (c • f)) m = c * fourierCoeff (ev f) m :=
    fourierCoeff.const_mul (ev f) c m
  let L : S →ₗ[ℂ] ℂ := { toFun f := fourierCoeff (ev f) m, map_add' := hadd, map_smul' := hsmul }
  let i : ElementarySchwartzIndex 0 1 0 := (0, 0, 0, 0)
  have hp : Continuous (fun f : S ↦ elementarySchwartzSeminorm i f) :=
    (withGeneratingSeminorms_spec _ _).continuous_seminorm i
  refine ⟨hadd, hsmul, (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp L fun _ ↦
    Seminorm.continuous_of_le (q := (elementarySchwartzSeminorm i : Seminorm ℂ S)) hp ?_⟩
  intro f
  have hb (z : T) : ‖ev f z‖ ≤ elementarySchwartzSeminorm i f := by
    change (‖ev f z‖₊ : ENNReal).toReal ≤ (elementarySchwartzBound f.val i).toReal
    apply ENNReal.toReal_mono (f.property.2 i).ne
    rw [show i = (0, 0, 0, 0) from rfl, elementarySchwartzBound_zero]
    exact le_iSup (fun g ↦ (‖f g‖₊ : ENNReal)) (point z)
  have h := norm_integral_le_of_norm_le_const (μ := (AddCircle.haarAddCircle : Measure T))
    (f := fun z : T ↦ fourier (-m) z • ev f z)
    (ae_of_all _ fun z ↦ by simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using hb z)
  change ‖fourierCoeff (ev f) m‖ ≤ elementarySchwartzSeminorm i f
  rw [fourierCoeff]
  simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h

/-- Paper: (7.2.1.4), p. 314. The coefficient uses Mathlib's Fourier integral
with probability Haar measure, which absorbs the factor (1 / log γ). -/
def cyclicFourierCoeff (m : ℤ) : StrongDual ℂ S where
  toFun f := fourierCoeff (fun z : T ↦ f (point z)) m
  map_add' := (cyclicFourierCoeff_spec m).1
  map_smul' := (cyclicFourierCoeff_spec m).2.1
  cont := (cyclicFourierCoeff_spec m).2.2

/-- Paper: Lemma 7.2.1.2, p. 314. A monomial has its own coefficient equal to
one and every other coefficient zero. -/
theorem cyclicFourierCoeff_exponential (m n : ℤ) :
    cyclicFourierCoeff m (cyclicExponential n) = if m = n then 1 else 0 := by
  change fourierCoeff (fourier n : C(T, ℂ)) m = _
  rw [fourierCoeff_fourier]
  by_cases h : m = n <;> simp [h]

local notation "Cover" => EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)

/-- Pull a circle Schwartz function back to its real periodic lift. -/
private def cyclicLift (f : S) (x : ℝ) : ℂ := f (point (x : T))

private theorem cyclicCover_eq_point (xt : Cover) (a : Fin 0 → ℤ) (b : PUnit) :
    elementaryCover xt a b = point ((xt.2 0 : ℝ) : T) := by
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Subsingleton.elim _ _))
  funext j
  have : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

private theorem cyclicLift_contDiff (f : S) : ContDiff ℝ ∞ (cyclicLift f) := by
  let s (x : ℝ) : Cover := (0, x • EuclideanSpace.single 0 1)
  have hs : ContDiff ℝ ∞ s := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have he (x : ℝ) : elementaryCover (s x) 0 PUnit.unit = point (x : T) := by
    rw [cyclicCover_eq_point]
    simp [s, PiLp.smul_apply]
  unfold cyclicLift
  simpa only [Function.comp_def, he] using (f.property.1 0 PUnit.unit).comp hs

private theorem cyclicLift_periodic (f : S) : Periodic (cyclicLift f) 1 := by
  intro x
  simp [cyclicLift]

/-- The mixed partial in the one-circle case is the ordinary iterated derivative. -/
private theorem cyclicPartial_eq (f : S) (i : ElementarySchwartzIndex 0 1 0)
    (xt : Cover) (a : Fin 0 → ℤ) (b : PUnit) :
    elementaryPartial f.val i.2.1 i.2.2.1 xt a b =
      iteratedDeriv (i.2.2.1 0) (cyclicLift f) (xt.2 0) := by
  let L : Cover →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let v : Cover := (0, EuclideanSpace.single 0 1)
  have hL : L v = 1 := by simp [L, v]
  let directions : List Cover := List.replicate (i.2.2.1 0) v
  have hdirs :
      (List.ofFn (fun j : Fin 0 ↦ List.replicate (i.2.1 j)
        ((EuclideanSpace.single j 1, 0) : Cover))).flatten ++
      (List.ofFn (fun j : Fin 1 ↦ List.replicate (i.2.2.1 j)
        ((0, EuclideanSpace.single j 1) : Cover))).flatten = directions := by
    simp [directions, v, List.ofFn_succ]
  dsimp only [elementaryPartial]
  rw [hdirs]
  simp only [cyclicCover_eq_point]
  change iteratedFDeriv ℝ directions.length (cyclicLift f ∘ L) xt directions.get = _
  rw [L.iteratedFDeriv_comp_right (cyclicLift_contDiff f) xt (by simp)]
  have hget : (fun j : Fin directions.length ↦ L (directions.get j)) = fun _ ↦ 1 := by
    funext j
    simp [directions, List.get_eq_getElem, hL]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hget,
    ← iteratedDeriv_eq_iteratedFDeriv, show directions.length = i.2.2.1 0 by simp [directions]]
  rfl

/-- Bounding the derivative on a fundamental interval bounds the Schwartz seminorm. -/
private theorem cyclicSeminorm_le (f : S) (i : ElementarySchwartzIndex 0 1 0)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Ico (0 : ℝ) 1, ‖iteratedDeriv (i.2.2.1 0) (cyclicLift f) x‖ ≤ C) :
    elementarySchwartzSeminorm i f ≤ C := by
  change (elementarySchwartzBound f.val i).toReal ≤ C
  rw [← ENNReal.toReal_ofReal hC]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  refine iSup_le fun xt ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  obtain ⟨x, hx, he⟩ := AddCircle.eq_coe_Ico ((xt.2 0 : ℝ) : T)
  let s : Cover := (0, x • EuclideanSpace.single 0 1)
  have hs : s.2 0 = x := by simp [s, PiLp.smul_apply]
  have hcover : elementaryCover s a b = elementaryCover xt a b := by
    rw [cyclicCover_eq_point, cyclicCover_eq_point, hs, he]
  have hD := elementaryPartial_descends f.val i.2.1 i.2.2.1 a b (f.property.1 a b)
  simp only [Fin.prod_univ_zero, one_mul, ENNReal.coe_nnreal_eq, coe_nnNorm]
  rw [← hD.2 s xt hcover, cyclicPartial_eq, hs]
  exact ENNReal.ofReal_le_ofReal (h x hx)

private theorem cyclicSeminorm_ge (f : S) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (cyclicLift f) x‖ ≤
      elementarySchwartzSeminorm (0, 0, fun _ ↦ k, 0) f := by
  let i : ElementarySchwartzIndex 0 1 0 := (0, 0, fun _ ↦ k, 0)
  let s : Cover := (0, x • EuclideanSpace.single 0 1)
  have hs : s.2 0 = x := by simp [s, PiLp.smul_apply]
  change (‖iteratedDeriv k (cyclicLift f) x‖₊ : ENNReal).toReal ≤
    (elementarySchwartzBound f.val i).toReal
  apply ENNReal.toReal_mono (f.property.2 i).ne
  refine le_iSup_of_le s (le_iSup_of_le 0 (le_iSup_of_le PUnit.unit ?_))
  simp only [Fin.prod_univ_zero, one_mul, cyclicPartial_eq f i s 0 PUnit.unit, hs, i, le_rfl]

private theorem cyclicFourierCoeff_eq_on (f : S) (m : ℤ) :
    cyclicFourierCoeff m f = fourierCoeffOn zero_lt_one (cyclicLift f) m := by
  change fourierCoeff (fun z : T ↦ f (point z)) m = _
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral]
  simp [cyclicLift]

/-- The net of finite Fourier sums converges in the circle Schwartz topology. -/
private theorem cyclicFourier_hasSum (f : S) :
    HasSum (fun m : ℤ ↦ cyclicFourierCoeff m f • cyclicExponential m) f := by
  let P (s : Finset ℤ) : S := ∑ m ∈ s, cyclicFourierCoeff m f • cyclicExponential m
  change Filter.Tendsto P Filter.atTop (𝓝 f)
  rw [elementarySchwartz_withSeminorms.tendsto_nhds]
  intro i ε hε
  have hP (s : Finset ℤ) : cyclicLift (P s) = fun t : ℝ ↦
      ∑ m ∈ s, fourierCoeffOn zero_lt_one (cyclicLift f) m * fourier m (t : T) := by
    funext t
    let ev : S →+ ℂ :=
      (Pi.evalAddMonoidHom (fun _ : G ↦ ℂ) (point (t : T))).comp
        (elementarySchwartzSubmodule 0 1 0 PUnit).subtype.toAddMonoidHom
    change ev (∑ m ∈ s, cyclicFourierCoeff m f • cyclicExponential m) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← cyclicFourierCoeff_eq_on]
    rfl
  have h := smooth_fourier_series (cyclicLift_contDiff f) (cyclicLift_periodic f) (i.2.2.1 0)
  simp only [← hP, Metric.tendstoUniformlyOn_iff, dist_eq_norm] at h
  filter_upwards [h (ε / 2) (by positivity)] with s hs
  refine lt_of_le_of_lt (cyclicSeminorm_le (P s - f) i (C := ε / 2) (by positivity) fun x hx ↦ ?_)
    (by linarith)
  change ‖iteratedDeriv (i.2.2.1 0) (fun x ↦ cyclicLift (P s) x - cyclicLift f x) x‖ ≤ _
  rw [iteratedDeriv_fun_sub ((cyclicLift_contDiff (P s)).of_le (by simp)).contDiffAt
    ((cyclicLift_contDiff f).of_le (by simp)).contDiffAt]
  rw [norm_sub_rev]
  exact (hs x hx).le

private def cyclicFrequency (m : ℤ) : ℂ := 2 * Real.pi * Complex.I * m

private theorem fourierCoeffOn_iteratedDeriv_cyclic (f : S) (m : ℤ) (k : ℕ) :
    fourierCoeffOn zero_lt_one (iteratedDeriv k (cyclicLift f)) m =
      cyclicFrequency m ^ k * cyclicFourierCoeff m f := by
  have hdiff (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j (cyclicLift f)) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using cyclicLift_contDiff f
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  have hper (j : ℕ) : Periodic (iteratedDeriv j (cyclicLift f)) 1 := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using cyclicLift_periodic f
    | succ j ih =>
      rw [iteratedDeriv_succ]
      intro x
      rw [← deriv_comp_add_const, show (fun y ↦ iteratedDeriv j (cyclicLift f) (y + 1)) =
        iteratedDeriv j (cyclicLift f) from funext ih]
  induction k with
  | zero => simp [cyclicFourierCoeff_eq_on]
  | succ k ih =>
    rw [iteratedDeriv_succ, fourierCoeffOn_deriv_one_periodic (hdiff k) (hper k), ih,
      pow_succ', cyclicFrequency]
    ring

private theorem norm_fourierCoeffOn_iteratedDeriv_cyclic (f : S) (m : ℤ) (k : ℕ) :
    ‖fourierCoeffOn zero_lt_one (iteratedDeriv k (cyclicLift f)) m‖ ≤
      elementarySchwartzSeminorm (0, 0, fun _ ↦ k, 0) f := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have h x (_ : x ∈ uIoc (0 : ℝ) 1) :
      ‖fourier (-m) (x : T) • iteratedDeriv k (cyclicLift f) x‖ ≤
        elementarySchwartzSeminorm (0, 0, fun _ ↦ k, 0) f := by
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact cyclicSeminorm_ge f k x
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

private theorem cyclicTerm_deriv (f : S) (m : ℤ) (k : ℕ) :
    iteratedDeriv k (cyclicLift (cyclicFourierCoeff m f • cyclicExponential m)) =
      fun x : ℝ ↦ (cyclicFrequency m ^ k * cyclicFourierCoeff m f) * fourier m (x : T) := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [((hasDerivAt_fourier 1 m x).const_mul
      (cyclicFrequency m ^ k * cyclicFourierCoeff m f)).deriv]
    simp only [Complex.ofReal_one, div_one, pow_succ', cyclicFrequency]
    ring

private def cyclicWeight (m : ℤ) : ℝ :=
  if m = 0 then 1 else ‖cyclicFrequency m‖⁻¹ ^ 2

private theorem cyclicWeight_nonneg (m : ℤ) : 0 ≤ cyclicWeight m := by
  unfold cyclicWeight
  split_ifs <;> positivity

private theorem cyclicWeight_summable : Summable cyclicWeight := by
  let a : ℂ := 2 * Real.pi * Complex.I
  have h := Real.summable_one_div_int_pow.mpr (by decide : 1 < (2 : ℕ))
  refine (h.mul_left (‖a‖⁻¹ ^ 2)).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with m hm
  rw [cyclicWeight, ite_eq_right hm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖a * (m : ℂ)‖⁻¹ ^ 2 ≤ ‖a‖⁻¹ ^ 2 * (1 / (m : ℝ) ^ 2)
  rw [norm_mul, mul_inv, mul_pow, Complex.norm_intCast]
  simp only [inv_pow, sq_abs, one_div, le_rfl]

/-- Two extra derivatives give an inverse-square bound for every nonzero Fourier mode. -/
private theorem cyclicTerm_seminorm_le (f : S) (i : ElementarySchwartzIndex 0 1 0) (m : ℤ) :
    elementarySchwartzSeminorm i (cyclicFourierCoeff m f • cyclicExponential m) ≤
      cyclicWeight m * (elementarySchwartzSeminorm (0, 0, 0, 0) f +
        elementarySchwartzSeminorm (0, 0, fun _ ↦ i.2.2.1 0 + 2, 0) f) := by
  let k := i.2.2.1 0
  have hp₀ : 0 ≤ elementarySchwartzSeminorm (0, 0, 0, 0) f := apply_nonneg _ _
  have hp₂ : 0 ≤ elementarySchwartzSeminorm (0, 0, fun _ ↦ k + 2, 0) f := apply_nonneg _ _
  refine cyclicSeminorm_le _ i (mul_nonneg (cyclicWeight_nonneg m) (add_nonneg hp₀ hp₂))
    fun x _ ↦ ?_
  rw [cyclicTerm_deriv, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  change ‖cyclicFrequency m ^ k * cyclicFourierCoeff m f‖ ≤
    cyclicWeight m * (elementarySchwartzSeminorm (0, 0, 0, 0) f +
      elementarySchwartzSeminorm (0, 0, fun _ ↦ k + 2, 0) f)
  by_cases hm : m = 0
  · subst m
    have h := norm_fourierCoeffOn_iteratedDeriv_cyclic f 0 0
    rw [iteratedDeriv_zero, ← cyclicFourierCoeff_eq_on] at h
    rw [cyclicWeight, ite_eq_left rfl, one_mul]
    by_cases hk : k = 0
    · rw [hk, pow_zero, one_mul]
      exact h.trans (le_add_of_nonneg_right (apply_nonneg _ _))
    · simpa [cyclicFrequency, zero_pow hk] using add_nonneg hp₀ hp₂
  · rw [cyclicWeight, ite_eq_right hm]
    have h := norm_fourierCoeffOn_iteratedDeriv_cyclic f m (k + 2)
    rw [fourierCoeffOn_iteratedDeriv_cyclic, pow_add, mul_right_comm, norm_mul, norm_pow] at h
    have ha : 0 < ‖cyclicFrequency m‖ ^ 2 := by
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have ha' : cyclicFrequency m ≠ 0 := by simp [cyclicFrequency, Real.pi_ne_zero, hmc]
      exact pow_pos (norm_pos_iff.mpr ha') _
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ ha]
    exact h.trans (le_add_of_nonneg_left hp₀)

/-- Dominate any continuous seminorm by finitely many of the defining seminorms. -/
private theorem cyclicFourier_isAbsolute :
    SchauderBasis.IsAbsolute (cyclicExponential ∘ freq) (cyclicFourierCoeff ∘ freq) := by
  classical
  intro q hq
  let p (i : ElementarySchwartzIndex 0 1 0) : Seminorm ℂ S := elementarySchwartzSeminorm i
  have hp : WithSeminorms p := elementarySchwartz_withSeminorms
  obtain ⟨I, C, _, hdom⟩ := Seminorm.bound_sum_of_continuous hp q hq
  let r (i : ElementarySchwartzIndex 0 1 0) : Seminorm ℂ S :=
    p (0, 0, 0, 0) + p (0, 0, fun _ ↦ i.2.2.1 0 + 2, 0)
  let D : NNReal := ⟨∑' m : ℤ, cyclicWeight m, tsum_nonneg cyclicWeight_nonneg⟩
  have hsum (v : S) (g : ElementarySchwartzIndex 0 1 0 → Seminorm ℂ S) :
      (∑ i ∈ I, g i) v = ∑ i ∈ I, g i v := by
    change FunLike.coeAddMonoidHom (Seminorm ℂ S) S ℝ (∑ i ∈ I, g i) v = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hr (i) : Continuous (r i) :=
    (hp.continuous_seminorm _).add (hp.continuous_seminorm _)
  have hr' := Seminorm.continuous_finsetSum (s := I) (fun i _ ↦ hr i)
  refine ⟨(D * C) • ∑ i ∈ I, r i, hr'.const_smul (D * C), fun f ↦ ?_⟩
  let term (m : ℤ) := cyclicFourierCoeff m f • cyclicExponential m
  have hle (m : ℤ) : q (term m) ≤ cyclicWeight m * ((C : ℝ) * ∑ i ∈ I, r i f) := by
    calc
      _ ≤ (C : ℝ) * ∑ i ∈ I, p i (term m) := by
        simpa only [smul_apply, NNReal.smul_def, smul_eq_mul, hsum]
          using hdom (term m)
      _ ≤ (C : ℝ) * ∑ i ∈ I, cyclicWeight m * r i f :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun i _ ↦ cyclicTerm_seminorm_le f i m)) C.coe_nonneg
      _ = _ := by rw [← Finset.mul_sum, mul_left_comm]
  have hmajor := cyclicWeight_summable.mul_right ((C : ℝ) * ∑ i ∈ I, r i f)
  have hqsum := hmajor.of_nonneg_of_le (fun m ↦ apply_nonneg q (term m)) hle
  have hbound := hqsum.tsum_le_tsum hle hmajor
  rw [tsum_mul_right] at hbound
  change Summable ((q ∘ term) ∘ freq) ∧
    (∑' n, (q ∘ term) (freq n)) ≤ ((D * C) • ∑ i ∈ I, r i) f
  refine ⟨(freq).summable_iff.mpr hqsum, ?_⟩
  rw [(freq).tsum_eq (q ∘ term), smul_apply, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_mul, hsum, mul_assoc]
  exact hbound

/-- Paper: Lemma 7.2.1.2(1), p. 314. The circle exponentials form an absolute
Schauder basis with the Fourier coefficient functionals.
Deviation: The Schauder basis predicates of §7.1 use the natural-number
enumeration of the integer frequencies. -/
theorem cyclicExponential_absoluteBasis :
    IsSchauderBasis (cyclicExponential ∘ freq) (cyclicFourierCoeff ∘ freq) ∧
      SchauderBasis.IsAbsolute (cyclicExponential ∘ freq) (cyclicFourierCoeff ∘ freq) := by
  refine ⟨⟨fun m n ↦ ?_, fun f ↦ ?_⟩, cyclicFourier_isAbsolute⟩
  · change cyclicFourierCoeff (freq m) (cyclicExponential (freq n)) = _
    simp [cyclicFourierCoeff_exponential]
  · exact ((freq).hasSum_iff.mpr (cyclicFourier_hasSum f)).mono_left
      (SummationFilter.conditional ℕ).le_atTop

/-- Paper: Lemma 7.2.1.2(2), p. 314. Fourier coefficients are an unconditional
Schauder basis of the strong dual, with coordinates given by evaluation on the monomials.
Deviation: Frequencies are enumerated by the natural numbers. -/
theorem cyclicFourierCoeff_unconditionalBasis :
    let ev := fun n : ℕ ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (cyclicExponential (freq n))
    IsSchauderBasis (cyclicFourierCoeff ∘ freq) ev ∧
      SchauderBasis.IsUnconditional (cyclicFourierCoeff ∘ freq) ev := by
  have hFrechet : IsFrechetTVS S := elementarySchwartz_isFrechet
  let : BarrelledSpace ℂ S := isFrechetTVS_barrelled hFrechet
  let : T2Space S := elementarySchwartz_t2
  obtain ⟨_, _, _, hComplete⟩ := hFrechet
  obtain ⟨e, he⟩ := elementarySchwartz_reflexive (m := 0) (n := 1) (r := 0) (F := PUnit)
  let eval : S →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ S) :=
    ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ)
  have hReflexive : IsHomeomorph eval := by
    have heq : (eval : S → StrongDual ℂ (StrongDual ℂ S)) = e := by
      funext f
      exact DFunLike.ext _ _ fun L ↦ (he f L).symm
    rw [heq]
    exact e.isHomeomorph
  obtain ⟨hb, ha⟩ := cyclicExponential_absoluteBasis
  exact ⟨SchauderBasis.isShrinking_of_isAbsolute hComplete hReflexive hb ha,
    SchauderBasis.strongDual_isUnconditional_of_isAbsolute hComplete hReflexive hb ha⟩

/-- Paper: Lemma 7.2.1.2(3), p. 314. The quotient Fourier coefficient is the
normalized integral of the lift over the multiplicative fundamental interval. -/
theorem cyclicFourierCoeff_interval (γ : ℝ) (hγ : 1 < γ) (f : S) (m : ℤ) :
    cyclicFourierCoeff m f =
      (Real.log γ : ℂ)⁻¹ * ∫ t in (1 : ℝ)..γ,
        f (point ((Real.log t / Real.log γ : ℝ) : T)) *
          Complex.exp (-phase[γ, m] * (Real.log t : ℂ)) / (t : ℂ) := by
  let F (x : ℝ) : ℂ := fourier (-m) (x : T) * cyclicLift f x
  have hF : Continuous F :=
    ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (cyclicLift_contDiff f).continuous
  have hlog : Real.log γ ≠ 0 := (Real.log_pos hγ).ne'
  have ht : ∀ t ∈ uIcc (1 : ℝ) γ, t ≠ 0 := by
    rw [uIcc_of_le hγ.le]
    exact fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) γ,
      HasDerivAt (fun x ↦ Real.log x / Real.log γ) (t⁻¹ / Real.log γ) t :=
    fun t h ↦ (Real.hasDerivAt_log (ht t h)).div_const _
  have hsub : (∫ t in (1 : ℝ)..γ, (t⁻¹ / Real.log γ) • F (Real.log t / Real.log γ)) =
      ∫ x in (0 : ℝ)..1, F x := by
    simpa only [Function.comp_apply, Real.log_one, zero_div, div_self hlog] using
      intervalIntegral.integral_deriv_smul_comp hderiv
        ((continuousOn_id.inv₀ ht).div_const (Real.log γ)) hF
  have hphase (t : ℝ) :
      fourier (-m) ((Real.log t / Real.log γ : ℝ) : T) =
        Complex.exp (-phase[γ, m] * (Real.log t : ℂ)) := by
    change cyclicExponential (-m) (point ((Real.log t / Real.log γ : ℝ) : T)) = _
    rw [cyclicExponential_apply γ hγ]
    simp only [Int.cast_neg, mul_neg, neg_div]
  change fourierCoeff (fun z : T ↦ f (point z)) m = _
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [div_one, one_smul, zero_add, smul_eq_mul]
  change (∫ x in (0 : ℝ)..1, F x) = _
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [F, cyclicLift, hphase, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv]
  ring

end Fourier

section ValdiviaClassification

private theorem withSeminorms_of_isInducing_seminorm {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    (f : A →ₗ[ℂ] B) (hf : IsInducing f) (p : Seminorm ℂ B)
    (hp : WithSeminorms (fun _ : Unit ↦ p)) :
    WithSeminorms (fun _ : Unit ↦ p.comp f) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  have hB := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf (fun _ : Unit ↦ p)).mp hp
  rw [hf.nhds_eq_comap, map_zero, hB, iInf_unique, iInf_unique, Filter.comap_comap]
  rfl

section Helpers

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] [PolynormableSpace ℂ X]

private theorem frechet_exists_monotone_withSeminorms (hF : IsFrechetTVS X) :
    ∃ p : ℕ → Seminorm ℂ X, Monotone p ∧ WithSeminorms p := by
  obtain ⟨_, _, hM, _⟩ := hF
  let : MetrizableSpace X := hM
  obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 (0 : X))
  have hstep (n : ℕ) : ∃ q : Seminorm ℂ X, Continuous q ∧ (q.ball 0 1 : Set X) ⊆ W n := by
    obtain ⟨q, hq_cont, hq_sub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ X).mem_iff.mp (hW.mem n)
    exact ⟨q, hq_cont, hq_sub⟩
  choose q hq_cont hq_sub using hstep
  let p : ℕ → Seminorm ℂ X := Nat.rec (q 0) (fun n pn ↦ pn ⊔ q (n + 1))
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun n ↦ le_sup_left
  have hp_ge (n : ℕ) : q n ≤ p n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_sup_right
  have hp_cont (n : ℕ) : Continuous (p n) := by
    induction n with
    | zero => exact hq_cont 0
    | succ n ih => exact ih.max (hq_cont (n + 1))
  refine ⟨p, hp_mono, ?_⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  apply le_antisymm
  · rw [le_iInf_iff]
    intro n U hU
    obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hopen : IsOpen {x : X | p n x < r} := isOpen_lt (hp_cont n) continuous_const
    have hmem : {x : X | p n x < r} ∈ 𝓝 (0 : X) :=
      hopen.mem_nhds (by simpa [map_zero] using hr)
    refine Filter.mem_of_superset hmem fun x hx ↦ hVU (hball ?_)
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg (p n) x)] using hx
  · intro U hU
    obtain ⟨n, hn⟩ := hW.mem_iff.mp hU
    refine Filter.mem_iInf_of_mem n ?_
    refine Filter.mem_comap.mpr ⟨Metric.ball (0 : ℝ) 1, Metric.ball_mem_nhds 0 one_pos, ?_⟩
    intro x hx
    apply hn (hq_sub n _)
    rw [Seminorm.mem_ball_zero]
    have hx' : p n x < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg (p n) x)] using hx
    exact (hp_ge n x).trans_lt hx'

/-- Continuous linear map into the local Banach space of a continuous seminorm. -/
private def toLocalBanachCLM (p₀ : Seminorm ℂ X) (hp₀ : Continuous p₀) :
    X →L[ℂ] LocalBanach p₀ :=
  ⟨UniformSpace.Completion.toComplL.toLinearMap.comp LinearMap.id,
    (norm_withSeminorms ℂ (LocalBanach p₀)).continuous_of_continuous_comp _ fun _ ↦
      Seminorm.continuous_of_le (q := p₀) hp₀ fun x ↦ (localBanach_norm_coe p₀ x).le⟩

private theorem norm_toLocalBanachCLM (p₀ : Seminorm ℂ X) (hp₀ : Continuous p₀) (x : X) :
    ‖toLocalBanachCLM p₀ hp₀ x‖ = p₀ x :=
  localBanach_norm_coe p₀ x

private theorem denseRange_toLocalBanachCLM (p₀ : Seminorm ℂ X) (hp₀ : Continuous p₀) :
    DenseRange (toLocalBanachCLM p₀ hp₀) :=
  UniformSpace.Completion.denseRange_coe (α := WithLocalSeminorm p₀)

/-- Finite norming family on a finite-dimensional subspace for a continuous seminorm. -/
private theorem exists_norming_finset_on_finiteDimensional
    (p₀ : Seminorm ℂ X) (hp₀ : Continuous p₀)
    (W : Submodule ℂ X) [FiniteDimensional ℂ W] :
    ∃ H : Finset (StrongDual ℂ X),
      (∀ h ∈ H, ∀ x : X, ‖h x‖ ≤ p₀ x) ∧
      ∀ w ∈ W, ∀ u : X, (∀ h ∈ H, h u = 0) → (3 / 4 : ℝ) * p₀ w ≤ p₀ (u - w) := by
  classical
  let j₀ := toLocalBanachCLM p₀ hp₀
  have hj₀ (x : X) : ‖j₀ x‖ = p₀ x := norm_toLocalBanachCLM p₀ hp₀ x
  let W₀ : Submodule ℂ (LocalBanach p₀) := LinearMap.range (j₀.toLinearMap.domRestrict W)
  have : FiniteDimensional ℂ W₀ := inferInstance
  have : ProperSpace W₀ := FiniteDimensional.proper ℂ W₀
  let Sph : Set W₀ := Metric.sphere 0 1
  have hSph : IsCompact Sph := isCompact_sphere 0 1
  obtain ⟨A, hA_sub, hA_cov⟩ := hSph.elim_nhds_subcover (fun v : W₀ ↦ Metric.ball v (1 / 4))
    (fun v _ ↦ Metric.ball_mem_nhds v (by norm_num))
  choose L hL_norm hL_eq using fun a : W₀ ↦ exists_dual_vector'' ℂ (a.val : LocalBanach p₀)
  let H : Finset (StrongDual ℂ X) := A.image (fun a ↦ (L a).comp j₀)
  refine ⟨H, ?_, ?_⟩
  · intro h hh x
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hh
    change ‖L a (j₀ x)‖ ≤ p₀ x
    calc
      ‖L a (j₀ x)‖ ≤ ‖L a‖ * ‖j₀ x‖ := (L a).le_opNorm _
      _ ≤ 1 * p₀ x := by rw [hj₀]; exact mul_le_mul_of_nonneg_right (hL_norm a) (apply_nonneg p₀ x)
      _ = p₀ x := one_mul _
  · intro w hw u hu
    by_cases hpw : p₀ w = 0
    · rw [hpw, mul_zero]
      exact apply_nonneg p₀ _
    · have hpw_pos : 0 < p₀ w := lt_of_le_of_ne (apply_nonneg p₀ w) (Ne.symm hpw)
      let v : W₀ := ⟨((p₀ w : ℂ)⁻¹) • j₀ w,
        Submodule.smul_mem W₀ _ ⟨⟨w, hw⟩, rfl⟩⟩
      have hv_norm : ‖v‖ = 1 := by
        change ‖((p₀ w : ℂ)⁻¹) • j₀ w‖ = 1
        rw [norm_smul, norm_inv, Complex.norm_of_nonneg hpw_pos.le, hj₀, inv_mul_cancel₀ hpw]
      have hv_mem : v ∈ Sph := by simpa [Sph, Metric.mem_sphere] using hv_norm
      obtain ⟨a, haA, hva⟩ := mem_iUnion₂.mp (hA_cov hv_mem)
      have ha_norm : ‖a.val‖ = 1 := by
        have := hA_sub a haA
        simpa [Sph, Metric.mem_sphere] using this
      have hdist : ‖v.val - a.val‖ < 1 / 4 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hva
      have hLv : (3 / 4 : ℝ) ≤ ‖L a v.val‖ := by
        have h1 : ‖L a a.val‖ = 1 := by rw [hL_eq a, ha_norm]; simp
        have h2 : ‖L a (v.val - a.val)‖ ≤ 1 / 4 := by
          calc
            ‖L a (v.val - a.val)‖ ≤ ‖L a‖ * ‖v.val - a.val‖ := (L a).le_opNorm _
            _ ≤ 1 * (1 / 4) := mul_le_mul (hL_norm a) hdist.le (norm_nonneg _) zero_le_one
            _ = 1 / 4 := one_mul _
        have htri : ‖L a a.val‖ ≤ ‖L a v.val‖ + ‖L a (v.val - a.val)‖ := by
          calc
            ‖L a a.val‖ = ‖L a v.val - L a (v.val - a.val)‖ := by rw [← map_sub, sub_sub_cancel]
            _ ≤ ‖L a v.val‖ + ‖L a (v.val - a.val)‖ := norm_sub_le _ _
        linarith
      have hLw : (3 / 4 : ℝ) * p₀ w ≤ ‖L a (j₀ w)‖ := by
        have heq : ‖L a v.val‖ = (p₀ w)⁻¹ * ‖L a (j₀ w)‖ := by
          change ‖L a (((p₀ w : ℂ)⁻¹) • j₀ w)‖ = _
          rw [map_smul, norm_smul, norm_inv, Complex.norm_of_nonneg hpw_pos.le]
        rw [heq, ← div_eq_inv_mul, le_div_iff₀ hpw_pos] at hLv
        exact hLv
      have hLu : L a (j₀ u) = 0 := hu ((L a).comp j₀) (Finset.mem_image_of_mem _ haA)
      calc
        (3 / 4 : ℝ) * p₀ w ≤ ‖L a (j₀ w)‖ := hLw
        _ = ‖L a (j₀ (u - w))‖ := by rw [map_sub, map_sub, hLu, zero_sub, norm_neg]
        _ ≤ ‖L a‖ * ‖j₀ (u - w)‖ := (L a).le_opNorm _
        _ ≤ 1 * p₀ (u - w) := by rw [hj₀]; exact mul_le_mul_of_nonneg_right (hL_norm a) (apply_nonneg _ _)
        _ = p₀ (u - w) := one_mul _

end Helpers

section BranchA

/-- Every closed subspace of `ℕ → ℂ` admits a continuous linear projection onto it
and is either finite-dimensional or topologically isomorphic to `ℕ → ℂ`. -/
private theorem closedSubmodule_omega_split (W : Submodule ℂ (ℕ → ℂ))
    (hW : IsClosed (W : Set (ℕ → ℂ))) :
    ∃ Q : (ℕ → ℂ) →L[ℂ] W, (∀ w : W, Q w.val = w) ∧
      (FiniteDimensional ℂ W ∨ Nonempty (W ≃L[ℂ] (ℕ → ℂ))) := by
  classical
  let I : Set ℕ := {n : ℕ | ∃ w ∈ W, (∀ k < n, w k = 0) ∧ w n ≠ 0}
  have hw_ex (n : ℕ) : ∃ v : ℕ → ℂ, v ∈ W ∧ (∀ k < n, v k = 0) ∧ (n ∈ I → v n = 1) := by
    by_cases hn : n ∈ I
    · obtain ⟨v, hvW, hv0, hvn⟩ := hn
      refine ⟨(v n)⁻¹ • v, W.smul_mem _ hvW, fun k hk ↦ ?_, fun _ ↦ ?_⟩
      · simp [hv0 k hk]
      · simp [inv_mul_cancel₀ hvn]
    · exact ⟨0, W.zero_mem, fun _ _ ↦ rfl, fun h ↦ absurd h hn⟩
  choose w hwW hw0 hw1 using hw_ex
  let step (n : ℕ) (prev : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ)) : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ) :=
    if n ∈ I then
      prev + ((ContinuousLinearMap.proj n - (ContinuousLinearMap.proj n).comp prev).smulRight (w n))
    else prev
  let approx : ℕ → ((ℕ → ℂ) →L[ℂ] (ℕ → ℂ)) := Nat.rec 0 step
  have happrox_succ (n : ℕ) : approx (n + 1) = step n (approx n) := rfl
  have happrox_mem (N : ℕ) (y : ℕ → ℂ) : approx N y ∈ W := by
    induction N with
    | zero => exact W.zero_mem
    | succ n ih =>
      rw [happrox_succ]
      dsimp only [step]
      split_ifs
      · exact W.add_mem ih (W.smul_mem _ (hwW n))
      · exact ih
  have happrox_lt (N : ℕ) (y : ℕ → ℂ) {k : ℕ} (hk : k < N) :
      approx (N + 1) y k = approx N y k := by
    rw [happrox_succ]
    dsimp only [step]
    split_ifs
    · simp [hw0 N k hk]
    · rfl
  have happrox_stab (k : ℕ) (y : ℕ → ℂ) : ∀ M, k + 1 ≤ M → approx M y k = approx (k + 1) y k :=
    fun M hM ↦ Nat.le_induction rfl (fun m hle ih ↦ (happrox_lt m y (by omega)).trans ih) M hM
  have happrox_pivot {n : ℕ} (hn : n ∈ I) (y : ℕ → ℂ) : approx (n + 1) y n = y n := by
    rw [happrox_succ]
    dsimp only [step]
    rw [ite_eq_left hn]
    simp [hw1 n hn]
  let Q₀ : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ) :=
    ContinuousLinearMap.pi fun k ↦ (ContinuousLinearMap.proj k).comp (approx (k + 1))
  have hQ₀_mem (y : ℕ → ℂ) : Q₀ y ∈ W := by
    have htend : Filter.Tendsto (fun N ↦ approx N y) Filter.atTop (𝓝 (Q₀ y)) := by
      rw [tendsto_pi_nhds]
      intro k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with M hM
      exact (happrox_stab k y M hM).symm
    exact hW.mem_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ happrox_mem N y)
  have hQ₀_pivot {n : ℕ} (hn : n ∈ I) (y : ℕ → ℂ) : Q₀ y n = y n :=
    happrox_pivot hn y
  have hvanish_on_I {z : ℕ → ℂ} (hzW : z ∈ W) (hzI : ∀ n ∈ I, z n = 0) : z = 0 := by
    by_contra hne
    have hex : ∃ k : ℕ, z k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let k₀ := Nat.find hex
    have hk₀_ne : z k₀ ≠ 0 := Nat.find_spec hex
    have hk₀_lt : ∀ k < k₀, z k = 0 := fun k hk ↦ by
      by_contra h
      exact Nat.find_min hex hk h
    have hk₀_mem : k₀ ∈ I := ⟨z, hzW, hk₀_lt, hk₀_ne⟩
    exact hk₀_ne (hzI k₀ hk₀_mem)
  have hQ₀_idem (z : ℕ → ℂ) (hzW : z ∈ W) : Q₀ z = z := by
    apply sub_eq_zero.mp
    apply hvanish_on_I (W.sub_mem (hQ₀_mem z) hzW)
    intro n hn
    change Q₀ z n - z n = 0
    rw [hQ₀_pivot hn, sub_self]
  let Q : (ℕ → ℂ) →L[ℂ] W := Q₀.codRestrict W hQ₀_mem
  have hQ_idem (z : W) : Q z.val = z := Subtype.ext (hQ₀_idem z.val z.property)
  let toI : W →L[ℂ] (I → ℂ) :=
    ContinuousLinearMap.pi fun i : I ↦ (ContinuousLinearMap.proj i.val).comp W.subtypeL
  let ext₀ : (I → ℂ) →L[ℂ] (ℕ → ℂ) :=
    ContinuousLinearMap.pi fun k : ℕ ↦
      if hk : k ∈ I then ContinuousLinearMap.proj ⟨k, hk⟩ else 0
  have hext₀_mem (a : I → ℂ) {k : ℕ} (hk : k ∈ I) : ext₀ a k = a ⟨k, hk⟩ := by
    simp [ext₀, dite_eq_left hk]
  let fromI : (I → ℂ) →L[ℂ] W := Q.comp ext₀
  have hto_from (a : I → ℂ) : toI (fromI a) = a := by
    funext ⟨k, hk⟩
    change Q₀ (ext₀ a) k = a ⟨k, hk⟩
    rw [hQ₀_pivot hk, hext₀_mem a hk]
  have hfrom_to (z : W) : fromI (toI z) = z := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hvanish_on_I (W.sub_mem (fromI (toI z)).property z.property)
    intro n hn
    change Q₀ (ext₀ (toI z)) n - z.val n = 0
    rw [hQ₀_pivot hn, hext₀_mem (toI z) hn]
    exact sub_self _
  let eWI : W ≃L[ℂ] (I → ℂ) :=
    ContinuousLinearEquiv.equivOfInverse toI fromI hfrom_to hto_from
  refine ⟨Q, hQ_idem, ?_⟩
  by_cases hIfin : I.Finite
  · left
    have : Finite I := hIfin.to_subtype
    exact Module.Finite.equiv eWI.toLinearEquiv.symm
  · right
    have hIinf : I.Infinite := hIfin
    have hI0 : ∃ m, m ∈ I := hIinf.nonempty
    have hnext (n : ℕ) : ∃ m, m ∈ I ∧ n < m := hIinf.exists_gt n
    let nextStep (prev : ℕ) : ℕ := Nat.find (hnext prev)
    have hnextStep (prev : ℕ) : nextStep prev ∈ I ∧ prev < nextStep prev :=
      Nat.find_spec (hnext prev)
    have hnextStep_min (prev m : ℕ) (hm : m ∈ I ∧ prev < m) : nextStep prev ≤ m :=
      Nat.find_min' (hnext prev) hm
    let enum : ℕ → ℕ := Nat.rec (Nat.find hI0) (fun _ prev ↦ nextStep prev)
    have henum_zero : enum 0 = Nat.find hI0 := rfl
    have henum_succ (n : ℕ) : enum (n + 1) = nextStep (enum n) := rfl
    have henum_mem (n : ℕ) : enum n ∈ I := by
      cases n with
      | zero => rw [henum_zero]; exact Nat.find_spec hI0
      | succ n => rw [henum_succ]; exact (hnextStep (enum n)).1
    have henum_strict : StrictMono enum :=
      strictMono_nat_of_lt_succ fun n ↦ by rw [henum_succ]; exact (hnextStep (enum n)).2
    have henum_surj (m : ℕ) (hm : m ∈ I) : ∃ n : ℕ, enum n = m := by
      have hex : ∃ k : ℕ, m ≤ enum k := ⟨m, henum_strict.id_le m⟩
      let k := @Nat.find (fun n ↦ m ≤ enum n) (fun n ↦ Nat.decLe m (enum n)) hex
      have hk_ge : m ≤ enum k := @Nat.find_spec (fun n ↦ m ≤ enum n) (fun n ↦ Nat.decLe m (enum n)) hex
      have hk_min : ∀ r < k, ¬ (m ≤ enum r) := fun r hr ↦
        @Nat.find_min (fun n ↦ m ≤ enum n) (fun n ↦ Nat.decLe m (enum n)) hex r hr
      refine ⟨k, le_antisymm ?_ hk_ge⟩
      cases hk : k with
      | zero => rw [henum_zero]; exact Nat.find_min' hI0 hm
      | succ r =>
        have hr_lt : enum r < m := lt_of_not_ge (hk_min r (by omega))
        rw [henum_succ]
        exact hnextStep_min (enum r) m ⟨hm, hr_lt⟩
    let eNat : ℕ ≃ I := Equiv.ofBijective
      (fun n : ℕ ↦ (⟨enum n, henum_mem n⟩ : I))
      ⟨fun a b hab ↦ henum_strict.injective (congrArg Subtype.val hab),
       fun ⟨m, hm⟩ ↦ let ⟨n, hn⟩ := henum_surj m hm; ⟨n, Subtype.ext hn⟩⟩
    let ePi : (I → ℂ) ≃L[ℂ] (ℕ → ℂ) :=
      { toFun a n := a (eNat n)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        invFun b i := b (eNat.symm i)
        left_inv a := funext fun i ↦ by simp
        right_inv b := funext fun n ↦ by simp
        continuous_toFun := continuous_pi fun n ↦ continuous_apply (eNat n)
        continuous_invFun := continuous_pi fun i ↦ continuous_apply (eNat.symm i) }
    exact ⟨eWI.trans ePi⟩

/-- A continuous linear functional on `ℕ → ℂ` depends on only finitely many coordinates. -/
private theorem strongDual_omega_eq_finsupp (L : StrongDual ℂ (ℕ → ℂ)) :
    ∃ c : ℕ →₀ ℂ, ∀ z : ℕ → ℂ, L z = Finsupp.linearCombination ℂ z c := by
  classical
  have hmem : L ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℕ → ℂ) :=
    L.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using Metric.ball_mem_nhds (0 : ℂ) one_pos)
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨F, hF_fin, t, ht_nhds, hsub⟩ := hmem
  let s : Finset ℕ := hF_fin.toFinset
  have hzero (z : ℕ → ℂ) (hz : ∀ k ∈ s, z k = 0) : L z = 0 := by
    by_contra hne
    have hpos : 0 < ‖L z‖ := norm_pos_iff.mpr hne
    let a : ℂ := ((‖L z‖⁻¹ : ℝ) : ℂ)
    have hmem_pi : a • z ∈ F.pi t := by
      intro k hk
      have hks : k ∈ s := hF_fin.mem_toFinset.mpr hk
      change a * z k ∈ t k
      rw [hz k hks, mul_zero]
      exact mem_of_mem_nhds (ht_nhds k)
    have hlt : ‖L (a • z)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hmem_pi
    rw [map_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne'] at hlt
    exact lt_irrefl 1 hlt
  let c : ℕ →₀ ℂ := ∑ k ∈ s, Finsupp.single k (L (Pi.single k 1))
  refine ⟨c, fun z ↦ ?_⟩
  let z₀ : ℕ → ℂ := ∑ k ∈ s, z k • Pi.single k (1 : ℂ)
  have hdiff : ∀ k ∈ s, (z - z₀) k = 0 := fun k hk ↦ by
    change z k - (∑ j ∈ s, z j • Pi.single j (1 : ℂ)) k = 0
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hnot; exact absurd hk hnot
  have hLz : L z = L z₀ := sub_eq_zero.mp ((map_sub L z z₀).symm.trans (hzero (z - z₀) hdiff))
  rw [hLz, map_sum]
  have hlin : Finsupp.linearCombination ℂ z c = ∑ k ∈ s, z k * L (Pi.single k 1) := by
    dsimp only [c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.linearCombination_single, smul_eq_mul, mul_comm]
  rw [hlin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- A closed subspace of `H × (ℕ → ℂ)` (with `H` normed) meeting `{0} × (ℕ → ℂ)` trivially
is normable. -/
private theorem isNormableSpace_closedSubmodule_banach_prod_omega
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : Submodule ℂ (H × (ℕ → ℂ))) (hB : IsClosed (B : Set (H × (ℕ → ℂ))))
    (hinter : ∀ y : ℕ → ℂ, ((0 : H), y) ∈ B → y = 0) :
    IsNormableSpace ℂ B := by
  classical
  let SubF : Submodule ℂ (ℕ →₀ ℂ) :=
    { carrier := {c | ∃ f : StrongDual ℂ H, ∀ b : B, f b.val.1 = Finsupp.linearCombination ℂ b.val.2 c}
      zero_mem' := ⟨0, fun _ ↦ by simp⟩
      add_mem' := by
        rintro c₁ c₂ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
        exact ⟨f₁ + f₂, fun b ↦ by simp [map_add, hf₁ b, hf₂ b]⟩
      smul_mem' := by
        rintro a c ⟨f, hf⟩
        exact ⟨a • f, fun b ↦ by simp [map_smul, hf b]⟩ }
  have hSubF : SubF = ⊤ := by
    by_contra hne
    obtain ⟨ComplT, hST⟩ := Submodule.exists_isCompl SubF
    have hTne : ComplT ≠ ⊥ := by
      intro hT
      have hsup : SubF ⊔ ComplT = ⊤ := hST.sup_eq_top
      rw [hT, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨t₀, ht₀T, ht₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hTne
    let eSpan := LinearEquiv.toSpanNonzeroSingleton ℂ ComplT ⟨t₀, ht₀T⟩ (by simpa [Subtype.ext_iff])
    obtain ⟨ψT, hψT⟩ := eSpan.symm.toLinearMap.exists_extend
    let projT : (ℕ →₀ ℂ) →ₗ[ℂ] ComplT := Submodule.projectionOnto ComplT SubF hST.symm
    let φ : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ := ψT.comp projT
    have hφS (c : ℕ →₀ ℂ) (hc : c ∈ SubF) : φ c = 0 := by
      change ψT (Submodule.projectionOnto ComplT SubF hST.symm c) = 0
      rw [Submodule.projectionOnto_apply_right hST.symm ⟨c, hc⟩, map_zero]
    have hφ_ne : φ t₀ ≠ 0 := by
      change ψT (Submodule.projectionOnto ComplT SubF hST.symm t₀) ≠ 0
      rw [show t₀ = ((⟨t₀, ht₀T⟩ : ComplT) : ℕ →₀ ℂ) from rfl,
        Submodule.projectionOnto_apply_left hST.symm ⟨t₀, ht₀T⟩]
      have h1 : (⟨t₀, ht₀T⟩ : ComplT) = (eSpan 1).val := by simp [eSpan]
      rw [h1]
      have := LinearMap.congr_fun hψT (eSpan 1)
      change ψT (eSpan 1).val = eSpan.symm (eSpan 1) at this
      rw [this, eSpan.symm_apply_apply]
      exact one_ne_zero
    let y : ℕ → ℂ := fun k ↦ φ (Finsupp.single k 1)
    have hlin_y (c : ℕ →₀ ℂ) : Finsupp.linearCombination ℂ y c = φ c := by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single k a =>
        rw [Finsupp.linearCombination_single, smul_eq_mul, ← smul_eq_mul, ← map_smul]
        simp [Finsupp.smul_single]
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hφ_ne
      rw [← hlin_y t₀, hy0]
      simp
    have hy_mem : ((0 : H), y) ∈ B := by
      by_contra hnot
      have : LocallyConvexSpace ℝ (H × (ℕ → ℂ)) := inferInstance
      obtain ⟨L, r, hLB, hr⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
        (B.restrictScalars ℝ).convex hB hnot
      have hLne : L ((0 : H), y) ≠ 0 := by
        intro h0
        simpa [h0] using (hLB 0 B.zero_mem).trans hr
      have hLzero (b : H × (ℕ → ℂ)) (hb : b ∈ B) : L b = 0 := by
        by_contra h
        have hlt' := (hLB _ (B.smul_mem (L ((0 : H), y) / L b) hb)).trans hr
        simp [map_smul, smul_eq_mul, h] at hlt'
      let L₁ : StrongDual ℂ H := L.comp (ContinuousLinearMap.inl ℂ H (ℕ → ℂ))
      let L₂ : StrongDual ℂ (ℕ → ℂ) := L.comp (ContinuousLinearMap.inr ℂ H (ℕ → ℂ))
      obtain ⟨c, hc⟩ := strongDual_omega_eq_finsupp L₂
      have hcS : c ∈ SubF := by
        refine ⟨-L₁, fun b ↦ ?_⟩
        have hb0 : L b.val = 0 := hLzero b.val b.property
        have hsplit : L b.val = L₁ b.val.1 + L₂ b.val.2 := by
          change L (b.val.1, b.val.2) = L (b.val.1, 0) + L (0, b.val.2)
          rw [← map_add]
          simp
        rw [hsplit, hc] at hb0
        change -L₁ b.val.1 = Finsupp.linearCombination ℂ b.val.2 c
        exact eq_of_sub_eq_zero (by linear_combination -hb0)
      have hLy0 : L ((0 : H), y) = 0 := by
        change L₂ y = 0
        rw [hc, hlin_y, hφS c hcS]
      exact hLne hLy0
    exact hy_ne (hinter y hy_mem)
  choose f hf using fun k : ℕ ↦ (show Finsupp.single k (1 : ℂ) ∈ SubF by rw [hSubF]; trivial)
  have hf_eq (k : ℕ) (b : B) : f k b.val.1 = b.val.2 k := by
    simpa [Finsupp.linearCombination_single] using hf k b
  let π : B →L[ℂ] H := (ContinuousLinearMap.fst ℂ H (ℕ → ℂ)).comp B.subtypeL
  let lift : H →L[ℂ] (H × (ℕ → ℂ)) :=
    (ContinuousLinearMap.id ℂ H).prod (ContinuousLinearMap.pi f)
  have hcomp : lift ∘ π = Subtype.val := by
    funext b
    exact Prod.ext rfl (funext fun k ↦ hf_eq k b)
  have hind : IsInducing π :=
    Topology.IsInducing.of_comp π.continuous lift.continuous (hcomp ▸ IsInducing.subtypeVal)
  exact ⟨⟨(normSeminorm ℂ H).comp π.toLinearMap,
    withSeminorms_of_isInducing_seminorm π.toLinearMap hind (normSeminorm ℂ H) (norm_withSeminorms ℂ H)⟩⟩

/-- Closed subspaces of `H × (ℕ → ℂ)` (for normed `H`) are either normable or split
as `B × (ℕ → ℂ)` for a closed normable subspace `B`. -/
private theorem closedSubmodule_banach_prod_omega_classification
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : Submodule ℂ (H × (ℕ → ℂ))) (hR : IsClosed (R : Set (H × (ℕ → ℂ)))) :
    IsNormableSpace ℂ R ∨
      ∃ B : Submodule ℂ R, IsClosed (B : Set R) ∧ IsNormableSpace ℂ B ∧
        Nonempty (R ≃L[ℂ] (B × (ℕ → ℂ))) := by
  let W : Submodule ℂ (ℕ → ℂ) :=
    { carrier := {y | ((0 : H), y) ∈ R}
      zero_mem' := R.zero_mem
      add_mem' := fun {y₁ y₂} h₁ h₂ ↦ by simpa using R.add_mem h₁ h₂
      smul_mem' := fun a {y} hy ↦ by simpa using R.smul_mem a hy }
  have hW : IsClosed (W : Set (ℕ → ℂ)) :=
    hR.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨Q, hQ_idem, hW_cases⟩ := closedSubmodule_omega_split W hW
  let projW : R →L[ℂ] W := Q.comp ((ContinuousLinearMap.snd ℂ H (ℕ → ℂ)).comp R.subtypeL)
  let B : Submodule ℂ R := LinearMap.ker projW.toLinearMap
  have hB_closed : IsClosed (B : Set R) := projW.isClosed_ker
  let B_amb : Submodule ℂ (H × (ℕ → ℂ)) :=
    { carrier := {p | p ∈ R ∧ Q p.2 = 0}
      zero_mem' := ⟨R.zero_mem, map_zero Q⟩
      add_mem' := fun {p₁ p₂} h₁ h₂ ↦ ⟨R.add_mem h₁.1 h₂.1, by simp [map_add, h₁.2, h₂.2]⟩
      smul_mem' := fun a {p} hp ↦ ⟨R.smul_mem a hp.1, by simp [map_smul, hp.2]⟩ }
  have hB_amb_closed : IsClosed (B_amb : Set (H × (ℕ → ℂ))) :=
    hR.inter (isClosed_eq (Q.continuous.comp continuous_snd) continuous_const)
  have hB_amb_inter (y : ℕ → ℂ) (hy : ((0 : H), y) ∈ B_amb) : y = 0 := by
    have hyW : y ∈ W := hy.1
    have hQy : Q y = 0 := hy.2
    have := (hQ_idem ⟨y, hyW⟩).symm.trans hQy
    exact congrArg Subtype.val this
  have hB_amb_norm : IsNormableSpace ℂ B_amb :=
    isNormableSpace_closedSubmodule_banach_prod_omega B_amb hB_amb_closed hB_amb_inter
  let eB : B ≃L[ℂ] B_amb :=
    { toFun b := ⟨b.val.val, b.val.property, b.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun b := ⟨⟨b.val, b.property.1⟩, b.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hB_norm : IsNormableSpace ℂ B := by
    obtain ⟨p₀, hp₀⟩ := hB_amb_norm.withSeminorms'
    exact ⟨⟨p₀.comp eB.toLinearMap,
      withSeminorms_of_isInducing_seminorm eB.toLinearMap eB.toHomeomorph.isInducing p₀ hp₀⟩⟩
  let toB : R →L[ℂ] B :=
    { toFun r := ⟨⟨r.val - (0, (projW r).val), R.sub_mem r.property (projW r).property⟩, by
        change Q (r.val.2 - (projW r).val) = 0
        rw [map_sub, hQ_idem]
        exact sub_self (projW r)⟩
      map_add' r₁ r₂ := by ext <;> simp [map_add, sub_add_sub_comm]
      map_smul' a r := by ext <;> simp [map_smul, smul_sub]
      cont := continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_subtype_val.sub
        (continuous_const.prodMk (continuous_subtype_val.comp projW.continuous)))) }
  let toBW : R →L[ℂ] (B × W) := toB.prod projW
  let fromBW : (B × W) →L[ℂ] R :=
    { toFun p := ⟨p.1.val.val + (0, p.2.val), R.add_mem p.1.val.property p.2.property⟩
      map_add' p₁ p₂ := by ext <;> simp [add_add_add_comm]
      map_smul' a p := by ext <;> simp [smul_add]
      cont := continuous_induced_rng.mpr ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).add
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))) }
  have hleft (r : R) : fromBW (toBW r) = r := by
    apply Subtype.ext
    apply Prod.ext <;> simp [fromBW, toBW, toB]
  have hright (p : B × W) : toBW (fromBW p) = p := by
    have hQ : projW (fromBW p) = p.2 := by
      change Q (p.1.val.val.2 + p.2.val) = p.2
      rw [map_add, show Q p.1.val.val.2 = 0 from p.1.property, zero_add, hQ_idem]
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change (p.1.val.val.1 + 0) - 0 = p.1.val.val.1; simp
      · change (p.1.val.val.2 + p.2.val) - (projW (fromBW p)).val = p.1.val.val.2
        rw [hQ]; simp
    · exact hQ
  let eRBW : R ≃L[ℂ] (B × W) := ContinuousLinearEquiv.equivOfInverse toBW fromBW hleft hright
  rcases hW_cases with hWfin | hWomega
  · left
    obtain ⟨pB, hpB⟩ := hB_norm.withSeminorms'
    let bW := Module.finBasis ℂ W
    let eWfin : W ≃L[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
      { bW.equivFun with
        continuous_toFun := bW.equivFun.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := bW.equivFun.symm.toLinearMap.continuous_of_finiteDimensional }
    let pW : Seminorm ℂ W := (normSeminorm ℂ (Fin (Module.finrank ℂ W) → ℂ)).comp eWfin.toLinearMap
    have hpW : WithSeminorms (fun _ : Unit ↦ pW) :=
      withSeminorms_of_isInducing_seminorm eWfin.toLinearMap eWfin.toHomeomorph.isInducing
        (normSeminorm ℂ _) (norm_withSeminorms ℂ _)
    let pBW : Seminorm ℂ (B × W) :=
      pB.comp (LinearMap.fst ℂ B W) ⊔ pW.comp (LinearMap.snd ℂ B W)
    have hpBW : WithSeminorms (fun _ : Unit ↦ pBW) := by
      rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
      have hB0 := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf (fun _ : Unit ↦ pB)).mp hpB
      have hW0 := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf (fun _ : Unit ↦ pW)).mp hpW
      rw [nhds_prod_eq, Prod.fst_zero, Prod.snd_zero, hB0, hW0]
      simp only [iInf_unique]
      apply le_antisymm
      · intro U hU
        obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
        refine Filter.mem_prod_iff.mpr
          ⟨pB ⁻¹' Metric.ball 0 r, Filter.preimage_mem_comap (Metric.ball_mem_nhds 0 hr),
           pW ⁻¹' Metric.ball 0 r, Filter.preimage_mem_comap (Metric.ball_mem_nhds 0 hr), ?_⟩
        rintro ⟨b, w⟩ ⟨hb, hw⟩
        apply hVU (hball ?_)
        have hb' : pB b < r := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg pB b)] using hb
        have hw' : pW w < r := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg pW w)] using hw
        have hmax : pBW (b, w) < r := max_lt hb' hw'
        simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg pBW (b, w))] using hmax
      · intro U hU
        obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hU
        obtain ⟨s', hs', hss'⟩ := Filter.mem_comap.mp hs
        obtain ⟨t', ht', htt'⟩ := Filter.mem_comap.mp ht
        obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hs'
        obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp ht'
        let r := min r₁ r₂
        have hr : 0 < r := lt_min hr₁ hr₂
        refine Filter.mem_comap.mpr ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, ?_⟩
        rintro ⟨b, w⟩ hbw
        have hbw' : pBW (b, w) < r := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg pBW (b, w))] using hbw
        apply hst
        refine ⟨hss' (hball₁ ?_), htt' (hball₂ ?_)⟩
        · have : pB b < r₁ := (le_max_left _ _).trans_lt (hbw'.trans_le (min_le_left _ _))
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg pB b)] using this
        · have : pW w < r₂ := (le_max_right _ _).trans_lt (hbw'.trans_le (min_le_right _ _))
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg pW w)] using this
    exact ⟨⟨pBW.comp eRBW.toLinearMap,
      withSeminorms_of_isInducing_seminorm eRBW.toLinearMap eRBW.toHomeomorph.isInducing pBW hpBW⟩⟩
  · right
    obtain ⟨eW⟩ := hWomega
    exact ⟨B, hB_closed, hB_norm, ⟨eRBW.trans (ContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℂ B) eW)⟩⟩

section BranchAEmbedding

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] [PolynormableSpace ℂ X]

/-- Continuous linear functionals bounded by the `n`-th seminorm. -/
private def dualBounded (p : ℕ → Seminorm ℂ X) (n : ℕ) : Submodule ℂ (StrongDual ℂ X) where
  carrier := {f | ∃ C : ℝ, ∀ x : X, ‖f x‖ ≤ C * p n x}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨Cf, hf⟩ ⟨Cg, hg⟩
    refine ⟨Cf + Cg, fun x ↦ (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (hf x) (hg x)
  smul_mem' := by
    rintro a f ⟨Cf, hf⟩
    refine ⟨‖a‖ * Cf, fun x ↦ ?_⟩
    change ‖a * f x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg a)

/-- Branch A: if `dualBounded p m / dualBounded p n₀` is finite-dimensional for all `m ≥ n₀`,
then the Fréchet space `X` embeds as a closed subspace of `LocalBanach (p n₀) × (ℕ → ℂ)`,
hence is normable or splits as `B × (ℕ → ℂ)`. -/
private theorem frechet_branchA_classification (hF : IsFrechetTVS X)
    (p : ℕ → Seminorm ℂ X) (hp_mono : Monotone p) (hp : WithSeminorms p) (n₀ : ℕ)
    (hfin : ∀ m ≥ n₀, ∃ F : Submodule ℂ (StrongDual ℂ X),
      FiniteDimensional ℂ F ∧ dualBounded p m ≤ dualBounded p n₀ ⊔ F) :
    IsNormableSpace ℂ X ∨
      ∃ B : Submodule ℂ X, IsClosed (B : Set X) ∧ IsNormableSpace ℂ B ∧
        Nonempty (X ≃L[ℂ] (B × (ℕ → ℂ))) := by
  classical
  let H (k : ℕ) := LocalBanach (p k)
  let j (k : ℕ) : X →L[ℂ] H k := toLocalBanachCLM (p k) (hp.continuous_seminorm k)
  have hj_norm (k : ℕ) (x : X) : ‖j k x‖ = p k x := norm_toLocalBanachCLM (p k) (hp.continuous_seminorm k) x
  have hj_dense (k : ℕ) : DenseRange (j k) := denseRange_toLocalBanachCLM (p k) (hp.continuous_seminorm k)
  -- Lift any `f ∈ dualBounded p k` to `StrongDual ℂ (H k)`.
  have hlift (k : ℕ) (f : StrongDual ℂ X) (hf : f ∈ dualBounded p k) :
      ∃ L : StrongDual ℂ (H k), L.comp (j k) = f := by
    obtain ⟨C, hC⟩ := hf
    let f₀ : WithLocalSeminorm (p k) →L[ℂ] ℂ :=
      LinearMap.mkContinuous f.toLinearMap (max C 0) fun x ↦
        (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (apply_nonneg (p k) x))
    refine ⟨f₀.fromCompletion, ContinuousLinearMap.ext fun x ↦ ?_⟩
    change f₀.fromCompletion ((show WithLocalSeminorm (p k) from x) : LocalBanach (p k)) = f x
    exact f₀.fromCompletion_apply_coe x
  -- Step 1: for each `m ≥ n₀`, bound `p m` by `p n₀` plus finitely many continuous functionals.
  have hstep (m : ℕ) (hm : n₀ ≤ m) :
      ∃ (d : ℕ) (g : Fin d → StrongDual ℂ X) (C : ℝ), 0 ≤ C ∧
        ∀ x : X, p m x ≤ C * (p n₀ x + ∑ r : Fin d, ‖g r x‖) := by
    let π : H m →L[ℂ] H n₀ := localBanachMap (p m) (p n₀) (hp_mono hm)
    have hπj (x : X) : π (j m x) = j n₀ x := localBanachMap_coe (p m) (p n₀) (hp_mono hm) x
    let ι : StrongDual ℂ (H n₀) →L[ℂ] StrongDual ℂ (H m) :=
      ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ π
    have hι_inj : Injective ι := by
      intro L₁ L₂ hL
      apply ContinuousLinearMap.ext
      exact congrFun ((hj_dense n₀).equalizer L₁.continuous L₂.continuous (funext fun x ↦ by
        have := congrArg (fun M : StrongDual ℂ (H m) ↦ M (j m x)) hL
        simpa only [Function.comp_apply, ι, ContinuousLinearMap.precomp_apply,
          ContinuousLinearMap.comp_apply, hπj] using this))
    let pull : StrongDual ℂ (H m) →ₗ[ℂ] StrongDual ℂ X :=
      (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ (j m)).toLinearMap
    have hpull_inj : Injective pull := by
      intro M₁ M₂ hM
      apply ContinuousLinearMap.ext
      exact congrFun ((hj_dense m).equalizer M₁.continuous M₂.continuous (funext fun x ↦
        congrArg (fun f : StrongDual ℂ X ↦ f x) hM))
    obtain ⟨F, hF_fin, hF_le⟩ := hfin m hm
    have hquot_fin : FiniteDimensional ℂ ((StrongDual ℂ (H m)) ⧸ LinearMap.range ι.toLinearMap) := by
      let q : StrongDual ℂ (H m) →ₗ[ℂ] (StrongDual ℂ X ⧸ dualBounded p n₀) :=
        (dualBounded p n₀).mkQ.comp pull
      have hker : LinearMap.ker q = LinearMap.range ι.toLinearMap := by
        ext M
        rw [LinearMap.mem_ker, LinearMap.mem_range]
        change (dualBounded p n₀).mkQ (pull M) = 0 ↔ ∃ L, ι L = M
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        constructor
        · intro hM
          obtain ⟨L, hL⟩ := hlift n₀ (pull M) hM
          refine ⟨L, hpull_inj ?_⟩
          apply ContinuousLinearMap.ext
          intro x
          change L (π (j m x)) = M (j m x)
          rw [hπj]
          exact congrArg (fun f : StrongDual ℂ X ↦ f x) hL
        · rintro ⟨L, rfl⟩
          refine ⟨‖L‖, fun x ↦ ?_⟩
          change ‖L (π (j m x))‖ ≤ ‖L‖ * p n₀ x
          rw [hπj, ← hj_norm n₀ x]
          exact L.le_opNorm _
      have hrange : LinearMap.range q ≤ F.map (dualBounded p n₀).mkQ := by
        rintro _ ⟨M, rfl⟩
        have hMmem : pull M ∈ dualBounded p m := ⟨‖M‖, fun x ↦ by
          change ‖M (j m x)‖ ≤ ‖M‖ * p m x
          rw [← hj_norm m x]
          exact M.le_opNorm _⟩
        obtain ⟨f₀, hf₀, f₁, hf₁, hsum⟩ := Submodule.mem_sup.mp (hF_le hMmem)
        refine ⟨f₁, hf₁, ?_⟩
        change (dualBounded p n₀).mkQ f₁ = (dualBounded p n₀).mkQ (pull M)
        rw [← hsum, map_add]
        simp only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hf₀, zero_add]
      have : FiniteDimensional ℂ (F.map (dualBounded p n₀).mkQ) := by
        have h1 : FiniteDimensional ℂ (LinearMap.range ((dualBounded p n₀).mkQ.domRestrict F)) :=
          inferInstance
        have heq : F.map (dualBounded p n₀).mkQ =
            LinearMap.range ((dualBounded p n₀).mkQ.domRestrict F) := by
          ext y; simp
        rw [heq]; exact h1
      have : FiniteDimensional ℂ (LinearMap.range q) := Submodule.finiteDimensional_of_le hrange
      exact Module.Finite.equiv (LinearMap.quotKerEquivRange q).symm |> fun h ↦ by
        rwa [hker] at h
    obtain ⟨Gc, hG_compl⟩ := Submodule.exists_isCompl (LinearMap.range ι.toLinearMap)
    have hG_fin : FiniteDimensional ℂ Gc :=
      Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _ hG_compl)
    have : CompleteSpace Gc := FiniteDimensional.completeSpace ℂ Gc
    let Φ : (StrongDual ℂ (H n₀) × Gc) →L[ℂ] StrongDual ℂ (H m) :=
      ι.comp (ContinuousLinearMap.fst ℂ _ _) + Gc.subtypeL.comp (ContinuousLinearMap.snd ℂ _ _)
    have hΦ_ker : Φ.ker = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      rintro ⟨L, g⟩ hLg
      change ι L + g.val = 0 at hLg
      have hg_in : g.val ∈ LinearMap.range ι.toLinearMap ⊓ Gc :=
        ⟨⟨-L, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hLg).symm⟩, g.property⟩
      rw [hG_compl.inf_eq_bot] at hg_in
      have hg0 : g = 0 := Subtype.ext hg_in
      subst hg0
      have hL0 : ι L = 0 := by simpa using hLg
      exact Prod.ext (hι_inj (hL0.trans (map_zero ι).symm)) rfl
    have hΦ_range : Φ.range = ⊤ := by
      rw [eq_top_iff]
      intro M _
      have hmem : M ∈ LinearMap.range ι.toLinearMap ⊔ Gc := by rw [hG_compl.sup_eq_top]; trivial
      obtain ⟨_, ⟨L, rfl⟩, g, hgG, hsum⟩ := Submodule.mem_sup.mp hmem
      exact ⟨(L, ⟨g, hgG⟩), hsum⟩
    let eΦ : (StrongDual ℂ (H n₀) × Gc) ≃L[ℂ] StrongDual ℂ (H m) :=
      ContinuousLinearEquiv.ofBijective Φ hΦ_ker hΦ_range
    let d := Module.finrank ℂ Gc
    let bG := Module.finBasis ℂ Gc
    let gFun (r : Fin d) : StrongDual ℂ X := (bG r).val.comp (j m)
    let eG : Gc →L[ℂ] (Fin d → ℂ) :=
      ⟨bG.equivFun.toLinearMap, bG.equivFun.toLinearMap.continuous_of_finiteDimensional⟩
    let C : ℝ := ‖eΦ.symm.toContinuousLinearMap‖ * (1 + ‖eG‖)
    refine ⟨d, gFun, C, by positivity, fun x ↦ ?_⟩
    obtain ⟨M, hM_norm, hM_eq⟩ := exists_dual_vector'' ℂ (j m x)
    let pLg := eΦ.symm M
    have hpLg_norm : ‖pLg‖ ≤ ‖eΦ.symm.toContinuousLinearMap‖ := by
      calc
        ‖eΦ.symm M‖ ≤ ‖eΦ.symm.toContinuousLinearMap‖ * ‖M‖ := eΦ.symm.toContinuousLinearMap.le_opNorm M
        _ ≤ ‖eΦ.symm.toContinuousLinearMap‖ * 1 := mul_le_mul_of_nonneg_left hM_norm (norm_nonneg _)
        _ = ‖eΦ.symm.toContinuousLinearMap‖ := mul_one _
    have hL_norm : ‖pLg.1‖ ≤ ‖eΦ.symm.toContinuousLinearMap‖ :=
      (norm_fst_le pLg).trans hpLg_norm
    have hg_norm : ‖pLg.2‖ ≤ ‖eΦ.symm.toContinuousLinearMap‖ :=
      (norm_snd_le pLg).trans hpLg_norm
    have hM_decomp : M = ι pLg.1 + pLg.2.val := by
      have := eΦ.apply_symm_apply M
      exact this.symm
    have hg_decomp : pLg.2.val = ∑ r : Fin d, (eG pLg.2 r) • (bG r).val := by
      have h1 := (bG.sum_equivFun pLg.2).symm
      have h2 := congrArg Gc.subtype h1
      rw [map_sum] at h2
      refine h2.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
      rfl
    have hMx : p m x = ‖M (j m x)‖ := by
      rw [hM_eq]
      simp [hj_norm m x]
    rw [hMx, hM_decomp]
    have hsplit : (ι pLg.1 + pLg.2.val) (j m x) =
        pLg.1 (j n₀ x) + ∑ r : Fin d, (eG pLg.2 r) * gFun r x := by
      rw [add_apply, hg_decomp, FunLike.coe_sum, Finset.sum_apply]
      change pLg.1 (π (j m x)) + _ = _
      rw [hπj]
      congr 1
    rw [hsplit]
    calc
      ‖pLg.1 (j n₀ x) + ∑ r : Fin d, (eG pLg.2 r) * gFun r x‖
          ≤ ‖pLg.1 (j n₀ x)‖ + ‖∑ r : Fin d, (eG pLg.2 r) * gFun r x‖ := norm_add_le _ _
      _ ≤ ‖pLg.1‖ * p n₀ x + ∑ r : Fin d, ‖eG pLg.2 r‖ * ‖gFun r x‖ := by
          refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ (norm_mul _ _).le))
          rw [← hj_norm n₀ x]
          exact pLg.1.le_opNorm _
      _ ≤ ‖eΦ.symm.toContinuousLinearMap‖ * p n₀ x +
            ∑ r : Fin d, (‖eG‖ * ‖eΦ.symm.toContinuousLinearMap‖) * ‖gFun r x‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_right hL_norm (apply_nonneg _ _))
            (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          calc
            ‖eG pLg.2 r‖ ≤ ‖eG pLg.2‖ := norm_le_pi_norm (eG pLg.2) r
            _ ≤ ‖eG‖ * ‖pLg.2‖ := eG.le_opNorm _
            _ ≤ ‖eG‖ * ‖eΦ.symm.toContinuousLinearMap‖ := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
      _ = ‖eΦ.symm.toContinuousLinearMap‖ * p n₀ x +
            (‖eΦ.symm.toContinuousLinearMap‖ * ‖eG‖) * ∑ r : Fin d, ‖gFun r x‖ := by
          rw [← Finset.mul_sum, mul_comm ‖eG‖]
      _ ≤ C * (p n₀ x + ∑ r : Fin d, ‖gFun r x‖) := by
          dsimp only [C]
          have h1 : 0 ≤ ‖eΦ.symm.toContinuousLinearMap‖ := norm_nonneg _
          have h2 : 0 ≤ ‖eG‖ := norm_nonneg _
          have h3 : 0 ≤ p n₀ x := apply_nonneg _ _
          have h4 : 0 ≤ ∑ r : Fin d, ‖gFun r x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have h12 : 0 ≤ ‖eΦ.symm.toContinuousLinearMap‖ * ‖eG‖ := mul_nonneg h1 h2
          have h13 : 0 ≤ ‖eΦ.symm.toContinuousLinearMap‖ * p n₀ x := mul_nonneg h1 h3
          have h14 : 0 ≤ ‖eΦ.symm.toContinuousLinearMap‖ * ∑ r : Fin d, ‖gFun r x‖ := mul_nonneg h1 h4
          have h123 : 0 ≤ (‖eΦ.symm.toContinuousLinearMap‖ * ‖eG‖) * p n₀ x := mul_nonneg h12 h3
          linarith
  choose d gFam C hC_nonneg hC_bound using fun k : ℕ ↦ hstep (n₀ + k) (Nat.le_add_right n₀ k)
  let gAll (k : ℕ) : StrongDual ℂ X :=
    if hk : k.unpair.2 < d k.unpair.1 then gFam k.unpair.1 ⟨k.unpair.2, hk⟩ else 0
  have hgAll_pair (k : ℕ) (idx : Fin (d k)) : gAll (Nat.pair k idx.val) = gFam k idx := by
    dsimp only [gAll]
    rw [Nat.unpair_pair]
    simp only [idx.isLt, ↓reduceDIte, Fin.eta]
  let Ψ : X →L[ℂ] (H n₀ × (ℕ → ℂ)) := (j n₀).prod (ContinuousLinearMap.pi gAll)
  have hΨ_ind : IsInducing Ψ := by
    rw [isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · exact Ψ.continuous.continuousAt.tendsto.le_comap
    · rw [← map_add_left_nhds_zero x, ← map_add_left_nhds_zero (Ψ x)]
      intro U hU
      rw [Filter.mem_map] at hU
      obtain ⟨⟨s, r⟩, hr, hball⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
      let k : ℕ := s.sup id
      have hsup_le : s.sup p ≤ p (n₀ + k) := Finset.sup_le fun i hi ↦
        hp_mono ((Finset.le_sup (f := id) hi).trans (Nat.le_add_left k n₀))
      let S_k : Finset ℕ := Finset.univ.image (fun idx : Fin (d k) ↦ Nat.pair k idx.val)
      have hr' : 0 < r := hr
      have hC1 : 0 < C k + 1 := by linarith [hC_nonneg k]
      have hd1 : 0 < 1 + (d k : ℝ) := by positivity
      let δ : ℝ := r / ((C k + 1) * (1 + (d k : ℝ)))
      have hδ : 0 < δ := div_pos hr' (mul_pos hC1 hd1)
      let V : Set (H n₀ × (ℕ → ℂ)) :=
        Metric.ball (0 : H n₀) δ ×ˢ (S_k : Set ℕ).pi (fun _ ↦ Metric.ball (0 : ℂ) δ)
      have hV : V ∈ 𝓝 (0 : H n₀ × (ℕ → ℂ)) := by
        rw [nhds_prod_eq, Prod.fst_zero, Prod.snd_zero]
        refine Filter.prod_mem_prod (Metric.ball_mem_nhds 0 hδ) ?_
        rw [nhds_pi, Filter.mem_pi]
        exact ⟨(S_k : Set ℕ), S_k.finite_toSet, fun _ ↦ Metric.ball (0 : ℂ) δ,
          fun _ ↦ Metric.ball_mem_nhds 0 hδ, Subset.rfl⟩
      refine Filter.mem_comap.mpr ⟨(fun z ↦ Ψ x + z) '' V, ?_, ?_⟩
      · rw [Filter.mem_map]
        refine Filter.mem_of_superset hV fun z hz ↦ ⟨z, hz, rfl⟩
      · rintro y ⟨z, hzV, hzy⟩
        have hyx : Ψ (y - x) = z := by
          rw [map_sub]
          exact sub_eq_of_eq_add' hzy.symm
        have h1 : p n₀ (y - x) < δ := by
          rw [← hj_norm n₀ (y - x)]
          have hmem1 : (Ψ (y - x)).1 ∈ Metric.ball (0 : H n₀) δ := hyx.symm ▸ hzV.1
          change ‖(Ψ (y - x)).1‖ < δ
          simpa [Metric.mem_ball, dist_zero_right] using hmem1
        have h2 (idx : Fin (d k)) : ‖gFam k idx (y - x)‖ < δ := by
          have hmem : Nat.pair k idx.val ∈ (S_k : Set ℕ) :=
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
          have := hzV.2 (Nat.pair k idx.val) hmem
          rw [← hyx] at this
          change gAll (Nat.pair k idx.val) (y - x) ∈ Metric.ball (0 : ℂ) δ at this
          rw [hgAll_pair] at this
          simpa [Metric.mem_ball, dist_zero_right] using this
        have hsum : ∑ idx : Fin (d k), ‖gFam k idx (y - x)‖ ≤ (d k : ℝ) * δ := by
          calc
            ∑ idx : Fin (d k), ‖gFam k idx (y - x)‖ ≤ ∑ _idx : Fin (d k), δ :=
              Finset.sum_le_sum fun idx _ ↦ (h2 idx).le
            _ = (d k : ℝ) * δ := by simp
        have hbound : p (n₀ + k) (y - x) < r := by
          calc
            p (n₀ + k) (y - x) ≤ C k * (p n₀ (y - x) + ∑ idx : Fin (d k), ‖gFam k idx (y - x)‖) :=
              hC_bound k (y - x)
            _ ≤ C k * (δ + (d k : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left (add_le_add h1.le hsum) (hC_nonneg k)
            _ < (C k + 1) * ((1 + (d k : ℝ)) * δ) := by
              have hpos1 : 0 < (1 + (d k : ℝ)) * δ := by positivity
              have heq : δ + (d k : ℝ) * δ = (1 + (d k : ℝ)) * δ := by ring
              rw [heq]
              exact mul_lt_mul_of_pos_right (lt_add_one (C k)) hpos1
            _ = r := by
              dsimp only [δ]
              rw [← mul_assoc, mul_div_cancel₀ r (mul_ne_zero hC1.ne' hd1.ne')]
        have hmem_ball : y - x ∈ (s.sup p).ball 0 r := by
          rw [Seminorm.mem_ball_zero]
          exact (hsup_le (y - x)).trans_lt hbound
        simpa [add_sub_cancel] using hball hmem_ball
  have hΨ_inj : Injective Ψ := hΨ_ind.injective
  have hR_closed : IsClosed (LinearMap.range Ψ.toLinearMap : Set (H n₀ × (ℕ → ℂ))) := by
    obtain ⟨_, _, _, hComplete⟩ := hF
    let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
    have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
    have : CompleteSpace X := hComplete
    have hΨ_uind : IsUniformInducing Ψ := by
      rw [isUniformInducing_iff_uniformSpace]
      apply UniformSpace.ext
      rw [uniformity_eq_comap_nhds_zero X,
        @uniformity_comap _ _ (inferInstance : UniformSpace (H n₀ × (ℕ → ℂ))) Ψ,
        uniformity_eq_comap_nhds_zero (H n₀ × (ℕ → ℂ)),
        Filter.comap_comap, hΨ_ind.nhds_eq_comap, map_zero, Filter.comap_comap]
      congr 1
      funext p
      exact (map_sub Ψ p.2 p.1).symm
    exact hΨ_uind.isComplete_range.isClosed
  let R : Submodule ℂ (H n₀ × (ℕ → ℂ)) := LinearMap.range Ψ.toLinearMap
  let eLin : X ≃ₗ[ℂ] R := LinearEquiv.ofInjective Ψ.toLinearMap hΨ_inj
  have heLin_cont : Continuous eLin := Ψ.continuous.subtype_mk _
  have heLin_ind : IsInducing eLin :=
    Topology.IsInducing.of_comp heLin_cont continuous_subtype_val hΨ_ind
  have heLin_inv_cont : Continuous eLin.symm := by
    rw [heLin_ind.continuous_iff]
    have hid : (eLin ∘ eLin.symm : R → R) = id := funext fun r ↦ eLin.apply_symm_apply r
    rw [hid]
    exact continuous_id
  let eXR : X ≃L[ℂ] R :=
    { eLin with
      continuous_toFun := heLin_cont
      continuous_invFun := heLin_inv_cont }
  rcases closedSubmodule_banach_prod_omega_classification R hR_closed with hRnorm | ⟨BR, hBR_closed, hBR_norm, ⟨eR⟩⟩
  · left
    obtain ⟨pR, hpR⟩ := hRnorm.withSeminorms'
    exact ⟨⟨pR.comp eXR.toLinearMap,
      withSeminorms_of_isInducing_seminorm eXR.toLinearMap eXR.toHomeomorph.isInducing pR hpR⟩⟩
  · right
    let B : Submodule ℂ X := BR.comap eXR.toLinearMap
    have hB_closed : IsClosed (B : Set X) := hBR_closed.preimage eXR.continuous
    let eB : B ≃L[ℂ] BR :=
      { toFun b := ⟨eXR b.val, b.property⟩
        map_add' _ _ := Subtype.ext (map_add eXR _ _)
        map_smul' _ _ := Subtype.ext (map_smul eXR _ _)
        invFun b := ⟨eXR.symm b.val, by change eXR (eXR.symm b.val) ∈ BR; simp [b.property]⟩
        left_inv b := Subtype.ext (eXR.symm_apply_apply b.val)
        right_inv b := Subtype.ext (eXR.apply_symm_apply b.val)
        continuous_toFun := continuous_induced_rng.mpr (eXR.continuous.comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.mpr (eXR.symm.continuous.comp continuous_subtype_val) }
    have hB_norm : IsNormableSpace ℂ B := by
      obtain ⟨pBR, hpBR⟩ := hBR_norm.withSeminorms'
      exact ⟨⟨pBR.comp eB.toLinearMap,
        withSeminorms_of_isInducing_seminorm eB.toLinearMap eB.toHomeomorph.isInducing pBR hpBR⟩⟩
    exact ⟨B, hB_closed, hB_norm,
      ⟨(eXR.trans eR).trans (ContinuousLinearEquiv.prodCongr eB.symm (ContinuousLinearEquiv.refl ℂ (ℕ → ℂ)))⟩⟩

end BranchAEmbedding

end BranchA

section BranchB

/-- Strong recursion on `ℕ` packaged as a finite prefix `Fin n → ValT`. -/
private def natRecFin {ValT : Type*} (step : ∀ n : ℕ, (Fin n → ValT) → ValT) : ∀ n : ℕ, Fin n → ValT
  | 0, i => Fin.elim0 i
  | n + 1, i => if h : i.val < n then natRecFin step n ⟨i.val, h⟩ else step n (natRecFin step n)

private theorem natRecFin_apply {ValT : Type*} (step : ∀ n : ℕ, (Fin n → ValT) → ValT) (n : ℕ) (i : Fin n) :
    natRecFin step n i = step i.val (natRecFin step i.val) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    dsimp only [natRecFin]
    split_ifs with h
    · exact ih ⟨i.val, h⟩
    · have hi : i.val = n := by omega
      rw [hi]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] [PolynormableSpace ℂ X]

/-- Separate a vector `u` from a submodule `W` in a continuous seminorm `p₀` with quantitative bound. -/
private theorem exists_dual_sep_submodule
    (p₀ : Seminorm ℂ X) (hp₀ : Continuous p₀)
    (W : Submodule ℂ X) (u : X) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ w ∈ W, δ ≤ p₀ (u - w)) :
    ∃ α : StrongDual ℂ X, (∀ w ∈ W, α w = 0) ∧ α u = (δ : ℂ) ∧ ∀ x : X, ‖α x‖ ≤ p₀ x := by
  have huW : u ∉ W := fun hu ↦ by
    have h := hdist u hu
    rw [sub_self, map_zero] at h
    linarith
  have hu0 : u ≠ 0 := fun h0 ↦ huW (h0 ▸ W.zero_mem)
  let M : Submodule ℂ X := W ⊔ Submodule.span ℂ {u}
  let W' : Submodule ℂ M := W.comap M.subtype
  let U' : Submodule ℂ M := (Submodule.span ℂ {u}).comap M.subtype
  have hcompl : IsCompl W' U' := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro ⟨x, hxM⟩ ⟨hxW, hxU⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxU
      by_cases hc : c = 0
      · subst hc; simp
      · exfalso
        have : u ∈ W := by
          have := W.smul_mem c⁻¹ hxW
          simpa [hc] using this
        exact huW this
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, hxM⟩ _
      obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.mp hxM
      have h1 : (⟨w, Submodule.mem_sup_left hw⟩ : M) ∈ W' := hw
      have h2 : (⟨v, Submodule.mem_sup_right hv⟩ : M) ∈ U' := hv
      have hsum : (⟨w + v, hxM⟩ : M) = ⟨w, Submodule.mem_sup_left hw⟩ + ⟨v, Submodule.mem_sup_right hv⟩ := rfl
      rw [hsum]
      exact Submodule.add_mem_sup h1 h2
  let projU : M →ₗ[ℂ] U' := Submodule.projectionOnto U' W' hcompl.symm
  let eSpan := LinearEquiv.toSpanNonzeroSingleton ℂ X u hu0
  let toSpan : U' →ₗ[ℂ] Submodule.span ℂ {u} :=
    LinearMap.codRestrict (Submodule.span ℂ {u}) (M.subtype.comp U'.subtype) fun z ↦ z.property
  let g : M →ₗ[ℂ] ℂ := (δ : ℂ) • (eSpan.symm.toLinearMap.comp (toSpan.comp projU))
  have hgW (w : X) (hw : w ∈ W) : g ⟨w, Submodule.mem_sup_left hw⟩ = 0 := by
    change (δ : ℂ) * eSpan.symm (toSpan (Submodule.projectionOnto U' W' hcompl.symm ⟨w, Submodule.mem_sup_left hw⟩)) = 0
    have hmem : (⟨w, Submodule.mem_sup_left hw⟩ : M) ∈ W' := hw
    rw [show (⟨w, Submodule.mem_sup_left hw⟩ : M) = ((⟨⟨w, Submodule.mem_sup_left hw⟩, hmem⟩ : W') : M) from rfl,
      Submodule.projectionOnto_apply_right hcompl.symm ⟨⟨w, Submodule.mem_sup_left hw⟩, hmem⟩,
      map_zero, map_zero, mul_zero]
  have hgu : g ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩ = (δ : ℂ) := by
    let uM : M := ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩
    have huU : uM ∈ U' := Submodule.mem_span_singleton_self u
    change (δ : ℂ) * eSpan.symm (toSpan (Submodule.projectionOnto U' W' hcompl.symm uM)) = (δ : ℂ)
    rw [show uM = ((⟨uM, huU⟩ : U') : M) from rfl,
      Submodule.projectionOnto_apply_left hcompl.symm ⟨uM, huU⟩]
    have hts : toSpan ⟨uM, huU⟩ = eSpan 1 := by
      apply Subtype.ext
      change u = (1 : ℂ) • u
      simp
    rw [hts, eSpan.symm_apply_apply, mul_one]
  have hg_bound (z : M) : ‖g z‖ ≤ p₀ z.val := by
    obtain ⟨w, hw, v, hv, hzv⟩ := Submodule.mem_sup.mp z.property
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hz_eq : z = ⟨w, Submodule.mem_sup_left hw⟩ + c • ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩ :=
      Subtype.ext hzv.symm
    rw [hz_eq, map_add, map_smul, hgW w hw, hgu, zero_add, smul_eq_mul]
    change ‖c * (δ : ℂ)‖ ≤ p₀ (w + c • u)
    by_cases hc : c = 0
    · subst hc; simp [apply_nonneg]
    · rw [norm_mul, Complex.norm_of_nonneg hδ.le]
      have hmemW : (-c⁻¹) • w ∈ W := W.smul_mem _ hw
      have h1 := mul_le_mul_of_nonneg_left (hdist ((-c⁻¹) • w) hmemW) (norm_nonneg c)
      rw [← map_smul_eq_mul p₀ c] at h1
      have h2 : c • (u - (-c⁻¹) • w) = w + c • u := by
        rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_one_smul, sub_neg_eq_add, add_comm]
      rwa [h2] at h1
  obtain ⟨α, hα_ext, hα_bound⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm M g hp₀ hg_bound
  refine ⟨α, fun w hw ↦ ?_, ?_, hα_bound⟩
  · exact (hα_ext ⟨w, Submodule.mem_sup_left hw⟩).trans (hgW w hw)
  · exact (hα_ext ⟨u, Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)⟩).trans hgu

/-- A functional vanishing on the common kernel of finitely many functionals lies in their span. -/
private theorem mem_span_of_ker_le (F : Finset (StrongDual ℂ X)) (φ : StrongDual ℂ X)
    (hker : ∀ x : X, (∀ f ∈ F, f x = 0) → φ x = 0) :
    φ ∈ Submodule.span ℂ (F : Set (StrongDual ℂ X)) := by
  classical
  let Tlin : X →ₗ[ℂ] (F → ℂ) :=
    { toFun x f := f.val x
      map_add' x y := funext fun f ↦ map_add f.val x y
      map_smul' a x := funext fun f ↦ map_smul f.val a x }
  have hkerT : LinearMap.ker Tlin ≤ LinearMap.ker φ.toLinearMap := fun x hx ↦
    hker x fun f hf ↦ congrFun hx ⟨f, hf⟩
  let ψ₀ : LinearMap.range Tlin →ₗ[ℂ] ℂ :=
    ((LinearMap.ker Tlin).liftQ φ.toLinearMap hkerT).comp (LinearMap.quotKerEquivRange Tlin).symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := ψ₀.exists_extend
  have hφ_eq (x : X) : φ x = ∑ f : F, ψ (Pi.single f 1) * f.val x := by
    have h1 : ψ (Tlin x) = φ x := by
      have := LinearMap.congr_fun hψ ⟨Tlin x, ⟨x, rfl⟩⟩
      change ψ (Tlin x) = ψ₀ ⟨Tlin x, ⟨x, rfl⟩⟩ at this
      rw [this]
      change ((LinearMap.ker Tlin).liftQ φ.toLinearMap hkerT)
        ((LinearMap.quotKerEquivRange Tlin).symm ⟨Tlin x, ⟨x, rfl⟩⟩) = φ x
      have hq : (LinearMap.quotKerEquivRange Tlin).symm ⟨Tlin x, ⟨x, rfl⟩⟩ = (LinearMap.ker Tlin).mkQ x := by
        apply (LinearMap.quotKerEquivRange Tlin).injective
        rw [(LinearMap.quotKerEquivRange Tlin).apply_symm_apply]
        rfl
      rw [hq]
      rfl
    rw [← h1]
    have hTx : Tlin x = ∑ f : F, (f.val x) • Pi.single f (1 : ℂ) := by
      funext g
      rw [Finset.sum_apply, Finset.sum_eq_single g]
      · simp [Tlin]
      · intro f _ hfg; simp [Pi.single_eq_of_ne (Ne.symm hfg)]
      · intro h; exact absurd (Finset.mem_univ g) h
    rw [hTx, map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hφ_sum : φ = ∑ f ∈ F.attach, (ψ (Pi.single f 1)) • f.val := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hφ_eq x, FunLike.coe_sum, Finset.sum_apply]
    rfl
  rw [hφ_sum]
  exact Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span f.property)

/-- Continuous linear right inverse for a finite tuple of continuous linear functionals. -/
private theorem exists_rightInverse_finset (F : Finset (StrongDual ℂ X)) :
    let Tmap : X →L[ℂ] (F → ℂ) := ContinuousLinearMap.pi fun f : F ↦ f.val
    ∃ Sec : LinearMap.range Tmap.toLinearMap →L[ℂ] X, ∀ y, Tmap (Sec y) = y.val := by
  classical
  let Tmap : X →L[ℂ] (F → ℂ) := ContinuousLinearMap.pi fun f : F ↦ f.val
  let R := LinearMap.range Tmap.toLinearMap
  let b := Module.Basis.ofVectorSpace ℂ R
  choose pre hpre using fun i ↦ (b i).property
  let S₀ : R →ₗ[ℂ] X := b.constr ℂ pre
  have hTS (y : R) : Tmap (S₀ y) = y.val := by
    have h : Tmap.toLinearMap.comp S₀ = R.subtype := by
      apply b.ext
      intro i
      change Tmap (S₀ (b i)) = (b i).val
      rw [show S₀ (b i) = pre i from b.constr_basis ℂ pre i]
      exact hpre i
    exact LinearMap.congr_fun h y
  exact ⟨⟨S₀, S₀.continuous_of_finiteDimensional⟩, hTS⟩

/-- Helper: extracting non-totally-boundedness in a seminorm as failure of finite nets. -/
private theorem exists_pos_no_finset_net_of_not_totallyBounded
    (p₀ : Seminorm ℂ X) {SetX : Set X}
    (hntb : ¬ @TotallyBounded X p₀.toSeminormedAddCommGroup.toUniformSpace SetX) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset X, (∀ a ∈ A, a ∈ SetX) → ∃ x ∈ SetX, ∀ a ∈ A, ε ≤ p₀ (x - a) := by
  let : SeminormedAddCommGroup X := p₀.toSeminormedAddCommGroup
  rw [Metric.totallyBounded_iff] at hntb
  push Not at hntb
  obtain ⟨ε, hε, hno⟩ := hntb
  refine ⟨ε, hε, fun A _ ↦ ?_⟩
  have hnot := hno (A : Set X) A.finite_toSet
  rw [not_subset] at hnot
  obtain ⟨x, hxS, hxnot⟩ := hnot
  refine ⟨x, hxS, fun a haA ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  apply hxnot
  refine mem_iUnion₂.mpr ⟨a, haA, ?_⟩
  rw [← p₀.ball_eq_metric, Seminorm.mem_ball]
  exact hlt

/-- Helper: a sequence in `X/M` bounded in every quotient seminorm is von Neumann bounded. -/
private theorem isVonNBounded_quotient_of_seminorm_lifts
    (p : ℕ → Seminorm ℂ X) (hp_mono : Monotone p) (hp : WithSeminorms p)
    (M : Submodule ℂ X) {ι : Type*} (z : ι → X)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ i : ι, ∃ y : X, y - z i ∈ M ∧ p k y ≤ C) :
    IsVonNBounded ℂ (M.mkQL '' range z) := by
  rw [isVonNBounded_iff_rescale]
  intro U hU
  have hpre : M.mkQL ⁻¹' U ∈ 𝓝 (0 : X) :=
    M.mkQL.continuous.continuousAt.preimage_mem_nhds (by simpa [map_zero] using hU)
  obtain ⟨⟨s, r⟩, hr, hball⟩ := hp.hasBasis_zero_ball.mem_iff.mp hpre
  have hr' : 0 < r := hr
  let k : ℕ := s.sup id
  have hsup_le : s.sup p ≤ p k := Finset.sup_le fun j hj ↦ hp_mono (Finset.le_sup (f := id) hj)
  obtain ⟨C, hC⟩ := hb k
  let R : ℝ := (max C 0 + 1) / r
  have hR : 0 < R := by positivity
  refine ⟨((R⁻¹ : ℝ) : ℂ), by exact_mod_cast (inv_pos.mpr hR).ne', ?_⟩
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨y, hyM, hyC⟩ := hC i
  have hmk_eq : M.mkQL y = M.mkQL (z i) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero M).mpr hyM
  dsimp only
  rw [← hmk_eq, ← map_smul]
  apply hball
  rw [Seminorm.mem_ball_zero]
  refine (hsup_le (((R⁻¹ : ℝ) : ℂ) • y)).trans_lt ?_
  rw [map_smul_eq_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul, div_lt_iff₀ hR]
  have h1 : p k y ≤ max C 0 := hyC.trans (le_max_left C 0)
  have hRr : r * R = max C 0 + 1 := by
    dsimp only [R]
    field_simp [hr'.ne']
  linarith

/-- Case 1 of Branch B: a bounded non-`p₀`-precompact set together with infinite-dimensional
jumps `E_{n+1} / E_n` produces a closed subspace whose quotient fails bounded lifting. -/
private theorem frechet_case1_contradiction
    (p : ℕ → Seminorm ℂ X) (hp_mono : Monotone p) (hp : WithSeminorms p)
    (hinf : ∀ n : ℕ, ¬ ∃ F : Submodule ℂ (StrongDual ℂ X),
      FiniteDimensional ℂ F ∧ dualBounded p (n + 1) ≤ dualBounded p n ⊔ F)
    (B₀ : Set X) (hB₀_bdd : IsVonNBounded ℂ B₀)
    (hB₀_ntb : ¬ @TotallyBounded X (p 0).toSeminormedAddCommGroup.toUniformSpace B₀)
    (hLift : ∀ M : Submodule ℂ X, IsClosed (M : Set X) → LiftsBoundedSets M.mkQL) :
    False := by
  classical
  -- Step 1: extract an ε-separated sequence in B₀ for p 0, and seminorm bounds R k on B₀.
  obtain ⟨ε, hε, hno_net⟩ := exists_pos_no_finset_net_of_not_totallyBounded (p 0) hB₀_ntb
  have hx_step (n : ℕ) (prev : Fin n → X) :
      ∃ y : X, y ∈ B₀ ∧ ((∀ m : Fin n, prev m ∈ B₀) → ∀ m : Fin n, ε ≤ p 0 (y - prev m)) := by
    by_cases hprev : ∀ m : Fin n, prev m ∈ B₀
    · obtain ⟨y, hyB, hysep⟩ := hno_net (Finset.univ.image prev) (by
        intro a ha
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha
        exact hprev m)
      exact ⟨y, hyB, fun _ m ↦ hysep (prev m) (Finset.mem_image_of_mem prev (Finset.mem_univ m))⟩
    · obtain ⟨y, hyB, _⟩ := hno_net ∅ (by simp)
      exact ⟨y, hyB, fun h ↦ absurd h hprev⟩
  let xStep (n : ℕ) (prev : Fin n → X) : X := (hx_step n prev).choose
  let xSeq (n : ℕ) : X := xStep n (natRecFin xStep n)
  have hxSeq_mem (n : ℕ) : xSeq n ∈ B₀ := (hx_step n (natRecFin xStep n)).choose_spec.1
  have hxSeq_sep {r s : ℕ} (hrs : r ≠ s) : ε ≤ p 0 (xSeq r - xSeq s) := by
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have h := (hx_step s (natRecFin xStep s)).choose_spec.2
        (fun m ↦ by rw [natRecFin_apply]; exact hxSeq_mem m.val) ⟨r, hlt⟩
      rw [natRecFin_apply] at h
      rwa [← map_neg_eq_map (p 0), neg_sub] at h
    · have h := (hx_step r (natRecFin xStep r)).choose_spec.2
        (fun m ↦ by rw [natRecFin_apply]; exact hxSeq_mem m.val) ⟨s, hgt⟩
      rw [natRecFin_apply] at h
      exact h
  have hR_ex (k : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ B₀, p k y ≤ R := by
    obtain ⟨R, hRpos, hR⟩ := (hp.isVonNBounded_iff_seminorm_bounded.mp hB₀_bdd) k
    exact ⟨R, hRpos.le, fun y hy ↦ (hR y hy).le⟩
  choose R hR_nonneg hR_bound using hR_ex
  -- Step 2: double index (i_n, j_n) with i_n ≥ 1, j_n ≥ 1.
  let idxI (n : ℕ) : ℕ := n.unpair.1 + 1
  let idxJ (n : ℕ) : ℕ := n.unpair.2 + 1
  -- Step 3: inductive biorthogonal step on T := X × StrongDual ℂ X × X × StrongDual ℂ X.
  let Tuple := X × StrongDual ℂ X × X × StrongDual ℂ X
  have hstep (n : ℕ) (prev : Fin n → Tuple) :
      ∃ t : Tuple,
        (∀ m : Fin n,
          (prev m).2.1 t.1 = 0 ∧ (prev m).2.2.2 t.1 = 0 ∧
          (prev m).2.1 t.2.2.1 = 0 ∧ (prev m).2.2.2 t.2.2.1 = 0 ∧
          t.2.1 (prev m).1 = 0 ∧ t.2.1 (prev m).2.2.1 = 0 ∧
          t.2.2.2 (prev m).1 = 0 ∧ t.2.2.2 (prev m).2.2.1 = 0) ∧
        t.2.1 t.1 = 1 ∧ t.2.1 t.2.2.1 = 0 ∧ t.2.2.2 t.1 = 0 ∧ t.2.2.2 t.2.2.1 = 1 ∧
        (∀ y : X, ‖t.2.1 y‖ ≤ (16 / (3 * ε)) * p 0 y) ∧
        (∀ y : X, ‖t.2.2.2 y‖ ≤ p (idxI n) y) ∧
        (∀ k ≤ n, p k t.1 ≤ 2 * R k + 1) ∧
        p (idxI n - 1) t.2.2.1 ≤ 1 / (idxJ n : ℝ) := by
    let Wset : Finset X :=
      Finset.univ.image (fun m : Fin n ↦ (prev m).1) ∪
      Finset.univ.image (fun m : Fin n ↦ (prev m).2.2.1)
    let W : Submodule ℂ X := Submodule.span ℂ (Wset : Set X)
    have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ Wset.finite_toSet
    let F : Finset (StrongDual ℂ X) :=
      Finset.univ.image (fun m : Fin n ↦ (prev m).2.1) ∪
      Finset.univ.image (fun m : Fin n ↦ (prev m).2.2.2)
    obtain ⟨H, _, hH_norm⟩ :=
      exists_norming_finset_on_finiteDimensional (p 0) (hp.continuous_seminorm 0) W
    let Ftilde : Finset (StrongDual ℂ X) := F ∪ H
    let Tmap : X →L[ℂ] (Ftilde → ℂ) := ContinuousLinearMap.pi fun f : Ftilde ↦ f.val
    obtain ⟨Sec, hTS⟩ := exists_rightInverse_finset Ftilde
    -- Find δ > 0 so that ‖y‖ < δ → p n (Sec y) ≤ min 1 (ε / 2).
    have hS_cont : ContinuousAt (fun y : LinearMap.range Tmap.toLinearMap ↦ p n (Sec y)) 0 :=
      ((hp.continuous_seminorm n).comp Sec.continuous).continuousAt
    have hS0 : p n (Sec 0) = 0 := by rw [map_zero, map_zero]
    have hmin_pos : 0 < min (1 : ℝ) (ε / 2) := lt_min one_pos (half_pos hε)
    have hnhds : {y : LinearMap.range Tmap.toLinearMap | p n (Sec y) < min 1 (ε / 2)} ∈ 𝓝 0 :=
      (isOpen_lt ((hp.continuous_seminorm n).comp Sec.continuous) continuous_const).mem_nhds
        (show p n (Sec 0) < min 1 (ε / 2) by rwa [hS0])
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    -- Tmap '' B₀ is bounded in finite-dimensional (Ftilde → ℂ), hence totally bounded.
    have hTB_bdd : IsBounded (Tmap '' B₀) :=
      (NormedSpace.isVonNBounded_iff ℂ).mp (hB₀_bdd.image Tmap)
    have : ProperSpace (Ftilde → ℂ) := FiniteDimensional.proper ℂ (Ftilde → ℂ)
    have hTB_tb : TotallyBounded (Tmap '' B₀) :=
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hTB_bdd.closure⟩).totallyBounded.subset subset_closure
    obtain ⟨centers, hcenters_fin, hcenters_cov⟩ := Metric.totallyBounded_iff.mp hTB_tb (δ / 2) (half_pos hδ)
    have : Finite centers := hcenters_fin.to_subtype
    have hpick (r : ℕ) : ∃ c : centers, Tmap (xSeq r) ∈ Metric.ball c.val (δ / 2) := by
      have hmem : Tmap (xSeq r) ∈ ⋃ c ∈ centers, Metric.ball c (δ / 2) :=
        hcenters_cov ⟨xSeq r, hxSeq_mem r, rfl⟩
      obtain ⟨c, hc, hball⟩ := mem_iUnion₂.mp hmem
      exact ⟨⟨c, hc⟩, hball⟩
    choose cOf hcOf using hpick
    obtain ⟨r, s, hrs, hcrs⟩ := Finite.exists_ne_map_eq_of_infinite cOf
    have hTdiff : ‖Tmap (xSeq r - xSeq s)‖ < δ := by
      rw [map_sub]
      have hr_d : dist (Tmap (xSeq r)) (cOf r).val < δ / 2 := Metric.mem_ball.mp (hcOf r)
      have hs_d : dist (Tmap (xSeq s)) (cOf r).val < δ / 2 := by
        rw [hcrs]; exact Metric.mem_ball.mp (hcOf s)
      have htri : dist (Tmap (xSeq r)) (Tmap (xSeq s)) < δ :=
        (dist_triangle_right _ _ (cOf r).val).trans_lt (by linarith)
      simpa [dist_eq_norm] using htri
    let ydiff : LinearMap.range Tmap.toLinearMap := ⟨Tmap (xSeq r - xSeq s), ⟨xSeq r - xSeq s, rfl⟩⟩
    have hpn_S : p n (Sec ydiff) ≤ min 1 (ε / 2) :=
      (hδ_ball (by simpa [Metric.mem_ball, dist_zero_right, ydiff] using hTdiff)).le
    let u : X := (xSeq r - xSeq s) - Sec ydiff
    have hu_Ftilde (f : StrongDual ℂ X) (hf : f ∈ Ftilde) : f u = 0 := by
      have hTu : Tmap u = 0 := by
        rw [map_sub, hTS ydiff]
        exact sub_self _
      exact congrFun hTu ⟨f, hf⟩
    have hu_pk (k : ℕ) (hk : k ≤ n) : p k u ≤ 2 * R k + 1 := by
      calc
        p k u ≤ p k (xSeq r - xSeq s) + p k (Sec ydiff) := map_sub_le_add (p k) _ _
        _ ≤ (p k (xSeq r) + p k (xSeq s)) + p n (Sec ydiff) :=
            add_le_add (map_sub_le_add (p k) _ _) (hp_mono hk _)
        _ ≤ (R k + R k) + 1 :=
            add_le_add (add_le_add (hR_bound k _ (hxSeq_mem r)) (hR_bound k _ (hxSeq_mem s)))
              (hpn_S.trans (min_le_left _ _))
        _ = 2 * R k + 1 := by ring
    have hu_p0 : ε / 2 ≤ p 0 u := by
      have h1 : ε ≤ p 0 (xSeq r - xSeq s) := hxSeq_sep hrs
      have h2 : p 0 (xSeq r - xSeq s) ≤ p 0 u + p 0 (Sec ydiff) := by
        have heq : xSeq r - xSeq s = u + Sec ydiff := by simp [u]
        rw [heq]
        exact map_add_le_add (p 0) _ _
      have h3 : p 0 (Sec ydiff) ≤ ε / 2 :=
        (hp_mono (Nat.zero_le n) _).trans (hpn_S.trans (min_le_right _ _))
      linarith
    have hu_dist (w : X) (hw : w ∈ W) : (3 * ε / 16 : ℝ) ≤ p 0 (u - w) := by
      have hH_w : (3 / 4 : ℝ) * p 0 w ≤ p 0 (u - w) :=
        hH_norm w hw u fun h hh ↦ hu_Ftilde h (Finset.mem_union_right F hh)
      have htri : p 0 u ≤ p 0 (u - w) + p 0 w := by
        calc p 0 u = p 0 ((u - w) + w) := by rw [sub_add_cancel]
          _ ≤ p 0 (u - w) + p 0 w := map_add_le_add (p 0) _ _
      by_cases hhalf : p 0 w ≤ p 0 u / 2 <;> linarith
    -- Construct α via Hahn-Banach separation from W.
    obtain ⟨α₀, hα₀W, hα₀u, hα₀_bound⟩ :=
      exists_dual_sep_submodule (p 0) (hp.continuous_seminorm 0) W u (by positivity : (0 : ℝ) < 3 * ε / 16) hu_dist
    let α : StrongDual ℂ X := ((16 / (3 * ε) : ℝ) : ℂ) • α₀
    have hαW (w : X) (hw : w ∈ W) : α w = 0 := by simp [α, hα₀W w hw]
    have hαu : α u = 1 := by
      change ((16 / (3 * ε) : ℝ) : ℂ) * α₀ u = 1
      rw [hα₀u, ← Complex.ofReal_mul]
      have : (16 / (3 * ε)) * (3 * ε / 16) = 1 := by field_simp [hε.ne']
      rw [this, Complex.ofReal_one]
    have hα_bound (y : X) : ‖α y‖ ≤ (16 / (3 * ε)) * p 0 y := by
      change ‖((16 / (3 * ε) : ℝ) : ℂ) * α₀ y‖ ≤ _
      rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hα₀_bound y) (by positivity)
    -- Construct β ∈ dualBounded p (idxI n) vanishing on W' = W ⊔ span {u}, not in E_{i-1} ⊔ span F'.
    let W' : Submodule ℂ X := W ⊔ Submodule.span ℂ {u}
    have : FiniteDimensional ℂ (Submodule.span ℂ ({u} : Set X)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton u)
    have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_sup W (Submodule.span ℂ {u})
    let F' : Finset (StrongDual ℂ X) := insert α F
    let i := idxI n
    have hi_eq : i - 1 + 1 = i := rfl
    have hβ_ex : ∃ β₀ : StrongDual ℂ X, β₀ ∈ dualBounded p i ∧ (∀ w ∈ W', β₀ w = 0) ∧
        β₀ ∉ dualBounded p (i - 1) ⊔ Submodule.span ℂ (F' : Set (StrongDual ℂ X)) := by
      by_contra hall
      push Not at hall
      let res : dualBounded p i →ₗ[ℂ] (W' →ₗ[ℂ] ℂ) :=
        { toFun f := f.val.toLinearMap.comp W'.subtype
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      have hres_fin : FiniteDimensional ℂ (LinearMap.range res) := inferInstance
      obtain ⟨G₀, hG₀_compl⟩ := Submodule.exists_isCompl (LinearMap.ker res)
      have hG₀_fin : FiniteDimensional ℂ G₀ := by
        have h1 : FiniteDimensional ℂ (dualBounded p i ⧸ LinearMap.ker res) :=
          Module.Finite.equiv (LinearMap.quotKerEquivRange res).symm
        exact Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _ hG₀_compl)
      let Gsub : Submodule ℂ (StrongDual ℂ X) := G₀.map (dualBounded p i).subtype
      have hG_fin : FiniteDimensional ℂ Gsub := by
        have h1 : FiniteDimensional ℂ (LinearMap.range ((dualBounded p i).subtype.domRestrict G₀)) :=
          inferInstance
        have heq : Gsub = LinearMap.range ((dualBounded p i).subtype.domRestrict G₀) := by ext y; simp [Gsub]
        rw [heq]; exact h1
      have hF'_fin : FiniteDimensional ℂ (Submodule.span ℂ (F' : Set (StrongDual ℂ X))) :=
        FiniteDimensional.span_of_finite ℂ F'.finite_toSet
      apply hinf (i - 1)
      refine ⟨Submodule.span ℂ (F' : Set (StrongDual ℂ X)) ⊔ Gsub,
        Submodule.finiteDimensional_sup _ _, ?_⟩
      rw [hi_eq]
      intro f hf
      have hfmem : (⟨f, hf⟩ : dualBounded p i) ∈ LinearMap.ker res ⊔ G₀ := by
        rw [hG₀_compl.sup_eq_top]; trivial
      obtain ⟨k₁, hk₁, g₁, hg₁, hsum⟩ := Submodule.mem_sup.mp hfmem
      have hk₁_zero : ∀ w ∈ W', k₁.val w = 0 := fun w hw ↦
        LinearMap.congr_fun hk₁ ⟨w, hw⟩
      have hk₁_in : k₁.val ∈ dualBounded p (i - 1) ⊔ Submodule.span ℂ (F' : Set (StrongDual ℂ X)) :=
        hall k₁.val k₁.property hk₁_zero
      have hg₁_in : g₁.val ∈ Gsub := ⟨g₁, hg₁, rfl⟩
      have hf_eq : f = k₁.val + g₁.val := (congrArg Subtype.val hsum).symm
      rw [hf_eq]
      obtain ⟨a₁, ha₁, b₁, hb₁, hkab⟩ := Submodule.mem_sup.mp hk₁_in
      rw [← hkab, add_assoc]
      exact Submodule.add_mem_sup ha₁ (Submodule.add_mem_sup hb₁ hg₁_in)
    obtain ⟨β₀, ⟨Cβ, hCβ⟩, hβ₀W', hβ₀_not⟩ := hβ_ex
    let Cβ' : ℝ := max Cβ 1
    have hCβ'_pos : 0 < Cβ' := lt_of_lt_of_le one_pos (le_max_right Cβ 1)
    let β : StrongDual ℂ X := ((Cβ'⁻¹ : ℝ) : ℂ) • β₀
    have hβW' (w : X) (hw : w ∈ W') : β w = 0 := by simp [β, hβ₀W' w hw]
    have hβ_bound (y : X) : ‖β y‖ ≤ p i y := by
      change ‖((Cβ'⁻¹ : ℝ) : ℂ) * β₀ y‖ ≤ p i y
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hCβ'_pos.le),
        ← div_eq_inv_mul, div_le_iff₀ hCβ'_pos, mul_comm]
      exact (hCβ y).trans (mul_le_mul_of_nonneg_right (le_max_left Cβ 1) (apply_nonneg _ _))
    have hβ_not : β ∉ dualBounded p (i - 1) ⊔ Submodule.span ℂ (F' : Set (StrongDual ℂ X)) := by
      intro hmem
      apply hβ₀_not
      have h1 := Submodule.smul_mem _ (Cβ' : ℂ) hmem
      have h2 : (Cβ' : ℂ) • β = β₀ := by
        dsimp only [β]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hCβ'_pos.ne', Complex.ofReal_one, one_smul]
      rwa [h2] at h1
    -- Construct v ∈ (F')_⊥ with β v = 1 and p (i - 1) v ≤ 1 / j.
    let j := idxJ n
    have hj_pos : (0 : ℝ) < (j : ℝ) := by dsimp [j, idxJ]; positivity
    have hv_ex : ∃ v : X, (∀ f ∈ F', f v = 0) ∧ β v = 1 ∧ p (i - 1) v ≤ 1 / (j : ℝ) := by
      by_contra hno
      push Not at hno
      let K_F' : Submodule ℂ X := ⨅ f ∈ F', LinearMap.ker f.toLinearMap
      have hK_mem (v : X) : v ∈ K_F' ↔ ∀ f ∈ F', f v = 0 := by
        simp [K_F', Submodule.mem_iInf]
      have hβ_le_on_K (v : K_F') : ‖β v.val‖ ≤ (j : ℝ) * p (i - 1) v.val := by
        by_contra hgt
        push Not at hgt
        have hβv_pos : 0 < ‖β v.val‖ := lt_of_le_of_lt (mul_nonneg hj_pos.le (apply_nonneg _ _)) hgt
        have hβv_ne : β v.val ≠ 0 := norm_pos_iff.mp hβv_pos
        let v' : X := (β v.val)⁻¹ • v.val
        have hv'_F' : ∀ f ∈ F', f v' = 0 := fun f hf ↦ by
          simp [v', map_smul, (hK_mem v.val).mp v.property f hf]
        have hv'_β : β v' = 1 := by simp [v', map_smul, inv_mul_cancel₀ hβv_ne]
        have hv'_p : p (i - 1) v' ≤ 1 / (j : ℝ) := by
          dsimp only [v']
          rw [map_smul_eq_mul, norm_inv, ← div_eq_inv_mul, div_le_div_iff₀ hβv_pos hj_pos]
          linarith
        exact (hno v' hv'_F' hv'_β).not_ge hv'_p
      let βj : K_F' →ₗ[ℂ] ℂ := (((j : ℝ)⁻¹ : ℝ) : ℂ) • (β.toLinearMap.domRestrict K_F')
      have hβj_le (v : K_F') : ‖βj v‖ ≤ p (i - 1) v.val := by
        change ‖(((j : ℝ)⁻¹ : ℝ) : ℂ) * β v.val‖ ≤ p (i - 1) v.val
        rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hj_pos.le),
          ← div_eq_inv_mul, div_le_iff₀ hj_pos, mul_comm]
        exact hβ_le_on_K v
      obtain ⟨γ₀, hγ₀_ext, hγ₀_bound⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm
        K_F' βj (hp.continuous_seminorm (i - 1)) hβj_le
      let γ : StrongDual ℂ X := (j : ℂ) • γ₀
      have hγ_ext (v : K_F') : γ v.val = β v.val := by
        change (j : ℂ) * γ₀ v.val = β v.val
        rw [hγ₀_ext v]
        change (j : ℂ) * ((((j : ℝ)⁻¹ : ℝ) : ℂ) * β v.val) = β v.val
        rw [← mul_assoc]
        have hjc : (j : ℂ) * (((j : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [show (j : ℂ) = ((j : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hj_pos.ne', Complex.ofReal_one]
        rw [hjc, one_mul]
      have hγ_mem : γ ∈ dualBounded p (i - 1) := ⟨(j : ℝ), fun y ↦ by
        change ‖(j : ℂ) * γ₀ y‖ ≤ (j : ℝ) * p (i - 1) y
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hγ₀_bound y) hj_pos.le⟩
      have hdiff_mem : β - γ ∈ Submodule.span ℂ (F' : Set (StrongDual ℂ X)) := by
        apply mem_span_of_ker_le F' (β - γ)
        intro y hy
        have hyK : y ∈ K_F' := (hK_mem y).mpr hy
        change β y - γ y = 0
        rw [hγ_ext ⟨y, hyK⟩]
        exact sub_self _
      have hβ_eq : β = γ + (β - γ) := by abel
      rw [hβ_eq] at hβ_not
      exact hβ_not (Submodule.add_mem_sup hγ_mem hdiff_mem)
    obtain ⟨v, hvF', hvβ, hvp⟩ := hv_ex
    refine ⟨(u, α, v, β), ?_, hαu, hvF' α (Finset.mem_insert_self α F),
      hβW' u (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)), hvβ, hα_bound, hβ_bound, hu_pk, hvp⟩
    intro m
    have hm1W : (prev m).1 ∈ W :=
      Submodule.subset_span (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
    have hm2W : (prev m).2.2.1 ∈ W :=
      Submodule.subset_span (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
    have hf1F : (prev m).2.1 ∈ F :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    have hf2F : (prev m).2.2.2 ∈ F :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
    exact ⟨hu_Ftilde _ (Finset.mem_union_left H hf1F),
      hu_Ftilde _ (Finset.mem_union_left H hf2F),
      hvF' _ (Finset.mem_insert_of_mem hf1F),
      hvF' _ (Finset.mem_insert_of_mem hf2F),
      hαW _ hm1W, hαW _ hm2W,
      hβW' _ (Submodule.mem_sup_left hm1W), hβW' _ (Submodule.mem_sup_left hm2W)⟩
  -- Step 4: run the recursion via `natRecFin`.
  let tStep (n : ℕ) (prev : Fin n → Tuple) : Tuple := (hstep n prev).choose
  let seq (n : ℕ) : Tuple := tStep n (natRecFin tStep n)
  let uSeq (n : ℕ) : X := (seq n).1
  let αSeq (n : ℕ) : StrongDual ℂ X := (seq n).2.1
  let vSeq (n : ℕ) : X := (seq n).2.2.1
  let βSeq (n : ℕ) : StrongDual ℂ X := (seq n).2.2.2
  have hspec (n : ℕ) := (hstep n (natRecFin tStep n)).choose_spec
  have hαu (n : ℕ) : αSeq n (uSeq n) = 1 := (hspec n).2.1
  have hαv (n : ℕ) : αSeq n (vSeq n) = 0 := (hspec n).2.2.1
  have hβu (n : ℕ) : βSeq n (uSeq n) = 0 := (hspec n).2.2.2.1
  have hβv (n : ℕ) : βSeq n (vSeq n) = 1 := (hspec n).2.2.2.2.1
  have hα_bdd (n : ℕ) (y : X) : ‖αSeq n y‖ ≤ (16 / (3 * ε)) * p 0 y := (hspec n).2.2.2.2.2.1 y
  have hβ_bdd (n : ℕ) (y : X) : ‖βSeq n y‖ ≤ p (idxI n) y := (hspec n).2.2.2.2.2.2.1 y
  have hu_bdd (n k : ℕ) (hk : k ≤ n) : p k (uSeq n) ≤ 2 * R k + 1 := (hspec n).2.2.2.2.2.2.2.1 k hk
  have hv_bdd (n : ℕ) : p (idxI n - 1) (vSeq n) ≤ 1 / (idxJ n : ℝ) := (hspec n).2.2.2.2.2.2.2.2
  have hortho {n r : ℕ} (hnr : n ≠ r) :
      αSeq n (uSeq r) = 0 ∧ αSeq n (vSeq r) = 0 ∧ βSeq n (uSeq r) = 0 ∧ βSeq n (vSeq r) = 0 := by
    rcases lt_or_gt_of_ne hnr with hlt | hgt
    · have h := (hspec r).1 ⟨n, hlt⟩
      rw [natRecFin_apply] at h
      exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1⟩
    · have h := (hspec n).1 ⟨r, hgt⟩
      rw [natRecFin_apply] at h
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  -- Step 5: define M and the bounded set B_Q in X ⧸ M.
  let mSeq (n : ℕ) : X := (idxI n : ℂ) • uSeq n + (idxJ n : ℂ) • vSeq n
  let M : Submodule ℂ X := (Submodule.span ℂ (range mSeq)).topologicalClosure
  let zSeq (n : ℕ) : X := (idxJ n : ℂ) • vSeq n
  have hBQ : IsVonNBounded ℂ (M.mkQL '' range zSeq) := by
    apply isVonNBounded_quotient_of_seminorm_lifts p hp_mono hp M zSeq
    intro k
    let Cfin0 : ℝ := ∑ n ∈ Finset.range k, p k (zSeq n)
    refine ⟨max 1 (max ((k : ℝ) * (2 * R k + 1)) Cfin0), fun n ↦ ?_⟩
    by_cases hgt : k < idxI n
    · refine ⟨zSeq n, by rw [sub_self]; exact M.zero_mem, ?_⟩
      have hle : k ≤ idxI n - 1 := by omega
      have h1 : p k (zSeq n) ≤ 1 := by
        dsimp only [zSeq]
        rw [map_smul_eq_mul, Complex.norm_natCast]
        calc
          (idxJ n : ℝ) * p k (vSeq n) ≤ (idxJ n : ℝ) * p (idxI n - 1) (vSeq n) :=
            mul_le_mul_of_nonneg_left (hp_mono hle _) (Nat.cast_nonneg _)
          _ ≤ (idxJ n : ℝ) * (1 / (idxJ n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hv_bdd n) (Nat.cast_nonneg _)
          _ = 1 := by
            have hj : (idxJ n : ℝ) ≠ 0 := by dsimp [idxJ]; positivity
            field_simp [hj]
      exact h1.trans (le_max_left _ _)
    · by_cases hkn : k ≤ n
      · refine ⟨-((idxI n : ℂ) • uSeq n), ?_, ?_⟩
        · have heq : -((idxI n : ℂ) • uSeq n) - zSeq n = -mSeq n := by
            dsimp only [mSeq, zSeq]; abel
          rw [heq]
          exact M.neg_mem (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
        · rw [map_neg_eq_map, map_smul_eq_mul, Complex.norm_natCast]
          have hi_le : (idxI n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show idxI n ≤ k by omega)
          have h1 : (idxI n : ℝ) * p k (uSeq n) ≤ (k : ℝ) * (2 * R k + 1) :=
            mul_le_mul hi_le (hu_bdd n k hkn) (apply_nonneg _ _) (Nat.cast_nonneg k)
          exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · refine ⟨zSeq n, by rw [sub_self]; exact M.zero_mem, ?_⟩
        have hlt : n < k := by omega
        have h1 : p k (zSeq n) ≤ Cfin0 :=
          Finset.single_le_sum (fun m _ ↦ apply_nonneg (p k) (zSeq m)) (Finset.mem_range.mpr hlt)
        exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 6: lift B_Q to a bounded set A ⊂ X and derive a contradiction via φ_n.
  obtain ⟨A, hA_bdd, hA_cov⟩ := hLift M isClosed_closure (M.mkQL '' range zSeq) hBQ
  have hw_ex (n : ℕ) : ∃ w ∈ A, w - zSeq n ∈ M := by
    obtain ⟨w, hwA, hwm⟩ := hA_cov ⟨zSeq n, ⟨n, rfl⟩, rfl⟩
    have hsub : M.mkQL (w - zSeq n) = 0 := by rw [map_sub, hwm, sub_self]
    exact ⟨w, hwA, (Submodule.Quotient.mk_eq_zero M).mp hsub⟩
  choose wSeq hwSeq_A hwSeq_M using hw_ex
  have hD_ex (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ A, p k y ≤ D := by
    obtain ⟨D, hDpos, hD⟩ := (hp.isVonNBounded_iff_seminorm_bounded.mp hA_bdd) k
    exact ⟨D, hDpos.le, fun y hy ↦ (hD y hy).le⟩
  choose D hD_nonneg hD_bound using hD_ex
  have hineq (n : ℕ) : (1 : ℝ) ≤ (16 * D 0) / (3 * ε * (idxI n : ℝ)) + D (idxI n) / (idxJ n : ℝ) := by
    let φ : StrongDual ℂ X := (idxJ n : ℂ) • αSeq n - (idxI n : ℂ) • βSeq n
    have hφ_m (r : ℕ) : φ (mSeq r) = 0 := by
      change (idxJ n : ℂ) * αSeq n (mSeq r) - (idxI n : ℂ) * βSeq n (mSeq r) = 0
      dsimp only [mSeq]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      by_cases hnr : n = r
      · subst hnr
        rw [hαu, hαv, hβu, hβv]
        ring
      · obtain ⟨h1, h2, h3, h4⟩ := hortho hnr
        rw [h1, h2, h3, h4]
        ring
    have hφ_M : ∀ x ∈ M, φ x = 0 := by
      have hspan : Submodule.span ℂ (range mSeq) ≤ LinearMap.ker φ.toLinearMap :=
        Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hφ_m r)
      have hcl : M ≤ LinearMap.ker φ.toLinearMap :=
        Submodule.topologicalClosure_minimal _ hspan φ.isClosed_ker
      exact fun x hx ↦ hcl hx
    have hφ_w : φ (wSeq n) = -((idxI n : ℂ) * (idxJ n : ℂ)) := by
      have hdiff : φ (wSeq n - zSeq n) = 0 := hφ_M _ (hwSeq_M n)
      rw [map_sub] at hdiff
      rw [sub_eq_zero.mp hdiff]
      change (idxJ n : ℂ) * αSeq n ((idxJ n : ℂ) • vSeq n) -
        (idxI n : ℂ) * βSeq n ((idxJ n : ℂ) • vSeq n) = _
      rw [map_smul, map_smul, hαv, hβv]
      ring
    have hnorm_lhs : ‖φ (wSeq n)‖ = (idxI n : ℝ) * (idxJ n : ℝ) := by
      rw [hφ_w, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hnorm_rhs : ‖φ (wSeq n)‖ ≤
        (idxJ n : ℝ) * ((16 / (3 * ε)) * D 0) + (idxI n : ℝ) * D (idxI n) := by
      change ‖(idxJ n : ℂ) * αSeq n (wSeq n) - (idxI n : ℂ) * βSeq n (wSeq n)‖ ≤ _
      calc
        ‖(idxJ n : ℂ) * αSeq n (wSeq n) - (idxI n : ℂ) * βSeq n (wSeq n)‖
            ≤ ‖(idxJ n : ℂ) * αSeq n (wSeq n)‖ + ‖(idxI n : ℂ) * βSeq n (wSeq n)‖ := norm_sub_le _ _
        _ = (idxJ n : ℝ) * ‖αSeq n (wSeq n)‖ + (idxI n : ℝ) * ‖βSeq n (wSeq n)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ (idxJ n : ℝ) * ((16 / (3 * ε)) * p 0 (wSeq n)) + (idxI n : ℝ) * p (idxI n) (wSeq n) :=
            add_le_add (mul_le_mul_of_nonneg_left (hα_bdd n _) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left (hβ_bdd n _) (Nat.cast_nonneg _))
        _ ≤ (idxJ n : ℝ) * ((16 / (3 * ε)) * D 0) + (idxI n : ℝ) * D (idxI n) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD_bound 0 _ (hwSeq_A n))
                (by positivity)) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left (hD_bound (idxI n) _ (hwSeq_A n)) (Nat.cast_nonneg _))
    rw [hnorm_lhs] at hnorm_rhs
    have hi_pos : (0 : ℝ) < (idxI n : ℝ) := by dsimp [idxI]; positivity
    have hj_pos : (0 : ℝ) < (idxJ n : ℝ) := by dsimp [idxJ]; positivity
    have hij_pos : (0 : ℝ) < (idxI n : ℝ) * (idxJ n : ℝ) := mul_pos hi_pos hj_pos
    have hdiv := div_le_div_of_nonneg_right hnorm_rhs hij_pos.le
    rw [div_self hij_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hi_pos.ne', hj_pos.ne', hε.ne']
  -- Choose i₀ large enough so 16 D 0 / (3 ε (i₀ + 1)) < 1 / 2, then j₀ so D (i₀ + 1) / (j₀ + 1) < 1 / 2.
  obtain ⟨i₀, hi₀⟩ := exists_nat_gt ((32 * D 0) / (3 * ε))
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (2 * D (i₀ + 1))
  let n₀ := Nat.pair i₀ j₀
  have h1 := hineq n₀
  have hi_eq : idxI n₀ = i₀ + 1 := by simp [idxI, n₀]
  have hj_eq : idxJ n₀ = j₀ + 1 := by simp [idxJ, n₀]
  rw [hi_eq, hj_eq] at h1
  have hterm1 : (16 * D 0) / (3 * ε * ((i₀ + 1 : ℕ) : ℝ)) < 1 / 2 := by
    have hpos : (0 : ℝ) < 3 * ε * ((i₀ + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hpos two_pos]
    have hi₀' : (32 * D 0) / (3 * ε) < ((i₀ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp hi₀'
    linarith
  have hterm2 : D (i₀ + 1) / ((j₀ + 1 : ℕ) : ℝ) < 1 / 2 := by
    have hpos : (0 : ℝ) < ((j₀ + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hpos two_pos]
    push_cast
    linarith
  linarith

/-- Case 2 of Branch B: if every bounded set is `p₀`-precompact, yet no `{p m ≤ 1}` is
`p₀`-precompact, we construct a closed subspace whose quotient fails bounded lifting. -/
private theorem frechet_case2_contradiction
    (p : ℕ → Seminorm ℂ X) (hp_mono : Monotone p) (hp : WithSeminorms p)
    (hU_ntb : ∀ m : ℕ, ¬ @TotallyBounded X (p 0).toSeminormedAddCommGroup.toUniformSpace {x | p m x ≤ 1})
    (hMontel0 : ∀ A : Set X, IsVonNBounded ℂ A →
      @TotallyBounded X (p 0).toSeminormedAddCommGroup.toUniformSpace A)
    (hLift : ∀ M : Submodule ℂ X, IsClosed (M : Set X) → LiftsBoundedSets M.mkQL) :
    False := by
  classical
  -- Step 1: quantitative non-precompactness radius ε m for each unit ball U_m.
  choose ε hε hno_net using fun m : ℕ ↦
    exists_pos_no_finset_net_of_not_totallyBounded (p 0) (hU_ntb m)
  -- Lemma 1 (quantitative): on any finite intersection of kernels of E₀-functionals,
  -- U_m still contains a vector with p₀ u ≥ ε m / 12.
  have hlemma1 (m : ℕ) (F : Finset (StrongDual ℂ X)) (hF : ∀ f ∈ F, f ∈ dualBounded p 0) :
      ∃ u : X, (∀ f ∈ F, f u = 0) ∧ p m u ≤ 1 ∧ ε m / 12 ≤ p 0 u := by
    by_contra hno
    push Not at hno
    let Tmap : X →L[ℂ] (F → ℂ) := ContinuousLinearMap.pi fun f : F ↦ f.val
    obtain ⟨Sec, hTS⟩ := exists_rightInverse_finset F
    have hopen : IsOpen {y : LinearMap.range Tmap.toLinearMap | p m (Sec y) < 1 ∧ p 0 (Sec y) < ε m / 4} :=
      (isOpen_lt ((hp.continuous_seminorm m).comp Sec.continuous) continuous_const).inter
        (isOpen_lt ((hp.continuous_seminorm 0).comp Sec.continuous) continuous_const)
    have hmem0 : {y : LinearMap.range Tmap.toLinearMap | p m (Sec y) < 1 ∧ p 0 (Sec y) < ε m / 4} ∈ 𝓝 0 :=
      hopen.mem_nhds ⟨by rw [map_zero, map_zero]; exact one_pos,
        by rw [map_zero, map_zero]; exact div_pos (hε m) four_pos⟩
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp hmem0
    -- Tmap '' U_m is bounded in finite-dimensional (F → ℂ).
    have hTU_bdd : IsBounded (Tmap '' {x | p m x ≤ 1}) := by
      rw [isBounded_iff_forall_norm_le]
      choose Cf hCf using fun f : F ↦ hF f.val f.property
      let Cmax : ℝ := ∑ f : F, max (Cf f) 0
      refine ⟨Cmax, ?_⟩
      rintro _ ⟨x, hxU, rfl⟩
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)]
      intro f
      have h1 : ‖f.val x‖ ≤ max (Cf f) 0 := by
        calc
          ‖f.val x‖ ≤ Cf f * p 0 x := hCf f x
          _ ≤ max (Cf f) 0 * p m x :=
            mul_le_mul (le_max_left _ _) (hp_mono (Nat.zero_le m) x) (apply_nonneg _ _) (le_max_right _ _)
          _ ≤ max (Cf f) 0 * 1 := mul_le_mul_of_nonneg_left hxU (le_max_right _ _)
          _ = max (Cf f) 0 := mul_one _
      exact h1.trans (Finset.single_le_sum (fun g _ ↦ le_max_right (Cf g) 0) (Finset.mem_univ f))
    have : ProperSpace (F → ℂ) := FiniteDimensional.proper ℂ (F → ℂ)
    have hTU_tb : TotallyBounded (Tmap '' {x | p m x ≤ 1}) :=
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hTU_bdd.closure⟩).totallyBounded.subset subset_closure
    obtain ⟨C0, hC0_fin, hC0_cov⟩ := Metric.totallyBounded_iff.mp hTU_tb (η / 2) (half_pos hη)
    let Cact : Set (F → ℂ) := {c ∈ C0 | ∃ x : X, p m x ≤ 1 ∧ Tmap x ∈ Metric.ball c (η / 2)}
    have hCact_fin : Cact.Finite := hC0_fin.subset fun _ hc ↦ hc.1
    choose pre hpreU hpreBall using fun c : Cact ↦ c.property.2
    have : Fintype Cact := hCact_fin.fintype
    let A : Finset X := Finset.univ.image pre
    obtain ⟨x, hxU, hxsep⟩ := hno_net m A (fun a ha ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
      exact hpreU c)
    obtain ⟨c₀, hc₀C0, hxc₀⟩ := mem_iUnion₂.mp (hC0_cov ⟨x, hxU, rfl⟩)
    have hc₀act : c₀ ∈ Cact := ⟨hc₀C0, x, hxU, hxc₀⟩
    let a : X := pre ⟨c₀, hc₀act⟩
    have haA : a ∈ A := Finset.mem_image_of_mem pre (Finset.mem_univ (⟨c₀, hc₀act⟩ : Cact))
    have haU : p m a ≤ 1 := hpreU ⟨c₀, hc₀act⟩
    have haBall : Tmap a ∈ Metric.ball c₀ (η / 2) := hpreBall ⟨c₀, hc₀act⟩
    have hTdiff : ‖Tmap (x - a)‖ < η := by
      rw [map_sub]
      have h1 : dist (Tmap x) c₀ < η / 2 := Metric.mem_ball.mp hxc₀
      have h2 : dist (Tmap a) c₀ < η / 2 := Metric.mem_ball.mp haBall
      have htri : dist (Tmap x) (Tmap a) < η :=
        (dist_triangle_right _ _ c₀).trans_lt (by linarith)
      simpa [dist_eq_norm] using htri
    let ydiff : LinearMap.range Tmap.toLinearMap := ⟨Tmap (x - a), ⟨x - a, rfl⟩⟩
    have hS_bd := hη_ball (show ydiff ∈ Metric.ball 0 η by simpa [Metric.mem_ball, dist_zero_right, ydiff] using hTdiff)
    let u : X := (x - a) - Sec ydiff
    have hu_F : ∀ f ∈ F, f u = 0 := fun f hf ↦ by
      have hTu : Tmap u = 0 := by rw [map_sub, hTS ydiff]; exact sub_self _
      exact congrFun hTu ⟨f, hf⟩
    have hu_pm : p m u ≤ 3 := by
      calc
        p m u ≤ p m (x - a) + p m (Sec ydiff) := map_sub_le_add (p m) _ _
        _ ≤ (p m x + p m a) + 1 := add_le_add (map_sub_le_add (p m) _ _) hS_bd.1.le
        _ ≤ (1 + 1) + 1 := add_le_add (add_le_add hxU haU) le_rfl
        _ = 3 := by norm_num
    have hu_p0 : p 0 u < ε m / 4 := by
      have h1 : p m ((1 / 3 : ℂ) • u) ≤ 1 := by
        rw [map_smul_eq_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
        linarith
      have h2 := hno ((1 / 3 : ℂ) • u) (fun f hf ↦ by simp [map_smul, hu_F f hf]) h1
      rw [map_smul_eq_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num] at h2
      linarith
    have hxa_lt : p 0 (x - a) < ε m := by
      have heq : x - a = u + Sec ydiff := by simp [u]
      rw [heq]
      have htri := map_add_le_add (p 0) u (Sec ydiff)
      linarith [hS_bd.2, hε m]
    exact (hxsep a haA).not_gt hxa_lt
  -- Step 2: construct biorthogonal (u_n, α_n) via natRecFin, indexed by n.unpair = (i, j).
  let δ (m : ℕ) : ℝ := ε m / 32
  have hδ_pos (m : ℕ) : 0 < δ m := by dsimp [δ]; linarith [hε m]
  let Pair := X × StrongDual ℂ X
  have hstep (n : ℕ) (prev : Fin n → Pair) :
      ∃ t : Pair,
        ((∀ m : Fin n, (prev m).2 ∈ dualBounded p 0) →
          (∀ m : Fin n, (prev m).2 t.1 = 0 ∧ t.2 (prev m).1 = 0) ∧
          t.2 t.1 = (δ n.unpair.1 : ℂ) ∧
          (∀ y : X, ‖t.2 y‖ ≤ p 0 y) ∧
          p n.unpair.1 t.1 ≤ 1) ∧
        t.2 ∈ dualBounded p 0 := by
    by_cases hprev : ∀ m : Fin n, (prev m).2 ∈ dualBounded p 0
    · let Wset : Finset X := Finset.univ.image (fun m : Fin n ↦ (prev m).1)
      let W : Submodule ℂ X := Submodule.span ℂ (Wset : Set X)
      have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ Wset.finite_toSet
      let F : Finset (StrongDual ℂ X) := Finset.univ.image (fun m : Fin n ↦ (prev m).2)
      obtain ⟨H, hH_bdd, hH_norm⟩ :=
        exists_norming_finset_on_finiteDimensional (p 0) (hp.continuous_seminorm 0) W
      have hFH_E0 : ∀ f ∈ F ∪ H, f ∈ dualBounded p 0 := fun f hf ↦ by
        rcases Finset.mem_union.mp hf with hfF | hfH
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hfF
          exact hprev m
        · exact ⟨1, fun y ↦ by simpa using hH_bdd f hfH y⟩
      obtain ⟨u, huFH, hu_pm, hu_p0⟩ := hlemma1 n.unpair.1 (F ∪ H) hFH_E0
      have hu_dist (w : X) (hw : w ∈ W) : δ n.unpair.1 ≤ p 0 (u - w) := by
        have hH_w : (3 / 4 : ℝ) * p 0 w ≤ p 0 (u - w) :=
          hH_norm w hw u fun h hh ↦ huFH h (Finset.mem_union_right F hh)
        have htri : p 0 u ≤ p 0 (u - w) + p 0 w := by
          calc p 0 u = p 0 ((u - w) + w) := by rw [sub_add_cancel]
            _ ≤ p 0 (u - w) + p 0 w := map_add_le_add (p 0) _ _
        have hεpos := hε n.unpair.1
        dsimp only [δ]
        by_cases hhalf : p 0 w ≤ p 0 u / 2 <;> linarith
      obtain ⟨α, hαW, hαu, hα_bdd⟩ :=
        exists_dual_sep_submodule (p 0) (hp.continuous_seminorm 0) W u (hδ_pos n.unpair.1) hu_dist
      refine ⟨(u, α), fun _ ↦ ⟨fun m ↦ ?_, hαu, hα_bdd, hu_pm⟩, ⟨1, fun y ↦ by simpa using hα_bdd y⟩⟩
      exact ⟨huFH _ (Finset.mem_union_left H (Finset.mem_image_of_mem _ (Finset.mem_univ m))),
        hαW _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ m)))⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hprev, Submodule.zero_mem _⟩
  let tStep (n : ℕ) (prev : Fin n → Pair) : Pair := (hstep n prev).choose
  let seq (n : ℕ) : Pair := tStep n (natRecFin tStep n)
  let uSeq (n : ℕ) : X := (seq n).1
  let αSeq (n : ℕ) : StrongDual ℂ X := (seq n).2
  have hα_E0 (n : ℕ) : αSeq n ∈ dualBounded p 0 := (hstep n (natRecFin tStep n)).choose_spec.2
  have hspec (n : ℕ) :=
    (hstep n (natRecFin tStep n)).choose_spec.1 (fun m ↦ by rw [natRecFin_apply]; exact hα_E0 m.val)
  have hαu_diag (n : ℕ) : αSeq n (uSeq n) = (δ n.unpair.1 : ℂ) := (hspec n).2.1
  have hα_bdd (n : ℕ) (y : X) : ‖αSeq n y‖ ≤ p 0 y := (hspec n).2.2.1 y
  have hu_pm (n : ℕ) : p n.unpair.1 (uSeq n) ≤ 1 := (hspec n).2.2.2
  have hortho {n r : ℕ} (hnr : n ≠ r) : αSeq n (uSeq r) = 0 := by
    rcases lt_or_gt_of_ne hnr with hlt | hgt
    · have h := (hspec r).1 ⟨n, hlt⟩
      rw [natRecFin_apply] at h
      exact h.1
    · have h := (hspec n).1 ⟨r, hgt⟩
      rw [natRecFin_apply] at h
      exact h.2
  -- Step 3: form the summed functionals φ j = ∑' i, (1/2)^i α (pair i j) ∈ E₀.
  have hterm_summable (j : ℕ) (y : X) :
      Summable (fun i : ℕ ↦ (((1 / 2 : ℝ) ^ i : ℝ) : ℂ) * αSeq (Nat.pair i j) y) := by
    apply Summable.of_norm
    refine ((summable_geometric_two).mul_right (p 0 y)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := pow_nonneg (by norm_num) i
    rw [norm_mul, Complex.norm_of_nonneg hpow_nonneg]
    exact mul_le_mul_of_nonneg_left (hα_bdd _ y) hpow_nonneg
  let φFun (j : ℕ) (y : X) : ℂ := ∑' i : ℕ, (((1 / 2 : ℝ) ^ i : ℝ) : ℂ) * αSeq (Nat.pair i j) y
  have hφ_bound (j : ℕ) (y : X) : ‖φFun j y‖ ≤ 2 * p 0 y := by
    have hnorm : Summable (fun i : ℕ ↦ ‖(((1 / 2 : ℝ) ^ i : ℝ) : ℂ) * αSeq (Nat.pair i j) y‖) :=
      (hterm_summable j y).norm
    calc
      ‖φFun j y‖ ≤ ∑' i : ℕ, ‖(((1 / 2 : ℝ) ^ i : ℝ) : ℂ) * αSeq (Nat.pair i j) y‖ :=
        norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i * p 0 y :=
        hnorm.tsum_le_tsum (fun i ↦ by
          have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := pow_nonneg (by norm_num) i
          rw [norm_mul, Complex.norm_of_nonneg hpow_nonneg]
          exact mul_le_mul_of_nonneg_left (hα_bdd _ y) hpow_nonneg)
          (summable_geometric_two.mul_right (p 0 y))
      _ = 2 * p 0 y := by rw [tsum_mul_right, tsum_geometric_two]
  let φLin (j : ℕ) : X →ₗ[ℂ] ℂ :=
    { toFun := φFun j
      map_add' x y := by
        dsimp only [φFun]
        simp_rw [map_add, mul_add]
        exact (hterm_summable j x).tsum_add (hterm_summable j y)
      map_smul' c x := by
        dsimp only [φFun]
        simp_rw [map_smul, smul_eq_mul, mul_left_comm _ c]
        exact tsum_mul_left }
  let φ (j : ℕ) : StrongDual ℂ X :=
    ⟨φLin j, (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp (φLin j) fun _ ↦
      Seminorm.continuous_of_le (q := (2 : NNReal) • p 0)
        ((hp.continuous_seminorm 0).const_smul 2) fun y ↦ hφ_bound j y⟩
  -- Step 4: rescale w i j = (2^i * (δ i)⁻¹) • uSeq (pair i j).
  let w (i j : ℕ) : X := (((2 : ℝ) ^ i * (δ i)⁻¹ : ℝ) : ℂ) • uSeq (Nat.pair i j)
  have hφ_w (r i j : ℕ) : φ r (w i j) = if r = j then 1 else 0 := by
    change ∑' k : ℕ, (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
      αSeq (Nat.pair k r) ((((2 : ℝ) ^ i * (δ i)⁻¹ : ℝ) : ℂ) • uSeq (Nat.pair i j)) = _
    by_cases hrj : r = j
    · subst hrj
      rw [ite_eq_left rfl, tsum_eq_single i]
      · rw [map_smul, smul_eq_mul, hαu_diag, Nat.unpair_pair, ← mul_assoc, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul]
        have h1 : (1 / 2 : ℝ) ^ i * ((2 : ℝ) ^ i * (δ i)⁻¹) * δ i = 1 := by
          rw [one_div, inv_pow]
          field_simp [(hδ_pos i).ne']
        rw [h1, Complex.ofReal_one]
      · intro k hki
        have hne : Nat.pair k r ≠ Nat.pair i r := fun heq ↦ hki (by
          have := congrArg (fun m ↦ m.unpair.1) heq
          simpa using this)
        rw [map_smul, smul_eq_mul, hortho hne, mul_zero, mul_zero]
    · rw [ite_eq_right hrj]
      have hz (k : ℕ) : (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) *
          αSeq (Nat.pair k r) ((((2 : ℝ) ^ i * (δ i)⁻¹ : ℝ) : ℂ) • uSeq (Nat.pair i j)) = 0 := by
        have hne : Nat.pair k r ≠ Nat.pair i j := fun heq ↦ hrj (by
          have := congrArg (fun m ↦ m.unpair.2) heq
          simpa using this)
        rw [map_smul, smul_eq_mul, hortho hne, mul_zero, mul_zero]
      simp_rw [hz]
      exact tsum_zero
  have hw_pk (k j : ℕ) : p k (w k j) ≤ (2 : ℝ) ^ k * (δ k)⁻¹ := by
    dsimp only [w]
    have hcoeff_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k * (δ k)⁻¹ :=
      mul_nonneg (pow_nonneg (by norm_num) k) (inv_nonneg.mpr (hδ_pos k).le)
    rw [map_smul_eq_mul, Complex.norm_of_nonneg hcoeff_nonneg]
    have h1 : p k (uSeq (Nat.pair k j)) ≤ 1 := by
      have := hu_pm (Nat.pair k j)
      simpa using this
    calc
      (2 : ℝ) ^ k * (δ k)⁻¹ * p k (uSeq (Nat.pair k j)) ≤ (2 : ℝ) ^ k * (δ k)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 hcoeff_nonneg
      _ = (2 : ℝ) ^ k * (δ k)⁻¹ := mul_one _
  -- Step 5: define M and B_Q = M.mkQL '' range (w 0).
  let M : Submodule ℂ X :=
    (Submodule.span ℂ {x : X | ∃ i j : ℕ, x = w i j - w (i + 1) j}).topologicalClosure
  have hw_diff_mem (k j : ℕ) : w k j - w 0 j ∈ M := by
    have ht : w 0 j - w k j = ∑ i ∈ Finset.range k, (w i j - w (i + 1) j) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        abel
    have hmem : w 0 j - w k j ∈ M := by
      rw [ht]
      exact Submodule.sum_mem M fun i _ ↦
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, j, rfl⟩)
    simpa only [neg_sub] using M.neg_mem hmem
  have hBQ : IsVonNBounded ℂ (M.mkQL '' range (w 0)) := by
    apply isVonNBounded_quotient_of_seminorm_lifts p hp_mono hp M (w 0)
    intro k
    exact ⟨(2 : ℝ) ^ k * (δ k)⁻¹, fun j ↦ ⟨w k j, hw_diff_mem k j, hw_pk k j⟩⟩
  have hφ_M (r : ℕ) : ∀ x ∈ M, φ r x = 0 := by
    have hspan : Submodule.span ℂ {x : X | ∃ i j : ℕ, x = w i j - w (i + 1) j} ≤
        LinearMap.ker (φ r).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, j, rfl⟩
      change φ r (w i j - w (i + 1) j) = 0
      rw [map_sub, hφ_w, hφ_w, sub_self]
    exact fun x hx ↦ Submodule.topologicalClosure_minimal _ hspan (φ r).isClosed_ker hx
  -- Step 6: lift B_Q to a bounded set A ⊂ X; A is p₀-totally bounded, contradicting separation!
  obtain ⟨A, hA_bdd, hA_cov⟩ := hLift M isClosed_closure (M.mkQL '' range (w 0)) hBQ
  have ha_ex (j : ℕ) : ∃ a ∈ A, a - w 0 j ∈ M := by
    obtain ⟨a, haA, ham⟩ := hA_cov ⟨w 0 j, ⟨j, rfl⟩, rfl⟩
    have hsub : M.mkQL (a - w 0 j) = 0 := by rw [map_sub, ham, sub_self]
    exact ⟨a, haA, (Submodule.Quotient.mk_eq_zero M).mp hsub⟩
  choose aSeq haSeq_A haSeq_M using ha_ex
  have ha_sep {j j' : ℕ} (hjj' : j ≠ j') : (1 / 2 : ℝ) ≤ p 0 (aSeq j - aSeq j') := by
    have h1 : φ j (aSeq j - aSeq j') = 1 := by
      have hja : φ j (aSeq j) = 1 := by
        have h0 := hφ_M j _ (haSeq_M j)
        rw [map_sub, hφ_w, ite_eq_left rfl] at h0
        exact sub_eq_zero.mp h0
      have hj'a : φ j (aSeq j') = 0 := by
        have h0 := hφ_M j _ (haSeq_M j')
        rw [map_sub, hφ_w, ite_eq_right hjj', sub_zero] at h0
        exact h0
      rw [map_sub, hja, hj'a, sub_zero]
    have h2 := hφ_bound j (aSeq j - aSeq j')
    change ‖φ j (aSeq j - aSeq j')‖ ≤ 2 * p 0 (aSeq j - aSeq j') at h2
    rw [h1, norm_one] at h2
    linarith
  have hA_tb := hMontel0 A hA_bdd
  let : SeminormedAddCommGroup X := (p 0).toSeminormedAddCommGroup
  obtain ⟨centers, hcenters_fin, hcenters_cov⟩ := Metric.totallyBounded_iff.mp hA_tb (1 / 4) (by norm_num)
  have : Finite centers := hcenters_fin.to_subtype
  have hpick (j : ℕ) : ∃ c : centers, p 0 (aSeq j - c.val) < 1 / 4 := by
    obtain ⟨c, hc, hball⟩ := mem_iUnion₂.mp (hcenters_cov (haSeq_A j))
    rw [← (p 0).ball_eq_metric, Seminorm.mem_ball] at hball
    exact ⟨⟨c, hc⟩, hball⟩
  choose cOf hcOf using hpick
  obtain ⟨j, j', hjj', hcj⟩ := Finite.exists_ne_map_eq_of_infinite cOf
  have htri : p 0 (aSeq j - aSeq j') < 1 / 2 := by
    have heq : aSeq j - aSeq j' = (aSeq j - (cOf j).val) - (aSeq j' - (cOf j).val) := by abel
    rw [heq]
    have h1 := hcOf j
    have h2 : p 0 (aSeq j' - (cOf j).val) < 1 / 4 := hcj ▸ hcOf j'
    have h3 := map_sub_le_add (p 0) (aSeq j - (cOf j).val) (aSeq j' - (cOf j).val)
    linarith
  linarith [ha_sep hjj']

end BranchB

end ValdiviaClassification

section QuotientDual

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] [PolynormableSpace ℂ X]

/-- Paper: Lemma 7.2.1.3, p. 316. Pullback along the quotient embeds the weak dual
and has image the continuous functionals vanishing on the closed subspace. -/
theorem quotientDual_weakEmbedding (M : Submodule ℂ X) (hM : IsClosed (M : Set X)) :
    let pull := fun l : WeakDual ℂ (X ⧸ M) ↦ StrongDual.toWeakDual (l.toStrongDual.comp M.mkQL)
    IsEmbedding pull ∧ range pull = {l | ∀ x ∈ M, l x = 0} := by
  dsimp only
  constructor
  · have he : IsEmbedding (fun l : WeakDual ℂ (X ⧸ M) ↦ (l : (X ⧸ M) → ℂ)) :=
      WeakBilin.isEmbedding (B := topDualPairing ℂ (X ⧸ M)) ContinuousLinearMap.coe_injective
    have hπ := M.mkQ_surjective.isEmbedding_comp (X := ℂ) M.mkQ
    apply Topology.IsEmbedding.of_comp (g := fun l : WeakDual ℂ X ↦ (l : X → ℂ))
      (WeakDual.continuous_of_continuous_eval fun x ↦ WeakDual.eval_continuous (M.mkQ x))
      WeakDual.coeFn_continuous
    exact hπ.comp he
  · ext l
    constructor
    · rintro ⟨v, rfl⟩ x hx
      change v (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero]
    · intro h
      refine ⟨StrongDual.toWeakDual (M.liftQL l.toStrongDual (fun x hx ↦ h x hx)), ?_⟩
      exact DFunLike.ext _ _ fun _ ↦ rfl

/-- Paper: Lemma 7.2.1.3, p. 316. The image of the quotient adjoint in the
strong dual consists precisely of the functionals vanishing on the subspace. -/
theorem quotientDual_strongRange (M : Submodule ℂ X) (hM : IsClosed (M : Set X)) :
    range (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ M.mkQL) =
      {l : StrongDual ℂ X | ∀ x ∈ M, l x = 0} := by
  exact (quotientDual_weakEmbedding M hM).2

/-- Paper: Lemma 7.2.1.3(1), p. 316. For a nuclear Fréchet space the quotient adjoint
is a topological embedding for the strong dual topologies. The separate theorem
`quotientDual_strongRange` identifies its image with the annihilator of the closed subspace. -/
theorem quotientDual_strongEmbedding_of_nuclear (M : Submodule ℂ X) (hM : IsClosed (M : Set X))
    (hN : IsNuclearTVS X) (hF : IsFrechetTVS X) :
    IsEmbedding (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ M.mkQL) := by
  -- Lift the compact closure of each bounded set in the nuclear Fréchet quotient.
  have hlift : LiftsBoundedSets M.mkQL := by
    let : T0Space X := inferInstance
    let : IsClosed (M : Set X) := hM
    let : PolynormableSpace ℂ (X ⧸ M) := polynormableSpace_quotient M
    have hNQ := isNuclearTVS_quotient hN M
    obtain ⟨_, _, _, hcompleteQ⟩ := isFrechetTVS_quotient hF M hM
    obtain ⟨_, _, hmetr, hcomplete⟩ := hF
    let : MetrizableSpace X := hmetr
    let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
    let : CompleteSpace X := hcomplete
    let : (uniformity X).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
    let := UniformSpace.metricSpace X
    let : UniformSpace (X ⧸ M) := IsTopologicalAddGroup.rightUniformSpace (X ⧸ M)
    let : IsUniformAddGroup (X ⧸ M) := isUniformAddGroup_of_addCommGroup
    let : CompleteSpace (X ⧸ M) := hcompleteQ
    intro B hB
    have htotal := (isPrecompactInCompletion_iff_totallyBounded B).mp
      (isPrecompactInCompletion_of_isNuclearTVS (X ⧸ M) hNQ hB)
    obtain ⟨A, hA, himage⟩ := exists_isCompact_image_eq_of_isOpenQuotientMap
      M.isOpenQuotientMap_mkQL (htotal.closure.isCompact_of_isClosed isClosed_closure)
    exact ⟨A, hA.isVonNBounded ℂ, himage.symm ▸ subset_closure⟩
  let pull : StrongDual ℂ (X ⧸ M) →L[ℂ] StrongDual ℂ X :=
    ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ M.mkQL
  have hind : IsUniformInducing pull := by
    constructor
    refine le_antisymm ?_ pull.uniformContinuous.le_comap
    have hX := (ContinuousLinearMap.hasBasis_nhds_zero
      (σ := RingHom.id ℂ) («E» := X) (F := ℂ)).uniformity_of_nhds_zero
    have hQ := (ContinuousLinearMap.hasBasis_nhds_zero
      (σ := RingHom.id ℂ) («E» := X ⧸ M) (F := ℂ)).uniformity_of_nhds_zero
    refine ((hX.comap (Prod.map pull pull)).le_basis_iff hQ).mpr ?_
    rintro ⟨B, U⟩ ⟨hB, hU⟩
    obtain ⟨A, hA, hcover⟩ := hlift B hB
    refine ⟨(A, U), ⟨hA, hU⟩, ?_⟩
    intro p hp
    change ∀ x ∈ A, (pull p.2 - pull p.1) x ∈ U at hp
    change ∀ y ∈ B, (p.2 - p.1) y ∈ U
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hcover hy
    exact hp x hx
  refine ⟨hind.isInducing, ?_⟩
  intro f g hfg
  ext y
  obtain ⟨x, rfl⟩ := M.mkQ_surjective y
  exact congrArg (fun l : StrongDual ℂ X ↦ l x) hfg

/-- Paper: Lemma 7.2.1.3(2), p. 316. For a Hilbert space the quotient adjoint
is a topological embedding for the strong dual topologies. The separate theorem
`quotientDual_strongRange` identifies its image with the annihilator of the closed subspace. -/
theorem quotientDual_strongEmbedding_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    IsEmbedding (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ M.mkQL) := by
  have : CompleteSpace M := hM.completeSpace_coe
  let s : (H ⧸ M) →L[ℂ] H :=
    Mᗮ.subtypeL.comp M.quotientEquivOrthogonal.toLinearIsometry.toContinuousLinearMap
  let r := ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ s
  apply Topology.IsEmbedding.of_leftInverse (f := r) _ r.continuous
    (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ M.mkQL).continuous
  intro φ
  ext x
  change φ (M.mkQ ((M.quotientEquivOrthogonal x : Mᗮ) : H)) = φ x
  congr 1
  exact (M.quotientEquivOrthogonal_symm_eq_mk _ (M.quotientEquivOrthogonal x).property).symm.trans
    (M.quotientEquivOrthogonal.symm_apply_apply x)

/-- Paper: Remark 7.2.1.4, p. 317. In a totally reflexive Fréchet space, a
strong embedding of the quotient adjoint implies bounded lifting for the quotient. -/
theorem liftsBoundedSets_of_quotientDual_strongEmbedding (hF : IsFrechetTVS X)
    (hR : ∀ (N : Submodule ℂ X), IsClosed (N : Set X) →
      ∃ e : (X ⧸ N) ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (X ⧸ N)),
        ∀ x l, e x l = l x)
    (M : Submodule ℂ X) (hM : IsClosed (M : Set X))
    (h : IsEmbedding (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ M.mkQL)) :
    LiftsBoundedSets M.mkQL := by
  clear hF
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  let : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  let : IsClosed (M : Set X) := hM
  let : UniformSpace (X ⧸ M) := IsTopologicalAddGroup.rightUniformSpace (X ⧸ M)
  let : IsUniformAddGroup (X ⧸ M) := isUniformAddGroup_of_addCommGroup
  let : PolynormableSpace ℂ (StrongDual ℂ X) :=
    uniformConvergenceCLM_polynormable (F := ℂ) {B : Set X | IsVonNBounded ℂ B}
      (fun _ h ↦ h) (by rw [sUnion_isVonNBounded_eq_univ, Submodule.span_univ]; simp)
  -- Total reflexivity at the zero subspace represents every bidual functional on X.
  have represent (ψ : StrongDual ℂ (StrongDual ℂ X)) : ∃ x : X, ∀ l : StrongDual ℂ X, l x = ψ l := by
    let N : Submodule ℂ X := ⊥
    let j : (X ⧸ N) ≃L[ℂ] X :=
      { N.quotEquivOfEqBot rfl with
        continuous_toFun := N.isQuotientMap_mkQL.continuous_iff.mpr continuous_id
        continuous_invFun := N.mkQL.continuous }
    let d := j.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)
    obtain ⟨i, hi⟩ := hR N (by simp [N])
    obtain ⟨z, hz⟩ := i.surjective (ψ.comp d.toContinuousLinearMap)
    refine ⟨j z, fun l ↦ ?_⟩
    have hz' := congrArg (fun φ : StrongDual ℂ (StrongDual ℂ (X ⧸ N)) ↦ φ (d.symm l)) hz
    change i z (d.symm l) = ψ (d (d.symm l)) at hz'
    rw [hi, d.apply_symm_apply] at hz'
    exact hz'
  let pull := ContinuousLinearMap.precomp (τ := RingHom.id ℂ) ℂ M.mkQL
  let e := LinearEquiv.ofInjective pull.toLinearMap h.injective
  intro B hB
  let tests := {s : Set (X ⧸ M) | IsVonNBounded ℂ s}
  let p := mappingSeminorm (F := ℂ) ⟨B, hB⟩ ⟨normSeminorm ℂ ℂ, continuous_norm⟩
  have hp : Continuous p :=
    (uniformConvergenceCLM_withSeminorms tests (fun _ hs ↦ hs)
      (by rw [show ⋃₀ tests = univ from sUnion_isVonNBounded_eq_univ, Submodule.span_univ]; simp)
      _ (norm_withSeminorms ℂ ℂ)).continuous_seminorm (⟨B, hB⟩, ())
  obtain ⟨q, hq, hdom⟩ := Seminorm.exists_le_comp_of_isInducing hp (f := pull.toLinearMap) h.isInducing
  -- A single polar bounds all Hahn–Banach extensions simultaneously.
  let A := {x : X | ∀ l : StrongDual ℂ X, ‖l x‖ ≤ q l}
  refine ⟨A, (isVonNBounded_iff_dual_image A).2 (fun l ↦ ?_), fun y hy ↦ ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨q l, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx l
  · let ev := (ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) y).toLinearMap.comp e.symm.toLinearMap
    have hev (l : pull.range) : ‖ev l‖ ≤ q l := by
      obtain ⟨g, rfl⟩ := e.surjective l
      change ‖(e.symm (e g)) y‖ ≤ q (pull g)
      rw [e.symm_apply_apply]
      refine le_trans ?_ (hdom g)
      change ‖g y‖ ≤ p g
      dsimp only [p]
      rw [mappingSeminorm_apply]
      obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff ℂ).mp (hB.image g))
      exact le_ciSup (f := fun x : B ↦ ‖g x‖)
        ⟨r, forall_mem_range.mpr fun x ↦ hr _ (mem_image_of_mem _ x.property)⟩ ⟨y, hy⟩
    obtain ⟨ψ, hψ, hψq⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm pull.range ev hq hev
    obtain ⟨x, hx⟩ := represent ψ
    refine ⟨x, fun l ↦ (hx l) ▸ hψq l, ?_⟩
    obtain ⟨i, hi⟩ := hR M hM
    apply i.injective
    ext l
    rw [hi, hi]
    change pull l x = l y
    refine (hx _).trans ((hψ (e l)).trans ?_)
    change (e.symm (e l)) y = l y
    rw [e.symm_apply_apply]

/-- Paper: Remark 7.2.1.4, p. 317. If every closed-subspace quotient of a Fréchet space
lifts bounded sets, Valdivia's classification gives a Schwartz space, a Banach space,
or a product of a Banach space with the space of all complex sequences. The Banach
factor is realized as a closed normable subspace of the complete space. -/
theorem frechet_classification_of_liftsBoundedSets (hF : IsFrechetTVS X)
    (h : ∀ M : Submodule ℂ X, IsClosed (M : Set X) → LiftsBoundedSets M.mkQL) :
    IsSchwartzTVS X ∨ IsNormableSpace ℂ X ∨
      ∃ B : Submodule ℂ X, IsClosed (B : Set X) ∧ IsNormableSpace ℂ B ∧
        Nonempty (X ≃L[ℂ] (B × (ℕ → ℂ))) := by
  by_cases hS : IsSchwartzTVS X
  · exact Or.inl hS
  obtain ⟨p, hp_mono, hp⟩ := frechet_exists_monotone_withSeminorms hF
  by_cases hA : ∃ n₀ : ℕ, ∀ m ≥ n₀, ∃ F : Submodule ℂ (StrongDual ℂ X),
      FiniteDimensional ℂ F ∧ dualBounded p m ≤ dualBounded p n₀ ⊔ F
  · obtain ⟨n₀, hfin⟩ := hA
    exact Or.inr (frechet_branchA_classification hF p hp_mono hp n₀ hfin)
  · exfalso
    push Not at hA
    -- From `¬ IsSchwartzTVS X`, find `k₀` such that no neighborhood of 0 is `p k₀`-totally bounded.
    have hk₀_ex : ∃ k₀ : ℕ, ∀ V ∈ 𝓝 (0 : X),
        ¬ @TotallyBounded X (p k₀).toSeminormedAddCommGroup.toUniformSpace V := by
      have hS' : ¬ ∀ q : Seminorm ℂ X, Continuous q → ∃ V ∈ 𝓝 (0 : X),
          @TotallyBounded X q.toSeminormedAddCommGroup.toUniformSpace V :=
        fun hall ↦ hS ⟨inferInstance, hall⟩
      push Not at hS'
      obtain ⟨q₀, hq₀_cont, hq₀_ntb⟩ := hS'
      obtain ⟨s, C, hC, hq₀_le⟩ := Seminorm.bound_of_continuous hp q₀ hq₀_cont
      let k₀ : ℕ := s.sup id
      have hle : ∀ x : X, q₀ x ≤ (C : ℝ) * p k₀ x := fun x ↦ by
        refine (hq₀_le x).trans ?_
        change (C : ℝ) * (s.sup p) x ≤ (C : ℝ) * p k₀ x
        exact mul_le_mul_of_nonneg_left
          (Finset.sup_le (fun j hj ↦ hp_mono (Finset.le_sup (f := id) hj)) x) C.coe_nonneg
      refine ⟨k₀, fun V hV htb ↦ hq₀_ntb V hV ?_⟩
      let uK := (p k₀).toSeminormedAddCommGroup.toUniformSpace
      let uQ := q₀.toSeminormedAddCommGroup.toUniformSpace
      have huc : @UniformContinuous X X uK uQ id := by
        rw [@Metric.uniformContinuous_iff X X
          (p k₀).toSeminormedAddCommGroup.toPseudoMetricSpace
          q₀.toSeminormedAddCommGroup.toPseudoMetricSpace id]
        intro ε hε
        have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by linarith [C.coe_nonneg]
        refine ⟨ε / ((C : ℝ) + 1), div_pos hε hC1, fun {x y} hxy ↦ ?_⟩
        have hxy' : p k₀ (x - y) < ε / ((C : ℝ) + 1) := by
          have : x ∈ @Metric.ball X (p k₀).toSeminormedAddCommGroup.toPseudoMetricSpace y (ε / ((C : ℝ) + 1)) := hxy
          rwa [← (p k₀).ball_eq_metric, Seminorm.mem_ball] at this
        have hq : q₀ (x - y) < ε := by
          calc q₀ (x - y) ≤ (C : ℝ) * p k₀ (x - y) := hle (x - y)
            _ ≤ ((C : ℝ) + 1) * p k₀ (x - y) := mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
            _ < ((C : ℝ) + 1) * (ε / ((C : ℝ) + 1)) := mul_lt_mul_of_pos_left hxy' hC1
            _ = ε := mul_div_cancel₀ _ hC1.ne'
        have : x ∈ q₀.ball y ε := (Seminorm.mem_ball q₀).mpr hq
        rwa [q₀.ball_eq_metric] at this
      simpa only [Set.image_id] using @TotallyBounded.image X X uK uQ id V htb huc
    obtain ⟨k₀, hk₀⟩ := hk₀_ex
    -- Extract a strictly increasing subsequence `idx` starting at `k₀` with infinite-dimensional jumps.
    have hjmp (n : ℕ) : ∃ m : ℕ, n < m ∧ ∀ F : Submodule ℂ (StrongDual ℂ X),
        FiniteDimensional ℂ F → ¬ dualBounded p m ≤ dualBounded p n ⊔ F := by
      obtain ⟨m, hm_ge, hm_not⟩ := hA n
      refine ⟨m, lt_of_le_of_ne hm_ge ?_, hm_not⟩
      rintro rfl
      exact hm_not ⊥ inferInstance (by simp)
    let nextIdx (n : ℕ) : ℕ := (hjmp n).choose
    have hnextIdx (n : ℕ) := (hjmp n).choose_spec
    let idx : ℕ → ℕ := Nat.rec k₀ (fun _ prev ↦ nextIdx prev)
    have hidx_zero : idx 0 = k₀ := rfl
    have hidx_succ (n : ℕ) : idx (n + 1) = nextIdx (idx n) := rfl
    have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦ by
      rw [hidx_succ]; exact (hnextIdx (idx n)).1
    let p' : ℕ → Seminorm ℂ X := fun n ↦ p (idx n)
    have hp'_mono : Monotone p' := hp_mono.comp hidx_strict.monotone
    have hp'_ws : WithSeminorms p' := by
      rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
      have h0 := (SeminormFamily.withSeminorms_iff_nhds_eq_iInf p).mp hp
      rw [h0]
      apply le_antisymm
      · exact le_iInf fun n ↦ iInf_le _ (idx n)
      · exact le_iInf fun m ↦ (iInf_le _ m).trans (by
          intro U hU
          obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
          refine Filter.mem_comap.mpr ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, fun x hx ↦ hVU (hball ?_)⟩
          have hx' : p (idx m) x < r := by
            simpa [p', Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg (p (idx m)) x)] using hx
          have hle : p m x ≤ p (idx m) x := hp_mono (hidx_strict.id_le m) x
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (apply_nonneg (p m) x)] using hle.trans_lt hx')
    have hp'_inf (n : ℕ) : ¬ ∃ F : Submodule ℂ (StrongDual ℂ X),
        FiniteDimensional ℂ F ∧ dualBounded p' (n + 1) ≤ dualBounded p' n ⊔ F := by
      rintro ⟨F, hF_fin, hle⟩
      exact (hnextIdx (idx n)).2 F hF_fin hle
    have hp'_Untb (m : ℕ) :
        ¬ @TotallyBounded X (p' 0).toSeminormedAddCommGroup.toUniformSpace {x | p' m x ≤ 1} := by
      apply hk₀ {x | p' m x ≤ 1}
      exact Filter.mem_of_superset
        ((isOpen_lt (hp'_ws.continuous_seminorm m) continuous_const).mem_nhds
          (by simp [map_zero]))
        fun x hx ↦ hx.le
    by_cases hCase1 : ∃ B₀ : Set X, IsVonNBounded ℂ B₀ ∧
        ¬ @TotallyBounded X (p' 0).toSeminormedAddCommGroup.toUniformSpace B₀
    · obtain ⟨B₀, hB₀_bdd, hB₀_ntb⟩ := hCase1
      exact frechet_case1_contradiction p' hp'_mono hp'_ws hp'_inf B₀ hB₀_bdd hB₀_ntb h
    · push Not at hCase1
      exact frechet_case2_contradiction p' hp'_mono hp'_ws hp'_Untb hCase1 h

end QuotientDual

section Kernel

variable (γ : ℝ) (hγ : 1 < γ)

/-- Paper: Lemma 7.2.1.5(2), p. 318. The periodization of exponential profiles
is continuous. Smoothness in part (1) is built into its elementary Schwartz target. -/
theorem cyclicPeriodization_continuous : Continuous (cyclicPeriodization γ hγ) := by
  let a : (univ : Set ℝ) := ⟨0, mem_univ _⟩
  have h : Continuous (fun f : E ↦ logExponentialDecayTwist univ a f) :=
    continuous_pi_iff.mp (positiveRealExponentialDecay_isEmbedding (univ : Set ℝ) univ_nonempty).continuous a
  exact (cyclicSchwartzPeriodization γ hγ).continuous.comp h

/-- An integer sequence that is zero up to `A` and one from `A + n` on has consecutive
differences summing to one: the finite telescoping sum is all that is left. -/
private theorem hasSum_int_sub_of_zero_of_one {a : ℤ → ℝ} (A : ℤ) (n : ℕ)
    (h0 : ∀ k ≤ A, a k = 0) (h1 : ∀ k, A + n ≤ k → a k = 1) :
    HasSum (fun k ↦ a (k + 1) - a k) 1 := by
  have hs : ∀ k ∉ (Finset.range n).image (fun i : ℕ ↦ A + i), a (k + 1) - a k = 0 := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk
    by_cases hkA : k < A
    · rw [h0 k hkA.le, h0 (k + 1) (by omega), sub_zero]
    · have hk' : A + n ≤ k := by
        by_contra hlt
        exact hk (k - A).toNat (by omega) (by omega)
      rw [h1 k hk', h1 (k + 1) (by omega), sub_self]
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hs using 1
  have ht := Finset.sum_range_sub (fun i : ℕ ↦ a (A + i)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at ht
  rw [Finset.sum_image (fun i _ j _ h ↦ by simpa using h), ht, h1 _ le_rfl, h0 _ le_rfl,
    sub_zero]

/-- The differences of the smooth step `smoothTransition` along integer translates form a
partition of unity: for every `u`, the sum over `k : ℤ` of
`smoothTransition (u + k + 1) - smoothTransition (u + k)` is one. -/
private theorem hasSum_smoothTransition_sub (u : ℝ) :
    HasSum (fun k : ℤ ↦ Real.smoothTransition (u + k + 1) - Real.smoothTransition (u + k)) 1 := by
  have h := hasSum_int_sub_of_zero_of_one (a := fun k : ℤ ↦ Real.smoothTransition (u + k))
    ⌊-u⌋ (⌈1 - u⌉ - ⌊-u⌋).toNat (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · simpa only [Int.cast_add, Int.cast_one, ← add_assoc] using h
  · apply Real.smoothTransition.zero_of_nonpos
    have hk' : (k : ℝ) ≤ ⌊-u⌋ := by exact_mod_cast hk
    linarith [Int.floor_le (-u)]
  · apply Real.smoothTransition.one_of_one_le
    have hk' : (⌈1 - u⌉ : ℝ) ≤ k := by exact_mod_cast (show ⌈1 - u⌉ ≤ k by omega)
    linarith [Int.le_ceil (1 - u)]

/-- Paper: Lemma 7.2.1.5(2), p. 318. Every smooth quotient function has an
exponentially decaying lift under periodization. -/
theorem cyclicPeriodization_surjective : Surjective (cyclicPeriodization γ hγ) := by
  -- Cut the periodic lift of `g` off with a smooth bump whose translates by `log γ` sum
  -- to one; the result has compact support, and its periodization is `g` again.
  intro g
  set L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  let F (u : ℝ) : ℂ := ((Real.smoothTransition (u + 1) - Real.smoothTransition u : ℝ) : ℂ)
  let φ (x : ℝ) : ℂ := F (x / L) * cyclicLift g (x / L)
  have hcoe : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hdiv : ContDiff ℝ ∞ (fun x : ℝ ↦ x / L) := contDiff_id.div_const L
  have hF : ContDiff ℝ ∞ F :=
    hcoe.comp ((hst.comp (contDiff_id.add contDiff_const)).sub hst)
  have hφd : ContDiff ℝ ∞ φ := (hF.comp hdiv).mul ((cyclicLift_contDiff g).comp hdiv)
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun x hx ↦ ?_
    have hF0 : F (x / L) = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      simp only [F, Complex.ofReal_eq_zero, sub_eq_zero]
      rcases hx with hx | hx
      · have hu : x / L < -1 := by rw [div_lt_iff₀ hL]; linarith
        rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      · have hu : 1 < x / L := by rw [lt_div_iff₀ hL]; linarith
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith)]
    simp only [φ, hF0, zero_mul]
  have hmem := mem_logExponentialDecaySubmodule_of_hasCompactSupport univ hφs hφd
  refine ⟨⟨φ, hmem⟩, ?_⟩
  apply Subtype.ext
  funext y
  -- Every point of the circle group is the image of a real logarithmic coordinate.
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (y.2.1 0)
  have hy : y = point (u : T) := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ (Subsingleton.elim _ _))
    funext j
    have : j = 0 := Subsingleton.elim _ _
    subst j
    exact hu.symm
  subst hy
  have h1 := cyclicPeriodization_hasSum γ hγ ⟨φ, hmem⟩ (u * L)
  rw [mul_div_cancel_right₀ u hL.ne'] at h1
  have h2 : HasSum (fun k : ℤ ↦ φ (u * L + (k : ℝ) * L)) (g (point (u : T))) := by
    have hsum := (Complex.hasSum_ofReal.mpr (hasSum_smoothTransition_sub u)).mul_right
      (cyclicLift g u)
    rw [Complex.ofReal_one, one_mul] at hsum
    refine hsum.congr_fun fun k ↦ ?_
    have hk : (u * L + (k : ℝ) * L) / L = u + k := by field_simp
    have hper : cyclicLift g (u + k) = cyclicLift g u := by
      simpa only [mul_one] using (cyclicLift_periodic g).int_mul k u
    simp only [φ, F, hk, hper, add_assoc]
  exact h1.unique h2

/-- Paper: Lemma 7.2.1.5(2), p. 318. Periodization sends open sets to open sets. -/
theorem cyclicPeriodization_isOpenMap : IsOpenMap (cyclicPeriodization γ hγ) := by
  -- Open mapping theorem: a continuous linear surjection from a Fréchet space onto a Fréchet
  -- space is open, because the range, being everything, is not meagre in the Baire target.
  obtain ⟨hTE, -, hME, hCE⟩ :=
    positiveRealExponentialDecay_frechet univ ordConnected_univ univ_nonempty
  obtain ⟨hTS, -, hMS, hCS⟩ := elementarySchwartz_isFrechet (m := 0) (n := 1) (r := 0) (F := PUnit)
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace E := hCE
  have : CompleteSpace S := hCS
  have : MetrizableSpace E := hME
  have : MetrizableSpace S := hMS
  have : T2Space S := elementarySchwartz_t2
  have : (uniformity S).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero S]
    infer_instance
  have : BaireSpace S := BaireSpace.of_completelyPseudoMetrizable
  let A : E →L[ℂ] S := ⟨cyclicPeriodization γ hγ, cyclicPeriodization_continuous γ hγ⟩
  refine isOpenMap_of_not_isMeagre_range A ?_
  change ¬ IsMeagre (range (cyclicPeriodization γ hγ))
  rw [(cyclicPeriodization_surjective γ hγ).range_eq]
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty

/-- Paper: Lemma 7.2.1.5(2), p. 318. Bundle the periodization and its continuity
as a continuous linear map. -/
def cyclicPeriodizationCLM : E →L[ℂ] S :=
  ⟨cyclicPeriodization γ hγ, cyclicPeriodization_continuous γ hγ⟩

/-- Paper: (7.2.1.2), p. 314. Evaluating the bundled periodization at a quotient
point gives the sum of the translates over all integer multiples of the logarithmic period. -/
theorem cyclicPeriodizationCLM_apply (f : E) (x : ℝ) :
    cyclicPeriodizationCLM γ hγ f (point ((x / Real.log γ : ℝ) : T)) =
      ∑' k : ℤ, f.val (x + (k : ℝ) * Real.log γ) :=
  (cyclicPeriodization_hasSum γ hγ f x).tsum_eq.symm

local notation "Φ" => cyclicPeriodizationCLM γ hγ
local notation "Mγ" => LinearMap.ker (ContinuousLinearMap.toLinearMap Φ)
local notation "Q" => E ⧸ Mγ
local notation "desc" => Submodule.liftQL Mγ Φ le_rfl

private theorem orbitDifference_hasSum {f : ℝ → ℂ} {x L : ℝ} {z : ℂ}
    (h : HasSum (fun n : ℤ ↦ f (x + n * L)) z) :
    HasSum (fun n : ℤ ↦ f (x + n * L) - f (x + n * L + L)) 0 := by
  have ht := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h
  simpa [Function.comp_def, add_mul, add_assoc] using h.sub ht

private theorem cyclic_eq_zero_of_lifts {L : ℝ} (hL : L ≠ 0) (u : S)
    (h : ∀ x : ℝ, u (point ((x/L : ℝ) : T)) = 0) : u = 0 := by
  apply Subtype.ext
  funext g
  let r := (AddCircle.equivIco 1 0) (g.2.1 0)
  have he : (point (((r : ℝ) * L / L : ℝ) : T)) = g := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun j ↦ ?_) (Subsingleton.elim _ _))
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (↑((r : ℝ) * L / L) : T) = _
    rw [mul_div_cancel_right₀ _ hL]
    exact AddCircle.coe_equivIco
  exact he ▸ h ((r : ℝ) * L)

/-- Paper: Lemma 7.2.1.5(3), p. 320. An exponential profile has zero periodization
exactly when it is the difference of one exponential profile and its translate by log γ. -/
theorem cyclicPeriodization_mem_ker_iff (f : E) :
    f ∈ Mγ ↔ ∃ g : E, ∀ x : ℝ, f.val x = g.val x - g.val (x + Real.log γ) := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  let P := cyclicPeriodizationCLM γ hγ
  constructor
  · intro hf
    change P f = 0 at hf
    let a₀ : (univ : Set ℝ) := ⟨0, mem_univ _⟩
    let F₀ := logExponentialDecayTwist univ a₀ f
    have hF (x : ℝ) : F₀ x = f.val x := by
      exact (logExponentialDecayTwist_apply univ a₀ f x).trans (by simp [a₀])
    have horb (x : ℝ) : HasSum (fun n : ℤ ↦ f.val (x + n * L)) 0 := by
      have hs := cyclicPeriodization_hasSum γ hγ f x
      change HasSum _ (P f _) at hs
      rwa [hf] at hs
    obtain ⟨g, hg, hdiff⟩ := schwartzOrbitPrimitive L hL F₀ (by simpa only [hF] using horb)
    simp only [hF] at hg hdiff
    have hback (x : ℝ) : g x = -(∑' n : ℕ, f.val (x - (n + 1) * L)) := by
      let v (m : ℤ) := f.val (x + m * L)
      have hp : Summable (fun n : ℕ ↦ v n) := (horb x).summable.comp_injective Nat.cast_injective
      have hm : Summable (fun n : ℕ ↦ v (-(n + 1))) :=
        (horb x).summable.comp_injective (fun i j h ↦ by omega)
      have h := (hp.hasSum.of_nat_of_neg_add_one hm.hasSum).unique (horb x)
      rw [hg]
      apply eq_neg_of_add_eq_zero_left
      simpa only [v, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one,
        neg_mul, ← sub_eq_add_neg] using h
    have hmem : (g : ℝ → ℂ) ∈ logExponentialDecaySubmodule univ := by
      apply (Submodule.mem_iInf _).2
      intro a
      let c := a.val
      let F := logExponentialDecayTwist univ a f
      have hFa (x : ℝ) : F x = (Real.exp (c * x) : ℂ) * f.val x :=
        logExponentialDecayTwist_apply _ _ _ _
      rcases lt_trichotomy 0 c with hc | hc | hc
      · let r := Real.exp (-c * L)
        obtain ⟨v, hv⟩ := schwartzGeometricTranslates F L r (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hL))
        refine ⟨v, funext fun x ↦ ?_⟩
        change v x = (Real.exp (c * x) : ℂ) * g x
        rw [hv, hg, ← tsum_mul_left]
        apply tsum_congr
        intro n
        rw [hFa, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        dsimp only [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      · refine ⟨g, funext fun x ↦ ?_⟩
        change g x = (Real.exp (c * x) : ℂ) * g x
        simp [← hc]
      · let r := Real.exp (c * L)
        obtain ⟨v, hv⟩ := schwartzGeometricTranslates F (-L) r (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hc hL))
        refine ⟨-(r • (v.compSubConstCLM ℂ L)), funext fun x ↦ ?_⟩
        change -(r • v (x - L)) = (Real.exp (c * x) : ℂ) * g x
        rw [hv, hback, mul_neg, Complex.real_smul, ← tsum_mul_left, ← tsum_mul_left]
        simp only [Complex.real_smul]
        congr 1
        apply tsum_congr
        intro n
        rw [hFa, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hx : x - L + n * (-L) = x - (n + 1) * L := by ring
        rw [hx]
        congr 2
        dsimp only [r]
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    exact ⟨⟨g, hmem⟩, hdiff⟩
  · rintro ⟨g, hg⟩
    apply cyclic_eq_zero_of_lifts hL.ne'
    intro x
    apply (cyclicPeriodization_hasSum γ hγ f x).unique
    simpa only [hg] using orbitDifference_hasSum (cyclicPeriodization_hasSum γ hγ g x)

/-- Paper: Lemma 7.2.1.5(3), p. 318. The kernel is the closed linear span of
the differences between an exponential profile and its translate by log γ. -/
theorem cyclicPeriodization_ker :
    Mγ = (Submodule.span ℂ {g : E | ∃ f : E,
      ∀ x : ℝ, g.val x = f.val x - f.val (x + Real.log γ)}).topologicalClosure := by
  have : T2Space S := elementarySchwartz_t2
  apply le_antisymm
  · intro f hf
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ((cyclicPeriodization_mem_ker_iff γ hγ f).mp hf))
  · apply Submodule.topologicalClosure_minimal _ _ (cyclicPeriodizationCLM γ hγ).isClosed_ker
    exact Submodule.span_le.mpr fun f hf ↦ (cyclicPeriodization_mem_ker_iff γ hγ f).mpr hf

/-- Paper: Lemma 7.2.1.5(3), p. 318. The quotient functional is obtained from
the Fourier coefficient by undoing probability Haar normalization.
Its pullback is the Mellin evaluation at the negative Fourier frequency. -/
def cyclicQuotientMellinCoeff (m : ℤ) : StrongDual ℂ Q :=
  (Real.log γ : ℂ) • (cyclicFourierCoeff m).comp desc

/-- Paper: Lemma 7.2.1.5(3), p. 318. On representatives the quotient functional
is the Mellin integral with exponent −2πim/log γ. -/
theorem cyclicQuotientMellinCoeff_mk (m : ℤ) (f : E) :
    cyclicQuotientMellinCoeff γ hγ m (Submodule.mkQL Mγ f) =
      mellin (fun t ↦ f.val (Real.log t)) (-phase[γ, m]) := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  -- Rescale the logarithmic profile so its periodization has period one.
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 L hL.ne')
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    (logExponentialDecayTwist univ ⟨0, mem_univ _⟩ f)
  let u : C(ℝ, ℂ) := ⟨g, g.continuous⟩
  have hu (x : ℝ) : u x = f.val (x * L) := by
    change logExponentialDecayTwist univ ⟨0, mem_univ _⟩
      (show logExponentialDecaySubmodule univ from f) (x * L) = _
    rw [logExponentialDecayTwist_apply]
    simp
  have hs (K : Compacts ℝ) :
      Summable fun n : ℤ ↦ ‖(u.comp (ContinuousMap.addRight n)).restrict K‖ := by
    have h := isBigO_norm_restrict_cocompact u (by norm_num) (g.isBigO_cocompact_rpow (-2)) K
    exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (h.comp_tendsto Int.tendsto_coe_cofinite)
  have hperiod : (fun z : T ↦ Φ f (point z)) = (u.periodic_tsum_comp_add_zsmul 1).lift := by
    funext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [Function.Periodic.lift_coe]
    simp only [zsmul_one]
    rw [← ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs)]
    have hsum := (cyclicPeriodization_hasSum γ hγ f (x * L)).tsum_eq.symm
    rw [show x * L / Real.log γ = x from mul_div_cancel_right₀ x hL.ne'] at hsum
    refine hsum.trans (tsum_congr fun n ↦ ?_)
    change f.val (x * L + (n : ℝ) * L) = u (x + n)
    rw [hu, add_mul]
  -- Logarithmic substitution in the Mellin integral and dilation in the Fourier integral
  -- give the same integral, with the Jacobian of the dilation as the only factor.
  let phase := -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (L : ℂ))
  let w (x : ℝ) := Complex.exp (phase * (x : ℂ)) * f.val x
  have hmellin : mellin (fun t ↦ f.val (Real.log t)) phase = ∫ x, w x := by
    rw [mellin, ← integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with x
    change Real.exp x • (((Real.exp x : ℝ) : ℂ) ^ (phase - 1) • f.val (Real.log (Real.exp x))) = _
    rw [Real.log_exp, Complex.real_smul, smul_eq_mul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
      ← mul_assoc, ← Complex.exp_add, show (x : ℂ) + x * (phase - 1) = phase * x by ring]
  have hFourier : FourierTransform.fourier (u : ℝ → ℂ) (m : ℝ) = |L⁻¹| • ∫ x, w x := by
    rw [← Measure.integral_comp_mul_left w, Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [hu, w, smul_eq_mul, mul_comm L x, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    congr 2
    dsimp [phase]
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  change (L : ℂ) * fourierCoeff (fun z : T ↦ Φ f (point z)) m = _
  rw [hperiod, Real.fourierCoeff_tsum_comp_add hs, hFourier, hmellin, abs_of_pos (inv_pos.mpr hL),
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul]

private def periodizationQuotientEquiv : Q ≃L[ℂ] S := by
  let P := cyclicPeriodizationCLM γ hγ
  have hs : Surjective P := cyclicPeriodization_surjective γ hγ
  have hq : IsOpenQuotientMap P := ⟨hs, P.continuous, cyclicPeriodization_isOpenMap γ hγ⟩
  let e := P.toLinearMap.quotKerEquivOfSurjective hs
  refine { e with
    continuous_toFun := P.ker.isQuotientMap_mkQL.continuous_iff.mpr P.continuous
    continuous_invFun := hq.isQuotientMap.continuous_iff.mpr (by
      change Continuous (fun x ↦ e.symm (P x))
      exact P.ker.mkQL.continuous.congr fun x ↦ (P.toLinearMap.quotKerEquivOfSurjective_symm_apply hs x).symm) }

section BasisTransport

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (e : X ≃L[ℂ] Y) {x : ℕ → X} {c : ℕ → StrongDual ℂ X}

private theorem transportSchauderBasis (hb : IsSchauderBasis x c) :
    IsSchauderBasis (e ∘ x) (fun n ↦ (c n).comp e.symm.toContinuousLinearMap) := by
  refine ⟨fun m n ↦ ?_, fun y ↦ ?_⟩
  · change c m (e.symm (e (x n))) = _
    rw [e.symm_apply_apply]
    exact hb.1 m n
  · simpa only [Function.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, map_smul, e.apply_symm_apply] using
      (hb.2 (e.symm y)).mapL e.toContinuousLinearMap

private theorem transportUnconditionalBasis (hu : SchauderBasis.IsUnconditional x c) :
    SchauderBasis.IsUnconditional (e ∘ x) (fun n ↦ (c n).comp e.symm.toContinuousLinearMap) := by
  intro y
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    map_smul, e.apply_symm_apply] using (hu (e.symm y)).mapL e.toContinuousLinearMap

end BasisTransport

/-- Pullback along the quotient isomorphism, scaled to undo Haar normalization. -/
private def mellinDualEquiv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (e : X ≃L[ℂ] S) (γ : ℝ) (hγ : 1 < γ) : StrongDual ℂ S ≃L[ℂ] StrongDual ℂ X :=
  e.symm.arrowCongr (ContinuousLinearEquiv.unitsEquivAut ℂ
    (Units.mk0 (Real.log γ : ℂ) (Complex.ofReal_ne_zero.mpr (Real.log_pos hγ).ne')))

private theorem mellinDualEquiv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (e : X ≃L[ℂ] S) (γ : ℝ) (hγ : 1 < γ) (f : StrongDual ℂ S) :
    mellinDualEquiv e γ hγ f = (Real.log γ : ℂ) • f.comp e.toContinuousLinearMap := by
  ext z
  exact mul_comm _ _

/-- Paper: Lemma 7.2.1.5(3), p. 318. The Mellin evaluations form an unconditional
Schauder basis on the strong quotient dual. Lemma 7.2.1.3 identifies this dual
with the annihilator with its inherited strong topology. -/
theorem cyclicQuotientMellinCoeff_unconditionalBasis :
    let δ := cyclicQuotientMellinCoeff γ hγ ∘ freq
    ∃ c : ℕ → StrongDual ℂ (StrongDual ℂ Q),
      IsSchauderBasis δ c ∧ SchauderBasis.IsUnconditional δ c := by
  let e := periodizationQuotientEquiv γ hγ
  let d := mellinDualEquiv e γ hγ
  have he : d ∘ (cyclicFourierCoeff ∘ freq) = cyclicQuotientMellinCoeff γ hγ ∘ freq := by
    funext n
    exact mellinDualEquiv_apply e γ hγ _
  obtain ⟨hb, hu⟩ := cyclicFourierCoeff_unconditionalBasis
  exact ⟨_, he ▸ transportSchauderBasis d hb, he ▸ transportUnconditionalBasis d hu⟩

/-- Paper: Remark 7.2.1.6, p. 318. Every bounded subset of a Hausdorff
quotient of the exponential decay space has a bounded lift. -/
theorem positiveRealExponentialDecay_liftsBoundedSets (M : Submodule ℂ E)
    (hM : IsClosed (M : Set E)) : LiftsBoundedSets M.mkQL := by
  have hE := positiveRealExponentialDecay_frechet (univ : Set ℝ) ordConnected_univ univ_nonempty
  have hN := positiveRealExponentialDecay_nuclear.{0} (univ : Set ℝ) ordConnected_univ univ_nonempty
  exact liftsBoundedSets_mkQL_of_schwartz_frechet hE (isSchwartzTVS_of_isNuclearTVS hN) M hM

end Kernel

/-- Paper: Corollary 7.2.1.7, p. 320. The Fourier coefficient basis of the
strong dual is absolute, with coordinates given by evaluation on the monomials. -/
theorem cyclicFourierCoeff_absolute :
    SchauderBasis.IsAbsolute (cyclicFourierCoeff ∘ freq)
      (fun n ↦ ContinuousLinearMap.applyₗ ℂ (RingHom.id ℂ) (cyclicExponential (freq n))) := by
  let : T2Space S := elementarySchwartz_t2
  let : BarrelledSpace ℂ (StrongDual ℂ S) := elementarySchwartz_strongDual_barrelled
  let : PolynormableSpace ℂ (StrongDual ℂ S) :=
    uniformConvergenceCLM_polynormable (F := ℂ) {B : Set S | IsVonNBounded ℂ B}
      (fun _ h ↦ h) (by rw [sUnion_isVonNBounded_eq_univ, Submodule.span_univ]; simp)
  apply SchauderBasis.isAbsolute_iff_summable_of_barrelled.2
  intro q hq L
  have hw (m : ℤ) : 0 < cyclicWeight m := by
    by_cases hm : m = 0
    · simp [cyclicWeight, hm]
    · simp [cyclicWeight, hm, cyclicFrequency, Real.pi_ne_zero, sq_pos_iff]
  let v (m : ℤ) := (cyclicWeight m : ℂ)⁻¹ • (L (cyclicExponential m) • cyclicFourierCoeff m)
  -- In the bidual it suffices to test these rescaled terms on circle functions.
  have hv : IsVonNBounded ℂ (range v) := by
    apply (isVonNBounded_iff_dual_image _).2
    intro φ
    obtain ⟨e, he⟩ := elementarySchwartz_reflexive (m := 0) (n := 1) (r := 0) (F := PUnit)
    obtain ⟨f, rfl⟩ := e.surjective φ
    let t (m : ℤ) := (cyclicWeight m : ℂ)⁻¹ • (cyclicFourierCoeff m f • cyclicExponential m)
    have ht : IsVonNBounded ℂ (range t) := by
      apply elementarySchwartz_withSeminorms.isVonNBounded_iff_seminorm_bounded.mpr
      intro i
      let C := elementarySchwartzSeminorm (0, 0, 0, 0) f +
        elementarySchwartzSeminorm (0, 0, fun _ ↦ i.2.2.1 0 + 2, 0) f
      have hC : 0 ≤ C := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
      refine ⟨C + 1, by positivity, ?_⟩
      rintro _ ⟨m, rfl⟩
      refine (map_smul_eq_mul (elementarySchwartzSeminorm i : Seminorm ℂ S)
        (cyclicWeight m : ℂ)⁻¹ (cyclicFourierCoeff m f • cyclicExponential m)).trans_lt ?_
      rw [norm_inv, Complex.norm_of_nonneg (hw m).le]
      exact lt_of_le_of_lt ((inv_mul_le_iff₀ (hw m)).mpr (cyclicTerm_seminorm_le f i m))
        (lt_add_one _)
    apply ((NormedSpace.isVonNBounded_iff ℂ).mp (ht.image L)).subset
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨_, mem_range_self m, ?_⟩
    rw [he]
    simp only [t, v, map_smul, smul_apply, smul_eq_mul, mul_comm (L _)]
  obtain ⟨C, _, hC⟩ :=
    (PolynormableSpace.withSeminorms ℂ (StrongDual ℂ S)).isVonNBounded_iff_seminorm_bounded.mp hv ⟨q, hq⟩
  change Summable ((fun m : ℤ ↦ q (L (cyclicExponential m) • cyclicFourierCoeff m)) ∘ freq)
  apply (freq).summable_iff.mpr
  apply (cyclicWeight_summable.mul_right C).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _)
  intro m
  have h : q (v m) ≤ C := (hC _ (mem_range_self m)).le
  dsimp only [v] at h
  rw [map_smul_eq_mul, norm_inv, Complex.norm_of_nonneg (hw m).le] at h
  exact (inv_mul_le_iff₀ (hw m)).mp h

/-- Paper: Corollary 7.2.1.7, p. 320. The Fourier coefficient functionals
are bounded in the strong dual. -/
theorem cyclicFourierCoeff_bounded :
    IsVonNBounded ℂ (range cyclicFourierCoeff) := by
  apply ContinuousLinearMap.isVonNBounded_iff.mpr
  intro B hB
  obtain ⟨C, _, hC⟩ := elementarySchwartz_withSeminorms.isVonNBounded_iff_seminorm_bounded.mp
    hB (0, 0, fun _ ↦ 0, 0)
  apply (NormedSpace.isVonNBounded_iff' ℂ).mpr
  refine ⟨C, ?_⟩
  rintro _ ⟨_, ⟨m, rfl⟩, f, hf, rfl⟩
  have h := norm_fourierCoeffOn_iteratedDeriv_cyclic f m 0
  rw [iteratedDeriv_zero, ← cyclicFourierCoeff_eq_on] at h
  exact h.trans (hC f hf).le

/-- Paper: Corollary 7.2.1.7, p. 320. The Fourier coefficient functionals are
equicontinuous as maps on the circle Schwartz space. -/
theorem cyclicFourierCoeff_equicontinuous :
    Equicontinuous (fun m : ℤ ↦ (cyclicFourierCoeff m : S → ℂ)) := by
  -- Every coefficient is bounded by the uniform norm, uniformly in the frequency.
  let i : ElementarySchwartzIndex 0 1 0 := (0, 0, fun _ ↦ 0, 0)
  intro f₀
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [(elementarySchwartz_withSeminorms.tendsto_nhds id f₀).mp Filter.tendsto_id i ε hε]
    with f hf m
  have h := norm_fourierCoeffOn_iteratedDeriv_cyclic (f - f₀) m 0
  rw [iteratedDeriv_zero, ← cyclicFourierCoeff_eq_on, map_sub] at h
  rw [dist_comm, dist_eq_norm]
  exact h.trans_lt hf

/-- Paper: Remark 7.2.1.8, p. 321. Periodization identifies the exponential-decay
space modulo its closed periodization kernel with the smooth circle space. -/
theorem cyclicPeriodization_quotient_equiv (γ : ℝ) (hγ : 1 < γ) :
    let P := cyclicPeriodizationCLM γ hγ
    ∃ e : (E ⧸ P.ker) ≃L[ℂ] S, ∀ f : E, e (P.ker.mkQL f) = P f := by
  exact ⟨periodizationQuotientEquiv γ hγ, fun _ ↦ rfl⟩

/-- Paper: Remark 7.2.1.8, p. 321. The exponential system is regular in
the smooth topology. -/
theorem cyclicExponential_regular :
    SchauderBasis.IsRegular (cyclicExponential ∘ freq) := by
  -- A monomial has its own coefficient one, and coefficients are bounded by the uniform norm,
  -- so no monomial lies in the open unit ball of that norm.
  let i : ElementarySchwartzIndex 0 1 0 := (0, 0, fun _ ↦ 0, 0)
  have hp : Continuous (fun f : S ↦ elementarySchwartzSeminorm i f) :=
    elementarySchwartz_withSeminorms.continuous_seminorm i
  refine ⟨{f | elementarySchwartzSeminorm i f < 1},
    (isOpen_lt hp continuous_const).mem_nhds
      ((map_zero (elementarySchwartzSeminorm i)).trans_lt one_pos), fun n hn ↦ ?_⟩
  have h := norm_fourierCoeffOn_iteratedDeriv_cyclic (cyclicExponential (freq n)) (freq n) 0
  rw [iteratedDeriv_zero, ← cyclicFourierCoeff_eq_on, cyclicFourierCoeff_exponential,
    ite_eq_left rfl, norm_one] at h
  exact lt_irrefl _ (h.trans_lt hn)

/-- Paper: Remark 7.2.1.8, p. 321. The exponential system is unbounded
in the smooth topology. -/
theorem cyclicExponential_not_bounded :
    ¬ IsVonNBounded ℂ (range cyclicExponential) := by
  -- The first-derivative seminorm of the monomial of frequency m is at least 2π|m|.
  intro hb
  let i : ElementarySchwartzIndex 0 1 0 := (0, 0, fun _ ↦ 1, 0)
  obtain ⟨r, -, hr⟩ :=
    (elementarySchwartz_withSeminorms.isVonNBounded_iff_seminorm_bounded).mp hb i
  let m : ℤ := ⌈r⌉₊
  have h := norm_fourierCoeffOn_iteratedDeriv_cyclic (cyclicExponential m) m 1
  rw [fourierCoeffOn_iteratedDeriv_cyclic, cyclicFourierCoeff_exponential, ite_eq_left rfl,
    mul_one, pow_one] at h
  have hnorm : ‖cyclicFrequency m‖ = 2 * Real.pi * ⌈r⌉₊ := by
    simp [cyclicFrequency, m, abs_of_pos Real.pi_pos]
  have hm : r ≤ ‖cyclicFrequency m‖ := by
    rw [hnorm]
    have h1 : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have h2 : (⌈r⌉₊ : ℝ) ≤ 2 * Real.pi * ⌈r⌉₊ :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three])
    exact h1.trans h2
  exact (hm.trans h).not_gt (hr _ ⟨m, rfl⟩)

section CompactSupport

local notation "D[" K "]" => 𝓓_{K}(ℝ, ℂ)
local notation "symmInterval[" a ", " b "]" =>
  Compacts.mk (Icc (Real.log b - Real.log a) (Real.log b + Real.log a)) isCompact_Icc

/-- Paper: §7.2.2, p. 322. A smooth logarithmic profile supported in a fixed
compact set satisfies all exponential Schwartz weights. -/
theorem compactLogProfile_mem (K : Compacts ℝ) (f : D[K]) :
    (f : ℝ → ℂ) ∈ logExponentialDecaySubmodule univ := by
  exact mem_logExponentialDecaySubmodule_of_hasCompactSupport univ f.hasCompactSupport f.contDiff

/-- Paper: §7.2.2, p. 322. Including profiles supported in a fixed compact set
into the exponential decay space is continuous for the uniform derivative topology. -/
theorem compactLogProfile_continuous (K : Compacts ℝ) :
    Continuous (Y := E) (fun f : D[K] ↦ ⟨(f : ℝ → ℂ), compactLogProfile_mem K f⟩) := by
  exact (supportedToLogDecayCLM univ univ_nonempty K).continuous

/-- Paper: §7.2.2, p. 322. The inclusion of the fixed-support test space
takes the same function as an exponentially decaying profile.
Deviation: The support set is the logarithmic image of the paper's K. -/
def compactLogProfileInclusion (K : Compacts ℝ) : D[K] →L[ℂ] E where
  toFun f := ⟨(f : ℝ → ℂ), compactLogProfile_mem K f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := compactLogProfile_continuous K

/-- Forgetting the exponential weights is the continuous projection to the zero twist. -/
private def unweightedLogProfile : E →L[ℂ] 𝓢(ℝ, ℂ) :=
  let a : (univ : Set ℝ) := ⟨0, mem_univ _⟩
  ⟨logExponentialDecayTwist univ a, (continuous_apply a).comp
    (positiveRealExponentialDecay_isEmbedding univ univ_nonempty).continuous⟩

private theorem unweightedLogProfile_apply (f : E) (x : ℝ) : unweightedLogProfile f x = f.val x := by
  let a : (univ : Set ℝ) := ⟨0, mem_univ _⟩
  change logExponentialDecayTwist univ a (show logExponentialDecaySubmodule univ from f) x = _
  rw [logExponentialDecayTwist_apply]
  simp [a]

/-- Paper: §7.2.2, p. 322. A decay profile lies in the image of the test
space precisely when its topological support is contained in the designated compact set. -/
theorem compactLogProfileInclusion_range (K : Compacts ℝ) (f : E) :
    f ∈ range (compactLogProfileInclusion K) ↔ tsupport f.val ⊆ (K : Set ℝ) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.tsupport_subset
  · intro h
    have hs : ContDiff ℝ ∞ f.val := by
      simpa only [show (unweightedLogProfile f : ℝ → ℂ) = f.val from funext (unweightedLogProfile_apply f)] using
        (unweightedLogProfile f).smooth (⊤ : ℕ∞)
    exact ⟨⟨f.val, hs, support_subset_iff'.mp ((subset_tsupport _).trans h)⟩, rfl⟩

/-- Paper: Theorem 7.2.2.1, p. 322. An entire function is a Fourier integral
of an L² function supported on the indicated interval exactly when it has
the stated exponential type and an L² trace on the real line. -/
theorem paleyWiener_compactInterval (A : ℝ) (hA : 0 < A) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) :
    (∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Ioo (-A) A)) ∧
      ∀ z, f z = ∫ x in Ioo (-A) A, F x * Complex.exp (Complex.I * (x : ℂ) * z)) ↔
    ((∃ C : ℝ, 0 < C ∧ ∀ z, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) ∧
      MemLp (fun x : ℝ ↦ f x) 2 volume) := by
  exact paleyWiener_interval A hA f hf

private theorem mellin_compactInterval_eq (A : ℝ) (F : ℝ → ℂ) (s : ℂ) :
    mellin ((Icc (Real.exp (-A)) (Real.exp A)).indicator (fun t ↦ F (Real.log t))) s =
      ∫ x in Icc (-A) A, F x * Complex.exp (s * (x : ℂ)) := by
  rw [mellin, ← integral_comp_exp, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc (-A) A
  · have hexp : Real.exp x ∈ Icc (Real.exp (-A)) (Real.exp A) :=
      ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩
    simp only [indicator_of_mem hx, indicator_of_mem hexp, Real.log_exp, Complex.real_smul,
      smul_eq_mul]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add, show (x : ℂ) + (x : ℂ) * (s - 1) = s * (x : ℂ) by ring, mul_comm]
  · have hexp : Real.exp x ∉ Icc (Real.exp (-A)) (Real.exp A) := fun h ↦
      hx ⟨Real.exp_le_exp.mp h.1, Real.exp_le_exp.mp h.2⟩
    simp only [indicator_of_notMem hx, indicator_of_notMem hexp, smul_zero]

/-- Paper: Theorem 7.2.2.1, p. 322. The Mellin transform of an L² logarithmic
profile cut off to the multiplicative interval [exp(−A), exp A] has the stated
Cauchy–Schwarz bound on each vertical line. -/
theorem mellin_compactInterval_bound (A : ℝ) (hA : 0 < A) (F : ℝ → ℂ)
    (hF : MemLp F 2 (volume.restrict (Icc (-A) A))) (s : ℂ) :
    ‖mellin ((Icc (Real.exp (-A)) (Real.exp A)).indicator (fun t ↦ F (Real.log t))) s‖ ≤
      Real.sqrt (2 * A) * (eLpNorm F 2 (volume.restrict (Icc (-A) A))).toReal *
        Real.exp (A * |s.re|) := by
  rw [mellin_compactInterval_eq]
  set μ : Measure ℝ := volume.restrict (Icc (-A) A)
  have hμ_univ : μ univ = ENNReal.ofReal (2 * A) := by
    simp [μ, Real.volume_Icc, sub_neg_eq_add, two_mul]
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  have hF1 : Integrable F μ := hF.integrable one_le_two
  have hbound_ae : ∀ᵐ x ∂μ, ‖F x * Complex.exp (s * (x : ℂ))‖ ≤ Real.exp (A * |s.re|) * ‖F x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, Complex.norm_exp, mul_comm (‖F x‖)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : (s * (x : ℂ)).re = s.re * x := by simp
    rw [hre]
    calc
      s.re * x ≤ |s.re * x| := le_abs_self _
      _ = |s.re| * |x| := abs_mul _ _
      _ ≤ |s.re| * A := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg _)
      _ = A * |s.re| := mul_comm _ _
  have hint : Integrable (fun x ↦ ‖F x * Complex.exp (s * (x : ℂ))‖) μ :=
    (hF1.norm.const_mul (Real.exp (A * |s.re|))).mono'
      (hF.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).norm
      (by filter_upwards [hbound_ae] with x hx; rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have h1 : ‖∫ x, F x * Complex.exp (s * (x : ℂ)) ∂μ‖ ≤
      Real.exp (A * |s.re|) * ∫ x, ‖F x‖ ∂μ := by
    calc
      ‖∫ x, F x * Complex.exp (s * (x : ℂ)) ∂μ‖
          ≤ ∫ x, ‖F x * Complex.exp (s * (x : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, Real.exp (A * |s.re|) * ‖F x‖ ∂μ :=
          integral_mono_ae hint (hF1.norm.const_mul _) hbound_ae
      _ = Real.exp (A * |s.re|) * ∫ x, ‖F x‖ ∂μ := integral_const_mul _ _
  have h2 : ∫ x, ‖F x‖ ∂μ ≤ Real.sqrt (2 * A) * (eLpNorm F 2 μ).toReal := by
    have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) one_le_two hF.aestronglyMeasurable
    have h1_eq : (eLpNorm F 1 μ).toReal = ∫ x, ‖F x‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hF.aestronglyMeasurable.norm]
      congr 1
      exact lintegral_congr fun x ↦ (ofReal_norm (F x)).symm
    have hrpow : (μ univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)).toReal =
        Real.sqrt (2 * A) := by
      rw [hμ_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
        show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * A) (by positivity),
        ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    have hne : eLpNorm F 2 μ * μ univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top hF.eLpNorm_lt_top.ne
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))
    rw [← h1_eq, mul_comm, ← hrpow, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hne hcs
  calc
    ‖∫ x, F x * Complex.exp (s * (x : ℂ)) ∂μ‖
        ≤ Real.exp (A * |s.re|) * ∫ x, ‖F x‖ ∂μ := h1
    _ ≤ Real.exp (A * |s.re|) * (Real.sqrt (2 * A) * (eLpNorm F 2 μ).toReal) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.sqrt (2 * A) * (eLpNorm F 2 μ).toReal * Real.exp (A * |s.re|) := by ring

/-- Paper: Theorem 7.2.2.1, p. 322. An entire function is a Mellin transform
with logarithmic L² input supported in [−A,A] exactly when its imaginary-axis
trace is in L² and its growth is bounded by a constant times exp(A |Re s|). -/
theorem paleyWiener_mellin_compactInterval (A : ℝ) (hA : 0 < A) (g : ℂ → ℂ)
    (hg : Differentiable ℂ g) :
    (∃ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Icc (-A) A)) ∧
      g = mellin ((Icc (Real.exp (-A)) (Real.exp A)).indicator (fun t ↦ F (Real.log t)))) ↔
    ((∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (A * |s.re|)) ∧
      MemLp (fun y : ℝ ↦ g (Complex.I * y)) 2 volume) := by
  have hμ : volume.restrict (Ioo (-A) A) = volume.restrict (Icc (-A) A) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  let f : ℂ → ℂ := fun z ↦ g (Complex.I * z)
  have hf : Differentiable ℂ f := hg.comp (differentiable_id.const_mul Complex.I)
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨⟨Real.sqrt (2 * A) * (eLpNorm F 2 (volume.restrict (Icc (-A) A))).toReal + 1,
      by positivity, fun s ↦ ?_⟩, ?_⟩
    · refine (mellin_compactInterval_bound A hA F hF s).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
    · refine ((paleyWiener_compactInterval A hA f hf).mp ⟨F, hμ.symm ▸ hF, fun z ↦ ?_⟩).2
      change mellin _ (Complex.I * z) = _
      rw [mellin_compactInterval_eq, ← hμ]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      congr 2
      ring
  · rintro ⟨⟨C, hC, hbound⟩, hL2⟩
    have hfbound : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖) := fun z ↦ by
      refine (hbound (Complex.I * z)).trans ?_
      have hre : |(Complex.I * z).re| ≤ ‖z‖ := by
        simpa [Complex.mul_re] using Complex.abs_im_le_norm z
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hA.le))
        hC.le
    obtain ⟨F, hF, hfeq⟩ := (paleyWiener_compactInterval A hA f hf).mpr ⟨⟨C, hC, hfbound⟩, hL2⟩
    refine ⟨F, hμ ▸ hF, funext fun s ↦ ?_⟩
    have hs : g s = f (-Complex.I * s) := by
      change g s = g (Complex.I * (-Complex.I * s))
      congr 1
      calc
        s = -(Complex.I * Complex.I) * s := by simp
        _ = Complex.I * (-Complex.I * s) := by ring
    rw [hs, hfeq (-Complex.I * s), hμ, mellin_compactInterval_eq]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    congr 2
    calc
      Complex.I * (x : ℂ) * (-Complex.I * s) = -(Complex.I * Complex.I) * (s * (x : ℂ)) := by ring
      _ = s * (x : ℂ) := by simp

variable (γ : ℝ) (hγ : 1 < γ)

local notation "Φ[" K "]" =>
  ContinuousLinearMap.comp (cyclicPeriodizationCLM γ hγ) (compactLogProfileInclusion K)

include hγ in
/-- Paper: Proposition 7.2.2.2(1), p. 323. Every orbit meets the interior of the
multiplicative interval [b/a, ba] when its logarithmic width exceeds log γ. -/
theorem cyclicQuotient_surjOn_interval (a b : ℝ) (ha : 1 < a) (hb : 0 < b)
    (hwide : Real.log γ < 2 * Real.log a) :
    SurjOn (fun x : ℝ ↦ ((x / Real.log γ : ℝ) : T))
      (interior (symmInterval[a, b] : Set ℝ)) univ := by
  intro z _
  let L := Real.log γ
  let A := Real.log b - L / 2
  have hL : 0 < L := Real.log_pos hγ
  let r := (AddCircle.equivIco (1 : ℝ) (A / L)) z
  have hr : (r : ℝ) ∈ Ico (A / L) (A / L + 1) := r.property
  refine ⟨(r : ℝ) * L, ?_, ?_⟩
  · change _ ∈ interior (Icc _ _)
    rw [interior_Icc]
    have hl := (div_le_iff₀ hL).mp hr.1
    have hu := mul_lt_mul_of_pos_right hr.2 hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hu
    change L < 2 * Real.log a at hwide
    dsimp only [A] at hl hu
    constructor <;> linarith
  · change (↑((r : ℝ) * L / L) : T) = z
    rw [mul_div_cancel_right₀ _ hL.ne']
    exact AddCircle.coe_equivIco

/-- Multiply a rescaled periodic lift by a fixed compactly supported window. -/
private def windowedCyclicLift (K : Compacts ℝ) (χ : D[K]) (t : ℝ) : S →L[ℂ] D[K] := by
  let g (f : S) (x : ℝ) := cyclicLift f (t * x)
  have hg (f : S) : ContDiff ℝ ∞ (g f) :=
    (cyclicLift_contDiff f).comp (contDiff_const.mul contDiff_id)
  let A : S →ₗ[ℂ] D[K] :=
    { toFun f := ⟨fun x ↦ χ x * g f x, χ.contDiff.mul (hg f), fun x hx ↦ by
        change χ x * g f x = 0
        simp [χ.zero_on_compl hx]⟩
      map_add' f f' := ContDiffMapSupportedIn.ext fun x ↦ mul_add _ _ _
      map_smul' c f := ContDiffMapSupportedIn.ext fun x ↦ mul_left_comm _ _ _ }
  refine ⟨A, (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K).continuous_of_continuous_comp A ?_⟩
  intro n
  choose C hC using fun i : ℕ ↦ K.isCompact.exists_bound_of_continuousOn
    (χ.contDiff.continuous_iteratedDeriv i (by simp)).continuousOn
  let w (i : ℕ) : NNReal := ⟨(n.choose i : ℝ) * |C i| * ‖t ^ (n - i)‖, by positivity⟩
  let p (i : ℕ) : Seminorm ℂ S := elementarySchwartzSeminorm (0, 0, fun _ ↦ n - i, 0)
  let q := ∑ i ∈ Finset.range (n + 1), w i • p i
  have hq : Continuous q := Seminorm.continuous_finsetSum fun i _ ↦
    (elementarySchwartz_withSeminorms.continuous_seminorm _).const_smul (w i)
  apply Seminorm.continuous_of_le (q := q) hq
  intro f
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (apply_nonneg q f) n (A f)).2
  intro x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv n (fun y ↦ χ y * g f y) x‖ ≤ q f
  rw [iteratedDeriv_fun_mul (χ.contDiff.of_le (by simp)).contDiffAt ((hg f).of_le (by simp)).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  have hqf : q f = ∑ i ∈ Finset.range (n + 1), (w i : ℝ) * p i f := by
    change FunLike.coeAddMonoidHom (Seminorm ℂ S) S ℝ _ f = _
    rw [map_sum, Finset.sum_apply]
    rfl
  rw [hqf]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [g]
  rw [iteratedDeriv_comp_const_smul ((cyclicLift_contDiff f).of_le (by simp)) t]
  simp only [norm_mul, Complex.norm_natCast, norm_smul]
  change _ ≤ ((n.choose i : ℝ) * |C i| * ‖t ^ (n - i)‖) * p i f
  simp only [mul_assoc]
  gcongr
  · exact (hC i x hx).trans (le_abs_self _)
  · exact cyclicSeminorm_ge f (n - i) _
/-- A difference of two translated smooth steps partitions unity along each orbit.
The extra width of the interval accommodates the transition between adjacent translates. -/
private theorem compactIntervalSection (a b : ℝ)
    (hwide : Real.log γ < 2 * Real.log a) :
    let K := symmInterval[a, b]
    ∃ s : S →L[ℂ] D[K], RightInverse s ((cyclicPeriodizationCLM γ hγ).comp
      (compactLogProfileInclusion K)) := by
  let L := Real.log γ
  let l := Real.log b - Real.log a
  let w := min L (2 * Real.log a - L)
  have hL : 0 < L := Real.log_pos hγ
  have hw : 0 < w := lt_min hL (sub_pos.mpr hwide)
  have hwL : w ≤ L := min_le_left _ _
  have hwidth : l + L + w ≤ Real.log b + Real.log a := by
    have := min_le_right L (2 * Real.log a - L)
    dsimp only [l, w]
    linarith
  let u (x : ℝ) : ℂ := Real.smoothTransition ((x - l)/w)
  have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const w))
  have u₀ {x} (hx : x ≤ l) : u x = 0 := by
    simp [u, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le)]
  have u₁ {x} (hx : l + w ≤ x) : u x = 1 := by
    simp [u, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).mpr (by linarith) : 1 ≤ (x - l)/w)]
  let K := symmInterval[a, b]
  let χ : D[K] :=
    ⟨fun x ↦ u x - u (x - L), hu.sub (hu.comp (contDiff_id.sub contDiff_const)), fun x hx ↦ by
      change u x - u (x - L) = 0
      change ¬(l ≤ x ∧ x ≤ Real.log b + Real.log a) at hx
      by_cases hxl : l ≤ x
      · have : Real.log b + Real.log a < x := lt_of_not_ge (fun h ↦ hx ⟨hxl, h⟩)
        rw [u₁ (by linarith), u₁ (by linarith), sub_self]
      · rw [u₀ (by linarith), u₀ (by linarith), sub_self]⟩
  let s := windowedCyclicLift K χ L⁻¹
  refine ⟨s, fun f ↦ ?_⟩
  apply Subtype.ext
  funext g
  let r := (AddCircle.equivIco 1 (l/L)) (g.2.1 0)
  let x := (r : ℝ) * L
  have hx : l ≤ x ∧ x < l + L := by
    obtain ⟨hr₁, hr₂⟩ := r.property
    exact ⟨(div_le_iff₀ hL).mp hr₁, by
      change (r : ℝ) * L < l + L
      convert mul_lt_mul_of_pos_right hr₂ hL using 1
      rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul]⟩
  have hxg : (point ((x/L : ℝ) : T)) = g := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun j ↦ ?_) (Subsingleton.elim _ _))
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change (↑((r : ℝ) * L / L) : T) = _
    rw [mul_div_cancel_right₀ _ hL.ne']
    exact AddCircle.coe_equivIco
  have hper (k : ℤ) : cyclicLift f (L⁻¹ * (x + k * L)) = f g := by
    have he : L⁻¹ * (x + k * L) = x/L + k * 1 := by field_simp [hL.ne']
    rw [he, (cyclicLift_periodic f).int_mul k]
    exact congrArg (fun z : G ↦ f z) hxg
  let F := compactLogProfileInclusion K (s f)
  have hterm (k : ℤ) : F.val (x + k * L) = (u (x + k * L) - u (x + k * L - L)) * f g := by
    change (u _ - u _) * cyclicLift f (L⁻¹ * (x + k * L)) = _
    rw [hper]
  have hs := cyclicPeriodization_hasSum γ hγ F x
  change ((cyclicPeriodization γ hγ F) g) = f g
  rw [← hxg, ← hs.tsum_eq, hxg]
  change (∑' k : ℤ, F.val (x + k * L)) = _
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
  · simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
      hterm, Int.cast_zero, Int.cast_one, zero_mul, add_zero, one_mul, add_sub_cancel_right]
    rw [u₀ (x := x - L) (by linarith [hx.2]), u₁ (x := x + L) (by linarith [hx.1])]
    ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [hterm]
    rcases lt_or_ge k 0 with hneg | hpos
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have h := mul_le_mul_of_nonneg_right hk' hL.le
      rw [u₀ (by linarith [hx.2]), u₀ (by linarith [hx.2]), sub_self, zero_mul]
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have h := mul_le_mul_of_nonneg_right hk' hL.le
      rw [u₁ (by linarith [hx.1]), u₁ (by linarith [hx.1]), sub_self, zero_mul]

include hγ in
/-- The periodization of a compactly supported smooth real function is locally finite,
hence summable, smooth, and invariant under translation by `log γ`. -/
private theorem compactSupport_orbitSum_props (K : Compacts ℝ) (u : 𝓓_{K}(ℝ, ℝ)) :
    (∀ y : ℝ, Summable (fun j : ℤ ↦ u (y + (j : ℝ) * Real.log γ))) ∧
    ContDiff ℝ ∞ (fun y : ℝ ↦ ∑' j : ℤ, u (y + (j : ℝ) * Real.log γ)) ∧
    ∀ (y : ℝ) (k : ℤ), (∑' j : ℤ, u (y + (k : ℝ) * Real.log γ + (j : ℝ) * Real.log γ)) =
      ∑' j : ℤ, u (y + (j : ℝ) * Real.log γ) := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hKbound : ∀ t ∈ (K : Set ℝ), |t| ≤ R := fun t ht ↦ by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR ht
  have hloc (y₀ : ℝ) : ∃ s : Finset ℤ, ∀ y ∈ Ioo (y₀ - 1) (y₀ + 1), ∀ j ∉ s,
      u (y + (j : ℝ) * L) = 0 := by
    let N : ℤ := ⌈(R + |y₀| + 1) / L⌉
    refine ⟨Finset.Icc (-N) N, fun y hy j hj ↦ ?_⟩
    apply u.zero_on_compl
    intro hmem
    have h1 : |y + (j : ℝ) * L| ≤ R := hKbound _ hmem
    have h2 : |y| ≤ |y₀| + 1 := by
      rw [abs_le]
      have hy₀ := neg_abs_le y₀
      have hy₀' := le_abs_self y₀
      constructor <;> linarith [hy.1, hy.2]
    have h3 : |(j : ℝ)| * L ≤ R + |y₀| + 1 := by
      have htri : |(j : ℝ) * L| ≤ |y + (j : ℝ) * L| + |y| := by
        calc
          |(j : ℝ) * L| = |(y + (j : ℝ) * L) - y| := by ring_nf
          _ ≤ |y + (j : ℝ) * L| + |y| := abs_sub _ _
      rw [abs_mul, abs_of_pos hL] at htri
      linarith
    have h4 : |(j : ℝ)| ≤ (N : ℝ) :=
      ((le_div_iff₀ hL).mpr h3).trans (Int.le_ceil _)
    have h5 : (-N : ℤ) ≤ j ∧ j ≤ N := by
      have h4' := abs_le.mp h4
      exact ⟨by exact_mod_cast h4'.1, by exact_mod_cast h4'.2⟩
    exact hj (Finset.mem_Icc.mpr h5)
  refine ⟨fun y ↦ ?_, ?_, fun y k ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hloc y
    exact summable_of_ne_finset_zero (s := s) fun j hj ↦ hs y ⟨by linarith, by linarith⟩ j hj
  · rw [contDiff_iff_contDiffAt]
    intro y₀
    obtain ⟨s, hs⟩ := hloc y₀
    have hfin : ContDiff ℝ ∞ (fun y : ℝ ↦ ∑ j ∈ s, u (y + (j : ℝ) * L)) :=
      ContDiff.sum fun j _ ↦ u.contDiff.comp (contDiff_id.add contDiff_const)
    refine hfin.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : y₀ - 1 < y₀) (by linarith : y₀ < y₀ + 1)] with y hy
    exact tsum_eq_sum (hs y hy)
  · have heq : (fun j : ℤ ↦ u (y + (k : ℝ) * L + (j : ℝ) * L)) =
        fun j : ℤ ↦ u (y + ((Equiv.addRight k j : ℤ) : ℝ) * L) := by
      funext j
      change u (y + (k : ℝ) * L + (j : ℝ) * L) = u (y + ((j + k : ℤ) : ℝ) * L)
      push_cast
      congr 1
      ring
    rw [heq]
    exact (Equiv.addRight k).tsum_eq (fun j : ℤ ↦ u (y + (j : ℝ) * L))

/-- Dividing a compactly supported real function by its strictly positive periodization
produces a continuous linear right inverse to fixed-support periodization. -/
private theorem cutoffSection_of_pos (K : Compacts ℝ) (u : 𝓓_{K}(ℝ, ℝ))
    (hpos : ∀ y : ℝ, 0 < ∑' j : ℤ, u (y + (j : ℝ) * Real.log γ)) :
    ∃ η : S →L[ℂ] D[K], RightInverse η Φ[K] ∧ ∀ g y,
      η g y = ((u y / ∑' j : ℤ, u (y + (j : ℝ) * Real.log γ) : ℝ) : ℂ) *
        g (point ((y / Real.log γ : ℝ) : T)) := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  obtain ⟨hsummable, hUdiff, hUper⟩ := compactSupport_orbitSum_props γ hγ K u
  let U (y : ℝ) : ℝ := ∑' j : ℤ, u (y + (j : ℝ) * L)
  let χ : D[K] :=
    ⟨fun y ↦ ((u y / U y : ℝ) : ℂ),
      Complex.ofRealCLM.contDiff.comp (u.contDiff.div hUdiff fun y ↦ (hpos y).ne'),
      fun y hy ↦ by simp [u.zero_on_compl hy]⟩
  let η : S →L[ℂ] D[K] := windowedCyclicLift K χ L⁻¹
  have hη_apply (g : S) (y : ℝ) :
      η g y = ((u y / U y : ℝ) : ℂ) * g (point ((y / L : ℝ) : T)) := by
    change χ y * cyclicLift g (L⁻¹ * y) = _
    rw [inv_mul_eq_div]
    rfl
  refine ⟨η, fun g ↦ ?_, hη_apply⟩
  apply sub_eq_zero.mp
  apply cyclic_eq_zero_of_lifts hL.ne'
  intro x
  change Φ[K] (η g) (point ((x / L : ℝ) : T)) - g (point ((x / L : ℝ) : T)) = 0
  apply sub_eq_zero.mpr
  change cyclicPeriodizationCLM γ hγ (compactLogProfileInclusion K (η g))
      (point ((x / L : ℝ) : T)) = g (point ((x / L : ℝ) : T))
  rw [cyclicPeriodizationCLM_apply]
  have hterm (k : ℤ) :
      (compactLogProfileInclusion K (η g)).val (x + (k : ℝ) * L) =
        ((u (x + (k : ℝ) * L) : ℝ) : ℂ) * (((U x : ℝ) : ℂ)⁻¹ * g (point ((x / L : ℝ) : T))) := by
    change η g (x + (k : ℝ) * L) = _
    rw [hη_apply]
    have hUk : U (x + (k : ℝ) * L) = U x := hUper x k
    have hper : g (point (((x + (k : ℝ) * L) / L : ℝ) : T)) = g (point ((x / L : ℝ) : T)) := by
      have hdiv : (x + (k : ℝ) * L) / L = x / L + (k : ℝ) * 1 := by
        rw [add_div, mul_div_cancel_right₀ _ hL.ne', mul_one]
      change cyclicLift g ((x + (k : ℝ) * L) / L) = cyclicLift g (x / L)
      rw [hdiv]
      exact (cyclicLift_periodic g).int_mul k (x / L)
    rw [hUk, hper, Complex.ofReal_div, div_eq_mul_inv, mul_assoc]
  change (∑' k : ℤ, (compactLogProfileInclusion K (η g)).val (x + (k : ℝ) * L)) = _
  simp_rw [hterm]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  change ((U x : ℝ) : ℂ) * (((U x : ℝ) : ℂ)⁻¹ * g (point ((x / L : ℝ) : T))) = _
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos x).ne'), one_mul]

/-- Paper: Proposition 7.2.2.2(1), p. 323. For a compact log-support set whose
interior meets every orbit, periodization identifies the supported space modulo
its kernel with the smooth circle space, by its action on representatives. -/
theorem compactIntervalPeriodization_quotient_equiv (K : Compacts ℝ)
    (hK : SurjOn (fun x : ℝ ↦ ((x / Real.log γ : ℝ) : T)) (interior (K : Set ℝ)) univ) :
    let P := Φ[K]
    ∃ e : (D[K] ⧸ P.ker) ≃L[ℂ] S, ∀ f : D[K], e (P.ker.mkQL f) = P f := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  have hbump (z : T) : ∃ u : 𝓓_{K}(ℝ, ℝ), (∀ y, 0 ≤ u y) ∧
      ∃ x : ℝ, ((x / L : ℝ) : T) = z ∧ 0 < u x := by
    obtain ⟨x, hx, hxz⟩ := hK (mem_univ z)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let b : ContDiffBump x := ⟨r / 3, r / 2, by positivity, by linarith⟩
    refine ⟨⟨b, b.contDiff, fun y hy ↦ ?_⟩, fun _ ↦ b.nonneg, x, hxz, ?_⟩
    · apply b.zero_of_le_dist
      by_contra hlt
      push Not at hlt
      have hlt' : dist y x < r / 2 := hlt
      have hmem : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball]
        linarith
      exact hy (interior_subset (hball hmem))
    · change 0 < b x
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
      exact zero_lt_one
  choose u hu_nonneg x_of hx_proj hu_pos using hbump
  let U (z : T) (y : ℝ) : ℝ := ∑' j : ℤ, u z (y + (j : ℝ) * L)
  have hU_props (z : T) := compactSupport_orbitSum_props γ hγ K (u z)
  have hU_per (z : T) : Periodic (fun t : ℝ ↦ U z (t * L)) 1 := by
    intro t
    have h1 := (hU_props z).2.2 (t * L) 1
    simpa [U, add_mul] using h1
  let W (z : T) : T → ℝ := (hU_per z).lift
  have hW_cont (z : T) : Continuous (W z) := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
    have heq : W z ∘ ((↑) : ℝ → T) = fun t : ℝ ↦ U z (t * L) := by
      funext t
      exact Function.Periodic.lift_coe (hU_per z) t
    rw [heq]
    exact (hU_props z).2.1.continuous.comp (continuous_id.mul continuous_const)
  have hW_eval (z : T) (y : ℝ) : W z ((y / L : ℝ) : T) = U z y := by
    change (hU_per z).lift ((y / L : ℝ) : T) = U z y
    rw [Function.Periodic.lift_coe, div_mul_cancel₀ _ hL.ne']
  let V (z : T) : Set T := {w : T | 0 < W z w}
  have hV_open (z : T) : IsOpen (V z) := isOpen_lt continuous_const (hW_cont z)
  have hV_cover : (univ : Set T) ⊆ ⋃ z : T, V z := fun z _ ↦ by
    refine mem_iUnion.mpr ⟨z, ?_⟩
    change 0 < W z z
    have hWzz : W z z = U z (x_of z) :=
      (congrArg (W z) (hx_proj z).symm).trans (hW_eval z (x_of z))
    rw [hWzz]
    have hle : u z (x_of z + (0 : ℤ) * L) ≤ U z (x_of z) :=
      ((hU_props z).1 (x_of z)).le_tsum 0 fun j _ ↦ hu_nonneg z _
    simp only [Int.cast_zero, zero_mul, add_zero] at hle
    exact (hu_pos z).trans_le hle
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV_open hV_cover
  let u_sum : 𝓓_{K}(ℝ, ℝ) := ∑ z ∈ s, u z
  have hu_sum_apply (y : ℝ) : u_sum y = ∑ z ∈ s, u z y := by
    change (∑ z ∈ s, u z : 𝓓_{K}(ℝ, ℝ)) y = _
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  have hpos (y : ℝ) : 0 < ∑' j : ℤ, u_sum (y + (j : ℝ) * L) := by
    have htsum : (∑' j : ℤ, u_sum (y + (j : ℝ) * L)) = ∑ z ∈ s, U z y := by
      simp_rw [hu_sum_apply]
      exact Summable.tsum_finsetSum fun z _ ↦ (hU_props z).1 y
    rw [htsum]
    obtain ⟨z₀, hz₀, hmem⟩ := mem_iUnion₂.mp (hs (mem_univ ((y / L : ℝ) : T)))
    have hnonneg : ∀ z ∈ s, 0 ≤ U z y := fun z _ ↦ tsum_nonneg fun j ↦ hu_nonneg z _
    have hpos₀ : 0 < U z₀ y := by
      rw [← hW_eval z₀ y]
      exact hmem
    exact hpos₀.trans_le (Finset.single_le_sum hnonneg hz₀)
  obtain ⟨η, hη, _⟩ := cutoffSection_of_pos γ hγ K u_sum hpos
  let P := Φ[K]
  let e := P.toLinearMap.quotKerEquivOfSurjective hη.surjective
  have hinv : Continuous e.symm := (P.ker.mkQL.continuous.comp η.continuous).congr fun y ↦ by
    change P.ker.mkQL (η y) = e.symm y
    apply e.injective
    exact (hη y).trans (e.apply_symm_apply y).symm
  let d : (D[K] ⧸ P.ker) ≃L[ℂ] S :=
    { e with
      continuous_toFun := P.ker.isQuotientMap_mkQL.continuous_iff.mpr P.continuous
      continuous_invFun := hinv }
  exact ⟨d, fun _ ↦ rfl⟩

/-- Paper: Proposition 7.2.2.2(1), p. 323. The induced isomorphism applies to
a translated multiplicative interval of logarithmic width greater than log γ. -/
theorem compactIntervalPeriodization_quotient_equiv_of_width (a b : ℝ) (ha : 1 < a) (hb : 0 < b)
    (hwide : Real.log γ < 2 * Real.log a) :
    let K := symmInterval[a, b]
    let P := Φ[K]
    ∃ e : (D[K] ⧸ P.ker) ≃L[ℂ] S, ∀ f : D[K], e (P.ker.mkQL f) = P f := by
  clear ha hb
  let P := Φ[symmInterval[a, b]]
  obtain ⟨s, hs⟩ := compactIntervalSection γ hγ a b hwide
  let e := P.toLinearMap.quotKerEquivOfSurjective hs.surjective
  have hinv : Continuous e.symm := (P.ker.mkQL.continuous.comp s.continuous).congr fun y ↦ by
    change P.ker.mkQL (s y) = e.symm y
    apply e.injective
    exact (hs y).trans (e.apply_symm_apply y).symm
  let d : (_ ⧸ P.ker) ≃L[ℂ] S :=
    { e with
      continuous_toFun := P.ker.isQuotientMap_mkQL.continuous_iff.mpr P.continuous
      continuous_invFun := hinv }
  exact ⟨d, fun _ ↦ rfl⟩

/-- Paper: Proposition 7.2.2.2(1), p. 324. Surjectivity of fixed-support
periodization requires the interior of the compact set to meet every orbit. -/
theorem cyclicQuotient_surjOn_interior_of_periodization_surjective (K : Compacts ℝ)
    (hP : Surjective Φ[K]) :
    SurjOn (fun x : ℝ ↦ ((x / Real.log γ : ℝ) : T)) (interior (K : Set ℝ)) univ := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  intro z _
  by_contra hz
  obtain ⟨f, hf⟩ := hP (cyclicExponential 0)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective z
  let x₀ : ℝ := r * L
  have hx₀ : ((x₀ / L : ℝ) : T) = z := by
    rw [show x₀ / L = r from mul_div_cancel_right₀ r hL.ne', hr]
  have hzero_off_int : ∀ y ∉ interior (K : Set ℝ), f y = 0 := by
    have hclosed : IsClosed {y : ℝ | f y = 0} :=
      isClosed_eq f.contDiff.continuous continuous_const
    have hsub : (K : Set ℝ)ᶜ ⊆ {y : ℝ | f y = 0} := fun y hy ↦ f.zero_on_compl hy
    have hcl : (interior (K : Set ℝ))ᶜ ⊆ {y : ℝ | f y = 0} := by
      rw [← closure_compl]
      exact closure_minimal hsub hclosed
    exact fun y hy ↦ hcl hy
  have hterm_zero (k : ℤ) : (compactLogProfileInclusion K f).val (x₀ + (k : ℝ) * L) = 0 := by
    change f (x₀ + (k : ℝ) * L) = 0
    apply hzero_off_int
    intro hint
    apply hz
    refine ⟨x₀ + (k : ℝ) * L, hint, ?_⟩
    have hdiv : (x₀ + (k : ℝ) * L) / L = r + (k : ℝ) := by
      dsimp only [x₀]
      field_simp [hL.ne']
    change ((x₀ + (k : ℝ) * L) / L : ℝ) = z
    rw [hdiv]
    have hk : ((r + (k : ℝ) : ℝ) : T) = (r : T) := by
      rw [QuotientAddGroup.eq]
      exact ⟨-k, by simp⟩
    rw [hk, hr]
  have hval : Φ[K] f (point z) = 0 := by
    rw [← hx₀]
    change cyclicPeriodizationCLM γ hγ (compactLogProfileInclusion K f)
      (point ((x₀ / L : ℝ) : T)) = 0
    rw [cyclicPeriodizationCLM_apply]
    change (∑' k : ℤ, (compactLogProfileInclusion K f).val (x₀ + (k : ℝ) * L)) = 0
    simp_rw [hterm_zero]
    simp
  have hone : Φ[K] f (point z) = 1 := by
    rw [hf]
    change fourier (0 : ℤ) z = 1
    simp
  exact one_ne_zero (hone.symm.trans hval)

/-- Paper: Proposition 7.2.2.2(2), p. 323. A supported profile of zero periodization
is the difference of a unique smooth compactly supported profile and its forward
translate. The solution is supported in the logarithmic image of [γb/a, ba]. -/
theorem compactIntervalPeriodization_kernel_support (a b : ℝ) (ha : 1 < a) (hb : 0 < b)
    (hK : SurjOn (fun x : ℝ ↦ ((x / Real.log γ : ℝ) : T))
      (interior (symmInterval[a, b] : Set ℝ)) univ)
    (φ : D[symmInterval[a, b]]) (hφ : Φ[symmInterval[a, b]] φ = 0) :
    ∃ ψ : 𝓓((⊤ : Opens ℝ), ℂ),
      tsupport (ψ : ℝ → ℂ) ⊆ Icc (Real.log b - Real.log a + Real.log γ) (Real.log b + Real.log a) ∧
      (∀ y, ψ y - ψ (y + Real.log γ) = φ y) ∧
      ∀ v : 𝓓((⊤ : Opens ℝ), ℂ), (∀ y, v y - v (y + Real.log γ) = φ y) → v = ψ := by
  clear ha hb hK
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  let l := Real.log b - Real.log a
  let r := Real.log b + Real.log a
  let F : 𝓢(ℝ, ℂ) := unweightedLogProfile (compactLogProfileInclusion (symmInterval[a, b]) φ)
  have hF (y : ℝ) : F y = φ y := unweightedLogProfile_apply _ y
  have horb (y : ℝ) : HasSum (fun n : ℤ ↦ F (y + (n : ℝ) * L)) 0 := by
    have hs := cyclicPeriodization_hasSum γ hγ (compactLogProfileInclusion (symmInterval[a, b]) φ) y
    change HasSum (fun n : ℤ ↦ φ (y + (n : ℝ) * L)) (Φ[symmInterval[a, b]] φ _) at hs
    rw [hφ] at hs
    change HasSum (fun n : ℤ ↦ φ (y + (n : ℝ) * L)) 0 at hs
    simpa only [hF] using hs
  obtain ⟨g, hg_sum, hg_diff⟩ := schwartzOrbitPrimitive L hL F horb
  have hg_back (y : ℝ) : g y = -(∑' n : ℕ, φ (y - ((n : ℝ) + 1) * L)) := by
    let v (m : ℤ) := F (y + (m : ℝ) * L)
    have hp : Summable (fun n : ℕ ↦ v n) := (horb y).summable.comp_injective Nat.cast_injective
    have hm : Summable (fun n : ℕ ↦ v (-(n + 1))) :=
      (horb y).summable.comp_injective (fun i j h ↦ by omega)
    have h := (hp.hasSum.of_nat_of_neg_add_one hm.hasSum).unique (horb y)
    rw [hg_sum]
    apply eq_neg_of_add_eq_zero_left
    simpa only [v, hF, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one,
      neg_mul, ← sub_eq_add_neg] using h
  have hsupp : support (g : ℝ → ℂ) ⊆ Icc (l + L) r := by
    intro y hy
    by_contra hnot
    apply hy
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · rw [hg_back]
      have hz (n : ℕ) : φ (y - ((n : ℝ) + 1) * L) = 0 := by
        apply φ.zero_on_compl
        change ¬ (l ≤ y - ((n : ℝ) + 1) * L ∧ y - ((n : ℝ) + 1) * L ≤ r)
        intro hmem
        have hpos : 0 ≤ (n : ℝ) * L := mul_nonneg (Nat.cast_nonneg n) hL.le
        linarith [hmem.1]
      simp [hz]
    · rw [hg_sum]
      have hz (n : ℕ) : F (y + (n : ℝ) * L) = 0 := by
        rw [hF]
        apply φ.zero_on_compl
        change ¬ (l ≤ y + (n : ℝ) * L ∧ y + (n : ℝ) * L ≤ r)
        intro hmem
        have hpos : 0 ≤ (n : ℝ) * L := mul_nonneg (Nat.cast_nonneg n) hL.le
        linarith [hmem.2]
      simp [hz]
  have htsupp : tsupport (g : ℝ → ℂ) ⊆ Icc (l + L) r := closure_minimal hsupp isClosed_Icc
  have hcomp : HasCompactSupport (g : ℝ → ℂ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) htsupp
  let ψ : 𝓓((⊤ : Opens ℝ), ℂ) := ⟨(g : ℝ → ℂ), g.smooth ⊤, hcomp, subset_univ _⟩
  refine ⟨ψ, htsupp, fun y ↦ (hg_diff y).symm.trans (hF y), fun v hv ↦ ?_⟩
  apply TestFunction.ext
  intro y
  let w (t : ℝ) : ℂ := v t - ψ t
  have hw_step (t : ℝ) : w (t + L) = w t := by
    have h1 := hv t
    have h2 : ψ t - ψ (t + L) = φ t := (hg_diff t).symm.trans (hF t)
    dsimp only [w]
    linear_combination h2 - h1
  have hw_per (n : ℕ) : w (y + (n : ℝ) * L) = w y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hw_step, ih]
  have hw_comp : HasCompactSupport w := v.hasCompactSupport.sub ψ.hasCompactSupport
  obtain ⟨R, hR⟩ := hw_comp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - y) / L)
  have hnotmem : y + (n : ℝ) * L ∉ tsupport w := fun hmem ↦ by
    have hle : |y + (n : ℝ) * L| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
    have hgt : R < y + (n : ℝ) * L := by
      have := (div_lt_iff₀ hL).mp hn
      linarith
    linarith [le_abs_self (y + (n : ℝ) * L)]
  have hw_zero : w y = 0 := (hw_per n).symm.trans (image_eq_zero_of_notMem_tsupport hnotmem)
  exact sub_eq_zero.mp hw_zero

include hγ in
/-- Paper: Remark 7.2.2.3, p. 323. A compact set containing a slightly
enlarged translated fundamental interval covers the quotient by its interior. -/
theorem cyclicQuotient_surjOn_of_contains (K : Compacts ℝ) (n : ℤ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hK : Icc (n * Real.log γ + Real.log (1 - ε))
      (n * Real.log γ + Real.log (γ + ε)) ⊆ (K : Set ℝ)) :
    SurjOn (fun x : ℝ ↦ ((x / Real.log γ : ℝ) : T)) (interior (K : Set ℝ)) univ := by
  intro z _
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  let r := (AddCircle.equivIco (1 : ℝ) (n : ℝ)) z
  have hr : (r : ℝ) ∈ Ico (n : ℝ) ((n : ℝ) + 1) := r.property
  refine ⟨(r : ℝ) * L, interior_mono hK ?_, ?_⟩
  · rw [interior_Icc]
    constructor
    · have hlog := Real.log_neg (by linarith : 0 < 1 - ε) (by linarith : 1 - ε < 1)
      exact (add_lt_of_neg_right _ hlog).trans_le (mul_le_mul_of_nonneg_right hr.1 hL.le)
    · have hlog : L < Real.log (γ + ε) := Real.log_lt_log (by linarith) (by linarith)
      have hu := mul_lt_mul_of_pos_right hr.2 hL
      rw [add_mul, one_mul] at hu
      exact hu.trans (add_lt_add_right hlog _)
  · change (↑((r : ℝ) * L / L) : T) = z
    rw [mul_div_cancel_right₀ _ hL.ne']
    exact AddCircle.coe_equivIco

/-- Paper: Lemma 7.2.2.4, p. 323. The test space with support in a given
compact set is a closed subspace of the exponential decay space. -/
theorem compactLogProfileInclusion_closed (K : Compacts ℝ)
    (hK : (interior (K : Set ℝ)).Nonempty) :
    IsClosed (range (compactLogProfileInclusion K)) := by
  clear hK
  have he : range (compactLogProfileInclusion K) = ⋂ x : ↥((K : Set ℝ)ᶜ), {f : E | f.val x = 0} := by
    ext f
    rw [compactLogProfileInclusion_range, mem_iInter]
    constructor
    · intro h x
      exact support_subset_iff'.mp ((subset_tsupport _).trans h) x x.property
    · intro h
      exact closure_minimal (support_subset_iff'.mpr fun x hx ↦ h ⟨x, hx⟩) K.isCompact.isClosed
  rw [he]
  apply isClosed_iInter
  intro x
  have hc : Continuous (fun f : E ↦ f.val x) := by
    simpa only [Function.comp_def, SchwartzMap.toBoundedContinuousFunctionCLM_apply, unweightedLogProfile_apply] using
      ((continuous_eval_const (F := BoundedContinuousFunction ℝ ℂ) (x : ℝ)).comp
        ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ).continuous.comp unweightedLogProfile.continuous))
  exact isClosed_eq hc continuous_const

/-- Paper: Lemma 7.2.2.4, p. 323. The test space's uniform derivative topology
agrees with the topology inherited from the exponential decay space. -/
theorem compactLogProfileInclusion_isEmbedding (K : Compacts ℝ)
    (hK : (interior (K : Set ℝ)).Nonempty) :
    IsEmbedding (compactLogProfileInclusion K) := by
  clear hK
  let P := compactLogProfileInclusion K
  have hi : Injective P := by
    intro f g he
    exact ContDiffMapSupportedIn.ext fun x ↦ congrArg (fun F : E ↦ F.val x) he
  let e := LinearEquiv.ofInjective P.toLinearMap hi
  let U := unweightedLogProfile.comp P.range.subtypeL
  have hfun (f : P.range) : (e.symm f : ℝ → ℂ) = (U f : ℝ → ℂ) := by
    obtain ⟨g, rfl⟩ := e.surjective f
    rw [e.symm_apply_apply]
    exact funext fun x ↦ (unweightedLogProfile_apply (P g) x).symm
  have hc : Continuous e.symm := by
    apply (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K).continuous_of_continuous_comp e.symm.toLinearMap
    intro n
    let q := (SchwartzMap.seminorm ℂ 0 n).comp U.toLinearMap
    apply Seminorm.continuous_of_le (q := q) (((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (0,n)).comp U.continuous)
    intro f
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (apply_nonneg q f) n (e.symm f)).2
    intro x _
    rw [hfun]
    exact (U f).norm_iteratedFDeriv_le_seminorm ℂ n x
  let H : D[K] ≃L[ℂ] P.range :=
    { e with continuous_toFun := P.rangeRestrict.continuous, continuous_invFun := hc }
  exact IsEmbedding.subtypeVal.comp H.toHomeomorph.isEmbedding

private theorem transportAbsoluteBasis {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (e : X ≃L[ℂ] Y) {x : ℕ → X} {c : ℕ → StrongDual ℂ X}
    (ha : SchauderBasis.IsAbsolute x c) :
    SchauderBasis.IsAbsolute (e ∘ x) (fun n ↦ (c n).comp e.symm.toContinuousLinearMap) := by
  intro q hq
  obtain ⟨p, hp, h⟩ := ha (q.comp e.toLinearMap) (hq.comp e.continuous)
  refine ⟨p.comp e.symm.toLinearMap, hp.comp e.symm.continuous, fun y ↦ ?_⟩
  have ht (n : ℕ) : (q.comp e.toLinearMap) (c n (e.symm y) • x n) =
      q ((c n).comp e.symm.toContinuousLinearMap y • (e ∘ x) n) :=
    congrArg q (map_smul e _ _)
  change _ ∧ _ ≤ p (e.symm y)
  simpa only [ht] using h (e.symm y)

/-- Paper: Proposition 7.2.2.5(1), p. 324. The Mellin evaluation sequence
is an absolute Schauder basis of the strong quotient dual. This dual is
identified with the annihilator by Lemma 7.2.1.3. -/
theorem cyclicQuotientMellinCoeff_absoluteBasis :
    let δ := cyclicQuotientMellinCoeff γ hγ ∘ freq
    ∃ c : ℕ → StrongDual ℂ (StrongDual ℂ (E ⧸ (cyclicPeriodizationCLM γ hγ).ker)),
      IsSchauderBasis δ c ∧ SchauderBasis.IsAbsolute δ c := by
  let e := periodizationQuotientEquiv γ hγ
  let d := mellinDualEquiv e γ hγ
  have he : d ∘ (cyclicFourierCoeff ∘ freq) = cyclicQuotientMellinCoeff γ hγ ∘ freq := by
    funext n
    exact mellinDualEquiv_apply e γ hγ _
  exact ⟨_, he ▸ transportSchauderBasis d cyclicFourierCoeff_unconditionalBasis.1,
    he ▸ transportAbsoluteBasis d cyclicFourierCoeff_absolute⟩

/-- Paper: Proposition 7.2.2.5(2), p. 324. For an interval wider than a
fundamental interval, all monomials have lifts supported in that same interval,
whose classes are an absolute Schauder basis for the fixed-support quotient. -/
theorem compactIntervalPeriodization_absoluteBasis (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hwide : Real.log γ < 2 * Real.log a) :
    let K := symmInterval[a, b]
    let P := Φ[K]
    ∃ u : ℤ → D[K], (∀ m, P (u m) = cyclicExponential m) ∧
      let basis := P.ker.mkQL ∘ u ∘ freq
      let coeff := fun n ↦ (cyclicFourierCoeff (freq n)).comp (P.ker.liftQL P le_rfl)
      IsSchauderBasis basis coeff ∧ SchauderBasis.IsAbsolute basis coeff := by
  let P := Φ[symmInterval[a, b]]
  obtain ⟨e, he⟩ := compactIntervalPeriodization_quotient_equiv_of_width γ hγ a b
    ((Real.log_pos_iff ha.le).mp (by linarith [Real.log_pos hγ])) hb hwide
  choose u hu using fun m ↦ P.ker.mkQ_surjective (e.symm (cyclicExponential m))
  refine ⟨u, fun m ↦ (he _).symm.trans ((congrArg e (hu m)).trans (e.apply_symm_apply _)), ?_⟩
  have hbasis : P.ker.mkQL ∘ u ∘ freq = e.symm ∘ (cyclicExponential ∘ freq) :=
    funext fun n ↦ hu (freq n)
  have hd : P.ker.liftQL P le_rfl = e.toContinuousLinearMap := by
    ext z
    obtain ⟨f, rfl⟩ := P.ker.mkQ_surjective z
    exact (he f).symm
  dsimp only
  rw [hbasis, hd]
  exact ⟨transportSchauderBasis e.symm cyclicExponential_absoluteBasis.1,
    transportAbsoluteBasis e.symm cyclicExponential_absoluteBasis.2⟩

/-- Paper: Proposition 7.2.2.5(2), p. 324. Descending the restricted Mellin
evaluations gives an absolute Schauder basis of the strong fixed-support quotient dual. -/
theorem compactIntervalPeriodization_dual_absoluteBasis (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hwide : Real.log γ < 2 * Real.log a) :
    let K := symmInterval[a, b]
    let P := Φ[K]
    let δ := fun n ↦ (Real.log γ : ℂ) •
      (cyclicFourierCoeff (freq n)).comp (P.ker.liftQL P le_rfl)
    ∃ c : ℕ → StrongDual ℂ (StrongDual ℂ (D[K] ⧸ P.ker)),
      IsSchauderBasis δ c ∧ SchauderBasis.IsAbsolute δ c := by
  let P := Φ[symmInterval[a, b]]
  obtain ⟨e, he⟩ := compactIntervalPeriodization_quotient_equiv_of_width γ hγ a b
    ((Real.log_pos_iff ha.le).mp (by linarith [Real.log_pos hγ])) hb hwide
  let d := mellinDualEquiv e γ hγ
  have hd : d ∘ (cyclicFourierCoeff ∘ freq) = fun n ↦
      (Real.log γ : ℂ) • (cyclicFourierCoeff (freq n)).comp (P.ker.liftQL P le_rfl) := by
    funext n
    rw [Function.comp_apply, mellinDualEquiv_apply]
    congr 2
    ext z
    obtain ⟨f, rfl⟩ := P.ker.mkQ_surjective z
    exact he f
  exact ⟨_, hd ▸ transportSchauderBasis d cyclicFourierCoeff_unconditionalBasis.1,
    hd ▸ transportAbsoluteBasis d cyclicFourierCoeff_absolute⟩

include hγ in
/-- Paper: Remark 7.2.2.6, p. 325. A nonnegative smooth cutoff equal to one on
a fundamental interval has periodization at least one at every representative. -/
theorem cyclicCutoff_one_le_periodization (K : Compacts ℝ) (u : 𝓓_{K}(ℝ, ℝ))
    (hu : ∀ y, 0 ≤ u y) (hplateau : EqOn (u : ℝ → ℝ) 1 (Icc 0 (Real.log γ))) (y : ℝ) :
    1 ≤ ∑' j : ℤ, u (y + j * Real.log γ) := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  have hs := (compactSupport_orbitSum_props γ hγ K u).1 y
  let j₀ : ℤ := -⌊y / L⌋
  have hj₀ : y + (j₀ : ℝ) * L ∈ Icc 0 L := by
    have h1 := Int.floor_le (y / L)
    have h2 := Int.lt_floor_add_one (y / L)
    have h3 : (j₀ : ℝ) = -(⌊y / L⌋ : ℝ) := by simp [j₀]
    rw [h3]
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hL.le
      rw [div_mul_cancel₀ _ hL.ne'] at this
      linarith
    · have := mul_lt_mul_of_pos_right h2 hL
      rw [div_mul_cancel₀ _ hL.ne', add_mul, one_mul] at this
      linarith
  have hval : u (y + (j₀ : ℝ) * L) = 1 := hplateau hj₀
  rw [← hval]
  exact hs.le_tsum j₀ fun j _ ↦ hu _

/-- Paper: Remark 7.2.2.6, p. 325. Dividing a nonnegative cutoff by its
periodization and multiplying by the periodic lift gives a continuous section.
Its values have the cutoff's fixed compact support bound, so the same formula
gives both the ordinary and the exponential Schwartz sections. -/
theorem cyclicPeriodization_cutoffSection (K : Compacts ℝ) (u : 𝓓_{K}(ℝ, ℝ))
    (hu : ∀ y, 0 ≤ u y) (hplateau : EqOn (u : ℝ → ℝ) 1 (Icc 0 (Real.log γ))) :
    ∃ η : S →L[ℂ] D[K], RightInverse η Φ[K] ∧ ∀ g y,
      η g y = ((u y / ∑' j : ℤ, u (y + j * Real.log γ) : ℝ) : ℂ) *
        g (point ((y / Real.log γ : ℝ) : T)) :=
  cutoffSection_of_pos γ hγ K u fun y ↦
    zero_lt_one.trans_le (cyclicCutoff_one_le_periodization γ hγ K u hu hplateau y)

/-- Paper: Remark 7.2.2.6, p. 325. Periodization on ordinary Schwartz
profiles has a continuous linear right inverse. -/
theorem cyclicSchwartzPeriodization_hasSection :
    ∃ s : S →L[ℂ] 𝓢(ℝ, ℂ), Function.RightInverse s (cyclicSchwartzPeriodization γ hγ) := by
  obtain ⟨s, hs⟩ := compactIntervalSection γ hγ γ 1 (by linarith [Real.log_pos hγ])
  exact ⟨unweightedLogProfile.comp ((compactLogProfileInclusion _).comp s), hs⟩

/-- Paper: Remark 7.2.2.6, p. 325. Periodization on exponential Schwartz
profiles has a continuous linear right inverse. -/
theorem cyclicPeriodization_hasSection :
    ∃ s : S →L[ℂ] E, Function.RightInverse s (cyclicPeriodizationCLM γ hγ) := by
  obtain ⟨s, hs⟩ := compactIntervalSection γ hγ γ 1 (by linarith [Real.log_pos hγ])
  exact ⟨(compactLogProfileInclusion _).comp s, hs⟩

/-- The enumeration of the rank-one lattice `Fin 1 → ℤ` by `ℕ`, through `Equiv.intEquivNat`. -/
abbrev latticeIndex : ℕ ≃ (Fin 1 → ℤ) :=
  (freq).trans (Equiv.funUnique (Fin 1) ℤ).symm

/-- The weight `1 + |k|` of the `n`-th lattice point `k` in the enumeration `latticeIndex`. -/
def latticeWeight (n : ℕ) : ℝ := 1 + |((freq n : ℤ) : ℝ)|

/-- The lattice weight of the `n`-th point is between `(n + 1) / 2` and `n + 1`, and at least `1`. -/
theorem latticeWeight_bounds (n : ℕ) :
    1 ≤ latticeWeight n ∧ latticeWeight n ≤ n + 1 ∧ (n : ℝ) + 1 ≤ 2 * latticeWeight n := by
  obtain ⟨m, rfl⟩ := Equiv.intEquivNat.surjective n
  rw [latticeWeight, Equiv.symm_apply_apply]
  cases m with
  | ofNat m =>
    change 1 ≤ 1 + |(m : ℝ)| ∧ 1 + |(m : ℝ)| ≤ ((2 * m : ℕ) : ℝ) + 1 ∧
      ((2 * m : ℕ) : ℝ) + 1 ≤ 2 * (1 + |(m : ℝ)|)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg m)]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith⟩
  | negSucc m =>
    simp only [Int.cast_negSucc, abs_neg]
    change _ ∧ _ ≤ ((2 * m + 1 : ℕ) : ℝ) + 1 ∧ ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ _
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith [Nat.cast_nonneg (α := ℝ) m], by linarith⟩

private theorem rapidBound_eq (a : (Fin 1 → ℤ) → ℂ) (j : ℕ) :
    rapidDecaySequenceBound j a =
      ∑' n, ENNReal.ofReal (latticeWeight n ^ j * ‖a (latticeIndex n)‖) := by
  unfold rapidDecaySequenceBound
  rw [← latticeIndex.tsum_eq]
  apply tsum_congr
  intro n
  have hw : 0 ≤ latticeWeight n := zero_le_one.trans (latticeWeight_bounds n).1
  rw [ENNReal.ofReal_mul (pow_nonneg hw _), ENNReal.ofReal_pow hw, ofReal_norm]
  congr 2
  rw [latticeWeight, ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  congr 1
  change ‖(WithLp.toLp 2 (fun i ↦ ((latticeIndex n i : ℤ) : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ₑ = _
  rw [← ofReal_norm, EuclideanSpace.norm_eq]
  simp [latticeIndex, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- A sequence on the rank-one lattice decays rapidly exactly when it is summable against every
power of the lattice weight. -/
theorem rapidSequence_mem_iff (a : (Fin 1 → ℤ) → ℂ) :
    a ∈ rapidDecaySequenceSubmodule 1 ↔
      ∀ j : ℕ, Summable (fun n ↦ latticeWeight n ^ j * ‖a (latticeIndex n)‖) := by
  change (∀ j, rapidDecaySequenceBound j a < ⊤) ↔ _
  have hw (j n : ℕ) : 0 ≤ latticeWeight n ^ j * ‖a (latticeIndex n)‖ :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (latticeWeight_bounds n).1) _) (norm_nonneg _)
  simp_rw [rapidBound_eq]
  constructor
  · intro h j
    simpa only [ENNReal.toReal_ofReal (hw j _)] using ENNReal.summable_toReal (h j).ne
  · intro h j
    rw [← ENNReal.ofReal_tsum_of_nonneg (hw j) (h j)]
    exact ENNReal.ofReal_lt_top

private theorem rapidSeminorm_eq (a : RapidDecaySequence 1) (j : ℕ) :
    rapidDecaySequenceSeminorm j a = ∑' n, latticeWeight n ^ j * ‖a (latticeIndex n)‖ := by
  change (rapidDecaySequenceBound j a.val).toReal = _
  rw [rapidBound_eq, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro n
  exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (zero_le_one.trans (latticeWeight_bounds n).1) _)
    (norm_nonneg _))
/-- Each coordinate of a rapidly decaying sequence on the rank-one lattice is continuous. -/
theorem rapidCoordinate_continuous (n : ℕ) :
    Continuous (fun a : RapidDecaySequence 1 ↦ a (latticeIndex n)) := by
  let L : RapidDecaySequence 1 →ₗ[ℂ] ℂ :=
    { toFun a := a (latticeIndex n), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let p (j : ℕ) : Seminorm ℂ (RapidDecaySequence 1) := rapidDecaySequenceSeminorm j
  have hp : WithSeminorms p := rapidDecaySequence_withSeminorms
  apply hp.continuous_normedSpace_rng ℂ L
  refine ⟨{0}, 1, fun a ↦ ?_⟩
  have hs := (rapidSequence_mem_iff a.val).mp a.property 0
  simp only [pow_zero, one_mul] at hs
  have h : ‖L a‖ ≤ p 0 a := by
    rw [show p 0 a = _ from rapidSeminorm_eq a 0]
    simp only [pow_zero, one_mul]
    exact hs.le_tsum n (fun _ _ ↦ norm_nonneg _)
  simpa [Seminorm.comp_apply] using h

private theorem summable_latticeWeight_inv_sq : Summable (fun n ↦ (latticeWeight n ^ 2)⁻¹) := by
  have h := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Nat.succ_injective
  apply (h.mul_left 4).of_nonneg_of_le (fun n ↦ by positivity)
  intro n
  change (latticeWeight n ^ 2)⁻¹ ≤ 4 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hn := (latticeWeight_bounds n).2.2
  have hw := (latticeWeight_bounds n).1
  rw [Nat.cast_succ, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos (by linarith))
    (sq_pos_of_pos (by positivity))]
  nlinarith [sq_nonneg (latticeWeight n), mul_self_le_mul_self (by positivity : 0 ≤ (n : ℝ) + 1) hn]

section RapidSynthesis

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
  {ι : Type*} {p : ι → Seminorm ℂ X}

/-- Synthesis from polynomially growing vectors with rapidly decreasing, separating coordinates. -/
private theorem rapidSynthesisEquiv (hX : IsFrechetTVS X) (hp : WithSeminorms p)
    (b : ℕ → X) (c : ℕ → StrongDual ℂ X)
    (hortho : ∀ n m, c n (b m) = if n = m then 1 else 0)
    (hsep : ∀ x, (∀ n, c n x = 0) → x = 0)
    (hgrowth : ∀ i, ∃ (C : ℝ) (k : ℕ), ∀ n, p i (b n) ≤ C * latticeWeight n ^ k)
    (hdecay : ∀ (j : ℕ) (x : X), ∃ C : ℝ, ∀ n, latticeWeight n ^ j * ‖c n x‖ ≤ C) :
    ∃ e : X ≃L[ℂ] RapidDecaySequence 1, ∀ x n, e x (latticeIndex n) = c n x := by
  classical
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _, hmet, hcomplete⟩ := hX
  let : PolynormableSpace ℂ X := hp.toPolynormableSpace
  let R := RapidDecaySequence 1
  have hR : IsFrechetTVS R := rapidDecaySequence_isFrechet
  let : MetrizableSpace R := hR.2.2.1
  let : BarrelledSpace ℂ R := isFrechetTVS_barrelled hR
  let coord (n : ℕ) : R →L[ℂ] ℂ :=
    { toFun a := a (latticeIndex n), map_add' _ _ := rfl, map_smul' _ _ := rfl,
      cont := rapidCoordinate_continuous n }
  let t (a : R) (n : ℕ) := coord n a • b n
  have ht (a : R) : Summable (t a) := by
    apply summable_iff_cauchySeq_finset.mpr
    rw [CauchySeq, cauchy_map_iff', uniformity_eq_comap_nhds_zero, Filter.tendsto_comap_iff,
      hp.tendsto_nhds]
    intro i ε hε
    obtain ⟨C, k, hC⟩ := hgrowth i
    let j : X →ₗ[ℂ] LocalBanach (p i) := UniformSpace.Completion.toComplL.toLinearMap.comp LinearMap.id
    have hj (x : X) : ‖j x‖ = p i x := localBanach_norm_coe (p i) x
    have hsum : Summable (fun n ↦ j (t a n)) := by
      apply Summable.of_norm
      apply (((rapidSequence_mem_iff a.val).mp a.property k).mul_left C).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _)
      intro n
      rw [hj, show p i (t a n) = ‖coord n a‖ * p i (b n) from map_smul_eq_mul ..]
      calc
        _ ≤ ‖coord n a‖ * (C * latticeWeight n ^ k) := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
        _ = _ := by change _ = C * (latticeWeight n ^ k * ‖coord n a‖); ring
    have ht' := cauchy_map_iff'.mp (summable_iff_cauchySeq_finset.mp hsum)
    rw [tendsto_uniformity_iff_dist_tendsto_zero, Metric.tendsto_nhds] at ht'
    filter_upwards [ht' ε hε] with z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm', ← map_sum, ← map_sum,
      ← map_sub, hj] at hz
    simpa only [sub_zero, Function.comp_apply] using hz
  let synthesisSum (N : ℕ) := ∑ n ∈ Finset.range N, (coord n).smulRight (b n)
  have htend : Filter.Tendsto (fun N a ↦ synthesisSum N a) Filter.atTop (𝓝 (fun a ↦ ∑' n, t a n)) := by
    apply tendsto_pi_nhds.mpr
    intro a
    simpa only [synthesisSum, sum_apply, ContinuousLinearMap.smulRight_apply] using (ht a).hasSum.tendsto_sum_nat
  let A : R →L[ℂ] X := continuousLinearMapOfTendsto synthesisSum htend
  have hc (a : R) (n : ℕ) : c n (A a) = coord n a := by
    have h := (ht a).hasSum.mapL (c n)
    change HasSum (fun m ↦ c n (coord m a • b m)) (c n (A a)) at h
    simp only [map_smul, hortho, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    simpa using h.tsum_eq.symm
  have hinj : Injective A := by
    intro a d he
    apply Subtype.ext
    funext i
    obtain ⟨n, rfl⟩ := latticeIndex.surjective i
    exact (hc a n).symm.trans ((congrArg (c n) he).trans (hc d n))
  have hsurj : Surjective A := by
    intro x
    let v (i : Fin 1 → ℤ) := c (latticeIndex.symm i) x
    have hv : v ∈ rapidDecaySequenceSubmodule 1 := by
      apply (rapidSequence_mem_iff v).mpr
      intro j
      obtain ⟨C, hC⟩ := hdecay (j + 2) x
      apply (summable_latticeWeight_inv_sq.mul_right C).of_nonneg_of_le
        (fun n ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (latticeWeight_bounds n).1) _) (norm_nonneg _))
      intro n
      simp only [v, latticeIndex.symm_apply_apply]
      rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le (latticeWeight_bounds n).1))]
      simpa only [pow_add, mul_right_comm] using hC n
    let a : R := ⟨v, hv⟩
    refine ⟨a, sub_eq_zero.mp (hsep _ fun n ↦ ?_)⟩
    rw [map_sub, hc]
    change c (latticeIndex.symm (latticeIndex n)) x - c n x = 0
    simp
  let e := LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  have hop : IsOpenMap A := isOpenMap_of_surjective_toLF (isLFSpace_of_isFrechetTVS ⟨inferInstance,
    inferInstance, hmet, hcomplete⟩) (X := fun _ ↦ R) (fun _ ↦ hR) (fun _ ↦ ContinuousLinearMap.id ℂ R)
    (fun _ ↦ Subset.rfl) (fun a ↦ ⟨0, a, rfl⟩) A hsurj
  let d : R ≃L[ℂ] X :=
    { e with continuous_toFun := A.continuous, continuous_invFun := e.toEquiv.continuous_symm_iff.mpr hop }
  refine ⟨d.symm, fun x n ↦ ?_⟩
  have h := hc (d.symm x) n
  change c n (d (d.symm x)) = d.symm x (latticeIndex n) at h
  simpa only [d.apply_symm_apply] using h.symm

end RapidSynthesis

/-- Paper: Remark 7.2.2.6, p. 325. The normalized Fourier coefficients identify
the circle Schwartz space with the space of rapidly decreasing integer sequences. -/
theorem cyclicSchwartz_fourier_equiv_rapidDecay :
    ∃ e : S ≃L[ℂ] RapidDecaySequence 1, ∀ f n,
      e f (latticeIndex n) = cyclicFourierCoeff (freq n) f := by
  let : T2Space S := elementarySchwartz_t2
  let b := cyclicExponential ∘ freq
  let c := cyclicFourierCoeff ∘ freq
  have hb := cyclicExponential_absoluteBasis.1
  have hn (m : ℤ) : ‖cyclicFrequency m‖ = (2 * Real.pi) * |(m : ℝ)| := by
    simp [cyclicFrequency, abs_of_pos Real.pi_pos]
  apply rapidSynthesisEquiv elementarySchwartz_isFrechet elementarySchwartz_withSeminorms b c hb.1
  · intro f hf
    have h := hb.2 f
    change HasSum (fun n ↦ c n f • b n) f (SummationFilter.conditional ℕ) at h
    simp only [hf, zero_smul] at h
    exact h.unique (by simp)
  · intro i
    let k := i.2.2.1 0
    refine ⟨(2 * Real.pi) ^ k, k, fun n ↦ cyclicSeminorm_le _ i (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (latticeWeight_bounds n).1) _)) fun x _ ↦ ?_⟩
    let m := freq n
    have hd := cyclicTerm_deriv (cyclicExponential m) m k
    simp only [cyclicFourierCoeff_exponential, ite_true, one_smul, mul_one] at hd
    change ‖iteratedDeriv k (cyclicLift (cyclicExponential m)) x‖ ≤ _
    rw [hd, norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_pow, hn, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by
      change |(m : ℝ)| ≤ 1 + |(m : ℝ)|
      linarith) _) (by positivity)
  · intro j f
    let p := (elementarySchwartzSeminorm (0, 0, fun _ ↦ j, 0) : Seminorm ℂ S)
    refine ⟨‖cyclicFourierCoeff 0 f‖ + p f, fun n ↦ ?_⟩
    let m := freq n
    by_cases hm : m = 0
    · change (1 + |(m : ℝ)|) ^ j * ‖cyclicFourierCoeff m f‖ ≤ _
      rw [hm]
      simp only [Int.cast_zero, abs_zero, add_zero, one_pow, one_mul]
      exact le_add_of_nonneg_right (apply_nonneg p f)
    · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hw : latticeWeight n ≤ ‖cyclicFrequency m‖ := by
        rw [hn]
        change 1 + |(m : ℝ)| ≤ _
        nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (m : ℝ))]
      have h := norm_fourierCoeffOn_iteratedDeriv_cyclic f m j
      rw [fourierCoeffOn_iteratedDeriv_cyclic, norm_mul, norm_pow] at h
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (latticeWeight_bounds n).1) hw j) (norm_nonneg _)).trans ?_
      exact h.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Paper: Remark 7.2.2.6, p. 325. The circle Schwartz space is topologically
and linearly isomorphic to the space of rapidly decreasing integer sequences. -/
theorem cyclicSchwartz_equiv_rapidDecay :
    Nonempty (S ≃L[ℂ] RapidDecaySequence 1) :=
  ⟨cyclicSchwartz_fourier_equiv_rapidDecay.choose⟩

/-- Paper: Remark 7.2.2.6, p. 325. The real Schwartz space is topologically
and linearly isomorphic to the space of rapidly decreasing sequences. -/
theorem realSchwartz_equiv_rapidDecay :
    Nonempty (𝓢(ℝ, ℂ) ≃L[ℂ] RapidDecaySequence 1) := by
  let V := EuclideanSpace ℝ (Fin 1)
  let J := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)
  obtain ⟨b, B, hb, hg, hd⟩ := euclideanSchwartz_hermite_estimates 1 (by decide)
  change ∀ n, J (b n) = B n at hb
  let c (n : ℕ) := (innerSL ℂ (B n)).comp J
  have hc (n : ℕ) (f : 𝓢(V, ℂ)) : c n f = B.repr (J f) n := (B.repr_apply_apply _ _).symm
  let e : V ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ _
  suffices h : ∃ d : 𝓢(V, ℂ) ≃L[ℂ] RapidDecaySequence 1,
      ∀ x n, d x (latticeIndex n) = c n x from
    ⟨(schwartzChangeVariable ℂ e).trans h.choose⟩
  apply rapidSynthesisEquiv (euclideanSchwartz_frechet 1) (schwartz_withSeminorms ℂ V ℂ) b c
  · intro n m
    rw [hc, hb, B.repr_self]
    by_cases h : n = m <;> simp [h, lp.single_apply]
  · intro f hf
    have hJ : J f = 0 := by
      apply B.repr.injective
      ext n
      rw [map_zero]
      exact (hc n f).symm.trans (hf n)
    apply SchwartzMap.ext
    have he := f.coeFn_toLp 2 (volume : Measure V)
    change f.toLp 2 (volume : Measure V) = 0 at hJ
    rw [hJ] at he
    exact congrFun ((f.continuous.ae_eq_iff_eq _ continuous_const).mp
      (he.symm.trans (Lp.coeFn_zero ..)))
  · intro i
    obtain ⟨C, k, hC, h⟩ := hg _ ((schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i)
    refine ⟨C * 2 ^ k, k, fun n ↦ (h n).trans ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (latticeWeight_bounds n).2.2 k) hC
  · intro j f
    obtain ⟨p, _, h⟩ := hd j
    refine ⟨p f, fun n ↦ ?_⟩
    rw [hc, mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (latticeWeight_bounds n).1) (latticeWeight_bounds n).2.1 j) (norm_nonneg _)).trans (h n f)

/-- Paper: Remark 7.2.2.6, p. 325. In log coordinates the sequence-space
isomorphism of the real Schwartz space assigns the normalized Hermite coefficients. -/
theorem realSchwartz_hermite_equiv_rapidDecay :
    ∃ e : 𝓢(ℝ, ℂ) ≃L[ℂ] RapidDecaySequence 1, ∀ f n,
      e f (latticeIndex n) = ∫ y : ℝ, (GaussianField.hermiteFunction n y : ℂ) * f y := by
  let V := EuclideanSpace ℝ (Fin 1)
  let J := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)
  let b (n : ℕ) : 𝓢(V, ℂ) := hermiteComplexSchwartz ((hermiteIndex 0).symm n)
  let B : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure V)) := hermiteComplexHilbertBasis 0
  have hb (n : ℕ) : J (b n) = B n := (hermiteComplexHilbertBasis_apply 0 n).symm
  have hg := hermiteComplex_enumerated_seminorm_bound 0
  have hd (k : ℕ) : ∃ p : Seminorm ℂ 𝓢(V, ℂ), Continuous p ∧
      ∀ (n : ℕ) (f : 𝓢(V, ℂ)), ‖B.repr (J f) n‖ * ((n : ℝ) + 1) ^ k ≤ p f := by
    apply hermiteComplex_coefficients_bound 0 (hermiteOscillator 1) _ k
    intro a f
    let g := hermiteComplexSchwartz a
    have hg' : ∀ x, g x = ((∏ i, GaussianField.hermiteFunction (a i) (x i) : ℝ) : ℂ) := fun _ ↦ rfl
    have heig := hermiteOscillator_eigen a g hg'
    have hsym := hermiteOscillator_symmetric g f
    change inner ℂ (J g) (J (hermiteOscillator 1 f)) =
      ((2 * (∑ i, a i) + 1 : ℕ) : ℂ) * inner ℂ (J g) (J f)
    rw [hsym, heig, J.map_smul, inner_smul_left]
    simp only [map_natCast, J]
  let c (n : ℕ) := (innerSL ℂ (B n)).comp J
  have hc (n : ℕ) (f : 𝓢(V, ℂ)) : c n f = B.repr (J f) n := (B.repr_apply_apply _ _).symm
  obtain ⟨d, hd_eq⟩ : ∃ d : 𝓢(V, ℂ) ≃L[ℂ] RapidDecaySequence 1,
      ∀ x n, d x (latticeIndex n) = c n x := by
    apply rapidSynthesisEquiv (euclideanSchwartz_frechet 1) (schwartz_withSeminorms ℂ V ℂ) b c
    · intro n m
      rw [hc, hb, B.repr_self]
      by_cases h : n = m <;> simp [h, lp.single_apply]
    · intro f hf
      have hJ : J f = 0 := by
        apply B.repr.injective
        ext n
        rw [map_zero]
        exact (hc n f).symm.trans (hf n)
      apply SchwartzMap.ext
      have he := f.coeFn_toLp 2 (volume : Measure V)
      change f.toLp 2 (volume : Measure V) = 0 at hJ
      rw [hJ] at he
      exact congrFun ((f.continuous.ae_eq_iff_eq _ continuous_const).mp
        (he.symm.trans (Lp.coeFn_zero ..)))
    · intro i
      obtain ⟨C, k, hC, h⟩ := hg _ ((schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i)
      refine ⟨C * 2 ^ k, k, fun n ↦ (h n).trans ?_⟩
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (latticeWeight_bounds n).2.2 k) hC
    · intro j f
      obtain ⟨p, _, h⟩ := hd j
      refine ⟨p f, fun n ↦ ?_⟩
      rw [hc, mul_comm]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (latticeWeight_bounds n).1) (latticeWeight_bounds n).2.1 j)
        (norm_nonneg _)).trans (h n f)
  let eV : V ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ _
  refine ⟨(schwartzChangeVariable ℂ eV).trans d, fun f n ↦ ?_⟩
  change d (schwartzChangeVariable ℂ eV f) (latticeIndex n) = _
  rw [hd_eq]
  change inner ℂ (B n) (J (schwartzChangeVariable ℂ eV f)) = _
  rw [← hb n]
  rw [show inner ℂ (J (b n)) (J (schwartzChangeVariable ℂ eV f)) =
      ∫ x : V, inner ℂ (b n x) ((schwartzChangeVariable ℂ eV f) x) from
      SchwartzMap.inner_toL2_toL2_eq (b n) (schwartzChangeVariable ℂ eV f) volume]
  have hbn (x : V) : b n x = (GaussianField.hermiteFunction n (eV x) : ℂ) := by
    change (hermitePi ((hermiteIndex 0).symm n) x.ofLp : ℂ) = _
    congr 1
    simp only [hermitePi, hermiteIndex, Equiv.funUnique_symm_apply]
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  have hinner : (fun x : V ↦ inner ℂ (b n x) ((schwartzChangeVariable ℂ eV f) x)) =
      fun x : V ↦ (GaussianField.hermiteFunction n (eV x) : ℂ) * f (eV x) := by
    funext x
    rw [hbn, RCLike.inner_apply', Complex.conj_ofReal]
    rfl
  rw [hinner]
  let me : V ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hme_mp : MeasurePreserving me volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hme_eq (x : V) : me x = eV x := rfl
  simp_rw [← hme_eq]
  exact hme_mp.integral_comp' (fun y : ℝ ↦ (GaussianField.hermiteFunction n y : ℂ) * f y)

/-- Paper: Remark 7.2.2.6, p. 325. The kernel of periodization of ordinary
Schwartz functions is topologically and linearly isomorphic to the source. -/
theorem cyclicSchwartzPeriodization_ker_equiv :
    Nonempty ((cyclicSchwartzPeriodization γ hγ).ker ≃L[ℂ] 𝓢(ℝ, ℂ)) := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  let P := cyclicSchwartzPeriodization γ hγ
  let A := ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) - SchwartzMap.compSubConstCLM ℂ (-L)
  have hA (f : 𝓢(ℝ, ℂ)) (x : ℝ) : A f x = f x - f (x + L) := by
    change f x - f (x - -L) = _
    rw [sub_neg_eq_add]
  let D := A.codRestrict P.ker (fun f ↦ by
    apply cyclic_eq_zero_of_lifts hL.ne'
    intro x
    apply (cyclicSchwartzPeriodization_hasSum γ hγ (A f) x).unique
    simpa only [hA] using orbitDifference_hasSum (cyclicSchwartzPeriodization_hasSum γ hγ f x))
  have hsur : Surjective D := by
    intro f
    have horb (x : ℝ) : HasSum (fun n : ℤ ↦ f.val (x + n * L)) 0 := by
      have hs := cyclicSchwartzPeriodization_hasSum γ hγ f.val x
      change HasSum _ (P f.val _) at hs
      rw [show P f.val = 0 from f.property] at hs
      exact hs
    obtain ⟨g, _, hg⟩ := schwartzOrbitPrimitive L hL f.val horb
    exact ⟨g, Subtype.ext (SchwartzMap.ext fun x ↦ (hA g x).trans (hg x).symm)⟩
  have hinj : Injective D := by
    suffices hz : ∀ f, D f = 0 → f = 0 by
      intro f g h
      exact sub_eq_zero.mp (hz _ (by rw [map_sub, h, sub_self]))
    intro f hf
    have he (x : ℝ) : f x = f (x + L) := sub_eq_zero.mp ((hA f x).symm.trans
      (congrArg (fun v : P.ker ↦ v.val x) hf))
    apply SchwartzMap.ext
    intro x
    have hper (n : ℕ) : f (x + n * L) = f x := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← he, ih]
    have hs := (cyclicSchwartzPeriodization_hasSum γ hγ f x).summable.comp_injective Nat.cast_injective
    change Summable (fun n : ℕ ↦ f (x + (n : ℤ) * L)) at hs
    change f x = 0
    simpa only [Int.cast_natCast, hper, summable_const_iff] using hs
  have : CompleteSpace 𝓢(ℝ, ℂ) := completeSpace_schwartzMap
  have : (uniformity 𝓢(ℝ, ℂ)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let : PolynormableSpace ℂ 𝓢(ℝ, ℂ) := (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  let : MetrizableSpace 𝓢(ℝ, ℂ) := UniformSpace.metrizableSpace
  let : T2Space S := elementarySchwartz_t2
  have : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  have hsrc : IsFrechetTVS 𝓢(ℝ, ℂ) := ⟨inferInstance, inferInstance, inferInstance,
    by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance⟩
  let : IsUniformAddGroup P.ker := P.ker.toAddSubgroup.isUniformAddGroup
  have htgt : IsFrechetTVS P.ker := ⟨inferInstance, inferInstance, MetrizableSpace.subtype _,
    by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance⟩
  let e := LinearEquiv.ofBijective D.toLinearMap ⟨hinj, hsur⟩
  have hop : IsOpenMap D := isOpenMap_of_surjective_toLF (isLFSpace_of_isFrechetTVS htgt)
    (X := fun _ ↦ 𝓢(ℝ, ℂ)) (fun _ ↦ hsrc) (fun _ ↦ ContinuousLinearMap.id ℂ _)
    (fun _ ↦ Subset.rfl) (fun f ↦ ⟨0, f, rfl⟩) D hsur
  let d : 𝓢(ℝ, ℂ) ≃L[ℂ] P.ker :=
    { e with continuous_toFun := D.continuous, continuous_invFun := e.toEquiv.continuous_symm_iff.mpr hop }
  exact ⟨d.symm⟩

/-- Paper: Remark 7.2.2.6, p. 325. A continuous section splits ordinary
periodization. The first coordinate sums the nonnegative translates of the
kernel component. The inverse adds the forward difference to the section. -/
theorem cyclicSchwartzPeriodization_splitting (η : S →L[ℂ] 𝓢(ℝ, ℂ))
    (hη : RightInverse η (cyclicSchwartzPeriodization γ hγ)) :
    let P := cyclicSchwartzPeriodization γ hγ
    ∃ e : 𝓢(ℝ, ℂ) ≃L[ℂ] (𝓢(ℝ, ℂ) × S),
      (∀ h, (e h).2 = P h) ∧
      (∀ h y, (e h).1 y = ∑' j : ℕ, (h - η (P h)) (y + j * Real.log γ)) ∧
      ∀ u g y, e.symm (u, g) y = u y - u (y + Real.log γ) + η g y := by
  let L := Real.log γ
  have hL : 0 < L := Real.log_pos hγ
  let P := cyclicSchwartzPeriodization γ hγ
  let A : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
    ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) - SchwartzMap.compSubConstCLM ℂ (-L)
  have hA (u : 𝓢(ℝ, ℂ)) (y : ℝ) : A u y = u y - u (y + L) := by
    change u y - u (y - -L) = _
    rw [sub_neg_eq_add]
  have hPA (u : 𝓢(ℝ, ℂ)) : P (A u) = 0 := by
    apply cyclic_eq_zero_of_lifts hL.ne'
    intro x
    apply (cyclicSchwartzPeriodization_hasSum γ hγ (A u) x).unique
    simpa only [hA] using orbitDifference_hasSum (cyclicSchwartzPeriodization_hasSum γ hγ u x)
  let inv : (𝓢(ℝ, ℂ) × S) →L[ℂ] 𝓢(ℝ, ℂ) :=
    A.comp (ContinuousLinearMap.fst ℂ 𝓢(ℝ, ℂ) S) + η.comp (ContinuousLinearMap.snd ℂ 𝓢(ℝ, ℂ) S)
  have hinv_apply (u : 𝓢(ℝ, ℂ)) (g : S) (y : ℝ) : inv (u, g) y = u y - u (y + L) + η g y := by
    change A u y + η g y = _
    rw [hA]
  have hPinv (u : 𝓢(ℝ, ℂ)) (g : S) : P (inv (u, g)) = g := by
    change P (A u + η g) = g
    rw [map_add, hPA, zero_add, hη g]
  have hinj : Injective inv := by
    suffices hz : ∀ p, inv p = 0 → p = 0 by
      intro p q h
      exact sub_eq_zero.mp (hz _ (by rw [map_sub, h, sub_self]))
    rintro ⟨u, g⟩ h
    have hg : g = 0 := by
      have hp := congrArg P h
      rw [hPinv, map_zero] at hp
      exact hp
    subst hg
    have hAu : A u = 0 := by
      change A u + η 0 = 0 at h
      rwa [map_zero, add_zero] at h
    have hu : u = 0 := by
      have he (x : ℝ) : u x = u (x + L) :=
        sub_eq_zero.mp ((hA u x).symm.trans (congrArg (fun v : 𝓢(ℝ, ℂ) ↦ v x) hAu))
      apply SchwartzMap.ext
      intro x
      have hper (n : ℕ) : u (x + (n : ℝ) * L) = u x := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← he, ih]
      have hs := (cyclicSchwartzPeriodization_hasSum γ hγ u x).summable.comp_injective
        Nat.cast_injective
      change Summable (fun n : ℕ ↦ u (x + (n : ℤ) * L)) at hs
      change u x = 0
      simpa only [Int.cast_natCast, hper, summable_const_iff] using hs
    exact Prod.ext hu rfl
  have hlift (h : 𝓢(ℝ, ℂ)) : ∃ u : 𝓢(ℝ, ℂ),
      (∀ y, u y = ∑' j : ℕ, (h - η (P h)) (y + (j : ℝ) * L)) ∧ inv (u, P h) = h := by
    have hker : P (h - η (P h)) = 0 := by rw [map_sub, hη (P h), sub_self]
    have horb (y : ℝ) : HasSum (fun n : ℤ ↦ (h - η (P h)) (y + (n : ℝ) * L)) 0 := by
      have hs := cyclicSchwartzPeriodization_hasSum γ hγ (h - η (P h)) y
      change HasSum _ (P (h - η (P h)) _) at hs
      rw [hker] at hs
      exact hs
    obtain ⟨u, hu_sum, hu_diff⟩ := schwartzOrbitPrimitive L hL (h - η (P h)) horb
    refine ⟨u, hu_sum, SchwartzMap.ext fun y ↦ ?_⟩
    rw [hinv_apply, ← hu_diff y]
    change h y - η (P h) y + η (P h) y = h y
    ring
  have hsurj : Surjective inv := fun h ↦ by
    obtain ⟨u, _, hu⟩ := hlift h
    exact ⟨(u, P h), hu⟩
  have : CompleteSpace 𝓢(ℝ, ℂ) := completeSpace_schwartzMap
  have : (uniformity 𝓢(ℝ, ℂ)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  let : PolynormableSpace ℂ 𝓢(ℝ, ℂ) := (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  let : MetrizableSpace 𝓢(ℝ, ℂ) := UniformSpace.metrizableSpace
  have hSchwartzF : IsFrechetTVS 𝓢(ℝ, ℂ) := ⟨inferInstance, inferInstance, inferInstance,
    by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance⟩
  obtain ⟨_, _, hMS, hCS⟩ := elementarySchwartz_isFrechet (m := 0) (n := 1) (r := 0) (F := PUnit)
  let : MetrizableSpace S := hMS
  let : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  have : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace S := hCS
  have hProdF : IsFrechetTVS (𝓢(ℝ, ℂ) × S) := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  have hop : IsOpenMap inv := isOpenMap_of_surjective_toLF (isLFSpace_of_isFrechetTVS hSchwartzF)
    (X := fun _ ↦ 𝓢(ℝ, ℂ) × S) (fun _ ↦ hProdF) (fun _ ↦ ContinuousLinearMap.id ℂ _)
    (fun _ ↦ Subset.rfl) (fun p ↦ ⟨0, p, rfl⟩) inv hsurj
  let eLin := LinearEquiv.ofBijective inv.toLinearMap ⟨hinj, hsurj⟩
  let d : (𝓢(ℝ, ℂ) × S) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
    { eLin with
      continuous_toFun := inv.continuous
      continuous_invFun := eLin.toEquiv.continuous_symm_iff.mpr hop }
  refine ⟨d.symm, fun h ↦ ?_, fun h y ↦ ?_, fun u g y ↦ hinv_apply u g y⟩
  · obtain ⟨u, _, hu⟩ := hlift h
    have hde : d.symm h = (u, P h) := by
      apply d.injective
      rw [d.apply_symm_apply]
      exact hu.symm
    rw [hde]
  · obtain ⟨u, hu_sum, hu⟩ := hlift h
    have hde : d.symm h = (u, P h) := by
      apply d.injective
      rw [d.apply_symm_apply]
      exact hu.symm
    rw [hde]
    exact hu_sum y

/-- Restrict a sequence to an injective subsequence that controls the original weight. -/
private def rapidSubsequence (i : ℕ → ℕ) (hi : Injective i)
    (hw : ∀ n, latticeWeight n ≤ 2 * latticeWeight (i n)) :
    RapidDecaySequence 1 →L[ℂ] RapidDecaySequence 1 := by
  let v (a : RapidDecaySequence 1) (m : Fin 1 → ℤ) := a (latticeIndex (i (latticeIndex.symm m)))
  let term (a : RapidDecaySequence 1) (j n : ℕ) := latticeWeight n ^ j * ‖a (latticeIndex n)‖
  have hs (a : RapidDecaySequence 1) (j : ℕ) : Summable (term a j) :=
    (rapidSequence_mem_iff a.val).mp a.property j
  have hb (a : RapidDecaySequence 1) (j n : ℕ) :
      latticeWeight n ^ j * ‖v a (latticeIndex n)‖ ≤ 2 ^ j * term a j (i n) := by
    simp only [v, latticeIndex.symm_apply_apply, term, ← mul_assoc, ← mul_pow]
    gcongr
    · exact zero_le_one.trans (latticeWeight_bounds n).1
    · exact hw n
  have hv (a : RapidDecaySequence 1) : v a ∈ rapidDecaySequenceSubmodule 1 :=
    (rapidSequence_mem_iff _).2 fun j ↦ (((hs a j).comp_injective hi).mul_left (2 ^ j)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (latticeWeight_bounds n).1) _) (norm_nonneg _)) (hb a j)
  let A : RapidDecaySequence 1 →ₗ[ℂ] RapidDecaySequence 1 :=
    { toFun a := ⟨v a, hv a⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let p (j : ℕ) : Seminorm ℂ (RapidDecaySequence 1) := rapidDecaySequenceSeminorm j
  have hp : WithSeminorms p := rapidDecaySequence_withSeminorms
  refine ⟨A, hp.continuous_of_continuous_comp A fun j ↦ ?_⟩
  apply Seminorm.continuous_of_le (q := (2 ^ j : NNReal) • p j) ((hp.continuous_seminorm j).const_smul _)
  intro a
  change rapidDecaySequenceSeminorm j (A a) ≤ (2 ^ j : ℝ) * rapidDecaySequenceSeminorm j a
  rw [rapidSeminorm_eq, rapidSeminorm_eq]
  refine (((rapidSequence_mem_iff _).mp (hv a) j).tsum_le_tsum (hb a j)
    (((hs a j).comp_injective hi).mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj (hs a j)
    (fun n ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (latticeWeight_bounds n).1) _) (norm_nonneg _)) hi)
    (by positivity)

/-- Paper: Remark 7.2.2.6, p. 325. The product of two rapid-decay sequence
spaces is topologically and linearly isomorphic to one such space. -/
theorem rapidDecaySequence_prod_equiv :
    Nonempty ((RapidDecaySequence 1 × RapidDecaySequence 1) ≃L[ℂ] RapidDecaySequence 1) := by
  let R := RapidDecaySequence 1
  let pick (d : ℕ) := rapidSubsequence (fun n ↦ 2 * n + d) (fun x y h ↦ by change 2 * x + d = 2 * y + d at h; omega) fun n ↦ by
    have h := (latticeWeight_bounds (2 * n + d)).2.2
    push_cast at h
    linarith [(latticeWeight_bounds n).2.1, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d]
  let A := (pick 0).prod (pick 1)
  have hap (a : R) (d n : ℕ) : pick d a (latticeIndex n) = a (latticeIndex (2 * n + d)) := by
    change a (latticeIndex (2 * latticeIndex.symm (latticeIndex n) + d)) = _
    rw [latticeIndex.symm_apply_apply]
  have hinj : Injective A := by
    intro a b h
    apply Subtype.ext
    funext i
    obtain ⟨n, rfl⟩ := latticeIndex.surjective i
    by_cases hn : n%2 = 0
    · have hh := congrArg (fun z : R × R ↦ z.1 (latticeIndex (n/2))) h
      change pick 0 a (latticeIndex (n/2)) = pick 0 b (latticeIndex (n/2)) at hh
      simpa only [hap, show 2 * (n/2) + 0 = n by omega] using hh
    · have hh := congrArg (fun z : R × R ↦ z.2 (latticeIndex (n/2))) h
      change pick 1 a (latticeIndex (n/2)) = pick 1 b (latticeIndex (n/2)) at hh
      simpa only [hap, show 2 * (n/2) + 1 = n by omega] using hh
  have hsurj : Surjective A := by
    rintro ⟨a, b⟩
    let u (n : ℕ) := if n%2 = 0 then a (latticeIndex (n/2)) else b (latticeIndex (n/2))
    let v (i : Fin 1 → ℤ) := u (latticeIndex.symm i)
    have hv (n : ℕ) : v (latticeIndex n) = u n := by simp [v]
    have he (n : ℕ) : u (2 * n) = a (latticeIndex n) := by simp [u]
    have ho (n : ℕ) : u (2 * n + 1) = b (latticeIndex n) := by simp [u, Nat.add_div]
    have hsub (c : R) (d : ℕ) (hd : d ≤ 1) (j : ℕ) :
        Summable (fun n ↦ latticeWeight (2 * n + d) ^ j * ‖c (latticeIndex n)‖) := by
      apply (((rapidSequence_mem_iff c.val).mp c.property j).mul_left (4 ^ j)).of_nonneg_of_le
        (fun n ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (latticeWeight_bounds _).1) _) (norm_nonneg _))
      intro n
      rw [← mul_assoc, ← mul_pow]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply pow_le_pow_left₀ (zero_le_one.trans (latticeWeight_bounds _).1)
      have h := (latticeWeight_bounds (2 * n + d)).2.1
      push_cast at h
      linarith [(latticeWeight_bounds n).2.2, (show (d : ℝ) ≤ 1 by exact_mod_cast hd)]
    have hmem : v ∈ rapidDecaySequenceSubmodule 1 := by
      apply (rapidSequence_mem_iff _).2
      intro j
      simp only [hv]
      apply Summable.even_add_odd
      · simpa only [Nat.add_zero, he] using hsub a 0 (by decide) j
      · simpa only [ho] using hsub b 1 (by decide) j
    let s : R := ⟨v, hmem⟩
    refine ⟨s, Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (Subtype.ext (funext fun i ↦ ?_))⟩
    · obtain ⟨n, rfl⟩ := latticeIndex.surjective i
      exact (hap s 0 n).trans ((hv _).trans (by simpa only [Nat.add_zero] using he n))
    · obtain ⟨n, rfl⟩ := latticeIndex.surjective i
      exact (hap s 1 n).trans ((hv _).trans (ho n))
  obtain ⟨_, _, hm, hc⟩ := (rapidDecaySequence_isFrechet (r := 1))
  let : CompleteSpace R := by rwa [IsUniformAddGroup.rightUniformSpace_eq] at hc
  have hprod : IsFrechetTVS (R × R) := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  have hop : IsOpenMap A := isOpenMap_of_surjective_toLF (isLFSpace_of_isFrechetTVS hprod)
    (X := fun _ ↦ R) (fun _ ↦ rapidDecaySequence_isFrechet) (fun _ ↦ ContinuousLinearMap.id ℂ R)
    (fun _ ↦ Subset.rfl) (fun a ↦ ⟨0, a, rfl⟩) A hsurj
  let e := LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  let d : R ≃L[ℂ] R × R :=
    { e with continuous_toFun := A.continuous, continuous_invFun := e.toEquiv.continuous_symm_iff.mpr hop }
  exact ⟨d.symm⟩

end CompactSupport

end RiemannMasullo
