module

public import RiemannMasullo.Ch10_HardySobolev.Sec2
public import RiemannMasullo.AppC_LCTVS.Sec3b
public import RiemannMasullo.AppC_LCTVS.Sec4
public import Mathlib.Order.Interval.Basic
public import RiemannMasullo.AppA_AlgebraicNT.Sec5b
public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Separation
import all RiemannMasullo.AppC_LCTVS.Sec3a
import all RiemannMasullo.AppC_LCTVS.Sec3a_part2
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import all RiemannMasullo.Ch10_HardySobolev.Sec1
import RiemannMasullo.AppD_SchwartzBruhat.Sec1a
import RiemannMasullo.AppD_SchwartzBruhat.Sec1b
import all RiemannMasullo.AppD_SchwartzBruhat.Sec2b
import all RiemannMasullo.AppD_SchwartzBruhat.Sec3a
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.Bochner.Seminorm
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Real
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Convex.TotallyBounded
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.Integral
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Module structures over test functions and approximate units

Masullo, §10.3, p. 574.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal UniformConvergenceCLM SchwartzMap

namespace RiemannMasullo

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

section RegularizedAction

variable [SecondCountableTopology G]
variable (μ : Measure G) [μ.IsHaarMeasure]
variable (m : G →ₜ* ℝ≥0ˣ)

set_option quotPrecheck false in
local notation "logMod" => (fun x ↦ Real.log ((m x).val : ℝ))
local notation "W" => (fun a b s ↦ CompactIntervalSobolev μ logMod a b s)
set_option quotPrecheck false in
local notation "Lβ" E => E →Lᵤ[ℂ, {s : Set E | Bornology.IsVonNBounded ℂ s}] E

/-- The Hardy–Sobolev density on a compact base interval is positive. -/
private theorem intervalSobolevDensity_pos' (a b s t : ℝ) : 0 < intervalSobolevDensity a b s t := by
  unfold intervalSobolevDensity
  exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- The Hardy–Sobolev density on a compact base interval is continuous. -/
private theorem continuous_intervalSobolevDensity (a b s : ℝ) :
    Continuous (intervalSobolevDensity a b s) := by
  unfold intervalSobolevDensity
  refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl ?_)
  positivity

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
/-- The logarithm of the module is continuous. -/
private theorem continuous_logModule' (m : G →ₜ* ℝ≥0ˣ) :
    Continuous (fun x ↦ Real.log ((m x).val : ℝ)) :=
  Real.continuousOn_log.comp_continuous
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous))
    fun _ ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'

/-- The compact-interval density of a shifted logarithmic coordinate is at most the square of
the endpoint twist times the polynomial factor of the shift, times the density. -/
private theorem intervalSobolevDensity_add_le (a b s : ℝ) (hs : 0 ≤ s) (L t : ℝ) :
    intervalSobolevDensity a b s (L + t) ≤
      (max (Real.exp (a * L)) (Real.exp (b * L)) * (1 + |L|) ^ (s / 2)) ^ 2 *
        intervalSobolevDensity a b s t := by
  unfold intervalSobolevDensity
  have key : ∀ c : ℝ,
      Real.exp (2 * c * (L + t)) = Real.exp (c * L) ^ 2 * Real.exp (2 * c * t) := fun c ↦ by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hM : ∀ c : ℝ, Real.exp (c * L) ≤ max (Real.exp (a * L)) (Real.exp (b * L)) →
      Real.exp (2 * c * t) ≤ max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) →
      Real.exp (2 * c * (L + t)) ≤ max (Real.exp (a * L)) (Real.exp (b * L)) ^ 2 *
        max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) := fun c h1 h2 ↦ by
    rw [key]
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le h1 2) h2 (Real.exp_pos _).le
      (sq_nonneg _)
  have h1 : max (Real.exp (2 * a * (L + t))) (Real.exp (2 * b * (L + t))) ≤
      max (Real.exp (a * L)) (Real.exp (b * L)) ^ 2 *
        max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) :=
    max_le (hM a (le_max_left _ _) (le_max_left _ _))
      (hM b (le_max_right _ _) (le_max_right _ _))
  have hL0 : 0 ≤ 1 + |L| := by positivity
  have hbase : 1 + (L + t) ^ 2 ≤ (1 + |L|) ^ 2 * (1 + t ^ 2) := by
    rcases le_total 0 L with hL | hL
    · rw [abs_of_nonneg hL]
      nlinarith [mul_nonneg hL (sq_nonneg (t - 1)), mul_nonneg hL (sq_nonneg t),
        sq_nonneg (L * t)]
    · rw [abs_of_nonpos hL]
      nlinarith [mul_nonneg (neg_nonneg.2 hL) (sq_nonneg (t + 1)),
        mul_nonneg (neg_nonneg.2 hL) (sq_nonneg t), sq_nonneg (L * t)]
  have hpow : ((1 + |L|) ^ 2) ^ (s / 2) = ((1 + |L|) ^ (s / 2)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL0,
      ← Real.rpow_mul hL0, mul_comm]
  have h2 : (1 + (L + t) ^ 2) ^ (s / 2) ≤
      ((1 + |L|) ^ (s / 2)) ^ 2 * (1 + t ^ 2) ^ (s / 2) :=
    calc (1 + (L + t) ^ 2) ^ (s / 2) ≤ ((1 + |L|) ^ 2 * (1 + t ^ 2)) ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = ((1 + |L|) ^ 2) ^ (s / 2) * (1 + t ^ 2) ^ (s / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = ((1 + |L|) ^ (s / 2)) ^ 2 * (1 + t ^ 2) ^ (s / 2) := by rw [hpow]
  have hmax : 0 ≤ max (Real.exp (a * L)) (Real.exp (b * L)) ^ 2 *
      max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) :=
    mul_nonneg (sq_nonneg _) (le_max_of_le_left (Real.exp_pos _).le)
  calc max (Real.exp (2 * a * (L + t))) (Real.exp (2 * b * (L + t))) *
        (1 + (L + t) ^ 2) ^ (s / 2)
      ≤ max (Real.exp (a * L)) (Real.exp (b * L)) ^ 2 *
          max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) *
        (((1 + |L|) ^ (s / 2)) ^ 2 * (1 + t ^ 2) ^ (s / 2)) :=
        mul_le_mul h1 h2 (by positivity) hmax
    _ = _ := by ring

/-- A pointwise bound for the translated density bounds translation in L². -/
private theorem translate_eLpNorm_le {H : Type*} [Group H] [MeasurableSpace H]
    [MeasurableMul H] (ν : Measure H) [ν.IsMulLeftInvariant] {d : H → ℝ≥0∞}
    (hd : Measurable d) (hd' : ∀ x, d x < ⊤) (g : H) {C : ℝ}
    (hle : ∀ x, d (g * x) ≤ ENNReal.ofReal C ^ 2 * d x)
    (u : H → ℂ) (hu : AEStronglyMeasurable u (ν.withDensity d))
    (ht : AEStronglyMeasurable (fun x ↦ u (g⁻¹ * x)) (ν.withDensity d)) :
    eLpNorm (fun x ↦ u (g⁻¹ * x)) 2 (ν.withDensity d) ≤
      ENNReal.ofReal C * eLpNorm u 2 (ν.withDensity d) := by
  have hI : ∀ v : H → ℂ, ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d) =
      ∫⁻ x, d x * ‖v x‖ₑ ^ (2 : ℝ) ∂ν := fun v ↦
    lintegral_withDensity_eq_lintegral_mul_non_measurable ν hd (ae_of_all _ hd') _
  have hmain : ∫⁻ x, ‖u (g⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d) ≤
      ENNReal.ofReal C ^ 2 * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d) :=
    calc ∫⁻ x, ‖u (g⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d)
        = ∫⁻ x, d x * ‖u (g⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂ν := hI fun x ↦ u (g⁻¹ * x)
      _ = ∫⁻ x, d (g * x) * ‖u (g⁻¹ * (g * x))‖ₑ ^ (2 : ℝ) ∂ν :=
          (lintegral_mul_left_eq_self (fun x ↦ d x * ‖u (g⁻¹ * x)‖ₑ ^ (2 : ℝ)) g).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal C ^ 2 * (d x * ‖u x‖ₑ ^ (2 : ℝ)) ∂ν :=
          lintegral_mono fun x ↦ by
            show d (g * x) * ‖u (g⁻¹ * (g * x))‖ₑ ^ (2 : ℝ) ≤
              ENNReal.ofReal C ^ 2 * (d x * ‖u x‖ₑ ^ (2 : ℝ))
            rw [inv_mul_cancel_left, ← mul_assoc]
            exact mul_le_mul' (hle x) le_rfl
      _ = ENNReal.ofReal C ^ 2 * ∫⁻ x, d x * ‖u x‖ₑ ^ (2 : ℝ) ∂ν :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal C ^ 2 * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d) := by rw [hI u]
  have h2 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ht,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
    ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖u (g⁻¹ * x)‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d)) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal C ^ 2 *
          ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hmain hhalf
    _ = ENNReal.ofReal C *
          (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂(ν.withDensity d)) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hhalf, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, h2, ENNReal.rpow_one]

/-- On a compactly supported continuous representative, translation is continuous
in L² for any locally finite measure. Near a fixed translate a single compact
set contains all the translated supports. -/
private theorem continuous_translate_compact_L2 (ν : Measure G) [IsLocallyFiniteMeasure ν]
    (f : G → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (v : G → Lp ℂ 2 ν) (hv : ∀ g, (v g : G → ℂ) =ᵐ[ν] fun x ↦ f (g⁻¹ * x)) :
    Continuous v := by
  classical
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨K, hK, hK₀⟩ := exists_compact_mem_nhds g₀
  let S := (fun p : G × G ↦ p.1 * p.2) '' (K ×ˢ tsupport f)
  have hS : IsCompact S := (hK.prod hc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  have hbound (y : G) : ‖f y‖ ≤ max M 0 := by
    by_cases hy : f y = 0
    · simp [hy]
    · exact (hM y (subset_tsupport _ hy)).trans (le_max_left _ _)
  have hout {g x : G} (hg : g ∈ K) (hx : x ∉ S) : f (g⁻¹ * x) = 0 := by
    by_contra hn
    exact hx ⟨(g, g⁻¹ * x), ⟨hg, subset_tsupport _ hn⟩, mul_inv_cancel_left _ _⟩
  let D (g x : G) := ‖f (g⁻¹ * x) - f (g₀⁻¹ * x)‖ ^ 2
  have hint : Tendsto (fun g ↦ ∫ x, D g x ∂ν) (𝓝 g₀) (𝓝 (∫ _ : G, (0 : ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (S.indicator (fun _ ↦ (2 * max M 0) ^ 2))
    · exact .of_forall fun g ↦ (show Continuous (D g) by dsimp [D]; fun_prop).aestronglyMeasurable
    · filter_upwards [hK₀] with g hg
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (norm_sub_le _ _).trans (by linarith [hbound (g⁻¹ * x), hbound (g₀⁻¹ * x)])
      · simp [indicator_of_notMem hx, hout hg hx, hout (mem_of_mem_nhds hK₀) hx]
    · exact (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet
    · refine .of_forall fun x ↦ ?_
      have hcont : Continuous (fun g ↦ D g x) := by dsimp [D]; fun_prop
      simpa [D] using hcont.tendsto g₀
  have hsq (g : G) : ‖v g - v g₀‖ ^ 2 = ∫ x, D g x ∂ν := by
    rw [← L2.integral_sq_norm (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v g) (v g₀), hv g, hv g₀] with x h hg h₀
    simp only [h, Pi.sub_apply, hg, h₀, D]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [integral_zero, comp_def, ← hsq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]
    using (Real.continuous_sqrt.tendsto _).comp hint

/-- A continuous positive density whose translates obey a locally uniform bound
gives a strongly continuous left regular representation on weighted L². -/
private theorem exists_translate_weighted_L2 (w C : G → ℝ) (hw : Continuous w)
    (hwpos : ∀ x, 0 < w x) (hC : Continuous C) (hCpos : ∀ g, 0 ≤ C g)
    (hshift : ∀ g x, w (g * x) ≤ C g ^ 2 * w x) :
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
    ∃ T : G →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν),
      (∀ g u, (T g u : G → ℂ) =ᵐ[μ] fun x ↦ u (g⁻¹ * x)) ∧
      Continuous (fun p : G × Lp ℂ 2 ν ↦ T p.1 p.2) := by
  classical
  intro ν
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hμν : μ ≪ ν := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hwpos x)).ne')
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hw
  let S (g : G) (u : Lp ℂ 2 ν) (x : G) := u (g⁻¹ * x)
  have hS (g : G) (u : Lp ℂ 2 ν) : AEStronglyMeasurable (S g u) ν :=
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_const.mul measurable_id)).aestronglyMeasurable
  have hbound (g : G) (u : Lp ℂ 2 ν) :
      eLpNorm (S g u) 2 ν ≤ ENNReal.ofReal (C g) * eLpNorm u 2 ν := by
    apply translate_eLpNorm_le μ hw.measurable.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_lt_top)
      g _ _ (Lp.aestronglyMeasurable u) (hS g u)
    intro x
    rw [← ENNReal.ofReal_pow (hCpos g), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hshift g x)
  have hmem (g : G) (u : Lp ℂ 2 ν) : MemLp (S g u) 2 ν :=
    (hbound g u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u))
  let U (g : G) (u : Lp ℂ 2 ν) := (hmem g u).toLp (S g u)
  have hU (g : G) (u : Lp ℂ 2 ν) : (U g u : G → ℂ) =ᵐ[μ] S g u :=
    hμν.ae_eq (hmem g u).coeFn_toLp
  let L (g : G) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := U g
      map_add' := fun u v ↦ by
        apply Lp.ext
        apply hνμ.ae_eq
        filter_upwards [hU g (u + v), hU g u, hU g v, hμν.ae_eq (Lp.coeFn_add (U g u) (U g v)),
          (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
            (hμν.ae_eq (Lp.coeFn_add u v))] with x h h₁ h₂ h₃ h₄
        exact h.trans (h₄.trans (by simpa [Pi.add_apply, h₁, h₂] using h₃.symm))
      map_smul' := fun c u ↦ by
        apply Lp.ext
        apply hνμ.ae_eq
        filter_upwards [hU g (c • u), hU g u, hμν.ae_eq (Lp.coeFn_smul c (U g u)),
          (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
            (hμν.ae_eq (Lp.coeFn_smul c u))] with x h h₁ h₂ h₃
        exact h.trans (h₃.trans (by simpa [Pi.smul_apply, h₁] using h₂.symm)) }
  have hnorm (g : G) (u : Lp ℂ 2 ν) : ‖L g u‖ ≤ C g * ‖u‖ := by
    change ‖(hmem g u).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (hCpos g), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
      (hbound g u)
  let T (g : G) := (L g).mkContinuous (C g) (hnorm g)
  let ρ : G →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
    { toFun := T
      map_one' := by
        ext u
        apply hνμ.ae_eq
        filter_upwards [hU 1 u] with x h
        simpa [T, L, S] using h
      map_mul' := fun g k ↦ by
        ext u
        apply hνμ.ae_eq
        filter_upwards [hU (g * k) u, hU g (T k u),
          (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (hU k u)]
          with x h h₁ h₂
        change U (g * k) u x = U g (T k u) x
        rw [h, h₁]
        exact (by simpa [S, T, L, Function.comp_def, mul_assoc] using h₂.symm) }
  refine ⟨ρ, hU, ?_⟩
  let D := {u : Lp ℂ 2 ν | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ (u : G → ℂ) =ᵐ[ν] f}
  have hdense : Dense D := by
    intro u
    apply EMetric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨f, hc, he, hf, hm⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by simp) hδ.ne'
    refine ⟨hm.toLp f, ⟨f, hf, hc, hm.coeFn_toLp⟩, ?_⟩
    rw [Lp.edist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub hm.coeFn_toLp)]
    exact he.trans_lt hδε
  have horbit (u : Lp ℂ 2 ν) (hu : u ∈ D) : Continuous (fun g ↦ ρ g u) := by
    obtain ⟨f, hf, hc, hu⟩ := hu
    apply continuous_translate_compact_L2 ν f hf hc
    intro g
    exact hνμ.ae_eq ((hU g u).trans ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (hμν.ae_eq hu)))
  rw [continuous_iff_continuousAt]
  intro p
  let K : ℝ≥0 := ⟨C p.1 + 1, by linarith [hCpos p.1]⟩
  let V := {g : G | C g < K}
  have hV : IsOpen V := isOpen_lt hC continuous_const
  have hp : p ∈ V ×ˢ (univ : Set (Lp ℂ 2 ν)) := ⟨by change C p.1 < C p.1 + 1; linarith, trivial⟩
  apply ContinuousOn.continuousAt _ ((hV.prod isOpen_univ).mem_nhds hp)
  apply continuousOn_prod_of_subset_closure_continuousOn_lipschitzOnWith' _
    (subset_univ D) (fun u _ ↦ hdense u) K
  · intro g hg
    apply LipschitzWith.lipschitzOnWith
    apply (T g).lipschitzWith.weaken
    exact_mod_cast ((T g).opNorm_le_bound (hCpos g) (hnorm g)).trans hg.le
  · exact fun u hu ↦ (horbit u hu).continuousOn

/-- Paper: Definition 10.3.1.1, p. 574. Left translation acts jointly continuously
on the compact-interval Hardy–Sobolev Hilbert space, with the translated function
as its almost-everywhere representative. -/
theorem exists_hardySobolevTranslation (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s) :
    ∃ ρ : G →* (W a b s →L[ℂ] W a b s),
      (∀ g u, (ρ g u : G → ℂ) =ᵐ[μ] fun x ↦ u (g⁻¹ * x)) ∧
      Continuous (fun p : G × W a b s ↦ ρ p.1 p.2) := by
  let w (x : G) := intervalSobolevDensity a b s (logMod x)
  let C (g : G) := max (Real.exp (a * logMod g)) (Real.exp (b * logMod g)) *
    (1 + |logMod g|) ^ (s / 2)
  have hlog := continuous_logModule' m
  have hw : Continuous w := (continuous_intervalSobolevDensity a b s).comp hlog
  have hC : Continuous C := by
    refine Continuous.mul ((Real.continuous_exp.comp (continuous_const.mul hlog)).max
      (Real.continuous_exp.comp (continuous_const.mul hlog))) ?_
    exact (continuous_const.add hlog.abs).rpow_const fun g ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + |logMod g|))
  apply exists_translate_weighted_L2 μ w C hw (fun _ ↦ intervalSobolevDensity_pos' ..) hC
    (fun _ ↦ mul_nonneg (le_max_of_le_left (Real.exp_pos _).le) (Real.rpow_nonneg (by positivity) _))
  intro g x
  have hlogmul : logMod (g * x) = logMod g + logMod x := by
    dsimp only
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.2 (m g).ne_zero) (NNReal.coe_ne_zero.2 (m x).ne_zero)]
  simpa only [w, C, hlogmul] using intervalSobolevDensity_add_le a b s _hs (logMod g) (logMod x)

/-- Paper: Definition 10.3.1.1, p. 574. Choose the regular representation characterized
by the left-translation formula. -/
def hardySobolevTranslation (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    G →* (W a b s →L[ℂ] W a b s) :=
  (exists_hardySobolevTranslation μ m a b s hab hs).choose

/-- Paper: Definition 10.3.1.1, p. 574. The action has the left-translation formula
on representatives almost everywhere. -/
theorem hardySobolevTranslation_apply (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (g : G) (u : W a b s) :
    (hardySobolevTranslation μ m a b s hab hs g u : G → ℂ) =ᵐ[μ]
      fun x ↦ u (g⁻¹ * x) :=
  (exists_hardySobolevTranslation μ m a b s hab hs).choose_spec.1 g u

/-- Continuity of a Bruhat-smooth function follows already from order zero.
Around each point its restriction factors through an elementary quotient. -/
theorem continuous_of_bruhatSmooth {f : G → ℂ} (hf : IsBruhatSmooth f) : Continuous f := by
  classical
  obtain ⟨k, hk, _, hdesc⟩ := hf 0
  have hkc := hk.isCompact
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, hU₁⟩ := exists_compact_mem_nhds (1 : G)
  let K := insert x (U ∪ (k : Set G))
  let H := Subgroup.closure K
  have hK : K ⊆ (H : Set G) := Subgroup.subset_closure
  have hK₁ : K ∈ 𝓝 (1 : G) := mem_of_superset hU₁ (subset_union_left.trans (subset_insert ..))
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (mem_of_superset hK₁ hK)
  let a : BruhatStructuralPair G :=
    ⟨(H, OrderDual.toDual k), hH,
      ⟨Subtype.val ⁻¹' K, continuous_subtype_val.continuousAt.preimage_mem_nhds hK₁,
        (H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal.isCompact_preimage
          ((hU.union hkc).insert x), Subgroup.closure_preimage_eq_top K⟩,
      hk, subset_union_right.trans ((subset_insert ..).trans hK)⟩
  let e := Classical.choice a.elementary
  obtain ⟨f₀, hval, hsm⟩ := hdesc a rfl
  let q : EuclideanSpace ℝ (Fin e.torusDim) → (Fin e.torusDim → AddCircle (1 : ℝ)) :=
    fun t i ↦ (t i : AddCircle (1 : ℝ))
  have hq : IsOpenQuotientMap q :=
    (IsOpenQuotientMap.piMap (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin e.torusDim ↦ ℝ)).toHomeomorph.isOpenQuotientMap
  have hmodel : Continuous (fun y : ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor ↦
      f₀ (e.equiv.symm (Multiplicative.ofAdd y))) := by
    rw [← (Homeomorph.prodAssoc _ _ _).isOpenQuotientMap.continuous_comp_iff]
    refine continuous_prod_of_discrete_right.mpr fun zd ↦ ?_
    rw [← ((IsOpenQuotientMap.id (X := EuclideanSpace ℝ (Fin e.realDim))).prodMap hq).continuous_comp_iff]
    exact (hsm e zd.1 zd.2).continuous
  have hf₀ : Continuous f₀ := by
    simpa only [Function.comp_def, ofAdd_toAdd, ContinuousMulEquiv.symm_apply_apply]
      using hmodel.comp (show Continuous (fun z : a.quotient ↦ (e.equiv z).toAdd) from e.equiv.continuous)
  have hcont : Continuous (fun z : H ↦ f (z : G)) :=
    (hf₀.comp (QuotientGroup.continuous_mk (N := (OrderDual.ofDual a.val.2).comap a.val.1.subtype))).congr hval
  exact hH.isOpenEmbedding_subtypeVal.continuousAt_iff.mp (hcont.continuousAt (x := ⟨x, hK (mem_insert ..)⟩))

/-- Testing a positive Pettis integral by a continuous functional gives the
ordinary scalar integral. -/
private theorem eval_pettis_positive {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] {f : G → V} {v : V}
    (h : HasPettisIntegral (.positive μ) f v) (δ : StrongDual ℂ V) :
    δ v = ∫ g, δ (f g) ∂μ :=
  congrArg (fun z : PettisWeakCompletion V ↦ (show Module.Dual ℂ (StrongDual ℂ V) from z) δ) h.2

section Pettis

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
variable (ρ : G →* (E →L[ℂ] E))

open scoped Pointwise in
/-- Compact support reduces the positive Haar integral to a finite measure.
The closed convex hull of a compact orbit is compact by completeness. -/
private theorem exists_test_kernel_operator [CompleteSpace E]
    (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2)) (φ : BruhatCompactSupport G) :
    ∃ T : E →L[ℂ] E, ∀ u, HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • ρ g u) (T u) := by
  classical
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  let K := tsupport φ.val
  have hK : IsCompact K := φ.property.2
  let ν := μ.restrict K
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hK.measure_lt_top⟩
  have hφ : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)
  let v (g : G) (u : E) := φ.val g • ρ g u
  have hv : Continuous (fun z : G × E ↦ v z.1 z.2) := (hφ.comp continuous_fst).smul hρ
  have horbit (u : E) : Continuous (v · u) := hv.comp (Continuous.prodMk_left u)
  have hsupp (u : E) : HasCompactSupport (v · u) := hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun g hg ↦ subset_tsupport _ (fun h ↦ hg (by simp [v, h]))) isClosed_closure)
  have hi (u : E) (δ : StrongDual ℂ E) : Integrable (fun g ↦ δ (v g u)) μ :=
    (δ.continuous.comp (horbit u)).integrable_of_hasCompactSupport ((hsupp u).comp_left δ.map_zero)
  let C (u : E) := closure (convexHull ℝ (insert 0 ((v · u) '' K)))
  have hP (u : E) : ∃ y ∈ ν.real univ • C u, HasPettisIntegral (.positive μ) (v · u) y := by
    have hc := (hK.image (horbit u)).insert (0 : E)
    obtain ⟨y, hy, _, he⟩ := exists_hasPettisIntegral_mem_smul_of_isCompact_convex ν
      (f := (v · u)) (fun δ ↦ (hi u δ).integrableOn)
      (hc.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure)
      (convex_convexHull ..).closure (subset_closure (subset_convexHull _ _ (mem_insert ..)))
      ((ae_restrict_mem hK.measurableSet).mono fun g hg ↦
        subset_closure (subset_convexHull _ _ (mem_insert_of_mem _ ⟨g, hg, rfl⟩)))
    refine ⟨y, hy, hi u, LinearMap.ext fun δ ↦ ?_⟩
    change δ y = ∫ g, δ (v g u) ∂μ
    exact (LinearMap.congr_fun he δ).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun g hg ↦ by simp [v, image_eq_zero_of_notMem_tsupport (f := φ.val) hg])
  choose P hbound hP using hP
  let L : E →ₗ[ℂ] E :=
    { toFun := P
      map_add' := fun u w ↦ by
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
        intro δ
        rw [map_add, eval_pettis_positive μ (hP (u + w)), eval_pettis_positive μ (hP u),
          eval_pettis_positive μ (hP w), ← integral_add (hi u δ) (hi w δ)]
        simp only [v, map_add, smul_add]
      map_smul' := fun c u ↦ by
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
        intro δ
        rw [RingHom.id_apply, map_smul, eval_pettis_positive μ (hP (c • u)),
          eval_pettis_positive μ (hP u), ← integral_smul]
        simp only [v, map_smul, smul_comm (φ.val _) c] }
  refine ⟨⟨L, ?_⟩, hP⟩
  apply continuous_of_tendsto_nhds_zero L
  apply (nhds_hasBasis_absConvex_closed ℝ E).tendsto_right_iff.2
  intro V hV
  let d := ν.real univ
  obtain ⟨U, N, _, hopen, hU, hW, hprod⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : E))) (isOpen_interior.preimage (hv.const_smul d)) (by
      rintro ⟨g, u⟩ ⟨_, hu : u = 0⟩
      simpa [v, hu] using mem_interior_iff_mem_nhds.mpr hV.1)
  filter_upwards [hopen.mem_nhds (hW (mem_singleton _))] with u hu
  obtain ⟨y, hy, he⟩ := hbound u
  change P u ∈ V
  rw [← he]
  apply (closure_minimal (t := (fun z : E ↦ d • z) ⁻¹' V) _
    (hV.2.1.preimage (continuous_const_smul d))) hy
  apply convexHull_min _ (hV.2.2.2.smul_preimage d)
  rintro _ (rfl | ⟨g, hg, rfl⟩)
  · simpa using mem_of_mem_nhds hV.1
  · exact interior_subset (s := V) (hprod (show (g, u) ∈ U ×ˢ N from ⟨hU hg, hu⟩))

/-- Paper: Remark 10.3.1.2, p. 575. Integrating a test function against continuous
left translation gives a continuous endomorphism and is linear in the test function. -/
theorem exists_bruhatRegularizedAction [CompleteSpace E]
    (_hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2)) :
    ∃ A : BruhatCompactSupport G →ₗ[ℂ] Lβ E,
      ∀ φ u, HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • ρ g u) (A φ u) := by
  have : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  choose T hT using exists_test_kernel_operator μ ρ _hρ
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_ }, hT⟩
  · intro φ ψ
    ext u
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
    intro δ
    change δ (T (φ + ψ) u) = δ (T φ u + T ψ u)
    calc
      _ = ∫ g, δ ((φ + ψ).val g • ρ g u) ∂μ := eval_pettis_positive μ (hT (φ + ψ) u) δ
      _ = ∫ g, (δ (φ.val g • ρ g u) + δ (ψ.val g • ρ g u)) ∂μ :=
        integral_congr_ae (.of_forall fun g ↦ by change δ ((φ.val g + ψ.val g) • ρ g u) = _; rw [add_smul, map_add])
      _ = _ := (integral_add ((hT φ u).1 δ) ((hT ψ u).1 δ)).trans
        ((congrArg₂ (· + ·) (eval_pettis_positive μ (hT φ u) δ).symm
          (eval_pettis_positive μ (hT ψ u) δ).symm).trans (δ.map_add _ _).symm)
  · intro c φ
    ext u
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
    intro δ
    change δ (T (c • φ) u) = δ (c • T φ u)
    calc
      _ = ∫ g, δ ((c • φ).val g • ρ g u) ∂μ := eval_pettis_positive μ (hT (c • φ) u) δ
      _ = ∫ g, c • δ (φ.val g • ρ g u) ∂μ :=
        integral_congr_ae (.of_forall fun g ↦ by change δ ((c * φ.val g) • ρ g u) = _; rw [mul_smul, map_smul])
      _ = _ := (integral_smul c _).trans ((congrArg (c • ·)
        (eval_pettis_positive μ (hT φ u) δ).symm).trans (δ.map_smul c _).symm)

/-- Paper: Definition 10.3.1.1, p. 574. A test function acts by integrating
its scalar multiples of left translations against Haar measure. -/
def bruhatRegularizedAction [CompleteSpace E]
    (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2)) :
    BruhatCompactSupport G →ₗ[ℂ] Lβ E :=
  (exists_bruhatRegularizedAction μ ρ hρ).choose

/-- Paper: Definition 10.3.1.1, p. 574. The action on each vector represents
the Pettis integral of the test function times its orbit. -/
theorem bruhatRegularizedAction_apply [CompleteSpace E]
    (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2)) (φ : BruhatCompactSupport G) (u : E) :
    HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • ρ g u)
      (bruhatRegularizedAction μ ρ hρ φ u) :=
  (exists_bruhatRegularizedAction μ ρ hρ).choose_spec φ u

/-- A finite weighted average of translates of a Cᵖ function is Cᵖ when the
translations and coefficients range over a compact parameter set. -/
private theorem contDiff_translate_average {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {p : ℕ∞} {f : V → ℂ} (hf : ContDiff ℝ p f)
    (q : Y → V) (c : Y → ℂ) (hq : Measurable q) (hc : Measurable c)
    {K : Set (V × ℂ)} (hK : IsCompact K) (hqc : ∀ y, (q y, c y) ∈ K) :
    (∀ u, Integrable (fun y ↦ c y * f (q y + u)) ν) ∧
      ContDiff ℝ p (fun u ↦ ∫ y, c y * f (q y + u) ∂ν) := by
  let k (y : Y) := (q y, c y)
  let η := ν.map k
  have hm : Measurable k := hq.prodMk hc
  let F (u : V) (z : V × ℂ) := z.2 * f (z.1 + u)
  have hF : ContDiff ℝ p F.uncurry :=
    contDiff_snd.snd.mul (hf.comp (contDiff_snd.fst.add contDiff_fst))
  have hmem : ∀ᵐ z ∂η, z ∈ K := (ae_map_iff hm.aemeasurable hK.measurableSet).mpr (.of_forall hqc)
  have hKU : K =ᵐ[η] (univ : Set (V × ℂ)) := ae_eq_univ.mpr hmem
  have hcont (u) : Continuous (F u) :=
    continuous_snd.mul (hf.continuous.comp (continuous_fst.add continuous_const))
  have hset (u) : (∫ z in K, F u z ∂η) = ∫ y, c y * f (q y + u) ∂ν := by
    rw [setIntegral_congr_set hKU, setIntegral_univ, integral_map hm.aemeasurable
      (hcont u).aestronglyMeasurable]
  refine ⟨fun u ↦ ?_, ?_⟩
  · apply (integrable_map_measure (hcont u).aestronglyMeasurable hm.aemeasurable).mp
    have hi := (hcont u).continuousOn.integrableOn_compact (μ := η) hK
    exact integrableOn_univ.mp (hi.congr_set_ae hKU.symm)
  · simpa only [← hset] using hF.parametric_integral (μ := η) hK (Subset.rfl) (measure_ne_top η K)

/-- On an elementary group, lift the torus parameter to a bounded fundamental
cube and sum over the finitely many discrete fibers in the averaging set. -/
private theorem elementary_average_contDiff {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {m n r : ℕ} {D : Type*} [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    (v : Y → ElementaryLieGroup m n r D) (hv : Continuous v)
    (c : Y → ℂ) (hc : Continuous c) {p : ℕ∞} (f : ElementaryLieGroup m n r D → ℂ)
    (hf : ∀ z d, ContDiff ℝ p (fun u ↦ f (elementaryCover u z d))) (z : Fin r → ℤ) (d : D) :
    ContDiff ℝ p (fun u ↦ ∫ y, c y * f (v y + elementaryCover u z d) ∂ν) := by
  classical
  let V := EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  let t (y : Y) (i : Fin n) := ((AddCircle.measurableEquivIco (1 : ℝ) 0 ((v y).2.1 i)).val)
  let q (y : Y) : V := ((v y).1, WithLp.toLp 2 (t y))
  have hq : Measurable q := hv.fst.measurable.prodMk <| (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
        (((continuous_apply i).comp hv.snd.fst).measurable)))
  let j (y : Y) := (v y).2.2
  have hj : Continuous j := hv.snd.snd
  let J := (isCompact_range hj).finite_of_discrete.toFinset
  let box : Set (Fin n → ℝ) := univ.pi (fun _ ↦ Icc 0 1)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let K := (range (fun y ↦ (v y).1)) ×ˢ ((WithLp.toLp 2) '' box)
  have hK : IsCompact K := (isCompact_range hv.fst).prod (hbox.image (PiLp.continuous_toLp 2 _))
  have hqK (y) : q y ∈ K := by
    refine ⟨⟨y, rfl⟩, ⟨t y, fun i _ ↦ ?_, rfl⟩⟩
    have hi := (AddCircle.measurableEquivIco (1 : ℝ) 0 ((v y).2.1 i)).property
    exact ⟨hi.1, by simpa using hi.2.le⟩
  let a (i : (Fin r → ℤ) × D) (y) := if j y = i then c y else 0
  have ha (i) : Continuous (a i) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hloc : ∀ᶠ x in 𝓝 y, j x = j y := hj.continuousAt
      ((isOpen_discrete ({j y} : Set ((Fin r → ℤ) × D))).mem_nhds rfl)
    by_cases h : j y = i
    · apply hc.continuousAt.congr_of_eventuallyEq
      exact hloc.mono fun x hx ↦ ite_eq_left (hx.trans h)
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      exact hloc.mono fun x hx ↦ ite_eq_right (hx ▸ h)
  let g (i : (Fin r → ℤ) × D) (u : V) := f (elementaryCover u (i.1 + z) (i.2 + d))
  have hpiece (i) := contDiff_translate_average ν (hf (i.1 + z) (i.2 + d)) q (a i) hq
    (ha i).measurable (hK.prod (isCompact_range (ha i))) (fun y ↦ ⟨hqK y, y, rfl⟩)
  have eq (u : V) (y : Y) : c y * f (v y + elementaryCover u z d) =
      ∑ i ∈ J, a i y * g i (q y + u) := by
    have hy : j y ∈ J := by simpa only [J, Set.Finite.mem_toFinset] using (mem_range_self y : j y ∈ range j)
    rw [Finset.sum_eq_single_of_mem (j y) hy (fun i _ hi ↦ by simp [a, hi.symm])]
    simp only [a, ite_true, g]
    apply congrArg (c y * ·) (congrArg f ?_)
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl)
    change (v y).2.1 i + (u.2 i : AddCircle (1 : ℝ)) = ((t y i + u.2 i : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add]
    exact congrArg (· + (u.2 i : AddCircle (1 : ℝ))) AddCircle.coe_equivIco.symm
  have hsum (u : V) : (∫ y, c y * f (v y + elementaryCover u z d) ∂ν) =
      ∑ i ∈ J, ∫ y, a i y * g i (q y + u) ∂ν := by
    simp_rw [eq]
    exact integral_finsetSum _ fun i _ ↦ (hpiece i).1 u
  simpa only [hsum] using (ContDiff.sum (s := J) fun i _ ↦ (hpiece i).2)

/-- Convolution with a continuous compactly supported kernel preserves each
finite order of Bruhat differentiability. All translations in its support
can be computed inside one larger compactly generated open subgroup. -/
private theorem bruhatContDiff_convolution {p : ℕ} {f g : G → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : IsBruhatContDiff p g) :
    IsBruhatContDiff p (lcaConvolution μ f g) := by
  classical
  obtain ⟨k, hk, hinv, hdesc⟩ := hg
  refine ⟨k, hk, fun h x ↦ ?_, fun a ha ↦ ?_⟩
  · apply integral_congr_ae
    exact .of_forall fun t ↦ by
      change f t * g (t⁻¹ * (h.val * x)) = _
      rw [mul_left_comm, hinv]
  let K := tsupport f
  let σ := μ.comap (Subtype.val : K → G)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hfc
  let : IsFiniteMeasure σ := ⟨by
    change (μ.comap (Subtype.val : K → G)) univ < (⊤ : ℝ≥0∞)
    rw [(MeasurableEmbedding.subtype_coe hfc.measurableSet).comap_apply, image_univ, Subtype.range_coe]
    exact hfc.measure_lt_top⟩
  obtain ⟨J, hJ⟩ := exists_openCompactlyGeneratedSubgroup_contains hfc
  obtain ⟨H, haH, hJH⟩ := (openCompactlyGeneratedSubgroups_colimit (G := G)).1.directed
    ⟨a.val.1, a.property.1, a.property.2.1⟩ J
  have hkA : k ≤ a.val.1 := ha ▸ a.property.2.2.2
  let b : BruhatStructuralPair G :=
    ⟨(H.val, OrderDual.toDual k), H.property.1, H.property.2, hk, hkA.trans haH⟩
  let i := Subgroup.inclusion (show a.val.1 ≤ H.val from haH)
  let j : a.quotient →* b.quotient := QuotientGroup.map _ _ i (by
    intro x hx
    change (x : G) ∈ OrderDual.ofDual a.val.2 at hx
    change (x : G) ∈ k
    rwa [ha] at hx)
  have hι : Continuous i := (continuous_subtype_val : Continuous ((↑) : a.val.1 → G)).subtype_mk _
  have hj : Continuous j := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hι)
  let t (y : K) : b.val.1 := ⟨y, hJH (hJ y.property)⟩
  let q (y : K) := (QuotientGroup.mk (t y) : b.quotient)⁻¹
  have ht : Continuous t := continuous_subtype_val.subtype_mk _
  have hq : Continuous q := (QuotientGroup.continuous_mk.comp ht).inv
  obtain ⟨g₀, hg₀, hgS⟩ := hdesc b rfl
  let F (z : b.quotient) := ∫ y : K, f y * g₀ (q y * z) ∂σ
  refine ⟨F ∘ j, fun x ↦ ?_, fun e z d ↦ ?_⟩
  · have heq (y : K) : g₀ (q y * j (QuotientGroup.mk x)) = g (y.val⁻¹ * x.val) :=
      hg₀ ((t y)⁻¹ * i x)
    change (∫ y : K, f y * g₀ (q y * j (QuotientGroup.mk x)) ∂σ) = _
    simp_rw [heq]
    rw [integral_subtype_comap hfc.measurableSet (fun y ↦ f y * g (y⁻¹ * x.val))]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      by simp [image_eq_zero_of_notMem_tsupport hy]
  · obtain ⟨e'⟩ := b.elementary
    let L := AddMonoidHom.toMultiplicative.symm
      (e'.equiv.toMulEquiv.toMonoidHom.comp (j.comp e.equiv.symm.toMulEquiv.toMonoidHom))
    have hL : Continuous L := e'.equiv.continuous.comp (hj.comp e.equiv.symm.continuous)
    let v (y : K) := (e'.equiv (q y)).toAdd
    let P := fun x ↦ g₀ (e'.equiv.symm (Multiplicative.ofAdd x))
    have hsm (z' d') := elementary_average_contDiff σ v (e'.equiv.continuous.comp hq)
      (fun y : K ↦ f y) (hf.comp continuous_subtype_val) P (hgS e') z' d'
    have h' : ∀ z' d', ContDiff ℝ (p : ℕ∞) (fun u ↦ F (e'.equiv.symm
        (Multiplicative.ofAdd (elementaryCover u z' d')))) := by
      intro z' d'
      convert hsm z' d' using 1
      funext u
      apply integral_congr_ae
      refine .of_forall fun y ↦ congrArg (f y * ·) (congrArg g₀ ?_)
      change q y * e'.equiv.symm _ = e'.equiv.symm (e'.equiv (q y) * _)
      exact ((congrArg (· * e'.equiv.symm (Multiplicative.ofAdd (elementaryCover u z' d')))
        (e'.equiv.symm_apply_apply (q y))).symm).trans
        (e'.equiv.symm.map_mul _ (Multiplicative.ofAdd (elementaryCover u z' d'))).symm
    let Q (w) := F (e'.equiv.symm (Multiplicative.ofAdd w))
    have hcomp := contDiff_comp_elementaryHom L hL (f := Q) h' z d
    have hEq (u) : Q (L (elementaryCover u z d)) =
        F (j (e.equiv.symm (Multiplicative.ofAdd (elementaryCover u z d)))) :=
      congrArg F (e'.equiv.symm_apply_apply _)
    exact Eq.subst (motive := fun h ↦ ContDiff ℝ (p : ℕ∞) h) (funext hEq) hcomp

/-- Haar invariance and Fubini give the convolution pairing, even against
an unbounded continuous coefficient, since both kernels have compact support. -/
private theorem test_convolution_pairing {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    HasCompactSupport (lcaConvolution μ f g) ∧ ∀ (D : G → ℂ), Continuous D →
      (∫ x, lcaConvolution μ f g x * D x ∂μ) = ∫ t, f t * (∫ y, g y * D (t * y) ∂μ) ∂μ := by
  let S := (fun p : G × G ↦ p.1 * p.2) '' (tsupport f ×ˢ tsupport g)
  have hS : IsCompact S := (hfc.prod hgc).image (by fun_prop)
  have hs {t x : G} (h : f t * g (t⁻¹ * x) ≠ 0) : t ∈ tsupport f ∧ x ∈ S :=
    ⟨subset_tsupport _ (left_ne_zero_of_mul h), ⟨(t, t⁻¹ * x),
      ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩,
      mul_inv_cancel_left _ _⟩⟩
  constructor
  · apply HasCompactSupport.intro hS
    intro x hx
    exact integral_eq_zero_of_ae (.of_forall fun t ↦ by_contra fun h ↦ hx (hs h).2)
  · intro D hD
    let Q (x t : G) := f t * g (t⁻¹ * x) * D x
    have hQc : Continuous (uncurry Q) :=
      ((hf.comp continuous_snd).mul (hg.comp (continuous_snd.inv.mul continuous_fst))).mul
        (hD.comp continuous_fst)
    have hQk : HasCompactSupport (uncurry Q) := by
      apply HasCompactSupport.of_support_subset_isCompact (hS.prod hfc)
      intro p hp
      have h : f p.2 * g (p.2⁻¹ * p.1) ≠ 0 := left_ne_zero_of_mul hp
      exact ⟨(hs h).2, (hs h).1⟩
    calc
      _ = ∫ x, ∫ t, Q x t ∂μ ∂μ := by simp only [Q, integral_mul_const, lcaConvolution]
      _ = ∫ t, ∫ x, Q x t ∂μ ∂μ := integral_integral_swap (hQc.integrable_of_hasCompactSupport hQk)
      _ = _ := by
        congr with t
        rw [← integral_mul_left_eq_self (fun x ↦ Q x t) t, ← integral_const_mul]
        congr with y
        simp [Q, mul_assoc]

/-- The scalar convolution pairing determines composition of the integrated
operators by separation by the continuous dual. -/
private theorem compose_test_operators {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
    (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2))
    (f g k : G → ℂ) (S T U : E → E)
    (hS : ∀ v (ℓ : StrongDual ℂ E), ℓ (S v) = ∫ x, f x * ℓ (ρ x v) ∂μ)
    (hT : ∀ v (ℓ : StrongDual ℂ E), ℓ (T v) = ∫ x, g x * ℓ (ρ x v) ∂μ)
    (hU : ∀ v (ℓ : StrongDual ℂ E), ℓ (U v) = ∫ x, k x * ℓ (ρ x v) ∂μ)
    (hpair : ∀ (D : G → ℂ), Continuous D → (∫ x, k x * D x ∂μ) =
      ∫ t, f t * (∫ y, g y * D (t * y) ∂μ) ∂μ) (u : E) : U u = S (T u) := by
  have : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro δ
  have hp := hpair (fun x ↦ δ (ρ x u)) (δ.continuous.comp (hρ.comp (Continuous.prodMk_left u)))
  refine (hU u δ).trans (hp.trans ((integral_congr_ae ?_).trans (hS (T u) δ).symm))
  refine .of_forall fun t ↦ congrArg (f t * ·) ?_
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans (hT u (δ.comp (ρ t))).symm
  change g y * δ (ρ (t * y) u) = g y * δ (ρ t (ρ y u))
  rw [map_mul, mul_apply_eq_comp]

/-- Paper: Remark 10.3.1.2, p. 575. Convolution of test kernels acts as
composition of their integrated endomorphisms.
Deviation: The convolution is represented by its pointwise formula in the test space. -/
theorem bruhatRegularizedAction_convolution [CompleteSpace E]
    (hρ : Continuous (fun p : G × E ↦ ρ p.1 p.2)) (φ ψ : BruhatCompactSupport G) :
    ∃ θ : BruhatCompactSupport G, θ.val = lcaConvolution μ φ.val ψ.val ∧
      ∀ u, bruhatRegularizedAction μ ρ hρ θ u =
        bruhatRegularizedAction μ ρ hρ φ (bruhatRegularizedAction μ ρ hρ ψ u) := by
  have hφs : IsBruhatSmooth φ.val := (mem_bruhatSmoothSubmodule_iff _).mp φ.property.1
  have hψs : IsBruhatSmooth ψ.val := (mem_bruhatSmoothSubmodule_iff _).mp ψ.property.1
  have hf : Continuous φ.val := continuous_of_bruhatSmooth hφs
  have hg : Continuous ψ.val := continuous_of_bruhatSmooth hψs
  let h :=  test_convolution_pairing μ hf hg φ.property.2 ψ.property.2
  let θ : BruhatCompactSupport G := (⟨lcaConvolution μ φ.val ψ.val,
    (mem_bruhatSmoothSubmodule_iff _).mpr (fun p ↦ bruhatContDiff_convolution μ hf φ.property.2 (hψs p)),
    h.1⟩ : bruhatCompactSupportSubmodule G)
  let A := bruhatRegularizedAction μ ρ hρ
  have ev (κ : BruhatCompactSupport G) (v : E) (ℓ : StrongDual ℂ E) :
      ℓ (A κ v) = ∫ x, κ.val x * ℓ (ρ x v) ∂μ :=
    (eval_pettis_positive μ (bruhatRegularizedAction_apply μ ρ hρ κ v) ℓ).trans
      (integral_congr_ae (.of_forall fun x ↦ ℓ.map_smul _ _))
  have eq := compose_test_operators μ ρ hρ φ.val ψ.val θ.val (A φ) (A ψ) (A θ)
    (ev φ) (ev ψ) (ev θ) h.2
  with_reducible exact ⟨θ, rfl, eq⟩

end Pettis

/-- Paper: Definition 10.3.1.1, p. 574. Test convolution on a compact-interval stage
integrates the left translates of each vector. -/
def hardySobolevTestAction (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    BruhatCompactSupport G →ₗ[ℂ] Lβ (W a b s) :=
  bruhatRegularizedAction μ (hardySobolevTranslation μ m a b s hab hs)
    (exists_hardySobolevTranslation μ m a b s hab hs).choose_spec.2

/-- Compactly supported L¹ kernels are Bochner integrable along each continuous
orbit. The orbit norm only has to be bounded on the support of the kernel. -/
private theorem integrable_smul_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : G → ℂ} (hi : Integrable φ μ) (hc : HasCompactSupport φ)
    {v : G → E} (hv : Continuous v) : Integrable (fun g ↦ φ g • v g) μ := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
  apply (hi.norm.mul_const C).mono' (hi.1.smul hv.aestronglyMeasurable)
  refine .of_forall fun g ↦ ?_
  change ‖φ g • v g‖ ≤ _
  rw [norm_smul]
  by_cases h : φ g = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hC g (subset_tsupport _ h)) (norm_nonneg _)

/-- Passing the orbit integral through an L² representative gives Haar convolution.
Positivity of the density transfers the resulting equality back to Haar measure. -/
private theorem hardySobolev_orbit_integral (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    {φ : G → ℂ} (hi : Integrable φ μ) (hc : HasCompactSupport φ) (u : W a b s) :
    let τ := hardySobolevTranslation μ m a b s hab hs
    ∀ᵐ x ∂μ, Integrable (fun g ↦ φ g * u (g⁻¹ * x)) μ ∧
      (∫ g, φ g • τ g u ∂μ) x = lcaConvolution μ φ u x := by
  intro τ
  let d (x : G) := ENNReal.ofReal (intervalSobolevDensity a b s (logMod x))
  let ν := μ.withDensity d
  have hν : ν ≪ μ := withDensity_absolutelyContinuous μ d
  have hd : Measurable d := by
    have hlog : Measurable (fun x : G ↦ Real.log ((m x).val : ℝ)) := Real.measurable_log.comp
      (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable
    have hD : Measurable (intervalSobolevDensity a b s) := by unfold intervalSobolevDensity; fun_prop
    exact (hD.comp hlog).ennreal_ofReal
  have hμ : μ ≪ ν := withDensity_absolutelyContinuous' hd.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _))).ne')
  have : SigmaFinite ν := MeasureTheory.SigmaFinite.withDensity_ofReal _
  have horbit : Continuous (fun g ↦ τ g u) :=
    (exists_hardySobolevTranslation μ m a b s hab hs).choose_spec.2.comp (Continuous.prodMk_left u)
  have hmeas : AEStronglyMeasurable (fun p : G × G ↦ φ p.1 * u (p.1⁻¹ * p.2)) (μ.prod ν) :=
    hi.1.comp_fst.mul ((Lp.stronglyMeasurable u).comp_measurable
      (measurable_fst.inv.mul measurable_snd)).aestronglyMeasurable
  apply hμ.ae_le
  apply integral_L2_representative (integrable_smul_orbit μ hi hc horbit) hmeas
  refine .of_forall fun g ↦ ?_
  filter_upwards [Lp.coeFn_smul (φ g) (τ g u),
    hν.ae_le (hardySobolevTranslation_apply μ m a b s hab hs g u)] with x hx hy
  rw [hx, Pi.smul_apply, hy, smul_eq_mul]

/-- A compact integrable kernel acting by Haar convolution on weighted representatives
also acts by the Bochner integral of the translations. -/
theorem hardySobolev_eq_integral_translation_of_convolution
    (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) {φ : G → ℂ}
    (hi : Integrable φ μ) (hc : HasCompactSupport φ)
    (A : W a b s →L[ℂ] W a b s) (hA : ∀ u, (A u : G → ℂ) =ᵐ[μ] lcaConvolution μ φ u) (u : W a b s) :
    A u = ∫ g, φ g • hardySobolevTranslation μ m a b s hab hs g u ∂μ := by
  apply Lp.ext
  apply (withDensity_absolutelyContinuous μ _).ae_eq
  exact (hA u).trans ((hardySobolev_orbit_integral μ m a b s hab hs hi hc u).mono fun _ hx ↦ hx.2.symm)

/-- Paper: (10.3.1.2), p. 574. The test action on the weighted Hilbert space
acts by the Haar convolution formula almost everywhere. -/
theorem hardySobolevTestAction_apply (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport G) (u : W a b s) :
    (hardySobolevTestAction μ m a b s hab hs φ u : G → ℂ) =ᵐ[μ]
      lcaConvolution μ φ.val u := by
  let τ := hardySobolevTranslation μ m a b s hab hs
  have hτ := (exists_hardySobolevTranslation μ m a b s hab hs).choose_spec.2
  have hi : Integrable φ.val μ :=
    (continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)).integrable_of_hasCompactSupport
      φ.property.2
  have hB := integrable_smul_orbit μ hi φ.property.2 (hτ.comp (Continuous.prodMk_left u))
  have heq := (bruhatRegularizedAction_apply μ τ hτ φ u).unique (Integrable.hasPettisIntegral hB)
  change ((bruhatRegularizedAction μ τ hτ φ u : W a b s) : G → ℂ) =ᵐ[μ] _
  rw [heq]
  exact (hardySobolev_orbit_integral μ m a b s hab hs hi φ.property.2 u).mono fun x hx ↦ hx.2

/-- A surjective modulation admits a section over all positive reals. -/
private theorem exists_fullModulationSection (hm : IsModulation m) (hms : Surjective m) :
    ∃ j : ℝ≥0ˣ →ₜ* G, RightInverse j m := by
  obtain ⟨j, hj⟩ := hm.exists_section
  let i : ℝ≥0ˣ →ₜ* m.toMonoidHom.range :=
    ⟨(MonoidHom.id _).codRestrict _ (fun t ↦ hms t), continuous_id.subtype_mk _⟩
  exact ⟨j.comp i, fun t ↦ hj (i t)⟩

/-- A single twist expresses point evaluation as a continuous Schwartz evaluation. -/
private theorem continuous_decay_eval (hm : IsModulation m) (I : Set ℝ) (hInt : OrdConnected I)
    (hne : I.Nonempty) (j : ℝ≥0ˣ →ₜ* G) (hj : RightInverse j m) (x : G) :
    Continuous (fun f : ModulatedExponentialDecay m I ↦ f.val x) := by
  let E := ModulatedExponentialDecay m I
  let b : I := ⟨hne.choose, hne.choose_spec⟩
  have htwist : Continuous (fun f : E ↦ modulatedExponentialDecayTwist m I b f) :=
    (continuous_apply b).comp (modulatedExponentialDecay_twists_continuous m I hm hInt hne j hj)
  let δ := (schwartzBruhat_dirac_support x).choose
  have hδ := (schwartzBruhat_dirac_support x).choose_spec.1
  let w : ℂ := (((m x).val : ℝ) ^ (b : ℝ) : ℝ)
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)) _).ne'
  refine (continuous_const (y := w⁻¹).mul (δ.continuous.comp htwist)).congr fun f ↦ ?_
  change w⁻¹ * δ (modulatedExponentialDecayTwist m I b f) = f.val x
  rw [hδ]
  change w⁻¹ * (w * f.val x) = f.val x
  exact inv_mul_cancel_left₀ hw _

/-- Pointwise evaluation of each Pettis integral recovers a represented function. -/
private theorem exists_pettis_function_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    [UniformSpace V] [IsUniformAddGroup V] [PolynormableSpace ℂ V] [T2Space V] [CompleteSpace V]
    (F : V → G → ℂ) (hF : ∀ x, ∃ δ : StrongDual ℂ V, ∀ u, δ u = F u x)
    (τ : G →* (V →L[ℂ] V)) (hτ : ∀ g u x, F (τ g u) x = F u (g⁻¹ * x))
    (hcτ : Continuous fun p : G × V ↦ τ p.1 p.2) :
    ∃ A : BruhatCompactSupport G →ₗ[ℂ] Lβ V, ∀ φ u,
      F (A φ u) = lcaConvolution μ φ.val (F u) ∧
      HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • τ g u) (A φ u) := by
  have formula (φ : G → ℂ) (u v : V)
      (h : HasPettisIntegral (.positive μ) (fun g ↦ φ g • τ g u) v) :
      F v = lcaConvolution μ φ (F u) := by
    funext x
    obtain ⟨δ, hδ⟩ := hF x
    calc
      F v x = δ v := (hδ v).symm
      _ = ∫ g, δ (φ g • τ g u) ∂μ := eval_pettis_positive μ h δ
      _ = _ := integral_congr_ae (.of_forall fun g ↦ by
        change δ (φ g • τ g u) = φ g * F u (g⁻¹ * x)
        rw [map_smul, hδ, hτ, smul_eq_mul])
  let A := bruhatRegularizedAction μ τ hcτ
  have h (φ : BruhatCompactSupport G) (u : V) := bruhatRegularizedAction_apply μ τ hcτ φ u
  have both (φ : BruhatCompactSupport G) (u : V) :=
    And.intro (formula φ.val u _ (h φ u)) (h φ u)
  with_reducible exact ⟨A, both⟩

/-- Continuous point evaluations as elements of the strong dual. -/
private theorem exists_decay_eval (hm : IsModulation m) (I : Set ℝ) (hInt : OrdConnected I)
    (hne : I.Nonempty) (j : ℝ≥0ˣ →ₜ* G) (hj : RightInverse j m) (x : G) :
    ∃ δ : StrongDual ℂ (ModulatedExponentialDecay m I), ∀ u, δ u = u.val x := by
  let δ : StrongDual ℂ (ModulatedExponentialDecay m I) :=
    ⟨(LinearMap.proj x).comp (modulatedExponentialDecaySubmodule m I).subtype,
      continuous_decay_eval m hm I hInt hne j hj x⟩
  exact ⟨δ, fun _ ↦ rfl⟩

/-- Point evaluations on the decay space recover the convolution represented by the
orbitwise Pettis integral. -/
private theorem exists_decayAction_pettis (hm : IsModulation m) (hms : Surjective m)
    (I : Set ℝ) (hInt : OrdConnected I) (hne : I.Nonempty)
    (τ : G →* (ModulatedExponentialDecay m I →L[ℂ] ModulatedExponentialDecay m I))
    (hτ : ∀ g (u : ModulatedExponentialDecay m I) x, (τ g u).val x = u.val (g⁻¹ * x))
    (hcτ : Continuous (fun p : G × ModulatedExponentialDecay m I ↦ τ p.1 p.2)) :
    ∃ A : BruhatCompactSupport G →ₗ[ℂ] Lβ (ModulatedExponentialDecay m I), ∀ φ u,
      (A φ u).val = lcaConvolution μ φ.val u.val ∧
      HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • τ g u) (A φ u) := by
  let E := ModulatedExponentialDecay m I
  let j := (exists_fullModulationSection m hm hms).choose
  have hj := (exists_fullModulationSection m hm hms).choose_spec
  have : CompleteSpace E := modulatedExponentialDecay_complete m I hm hInt hne j hj
  have : T2Space E := (modulatedExponentialDecay_strictLF m I hm hInt hne j hj).1
  let F (u : ModulatedExponentialDecay m I) : G → ℂ := u.val
  with_reducible
    exact exists_pettis_function_action (V := E) μ F
      (exists_decay_eval m hm I hInt hne j hj) τ hτ hcτ

/-- Paper: Remark 10.3.1.2, p. 575. Convolution by a test function defines
a continuous endomorphism of the exponential-decay space and depends linearly on the test.
Deviation: Evaluating the Pettis integral at each group element gives this pointwise formula. -/
theorem exists_modulatedExponentialDecayTestAction
    (_hm : IsModulation m) (_hms : Surjective m)
    (I : Set ℝ) (_hInt : OrdConnected I) (_hne : I.Nonempty) :
    ∃ A : BruhatCompactSupport G →ₗ[ℂ] Lβ (ModulatedExponentialDecay m I),
      ∀ φ u, (A φ u).val = lcaConvolution μ φ.val u.val := by
  let t := exists_modulatedExponentialDecay_translationAction m I _hm _hms _hInt _hne
  let h := exists_decayAction_pettis μ m _hm _hms I _hInt _hne t.choose t.choose_spec.1 t.choose_spec.2
  with_reducible exact ⟨h.choose, fun φ u ↦ (h.choose_spec φ u).1⟩

/-- Paper: Definition 10.3.1.1, p. 574. The regularized action on the
exponential-decay space acts by convolution of the test function with the input. -/
def modulatedExponentialDecayTestAction (hm : IsModulation m) (hms : Surjective m)
    (I : Set ℝ) (hInt : OrdConnected I) (hne : I.Nonempty) :
    BruhatCompactSupport G →ₗ[ℂ] Lβ (ModulatedExponentialDecay m I) :=
  (exists_modulatedExponentialDecayTestAction μ m hm hms I hInt hne).choose

/-- Paper: (10.3.1.2), p. 574. The test action on the exponential-decay space
has the usual pointwise Haar convolution formula. -/
theorem modulatedExponentialDecayTestAction_apply (hm : IsModulation m) (hms : Surjective m)
    (I : Set ℝ) (hInt : OrdConnected I) (hne : I.Nonempty)
    (φ : BruhatCompactSupport G) (u : ModulatedExponentialDecay m I) :
    (modulatedExponentialDecayTestAction μ m hm hms I hInt hne φ u).val =
      lcaConvolution μ φ.val u.val := by
  delta modulatedExponentialDecayTestAction
  with_reducible exact (exists_modulatedExponentialDecayTestAction μ m hm hms I hInt hne).choose_spec φ u

/-- Paper: Definition 10.3.1.1, p. 574. The decay-space convolution integrates
the orbits of the left-translation representation of Proposition D.3.3.12. -/
theorem modulatedExponentialDecayTestAction_pettis (hm : IsModulation m) (hms : Surjective m)
    (I : Set ℝ) (hInt : OrdConnected I) (hne : I.Nonempty)
    (φ : BruhatCompactSupport G) (u : ModulatedExponentialDecay m I) :
    let τ := (exists_modulatedExponentialDecay_translationAction m I hm hms hInt hne).choose
    HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • τ g u)
      (modulatedExponentialDecayTestAction μ m hm hms I hInt hne φ u) := by
  intro τ
  let t := exists_modulatedExponentialDecay_translationAction m I hm hms hInt hne
  let h := exists_decayAction_pettis μ m hm hms I hInt hne t.choose t.choose_spec.1 t.choose_spec.2
  have heq : h.choose φ u = modulatedExponentialDecayTestAction μ m hm hms I hInt hne φ u :=
    Subtype.ext ((h.choose_spec φ u).1.trans
      (modulatedExponentialDecayTestAction_apply μ m hm hms I hInt hne φ u).symm)
  let P (v : ModulatedExponentialDecay m I) := HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • τ g u) v
  with_reducible exact Eq.subst (motive := P) heq (h.choose_spec φ u).2

open scoped Pointwise in
/-- On a compact set of group elements a jointly continuous action carries a bounded
family of vectors to a family bounded for each continuous seminorm. -/
private theorem bounded_compact_orbits {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun z : G × E ↦ ρ z.1 z.2)
    (K : TopologicalSpace.Compacts G) {B : Set E} (hB : Bornology.IsVonNBounded ℂ B)
    (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ C : ℝ≥0, ∀ g ∈ (K : Set G), ∀ x ∈ B, p (ρ g x) ≤ C := by
  let N := {z : G × E | p (ρ z.1 z.2) < 1}
  have hN : IsOpen N := isOpen_lt (hp.comp hρ) continuous_const
  have hsub : (K : Set G) ×ˢ {(0 : E)} ⊆ N := by
    rintro ⟨g, x⟩ ⟨_, rfl : x = 0⟩
    change p (ρ g 0) < 1
    simp
  obtain ⟨V, U, -, hU, hKV, h0U, hVU⟩ :=
    generalized_tube_lemma K.isCompact isCompact_singleton hN hsub
  obtain ⟨r, hr, h⟩ := (hB (hU.mem_nhds (h0U (mem_singleton 0)))).exists_pos
  have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨⟨r, hr.le⟩, fun g hg x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := h (r : ℂ) hnorm.ge hx
  have hsmall : p (ρ g y) < 1 := hVU (show (g,y) ∈ V ×ˢ U from ⟨hKV hg, hy⟩)
  change p (ρ g ((r : ℂ) • y)) ≤ r
  rw [map_smul, map_smul_eq_mul, hnorm]
  exact mul_le_of_le_one_right hr.le hsmall.le

/-- The order-zero seminorm of an elementary stage bounds all its realized values. -/
private theorem stage_value_le (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient)
    (f : SchwartzBruhatStage e) (x : G) :
    ‖schwartzBruhatStageRealization a e f x‖ ≤ elementarySchwartzSeminorm (0, 0, 0, 0) f := by
  rw [schwartzBruhatStageRealization_apply]
  split_ifs with hx
  · change (‖f _‖₊ : ENNReal).toReal ≤ (elementarySchwartzBound f.val (0, 0, 0, 0)).toReal
    apply ENNReal.toReal_mono (f.property.2 _).ne
    rw [elementarySchwartzBound_zero]
    exact le_iSup (fun y ↦ (‖f y‖₊ : ENNReal)) _
  · exact norm_zero.trans_le (apply_nonneg _ _)

/-- A support and a uniform bound for a scalar kernel control each mapping
seminorm of its Pettis operator. -/
private theorem mappingSeminorm_pettis_bound {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
    (ρ : G →* (E →L[ℂ] E)) (K : TopologicalSpace.Compacts G)
    (B : {B : Set E // Bornology.IsVonNBounded ℂ B}) (p : {p : Seminorm ℂ E // Continuous p})
    {C M : ℝ≥0} (hC : ∀ g ∈ (K : Set G), ∀ u ∈ B.val, p.val (ρ g u) ≤ C)
    (φ : G → ℂ) (hoff : ∀ g ∉ (K : Set G), φ g = 0) (hM : ∀ g, ‖φ g‖ ≤ M)
    (T : E →L[ℂ] E) (hT : ∀ u, HasPettisIntegral (.positive μ) (fun g ↦ φ g • ρ g u) (T u)) :
    mappingSeminorm B p T ≤ (M * C) * μ.real (K : Set G) := by
  rw [mappingSeminorm_apply]
  apply Real.iSup_le _ (by positivity)
  intro u
  obtain ⟨δ, hδ, heq⟩ := exists_dual_norm_eq_seminorm p.val p.property (T u.val)
  rw [← heq, eval_pettis_positive μ (hT u.val) δ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) (s := (K : Set G))
    (fun g hg ↦ by rw [hoff g hg, zero_smul, map_zero])]
  apply norm_setIntegral_le_of_norm_le_const K.isCompact.measure_lt_top
  intro g hg
  rw [map_smul, norm_smul]
  exact mul_le_mul (hM g) ((hδ _).trans (hC g hg u.val u.property)) (norm_nonneg _) M.coe_nonneg

/-- An orbitwise Pettis action is continuous for uniform convergence on bounded
sets. On each fixed-support stage its mapping seminorms are controlled by the
zero-order Schwartz seminorm times the Haar mass of the support. -/
private theorem continuous_pettis_test_action {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
    (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun z : G × E ↦ ρ z.1 z.2)
    (A : BruhatCompactSupport G →ₗ[ℂ] Lβ E)
    (hA : ∀ φ u, HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • ρ g u) (A φ u)) :
    Continuous A := by
  classical
  let S := {B : Set E | Bornology.IsVonNBounded ℂ B}
  have hd : Dense (Submodule.span ℂ (⋃₀ S) : Set E) := by
    have he : ⋃₀ S = univ := eq_univ_of_forall fun x ↦
      mem_sUnion.mpr ⟨{x}, Bornology.isVonNBounded_singleton (𝕜 := ℂ) x, mem_singleton x⟩
    rw [he, Submodule.span_univ, Submodule.top_coe]
    exact dense_univ
  apply (uniformConvergenceCLM_withSeminorms S (fun _ h ↦ h) hd _
    (PolynormableSpace.withSeminorms ℂ E)).continuous_of_continuous_comp A
  rintro ⟨B, p⟩
  let Q := (mappingSeminorm B p).comp A
  have hstage (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient) (K : TopologicalSpace.Compacts G) :
      Continuous (Q ∘ bruhatCompactSupportStageInclusion a e K) := by
    let hb := bounded_compact_orbits ρ hρ K B.property p.val p.property
    let C := hb.choose
    have hC := hb.choose_spec
    let q₀ : Seminorm ℂ (SchwartzBruhatStage e) := elementarySchwartzSeminorm (0, 0, 0, 0)
    let q : Seminorm ℂ (bruhatCompactSupportStage a e K) := q₀.comp (bruhatCompactSupportStage a e K).subtype
    have hq : Continuous q := (elementarySchwartz_withSeminorms.continuous_seminorm
      (0, 0, 0, 0)).comp continuous_subtype_val
    let c : ℝ≥0 := C * (μ (K : Set G)).toNNReal
    change Continuous ((Q.comp (bruhatCompactSupportStageInclusion a e K)) : Seminorm ℂ _)
    apply Seminorm.continuous_of_le (q := c • q) (hq.const_smul c)
    intro f
    let φ : BruhatCompactSupport G := bruhatCompactSupportStageInclusion a e K f
    change mappingSeminorm B p (A φ) ≤ (c : ℝ) * q f
    have hoff (g : G) (hg : g ∉ (K : Set G)) : φ.val g = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h ↦ hg ((mem_bruhatCompactSupportStage_iff a e K f.val).mp f.property h)
    let M : ℝ≥0 := ⟨q f, apply_nonneg _ _⟩
    have hh := mappingSeminorm_pettis_bound μ ρ K B p (M := M) hC φ.val hoff
      (stage_value_le a e f.val) (A φ) (hA φ)
    exact hh.trans_eq (by change (q f * C) * (μ (K : Set G)).toReal =
      (C * (μ (K : Set G)).toReal) * q f; ring)
  let J := {q : Seminorm ℂ (bruhatCompactSupportSubmodule G) //
    ∀ (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient) (K : TopologicalSpace.Compacts G),
      Continuous (q ∘ bruhatCompactSupportStageInclusion a e K)}
  let j : J := ⟨Q, hstage⟩
  have hj := (withGeneratingSeminorms_spec (bruhatCompactSupportSubmodule G)
    (Subtype.val : J → Seminorm ℂ (bruhatCompactSupportSubmodule G))).continuous_seminorm j
  exact hj.congr (fun _ ↦ rfl)

/-- Paper: Lemma 10.3.1.3, p. 575. The compact-stage test action is continuous for
uniform convergence on bounded sets. -/
theorem continuous_hardySobolevTestAction (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    Continuous (hardySobolevTestAction μ m a b s hab hs) := by
  let τ := hardySobolevTranslation μ m a b s hab hs
  have hτ := (exists_hardySobolevTranslation μ m a b s hab hs).choose_spec.2
  exact continuous_pettis_test_action μ τ hτ (hardySobolevTestAction μ m a b s hab hs)
    (bruhatRegularizedAction_apply μ τ hτ)

/-- Paper: Lemma 10.3.1.3, p. 575. The test action on the exponential-decay
space is continuous into the topology of uniform convergence on bounded sets. -/
theorem continuous_modulatedExponentialDecayTestAction (hm : IsModulation m) (hms : Surjective m)
    (I : Set ℝ) (hInt : OrdConnected I) (hne : I.Nonempty) :
    Continuous (modulatedExponentialDecayTestAction μ m hm hms I hInt hne) := by
  let t := exists_modulatedExponentialDecay_translationAction m I hm hms hInt hne
  let j := (exists_fullModulationSection m hm hms).choose
  have : T2Space (ModulatedExponentialDecay m I) :=
    (modulatedExponentialDecay_strictLF m I hm hInt hne j
      (exists_fullModulationSection m hm hms).choose_spec).1
  with_reducible
    exact continuous_pettis_test_action μ t.choose t.choose_spec.2
      (modulatedExponentialDecayTestAction μ m hm hms I hInt hne)
      (modulatedExponentialDecayTestAction_pettis μ m hm hms I hInt hne)

section

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [BorelSpace G] [SecondCountableTopology G] in
/-- The identity on representatives gives a complex-linear restriction between
weighted (L^2) spaces when the target measure is bounded by a finite multiple
of the source measure. -/
private theorem exists_complexLpRestriction {ν η : Measure G} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : η ≤ c • ν) :
    ∃ R : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 η, ∀ u, (R u : G → ℂ) =ᵐ[η] u := by
  let R := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) hc h
  have hR := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) hc h
  let T : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 η :=
    { toFun := R
      map_add' := R.map_add
      map_smul' := fun z u ↦ Lp.ext ((hR (z • u)).trans
        (((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul z u)).trans
          ((Lp.coeFn_smul z (R u)).trans ((hR u).mono fun x hx ↦ congrArg (z • ·) hx)).symm)) }
  exact ⟨⟨T, R.continuous⟩, hR⟩

/-- A smaller interval has a smaller density at each logarithmic coordinate. -/
private theorem intervalSobolevDensity_mono_left_right {a b c d : ℝ}
    (ha : a ≤ c) (hb : d ≤ b) (s x : ℝ) (hcd : c ≤ d) :
    intervalSobolevDensity c d s x ≤ intervalSobolevDensity a b s x := by
  unfold intervalSobolevDensity
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  rcases le_total 0 x with hx | hx
  · have h t (ht : t ≤ b) : Real.exp (2 * t * x) ≤ Real.exp (2 * b * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx)
    exact (max_le (h c (hcd.trans hb)) (h d hb)).trans (le_max_right _ _)
  · have h t (ht : a ≤ t) : Real.exp (2 * t * x) ≤ Real.exp (2 * a * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hx)
    exact (max_le (h c ha) (h d (ha.trans hcd))).trans (le_max_left _ _)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- The base measure is absolutely continuous with respect to the positive Sobolev density. -/
private theorem intervalSobolev_base_ac (ν : Measure G) (r : G →ₜ* ℝ≥0ˣ) (a b s : ℝ) :
    ν ≪ intervalSobolevMeasure ν (fun x ↦ Real.log ((r x).val : ℝ)) a b s := by
  change ν ≪ ν.withDensity (fun x ↦ ENNReal.ofReal (intervalSobolevDensity a b s (Real.log ((r x).val : ℝ))))
  exact withDensity_absolutelyContinuous'
    ((continuous_intervalSobolevDensity a b s).comp
      (continuous_logModule' r)).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦
      (ENNReal.ofReal_pos.mpr (intervalSobolevDensity_pos' a b s (Real.log ((r x).val : ℝ)))).ne')

end

section ClosedInterval

variable (hm : IsModulation m) (I : Set ℝ) (s : ℝ) (hs : 0 ≤ s)
set_option quotPrecheck false in
local notation "E" => ↥(modulatedIntervalSobolevFamily m hm I s)

include hs

/-- Paper: Definition 10.2.2.9, p. 570. For a compact interval its endpoint stage recovers
the completion by a linear homeomorphism.
Deviation: This formulation allows any modulation, including one with discrete image. -/
theorem modulatedIntervalSobolevFamily_compact_of_isModulation (K : NonemptyInterval ℝ) :
    ∃ e : ↥(modulatedIntervalSobolevFamily m hm (K : Set ℝ) s) ≃L[ℂ]
        ModulatedIntervalSobolev m hm K.fst K.snd s,
      ∀ u, e u = u.val ⟨K.fst, K.snd, K.fst_le_snd, Subset.rfl⟩ := by
  classical
  let ν := canonicalModulatedHaar m hm
  let V (D : SobolevSubinterval (K : Set ℝ)) := CompactIntervalSobolev ν logMod D.left D.right s
  let D₀ : SobolevSubinterval (K : Set ℝ) := ⟨K.fst, K.snd, K.fst_le_snd, Subset.rfl⟩
  let X := modulatedIntervalSobolevFamily m hm (K : Set ℝ) s
  let restriction (D : SobolevSubinterval (K : Set ℝ)) :
      ∃ R : V D₀ →L[ℂ] V D, ∀ u, (R u : G → ℂ) =ᵐ[intervalSobolevMeasure ν logMod D.left D.right s] u :=
    exists_complexLpRestriction (c := 1) (by simp) (by
      rw [one_smul]
      apply withDensity_mono
      refine ae_of_all _ fun x ↦ ?_
      exact ENNReal.ofReal_le_ofReal (intervalSobolevDensity_mono_left_right
        ((D.subset (left_mem_Icc.mpr D.ordered)).1)
        ((D.subset (right_mem_Icc.mpr D.ordered)).2) _ _ D.ordered))
  let R (D : SobolevSubinterval (K : Set ℝ)) := (restriction D).choose
  have hR (D) (u : V D₀) : (R D u : G → ℂ) =ᵐ[ν] u :=
    (intervalSobolev_base_ac ν m D.left D.right s).ae_eq ((restriction D).choose_spec u)
  have hExt (D) {v w : V D} (h : (v : G → ℂ) =ᵐ[ν] w) : v = w :=
    Lp.ext ((withDensity_absolutelyContinuous ν _).ae_eq h)
  let J : V D₀ →L[ℂ] (∀ D, V D) := ContinuousLinearMap.pi R
  let P : (∀ D, V D) →L[ℂ] V D₀ := ContinuousLinearMap.proj D₀
  have hPJ (u : V D₀) : P (J u) = u := hExt D₀ (hR D₀ u)
  let T : Set (∀ D, V D) := {u | ∃ f : ModulatedExponentialDecay m univ,
    ∀ D, (u D : G → ℂ) =ᵐ[ν] f.val}
  have hX : X = (Submodule.span ℂ T).topologicalClosure := by
    change (Submodule.span ℂ _).topologicalClosure = _
    congr 2
    ext u
    change (∃ f, f ∈ range (fun g : ModulatedExponentialDecay m univ ↦ g.val) ∧
      ∀ D, (u D : G → ℂ) =ᵐ[ν] f) ↔ ∃ g : ModulatedExponentialDecay m univ,
        ∀ D, (u D : G → ℂ) =ᵐ[ν] g.val
    exact ⟨fun ⟨_, ⟨g, rfl⟩, hg⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g.val, mem_range_self _, hg⟩⟩
  have hJP (u : X) : J (P u.val) = u.val := by
    let L := J.comp P - ContinuousLinearMap.id ℂ (∀ D, V D)
    have hker : Submodule.span ℂ T ≤ L.ker := Submodule.span_le.2 fun u ⟨f, hf⟩ ↦ by
      apply (sub_eq_zero.2 : J (P u) = u → L u = 0)
      funext D
      exact hExt D ((hR D (P u)).trans ((hf D₀).trans (hf D).symm))
    have hx : u.val ∈ closure (Submodule.span ℂ T : Set (∀ D, V D)) := by
      change u.val ∈ (Submodule.span ℂ T).topologicalClosure
      rw [← hX]
      exact u.property
    have hu : u.val ∈ L.ker := closure_minimal hker L.isClosed_ker hx
    exact sub_eq_zero.mp hu
  obtain ⟨j, -, hd, hj⟩ := modulatedIntervalSobolev_dense_prev m hm K.fst K.snd s K.fst_le_snd
    hs univ isOpen_univ ordConnected_univ (subset_univ _)
  have hclosed : IsClosed (X : Set (∀ D, V D)) := by
    rw [hX]
    exact Submodule.isClosed_topologicalClosure _
  have hJ (u : V D₀) : J u ∈ X := by
    apply closure_minimal (s := range j) _ (hclosed.preimage J.continuous) (hd u)
    rintro _ ⟨f, rfl⟩
    rw [hX]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      (show J (j f) ∈ T from ⟨f, fun D ↦ (hR D (j f)).trans (hj f)⟩))
  let j' := J.codRestrict X hJ
  let p' := P.comp X.subtypeL
  let e : X ≃L[ℂ] V D₀ :=
    { toLinearEquiv := { p'.toLinearMap with
        invFun := j'
        left_inv := fun u ↦ Subtype.ext (hJP u)
        right_inv := hPJ }
      continuous_toFun := p'.continuous
      continuous_invFun := j'.continuous }
  exact ⟨e, fun _ ↦ rfl⟩

section

omit hs

omit [CommGroup G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
/-- A jointly continuous representation restricts to an invariant submodule. -/
private theorem exists_restrict_jointAction {H Y : Type*} [Monoid H] [TopologicalSpace H]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (T : H →* (Y →L[ℂ] Y)) (hT : Continuous fun p : H × Y ↦ T p.1 p.2)
    (X : Submodule ℂ Y) (hX : ∀ g, ∀ v ∈ X, T g v ∈ X) :
    ∃ ρ : H →* (X →L[ℂ] X), (∀ g u, (ρ g u : Y) = T g u) ∧
      Continuous (fun p : H × X ↦ ρ p.1 p.2) := by
  let R (g : H) : X →L[ℂ] X := (T g).restrict (hX g)
  refine ⟨{ toFun := R, map_one' := ?_, map_mul' := ?_ }, fun g u ↦ rfl, ?_⟩
  · exact ContinuousLinearMap.ext fun u ↦ Subtype.ext
      (show T 1 u = u by rw [map_one]; rfl)
  · intro g h
    exact ContinuousLinearMap.ext fun u ↦ Subtype.ext
      (show T (g * h) u = T g (T h u) by rw [map_mul]; rfl)
  · exact (hT.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- A continuous linear map preserving the generators preserves their closed linear span. -/
private theorem mapsTo_closedSpan {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [ContinuousAdd Y] [ContinuousConstSMul ℂ Y]
    (L : Y →L[ℂ] Y) {S : Set Y} (hS : MapsTo L S S) :
    MapsTo L (Submodule.span ℂ S).topologicalClosure (Submodule.span ℂ S).topologicalClosure := by
  have hspan : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap L.toLinearMap :=
    Submodule.span_le.2 fun v hv ↦ Submodule.subset_span (hS hv)
  have hclosed := (Submodule.span ℂ S).isClosed_topologicalClosure.preimage L.continuous
  apply closure_minimal _ hclosed
  exact fun v hv ↦ Submodule.le_topologicalClosure _ (hspan hv)

end

/-- Paper: Definition 10.3.1.1, p. 574. On every nonempty closed interval the left
translations form a jointly continuous representation, acting on each compact stage by the
usual translation of representatives. -/
theorem exists_hardySobolevTranslation_closedInterval (hms : Surjective m)
    (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) :
    ∃ τ : G →* (E →L[ℂ] E), Continuous (fun p : G × E ↦ τ p.1 p.2) ∧
      ∀ g u (K : SobolevSubinterval I), ((τ g u).val K : G → ℂ) =ᵐ[canonicalModulatedHaar m hm]
        fun x ↦ u.val K (g⁻¹ * x) := by
  let ν := canonicalModulatedHaar m hm
  let : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let V (K : SobolevSubinterval I) := CompactIntervalSobolev ν logMod K.left K.right s
  let t (K : SobolevSubinterval I) : G →* (V K →L[ℂ] V K) :=
    hardySobolevTranslation ν m K.left K.right s K.ordered hs
  let T : G →* ((∀ K, V K) →L[ℂ] (∀ K, V K)) :=
    { toFun := fun g ↦ ContinuousLinearMap.pi fun K ↦ (t K g).comp (ContinuousLinearMap.proj K)
      map_one' := ContinuousLinearMap.ext fun u ↦ funext fun K ↦
        show t K 1 (u K) = u K by rw [map_one]; rfl
      map_mul' := fun g h ↦ ContinuousLinearMap.ext fun u ↦ funext fun K ↦
        show t K (g * h) (u K) = t K g (t K h (u K)) by rw [map_mul]; rfl }
  have hT : Continuous (fun p : G × (∀ K, V K) ↦ T p.1 p.2) := by
    refine continuous_pi fun K ↦ ?_
    exact (exists_hardySobolevTranslation ν m K.left K.right s K.ordered hs).choose_spec.2.comp
      (continuous_fst.prodMk ((continuous_apply K).comp continuous_snd))
  have hreps (g) (u : ∀ K, V K) (K) :
      ((T g u) K : G → ℂ) =ᵐ[ν] fun x ↦ u K (g⁻¹ * x) :=
    hardySobolevTranslation_apply ν m K.left K.right s K.ordered hs g (u K)
  let tests := range fun f : ModulatedExponentialDecay m univ ↦ f.val
  let S : Set (∀ K, V K) := {u | ∃ f ∈ tests, ∀ K, (u K : G → ℂ) =ᵐ[ν] f}
  have hS (g : G) : MapsTo (T g) S S := by
    rintro u ⟨_, ⟨f, rfl⟩, hf⟩
    let f' : ModulatedExponentialDecay m univ :=
      ⟨fun x ↦ f.val (g⁻¹ * x), modulatedExponentialDecaySubmodule_translate m univ hm hms g f⟩
    exact ⟨f'.val, mem_range_self _, fun K ↦
      (hreps g u K).trans ((measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae_eq_comp (hf K))⟩
  have hX (g) : ∀ u ∈ modulatedIntervalSobolevFamily m hm I s,
      T g u ∈ modulatedIntervalSobolevFamily m hm I s := mapsTo_closedSpan (T g) (hS g)
  obtain ⟨τ, hτ, hc⟩ := exists_restrict_jointAction T hT (modulatedIntervalSobolevFamily m hm I s) hX
  exact ⟨τ, hc, fun g u K ↦ by rw [hτ g u]; exact hreps g u.val K⟩

/-- Paper: Definition 10.3.1.1, p. 574. The regular representation on the closed-interval
completion is specified by its translates on all compact subintervals. -/
def hardySobolevTranslation_closedInterval (hms : Surjective m)
    (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) : G →* (E →L[ℂ] E) :=
  (exists_hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne).choose

/-- Paper: Definition 10.3.1.1, p. 574. The selected closed-interval action translates
the a.e. representative at each compact stage. -/
theorem hardySobolevTranslation_closedInterval_apply (hms : Surjective m)
    (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) (g : G) (u : E)
    (K : SobolevSubinterval I) :
    ((hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne g u).val K : G → ℂ)
      =ᵐ[canonicalModulatedHaar m hm] fun x ↦ u.val K (g⁻¹ * x) :=
  (exists_hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne).choose_spec.2 g u K

omit hs in
/-- A jointly continuous action on a complete space integrates to a continuous
test action for bounded convergence. -/
private theorem exists_continuous_bruhatRegularizedAction {Y : Type*}
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [PolynormableSpace ℂ Y] [T2Space Y] [CompleteSpace Y]
    (ρ : G →* (Y →L[ℂ] Y)) (hρ : Continuous (fun p : G × Y ↦ ρ p.1 p.2)) :
    ∃ A : BruhatCompactSupport G →L[ℂ] Lβ Y, ∀ φ u,
      HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • ρ g u) (A φ u) := by
  obtain ⟨A, hA⟩ := exists_bruhatRegularizedAction μ ρ hρ
  exact ⟨⟨A, continuous_pettis_test_action μ ρ hρ A hA⟩, hA⟩

/-- Paper: Lemma 10.3.1.3, p. 575. Integrating the chosen Haar measure on each vector
gives a test action continuous for uniform convergence on bounded subsets of the completion. -/
theorem exists_hardySobolevTestAction_closedInterval (hms : Surjective m)
    (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty) :
    let τ := hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne
    ∃ A : BruhatCompactSupport G →L[ℂ] Lβ E, ∀ φ u,
      HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • τ g u) (A φ u) := by
  intro τ
  let : IsUniformAddGroup E :=
    (modulatedIntervalSobolevFamily m hm I s).toAddSubgroup.isUniformAddGroup
  have hτ : Continuous (fun p : G × E ↦ τ p.1 p.2) :=
    (exists_hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne).choose_spec.1
  exact exists_continuous_bruhatRegularizedAction μ τ hτ

section

omit hs

/-- A continuous linear map transports a Pettis integral against a positive measure. -/
private theorem map_pettis_positive {H Y Z : Type*} [MeasurableSpace H]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    {ν : Measure H} {f : H → Y} {v : Y} (h : HasPettisIntegral (.positive ν) f v)
    (T : Y →L[ℂ] Z) : HasPettisIntegral (.positive ν) (T ∘ f) (T v) := by
  refine ⟨fun δ ↦ h.1 (δ.comp T), LinearMap.ext fun δ ↦ ?_⟩
  exact congrArg (fun z : PettisWeakCompletion Y ↦
    (show Module.Dual ℂ (StrongDual ℂ Y) from z) (δ.comp T)) h.2

omit [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [BorelSpace G] [SecondCountableTopology G] in
/-- Multiplying a measure by a positive finite constant multiplies its L² norm
by the square root of the constant, with the same almost-everywhere representatives. -/
private theorem exists_complexL2_scale {ν η : Measure G} {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc : c ≠ ⊤) (hη : η = c • ν) :
    ∃ j : Lp ℂ 2 ν ≃L[ℂ] Lp ℂ 2 η, (∀ u, (j u : G → ℂ) =ᵐ[η] u) ∧
      ∀ u, ‖j u‖ = Real.sqrt c.toReal * ‖u‖ := by
  obtain ⟨R, hR⟩ := exists_complexLpRestriction hc hη.le
  have hle : ν ≤ c⁻¹ • η := by
    rw [hη, smul_smul, ENNReal.inv_mul_cancel hc₀ hc, one_smul]
  obtain ⟨S, hS⟩ := exists_complexLpRestriction (ENNReal.inv_ne_top.mpr hc₀) hle
  have hην := Measure.absolutelyContinuous_of_le_smul hη.le
  have hνη := Measure.absolutelyContinuous_of_le_smul hle
  let j : Lp ℂ 2 ν ≃L[ℂ] Lp ℂ 2 η :=
    { toLinearEquiv := { R.toLinearMap with
        invFun := S
        left_inv := fun u ↦ Lp.ext ((hS (R u)).trans (hνη.ae_eq (hR u)))
        right_inv := fun u ↦ Lp.ext ((hR (S u)).trans (hην.ae_eq (hS u))) }
      continuous_toFun := R.continuous
      continuous_invFun := S.continuous }
  refine ⟨j, hR, fun u ↦ ?_⟩
  have hnorm (f : G → ℂ) : eLpNorm f 2 η =
      c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 ν := by
    rw [hη, eLpNorm_smul_measure_of_ne_zero hc₀, smul_eq_mul]
  change ‖R u‖ = Real.sqrt c.toReal * ‖u‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hR u), hnorm,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num

/-- Conjugation by a linear equivalence that scales every vector by the same
positive factor preserves the operator norm. -/
private theorem opNorm_conj_of_norm_scale {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (j : Y ≃L[ℂ] Z) {k : ℝ} (hk : 0 < k)
    (hj : ∀ u, ‖j u‖ = k * ‖u‖) (T : Z →L[ℂ] Z) :
    ‖(j.symm.toContinuousLinearMap.comp T).comp j.toContinuousLinearMap‖ = ‖T‖ := by
  let B := (j.symm.toContinuousLinearMap.comp T).comp j.toContinuousLinearMap
  have hB (u : Y) : j (B u) = T (j u) := j.apply_symm_apply _
  change ‖B‖ = ‖T‖
  apply le_antisymm
  · refine B.opNorm_le_bound (norm_nonneg T) fun u ↦ le_of_mul_le_mul_left ?_ hk
    calc k * ‖B u‖ = ‖j (B u)‖ := (hj _).symm
      _ = ‖T (j u)‖ := congrArg norm (hB u)
      _ ≤ ‖T‖ * ‖j u‖ := T.le_opNorm _
      _ = k * (‖T‖ * ‖u‖) := by rw [hj]; ring
  · refine T.opNorm_le_bound (norm_nonneg B) ?_
    intro v
    obtain ⟨u, rfl⟩ := j.surjective v
    rw [← hB, hj, hj]
    calc k * ‖B u‖ ≤ k * (‖B‖ * ‖u‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) hk.le
      _ = ‖B‖ * (k * ‖u‖) := by ring

end

/-- Paper: Definition 10.3.1.1, p. 574, and Lemma 10.3.2.1, p. 576. Identifying
representatives on a compact stage intertwines the two realizations of test convolution.
Deviation: For a convolution Haar measure equal to c times canonical Haar, this
identification multiplies vector norms by √c and preserves operator norms under conjugation. -/
theorem modulatedIntervalSobolevFamily_changeHaar (hms : Surjective m) (a b : ℝ) (hab : a ≤ b) :
    let ν := canonicalModulatedHaar m hm
    letI : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
    let c : ℝ := Measure.haarScalarFactor μ ν
    let V := ModulatedIntervalSobolev m hm a b s
    let D : SobolevSubinterval (Icc a b) := ⟨a, b, hab, Subset.rfl⟩
    let A := (exists_hardySobolevTestAction_closedInterval μ m hm (Icc a b) s hs hms
      isClosed_Icc ordConnected_Icc ⟨a, left_mem_Icc.mpr hab⟩).choose
    ∃ j : V ≃L[ℂ] W a b s,
      (∀ u, (j u : G → ℂ) =ᵐ[μ] (u : G → ℂ)) ∧
      (∀ u, ‖j u‖ = Real.sqrt c * ‖u‖) ∧
      (∀ T : W a b s →L[ℂ] W a b s, ‖(j.symm.toContinuousLinearMap.comp T).comp
        j.toContinuousLinearMap‖ = ‖T‖) ∧
      ∀ φ u, j ((A φ u).val D) = hardySobolevTestAction μ m a b s hab hs φ (j (u.val D)) := by
  intro ν c V D A
  let : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let d (x : G) := ENNReal.ofReal (intervalSobolevDensity a b s (logMod x))
  have hμ : μ = (Measure.haarScalarFactor μ ν : ℝ≥0∞) • ν :=
    Measure.isMulLeftInvariant_eq_smul μ ν
  have hc : 0 < Measure.haarScalarFactor μ ν := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hd : μ.withDensity d = (Measure.haarScalarFactor μ ν : ℝ≥0∞) • ν.withDensity d :=
    (congrArg (fun ξ : Measure G ↦ ξ.withDensity d) hμ).trans (withDensity_smul_measure _ _)
  obtain ⟨j, hj, hjnorm⟩ := exists_complexL2_scale (ENNReal.coe_ne_zero.mpr hc.ne')
    ENNReal.coe_ne_top hd
  have hrep (u : V) : (j u : G → ℂ) =ᵐ[μ] u :=
    (intervalSobolev_base_ac μ m a b s).ae_eq (hj u)
  have hnorm (u : V) : ‖j u‖ = Real.sqrt c * ‖u‖ := by
    simpa only [ENNReal.coe_toReal] using hjnorm u
  refine ⟨j, hrep, hnorm, opNorm_conj_of_norm_scale j
    (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hc)) hnorm, ?_⟩
  intro φ u
  let τ := hardySobolevTranslation_closedInterval m hm (Icc a b) s hs hms
    isClosed_Icc ordConnected_Icc ⟨a, left_mem_Icc.mpr hab⟩
  let ρ := hardySobolevTranslation μ m a b s hab hs
  let J : ↥(modulatedIntervalSobolevFamily m hm (Icc a b) s) →L[ℂ] W a b s :=
    j.toContinuousLinearMap.comp ((ContinuousLinearMap.proj D).comp
      (modulatedIntervalSobolevFamily m hm (Icc a b) s).subtypeL)
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hμ.le
  have hcomm (g : G) : J (τ g u) = ρ g (J u) := by
    have hτ := hardySobolevTranslation_closedInterval_apply m hm (Icc a b) s hs hms
      isClosed_Icc ordConnected_Icc ⟨a, left_mem_Icc.mpr hab⟩ g u D
    have hρ := hardySobolevTranslation_apply μ m a b s hab hs g (J u)
    have hJ := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (hrep (u.val D))
    refine Lp.ext ((withDensity_absolutelyContinuous μ d).ae_eq ?_)
    exact (hrep ((τ g u).val D)).trans
      ((hμν.ae_eq hτ).trans (hJ.symm.trans hρ.symm))
  have hA := (exists_hardySobolevTestAction_closedInterval μ m hm (Icc a b) s hs hms
    isClosed_Icc ordConnected_Icc ⟨a, left_mem_Icc.mpr hab⟩).choose_spec φ u
  have hleft := map_pettis_positive hA J
  have heq : J ∘ (fun g ↦ φ.val g • τ g u) = fun g ↦ φ.val g • ρ g (J u) := by
    funext g
    exact (J.map_smul (φ.val g) (τ g u)).trans (congrArg (φ.val g • ·) (hcomm g))
  rw [heq] at hleft
  exact hleft.unique (bruhatRegularizedAction_apply μ ρ
    (exists_hardySobolevTranslation μ m a b s hab hs).choose_spec.2 φ (J u))

end ClosedInterval

/-- Restricting a jointly continuous action to a closed invariant submodule
also restricts its regularization. The inclusion transports the Pettis integral. -/
private theorem existsUnique_bruhatRegularizedAction_restrict {Y : Type*}
    [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [PolynormableSpace ℂ Y] [T2Space Y] [CompleteSpace Y] (X : Submodule ℂ Y)
    (hclosed : IsClosed (X : Set Y))
    (τ : G →* (Y →L[ℂ] Y)) (hτ : Continuous (fun p : G × Y ↦ τ p.1 p.2))
    (hX : ∀ g, ∀ u ∈ X, τ g u ∈ X)
    (A : BruhatCompactSupport G →L[ℂ] Lβ Y)
    (hA : ∀ φ u, HasPettisIntegral (.positive μ) (fun g ↦ φ.val g • τ g u) (A φ u)) :
    ∃! B : BruhatCompactSupport G →L[ℂ] Lβ (↥X), ∀ φ u, (B φ u).val = A φ u.val := by
  obtain ⟨ρ, hρ, hc⟩ := exists_restrict_jointAction τ hτ X hX
  let : IsUniformAddGroup X := X.toAddSubgroup.isUniformAddGroup
  let : CompleteSpace X := hclosed.completeSpace_coe
  obtain ⟨B, hB⟩ := exists_continuous_bruhatRegularizedAction μ ρ hc
  have hBA (φ : BruhatCompactSupport G) (u : X) : (B φ u).val = A φ u.val := by
    have hleft := map_pettis_positive (hB φ u) X.subtypeL
    have hh : X.subtypeL ∘ (fun g ↦ φ.val g • ρ g u) = fun g ↦ φ.val g • τ g u.val := by
      funext g
      exact (X.subtypeL.map_smul _ _).trans (congrArg (φ.val g • ·) (hρ g u))
    rw [hh] at hleft
    exact hleft.unique (hA φ u.val)
  exact ⟨B, hBA, fun B' hB' ↦ ContinuousLinearMap.ext fun φ ↦
    ContinuousLinearMap.ext fun u ↦ Subtype.ext ((hB' φ u).trans (hBA φ u).symm)⟩

section ThetaRestriction

open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing

variable (F : Type*) [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
attribute [local instance] instT2ClassSec2 instLocallyCompactClassSec2 instMeasurableClassSec2
  instBorelClassSec2

local instance instIdeleClassSecondCountableSec3 : SecondCountableTopology C𝔽 :=
  letI := idele_secondCountable F
  inferInstanceAs (SecondCountableTopology
    (IdeleGroup (𝓞 F) F ⧸ IdeleGroup.principalSubgroup (𝓞 F) F))

/-- Dilation by an idele preserves both vanishing conditions of a polar-free test. -/
private theorem schwartzBruhatUnitTranslate_mem_adelePolarSubspace
    (g : IdeleGroup (𝓞 F) F) (f : adelePolarSubspace F) :
    schwartzBruhatUnitTranslate g f.val ∈ adelePolarSubspace F := by
  have hf := (mem_adelePolarSubspace f.val).mp f.property
  refine (mem_adelePolarSubspace _).mpr ⟨?_, ?_⟩
  · change f.val (Multiplicative.ofAdd (g.inv * 0)) = 0
    rw [mul_zero]
    exact hf.1
  · let μ := additiveTamagawaMeasure F
    let : MeasurableSpace 𝔸[F] := borel _
    let : BorelSpace 𝔸[F] := ⟨rfl⟩
    let : μ.IsAddHaarMeasure := (additiveTamagawaMeasure_existsUnique F).exists.choose_spec.1
    let d : 𝔸[F] ≃ᵐ 𝔸[F] := (Homeomorph.smul (g⁻¹ : IdeleGroup (𝓞 F) F)).toMeasurableEquiv
    have hpre (U : Set 𝔸[F]) : d ⁻¹' U = (fun x : 𝔸[F] ↦ g.val * x) '' U := by
      ext x
      constructor
      · intro hx
        exact ⟨(g⁻¹ : IdeleGroup (𝓞 F) F).val * x, hx, Units.mul_inv_cancel_left g x⟩
      · rintro ⟨a, ha, rfl⟩
        change (g⁻¹ : IdeleGroup (𝓞 F) F).val * (g.val * a) ∈ U
        rwa [Units.inv_mul_cancel_left]
    have hmap : μ.map d = ((ideleNorm F g).val : ℝ≥0∞) • μ := by
      refine Measure.ext fun U hU ↦ ?_
      rw [Measure.map_apply d.measurable hU, hpre, smul_apply]
      exact adeleHaar_mul_image F μ g U hU
    let k (x : 𝔸[F]) := f.val (Multiplicative.ofAdd x)
    calc
      _ = ∫ x, k (d x) ∂μ := (adeleSchwartzFourier_apply_zero _).2
      _ = ∫ x, k x ∂(μ.map d) := (integral_map_equiv d k).symm
      _ = 0 := by
        rw [hmap, integral_smul_measure, ← (adeleSchwartzFourier_apply_zero f.val).2, hf.2, smul_zero]

/-- A translation on coordinate representatives preserves the polar-free theta profiles. -/
private theorem mapsTo_globalTheta_profiles {Y J : Type*} (μ : Measure C𝔽) [μ.IsHaarMeasure]
    (rep : Y → J → C𝔽 → ℂ) (T : C𝔽 → Y → Y)
    (hT : ∀ g u K, rep (T g u) K =ᵐ[μ] fun x ↦ rep u K (g⁻¹ * x)) (g : C𝔽) :
    MapsTo (T g) {u | ∃ f : adelePolarSubspace F, ∀ K, rep u K =ᵐ[μ] adelicTheta f.val}
      {u | ∃ f : adelePolarSubspace F, ∀ K, rep u K =ᵐ[μ] adelicTheta f.val} := by
  obtain ⟨v, rfl⟩ := (show Surjective (QuotientGroup.mk :
    IdeleGroup (𝓞 F) F → C𝔽) from QuotientGroup.mk_surjective) g
  rintro u ⟨f, hf⟩
  let f' : adelePolarSubspace F :=
    ⟨schwartzBruhatUnitTranslate v f.val, schwartzBruhatUnitTranslate_mem_adelePolarSubspace F v f⟩
  refine ⟨f', fun K ↦ (hT _ _ _).trans ?_⟩
  have h := (measurePreserving_mul_left μ (QuotientGroup.mk v : C𝔽)⁻¹).quasiMeasurePreserving
  exact (h.ae_eq_comp (hf K)).trans (ae_of_all _ fun x ↦ (adelicTheta_unitTranslate v f.val x).symm)

/-- Paper: Remark 10.3.1.4, p. 575. The continuous test action restricts to the closure
in the closed-interval Sobolev space of the untwisted polar-free global theta image. -/
theorem globalThetaClosure_testAction (I : Set ℝ) (hI : IsClosed I) (hconn : OrdConnected I)
    (hne : I.Nonempty) (s : ℝ) (hs : 0 ≤ s) (μ : Measure C𝔽) [μ.IsHaarMeasure] :
    let m := continuousIdeleClassNorm F
    let hm : IsModulation m := ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    let hms : Surjective m := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.2.2.2.1
    let Whole := ↥(modulatedIntervalSobolevFamily m hm I s)
    let X := (Submodule.span ℂ {u : Whole | ∃ f : adelePolarSubspace F, ∀ K,
      (u.val K : C𝔽 → ℂ) =ᵐ[μ] adelicTheta (F := F) f.val}).topologicalClosure
    let A := (exists_hardySobolevTestAction_closedInterval μ m hm I s hs hms hI hconn hne).choose
    ∃! B : BruhatCompactSupport C𝔽 →L[ℂ] Lβ (↥X), ∀ φ u, (B φ u).val = A φ u.val := by
  intro m hm hms Whole X A
  let ν := canonicalModulatedHaar m hm
  let : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  have hμν : μ ≪ ν :=
    Measure.absolutelyContinuous_of_le_smul (Measure.isMulLeftInvariant_eq_smul μ ν).le
  let τ := hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne
  have hτ : Continuous (fun p : C𝔽 × Whole ↦ τ p.1 p.2) :=
    (exists_hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne).choose_spec.1
  let S : Set Whole := {u | ∃ f : adelePolarSubspace F, ∀ K,
    (u.val K : C𝔽 → ℂ) =ᵐ[μ] adelicTheta (F := F) f.val}
  have hS (g : C𝔽) : MapsTo (τ g) S S := by
    refine mapsTo_globalTheta_profiles F μ (fun (u : Whole) (K : SobolevSubinterval I) ↦
      (u.val K : C𝔽 → ℂ)) (fun g u ↦ τ g u) ?_ g
    exact fun g u K ↦ hμν.ae_eq
      (hardySobolevTranslation_closedInterval_apply m hm I s hs hms hI hconn hne g u K)
  let : IsUniformAddGroup Whole :=
    (modulatedIntervalSobolevFamily m hm I s).toAddSubgroup.isUniformAddGroup
  exact existsUnique_bruhatRegularizedAction_restrict μ X
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)) τ hτ
    (fun g ↦ mapsTo_closedSpan (τ g) (hS g)) A
    (exists_hardySobolevTestAction_closedInterval μ m hm I s hs hms hI hconn hne).choose_spec

attribute [local instance] instQuotientMeasurableSec3

/-- Paper: Remark 10.3.1.4, p. 575. On the full S-local theta quotient the continuous
test action integrates each translated vector against the quotient Tamagawa measure. -/
theorem sLocalTheta_testAction (S : Finset (HeightOneSpectrum (𝓞 F))) :
    let τ := (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose
    ∃ A : BruhatCompactSupport (SIdeleQuotient F S) →L[ℂ] Lβ (SLocalAdelicThetaSpace F S),
      ∀ φ u, HasPettisIntegral (.positive (sLocalQuotientTamagawaMeasure F S))
        (fun g ↦ φ.val g • τ g u) (A φ u) := by
  intro τ
  let J := SIdeleQuotient F S
  let Y := SLocalAdelicThetaSpace F S
  let : BorelSpace J := ⟨rfl⟩
  let : T2Space Y := (sLocalAdelicThetaSpace_t2_iff_isClosed (F := F) (S := S)).mpr
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : PolynormableSpace ℂ Y := sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  let : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace Y := sLocalAdelicThetaSpace_complete (F := F) (S := S)
  let : (sLocalQuotientTamagawaMeasure F S).IsHaarMeasure :=
    (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).1
  exact exists_continuous_bruhatRegularizedAction (sLocalQuotientTamagawaMeasure F S) τ
    (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.1

end ThetaRestriction

/-- A continuous endomorphism of a weighted L² space of a left-invariant measure that acts
by left translation on representatives has norm at most `C` when the translated density is
at most `C ^ 2` times the density. -/
private theorem opNorm_le_of_translate_density {H : Type*} [Group H] [MeasurableSpace H]
    [MeasurableMul H] (ν : Measure H) [ν.IsMulLeftInvariant] {d : H → ℝ≥0∞}
    (hd : Measurable d) (hd' : ∀ x, d x < ⊤) (g : H) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, d (g * x) ≤ ENNReal.ofReal C ^ 2 * d x)
    (T : Lp ℂ 2 (ν.withDensity d) →L[ℂ] Lp ℂ 2 (ν.withDensity d))
    (hT : ∀ u, (T u : H → ℂ) =ᵐ[ν] fun x ↦ u (g⁻¹ * x)) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun u ↦ ?_
  have hae : (T u : H → ℂ) =ᵐ[ν.withDensity d] fun x ↦ u (g⁻¹ * x) :=
    (withDensity_absolutelyContinuous ν d).ae_eq (hT u)
  have hnorm : eLpNorm (T u) 2 (ν.withDensity d) ≤
      ENNReal.ofReal C * eLpNorm u 2 (ν.withDensity d) := by
    rw [eLpNorm_congr_ae hae]
    exact translate_eLpNorm_le ν hd hd' g hle u (Lp.aestronglyMeasurable u)
      ((Lp.aestronglyMeasurable (T u)).congr hae)
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (T u) 2 (ν.withDensity d)).toReal
      ≤ (ENNReal.ofReal C * eLpNorm u 2 (ν.withDensity d)).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hnorm
    _ = C * (eLpNorm u 2 (ν.withDensity d)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- Paper: Lemma 10.3.1.5, p. 576. Left translation is bounded by the maximum
endpoint twist times a polynomial in the absolute log-module. -/
theorem norm_hardySobolevTranslation_le (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) (g : G) :
    ‖hardySobolevTranslation μ m a b s hab hs g‖ ≤
      max (Real.exp (a * logMod g)) (Real.exp (b * logMod g)) *
        (1 + |logMod g|) ^ (s / 2) := by
  have hD : Measurable fun t : ℝ ↦ intervalSobolevDensity a b s t := by
    unfold intervalSobolevDensity
    fun_prop
  have hmeas : Measurable fun x : G ↦ Real.log ((m x).val : ℝ) :=
    Real.measurable_log.comp
      (NNReal.continuous_coe.comp (Units.continuous_val.comp (map_continuous m))).measurable
  have hlog : ∀ x : G, Real.log ((m (g * x)).val : ℝ) =
      Real.log ((m g).val : ℝ) + Real.log ((m x).val : ℝ) := fun x ↦ by
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.2 (m g).ne_zero) (NNReal.coe_ne_zero.2 (m x).ne_zero)]
  have hC : 0 ≤ max (Real.exp (a * Real.log ((m g).val : ℝ)))
      (Real.exp (b * Real.log ((m g).val : ℝ))) *
      (1 + |Real.log ((m g).val : ℝ)|) ^ (s / 2) :=
    mul_nonneg (le_max_of_le_left (Real.exp_pos _).le) (Real.rpow_nonneg (by positivity) _)
  have key := opNorm_le_of_translate_density μ
    (d := fun x ↦ ENNReal.ofReal (intervalSobolevDensity a b s (Real.log ((m x).val : ℝ))))
    (hD.comp hmeas).ennreal_ofReal (fun _ ↦ ENNReal.ofReal_lt_top) g hC fun x ↦ by
      show ENNReal.ofReal (intervalSobolevDensity a b s (Real.log ((m (g * x)).val : ℝ))) ≤
        ENNReal.ofReal _ ^ 2 * ENNReal.ofReal _
      rw [hlog x, ← ENNReal.ofReal_pow hC, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (intervalSobolevDensity_add_le a b s hs _ _)
  exact key (hardySobolevTranslation μ m a b s hab hs g)
    (hardySobolevTranslation_apply μ m a b s hab hs g)

/-- Paper: Lemma 10.3.1.5, p. 576. Each continuous operator seminorm has an
endpoint-twist and logarithmic bound with a positive constant depending on the seminorm. -/
theorem seminorm_hardySobolevTranslation_le (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (p : Seminorm ℂ (Lβ (W a b s))) (hp : Continuous p) :
    ∃ C > (0 : ℝ), ∀ g, p (hardySobolevTranslation μ m a b s hab hs g) ≤
      C * max (Real.exp (a * logMod g)) (Real.exp (b * logMod g)) * (1 + |logMod g|) ^ (s / 2) := by
  let V := W a b s
  let j := ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) V
    {S : Set V | Bornology.IsVonNBounded ℂ S}
  have hj : Continuous j := ContinuousLinearMap.toUniformConvergenceCLM_continuous
    (RingHom.id ℂ) V _ Subset.rfl
  obtain ⟨C, hC, hbound⟩ := (p.comp j.toLinearMap).bound_of_continuous_normedSpace (hp.comp hj)
  refine ⟨C, hC, fun g ↦ ?_⟩
  let T := hardySobolevTranslation μ m a b s hab hs g
  calc
    p T ≤ C * ‖T‖ := hbound T
    _ ≤ C * (max (Real.exp (a * logMod g)) (Real.exp (b * logMod g)) *
        (1 + |logMod g|) ^ (s / 2)) :=
      mul_le_mul_of_nonneg_left (norm_hardySobolevTranslation_le μ m a b s hab hs g) hC.le
    _ = _ := (mul_assoc _ _ _).symm

/-- Paper: Lemma 10.3.1.5, p. 576. Removing the character on a singleton base leaves
a polynomial-growth bound in the absolute logarithm of the module. -/
theorem norm_twisted_hardySobolevTranslation_le (b s : ℝ) (hs : 0 ≤ s) (g : G) :
    ‖(Real.exp (-b * logMod g) : ℂ) • hardySobolevTranslation μ m b b s le_rfl hs g‖ ≤
      (1 + |logMod g|) ^ (s / 2) := by
  have h := norm_hardySobolevTranslation_le μ m b b s le_rfl hs g
  rw [max_self] at h
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-b * logMod g) *
        (Real.exp (b * logMod g) * (1 + |logMod g|) ^ (s / 2)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- Paper: Lemma 10.3.1.5, p. 576. The operator norm of left translation is a
lower semicontinuous function of the translating element. -/
theorem lowerSemicontinuous_hardySobolevTranslation_norm (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    LowerSemicontinuous (fun g ↦ ‖hardySobolevTranslation μ m a b s hab hs g‖) := by
  have hcont (u : W a b s) : Continuous (fun g ↦ hardySobolevTranslation μ m a b s hab hs g u) :=
    (exists_hardySobolevTranslation μ m a b s hab hs).choose_spec.2.comp
      (Continuous.prodMk_left u)
  have hEq : (fun g ↦ ‖hardySobolevTranslation μ m a b s hab hs g‖) =
      fun g ↦ ⨆ u : Metric.closedBall (0 : W a b s) 1,
        ‖hardySobolevTranslation μ m a b s hab hs g u‖ := by
    funext g
    rw [← ContinuousLinearMap.sSup_unitClosedBall_eq_norm, sSup_image', iSup]
  rw [hEq]
  refine lowerSemicontinuous_ciSup (fun g ↦ ?_) fun u ↦ ?_
  · refine ⟨‖hardySobolevTranslation μ m a b s hab hs g‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ((hardySobolevTranslation μ m a b s hab hs g).le_opNorm_of_le
      (mem_closedBall_zero_iff.mp u.2)).trans_eq (mul_one _)
  · exact ((hcont u).norm).lowerSemicontinuous

/-- Paper: Lemma 10.3.1.5, p. 576. The operator norm of left translation is a
measurable function of the translating element. -/
theorem measurable_hardySobolevTranslation_norm (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    Measurable (fun g ↦ ‖hardySobolevTranslation μ m a b s hab hs g‖) :=
  (lowerSemicontinuous_hardySobolevTranslation_norm μ m a b s hab hs).measurable

end RegularizedAction

section ApproximateUnits

variable [SecondCountableTopology G]
variable (μ : Measure G) [μ.IsHaarMeasure]
variable (m : G →ₜ* ℝ≥0ˣ)

/-- The logarithm of a positive character is a Fourier multiplier on Schwartz–Bruhat
functions. On the dual it is a constant multiple of a first derivative. -/
private theorem log_mul_schwartz (f : SchwartzBruhat G) :
    (fun x ↦ (Real.log ((m x).val : ℝ) : ℂ) * f x) ∈ schwartzBruhatSubmodule G := by
  let ℓ : G →ₜ* Multiplicative ℝ := (positiveRealLogEquiv : ℝ≥0ˣ →ₜ* Multiplicative ℝ).comp m
  let H := PontryaginDual G
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  obtain ⟨b, _⟩ := pontryaginDual_bidual (G := G)
  obtain ⟨σ, _, _, hχ⟩ := bruhatDiffDegreeOne_frequency (G := H)
  let d := σ.symm (ℓ.comp (b.symm : PontryaginDual H →ₜ* G))
  obtain ⟨a, ha⟩ := (mem_bruhatDiffDegreeOneReal_iff d.val).mp d.property
  let P := bruhatDiffGenerator a
  let c : ℂ := 2 * ↑Real.pi * Complex.I
  have hc : c ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hP (x : G) : bruhatDiffSymbol P (b x) = c * (Real.log ((m x).val : ℝ) : ℂ) := by
    apply bruhatDiffSymbol_generator
    have h := hχ a d ha (b x)
    have hdx : σ d (b x) = ℓ x := by
      rw [show σ d = ℓ.comp (b.symm : PontryaginDual H →ₜ* G) from σ.apply_symm_apply _]
      exact congrArg ℓ (b.symm_apply_apply x)
    rw [hdx, show (ℓ x).toAdd = Real.log ((m x).val : ℝ) from positiveRealLogEquiv_apply _] at h
    exact h
  let ν : Measure H := Measure.haar
  obtain ⟨F, hF⟩ := schwartzBruhat_fourier_equiv ν
  let T := (exists_schwartzBruhat_pullback b.symm).choose
  let U := (exists_schwartzBruhat_pullback b).choose
  have hT := (exists_schwartzBruhat_pullback b.symm).choose_spec
  have hU := (exists_schwartzBruhat_pullback b).choose_spec
  let u := F.symm (T f)
  obtain ⟨_, v, _, _, _, hv⟩ := lcaFourier_bruhatDiff ν P u
  have heq : (fun x ↦ (Real.log ((m x).val : ℝ) : ℂ) * f x) =
      c⁻¹ • (U (F v)).val := by
    funext x
    change _ = c⁻¹ * U (F v) x
    have hfu : F u = T f := F.apply_symm_apply _
    calc
      _ = c⁻¹ * ((c * (Real.log ((m x).val : ℝ) : ℂ)) * f x) := by rw [mul_assoc, inv_mul_cancel_left₀ hc]
      _ = c⁻¹ * (bruhatDiffSymbol P (b x) * F u (b x)) := by
        have eqval : F u (b x) = f x := (congrArg (fun z : SchwartzBruhat (PontryaginDual H) ↦ z (b x)) hfu).trans
          ((hT f (b x)).trans (congrArg f (b.symm_apply_apply x)))
        exact congrArg (c⁻¹ * ·) (congrArg₂ (· * ·) (hP x).symm eqval.symm)
      _ = c⁻¹ * lcaFourier ν v (b x) := congrArg (c⁻¹ * ·) (by
        exact (congrArg (bruhatDiffSymbol P (b x) * ·) ((hF u).2 (b x))).trans (congrFun hv (b x)).symm)
      _ = _ := congrArg (c⁻¹ * ·) (((hF v).2 (b x)).symm.trans (hU (F v) x).symm)
  exact Eq.subst (motive := (· ∈ schwartzBruhatSubmodule G)) heq.symm (show c⁻¹ • (U (F v)).val ∈ schwartzBruhatSubmodule G from
    (schwartzBruhatSubmodule G).smul_mem c⁻¹ (U (F v)).property)

/-- Integrability of Schwartz functions persists under every polynomial weight in
the logarithm of a continuous positive character. -/
private theorem integrable_schwartz_log_weight (f : SchwartzBruhat G) (r : ℝ) :
    Integrable (fun x ↦ ‖f x‖ * (1 + |Real.log ((m x).val : ℝ)|) ^ r) μ := by
  let t (x : G) := Real.log ((m x).val : ℝ)
  have ht : Continuous t := (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).log
    fun x ↦ NNReal.coe_ne_zero.2 (m x).ne_zero
  have hpoly (n : ℕ) : (fun x ↦ (t x : ℂ) ^ n * f x) ∈ schwartzBruhatSubmodule G := by
    induction n with
    | zero => simpa using f.property
    | succ n ih =>
      have h := log_mul_schwartz m (⟨_, ih⟩ : SchwartzBruhat G)
      convert h using 1
      funext x
      change (t x : ℂ) ^ (n + 1) * f x = (t x : ℂ) * ((t x : ℂ) ^ n * f x)
      ring
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hI := (schwartzBruhat_fourier_equiv μ).choose_spec
  have hf := (hI f).1.norm
  have hp := (hI (⟨_, hpoly n⟩ : SchwartzBruhat G)).1.norm
  have H := (hf.add hp).const_mul ((2 : ℝ) ^ n)
  refine H.mono' ((continuous_schwartzBruhat f).norm.mul
    ((continuous_const.add ht.abs).rpow_const fun x ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + |t x|)))).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  change ‖‖f x‖ * (1 + |t x|) ^ r‖ ≤ 2 ^ n * (‖f x‖ + ‖(t x : ℂ) ^ n * f x‖)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)),
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (t x)] : 1 ≤ 1 + |t x|) hn
  rw [Real.rpow_natCast] at h
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  rcases le_total |t x| 1 with hsmall | hlarge
  · have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t x|) (by linarith : 1 + |t x| ≤ 2) n
    nlinarith [mul_le_mul_of_nonneg_left h' (norm_nonneg (f x)),
      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n) (mul_nonneg (pow_nonneg (abs_nonneg (t x)) n) (norm_nonneg (f x)))]
  · have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |t x|) (by linarith : 1 + |t x| ≤ 2 * |t x|) n
    rw [mul_pow] at h'
    nlinarith [mul_le_mul_of_nonneg_left h' (norm_nonneg (f x)),
      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n) (norm_nonneg (f x))]

/-- A weighted L¹ seminorm finite on Schwartz–Bruhat functions is continuous.
On each metrizable barrelled stage its sublevel sets are closed by Fatou's lemma. -/
private theorem schwartz_integral_seminorm (w : G → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hi : ∀ f : SchwartzBruhat G, Integrable (fun x ↦ ‖f x‖ * w x) μ) :
    ∃ q : Seminorm ℂ (SchwartzBruhat G), Continuous q ∧
      ∀ f, q f = ∫ x, ‖f x‖ * w x ∂μ := by
  let j : SchwartzBruhat G →ₗ[ℂ] (G → ℂ) := (schwartzBruhatSubmodule G).subtype
  let h := exists_integral_seminorm μ j w hw (fun f ↦ hi f)
  let q := h.choose
  have hq := h.choose_spec
  refine ⟨q, ?_, hq⟩
  have hstage (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient) :
      Continuous (q.comp (schwartzBruhatStageInclusion a e)) := by
    let : FirstCountableTopology (SchwartzBruhatStage e) :=
      elementarySchwartz_withSeminorms.firstCountableTopology
    let : BarrelledSpace ℂ (SchwartzBruhatStage e) := elementarySchwartz_barrelled
    let i := schwartzBruhatStageInclusion a e
    exact continuous_integral_seminorm μ (fun u x ↦ schwartzBruhatStageRealization a e u x)
      (continuous_schwartzBruhatStage_eval a e) w hw (fun u ↦ hi (i u)) (q.comp i) (fun u ↦ hq (i u))
  let J := {p : Seminorm ℂ (schwartzBruhatSubmodule G) //
    ∀ (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient),
      Continuous (p ∘ schwartzBruhatStageInclusion a e)}
  let z : J := ⟨q, fun a e ↦ hstage a e⟩
  have hc := (withGeneratingSeminorms_spec (schwartzBruhatSubmodule G)
    (Subtype.val : J → Seminorm ℂ (schwartzBruhatSubmodule G))).continuous_seminorm z
  exact hc.congr fun _ ↦ rfl

omit [CommGroup G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
/-- Integrating the orbits of a strongly continuous operator family gives a
continuous map into bounded operators when a continuous seminorm controls its
weighted kernel integrals. -/
private theorem integrated_kernel_family {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (j : V →ₗ[ℂ] (G → ℂ)) (T : G → E →L[ℂ] E)
    (hj : ∀ f, Continuous (j f)) (hT : ∀ u, Continuous fun g ↦ T g u)
    (w : G → ℝ) (hw : ∀ g, ‖T g‖ ≤ w g)
    (hi : ∀ f, Integrable (fun g ↦ ‖j f g‖ * w g) μ)
    (q : Seminorm ℂ V) (hc : Continuous q) (hq : ∀ f, q f = ∫ g, ‖j f g‖ * w g ∂μ) :
    ∃ A : V →L[ℂ] (E →L[ℂ] E), ∀ f u,
      HasPettisIntegral (.positive μ) (fun g ↦ j f g • T g u) (A f u) := by
  have hb (f u g) : ‖j f g • T g u‖ ≤ (‖j f g‖ * w g) * ‖u‖ := by
    rw [norm_smul, mul_assoc]
    gcongr
    exact ((T g).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hw g) (norm_nonneg _))
  have hI (f u) : Integrable (fun g ↦ j f g • T g u) μ :=
    ((hi f).mul_const ‖u‖).mono' ((hj f).smul (hT u)).aestronglyMeasurable
      (.of_forall (hb f u))
  let L (f : V) : E →ₗ[ℂ] E :=
    { toFun := fun u ↦ ∫ g, j f g • T g u ∂μ
      map_add' := fun u v ↦ by simp only [map_add, smul_add]; exact integral_add (hI f u) (hI f v)
      map_smul' := fun c u ↦ by simp only [map_smul, smul_comm (j f _) c, integral_smul, RingHom.id_apply] }
  have hB (f u) : ‖L f u‖ ≤ q f * ‖u‖ := calc
    _ ≤ ∫ g, ‖j f g • T g u‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g, (‖j f g‖ * w g) * ‖u‖ ∂μ := integral_mono (hI f u).norm ((hi f).mul_const _) (hb f u)
    _ = _ := by rw [integral_mul_const, hq]
  let B (f : V) := (L f).mkContinuous (q f) (hB f)
  let A : V →ₗ[ℂ] (E →L[ℂ] E) :=
    { toFun := B
      map_add' := fun f k ↦ by
        ext u
        change (∫ g, j (f + k) g • T g u ∂μ) = _ + _
        simp only [map_add, Pi.add_apply, add_smul]
        exact integral_add (hI f u) (hI k u)
      map_smul' := fun c f ↦ by
        ext u
        change (∫ g, j (c • f) g • T g u ∂μ) = c • _
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]
        rfl }
  have hAc : Continuous A := by
    refine (norm_withSeminorms ℂ (E →L[ℂ] E)).continuous_of_continuous_comp A fun _ ↦ ?_
    exact Seminorm.continuous_of_le hc fun f ↦ (B f).opNorm_le_bound (apply_nonneg q f) (hB f)
  exact ⟨⟨A, hAc⟩, fun f u ↦ Integrable.hasPettisIntegral (hI f u)⟩

/-- On a singleton line, division by the endpoint character leaves only the
polynomial translation bound. The normalized orbits therefore act on Schwartz kernels. -/
private theorem exists_normalized_line_action (b s : ℝ) (hs : 0 ≤ s) :
    let W := CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) b b s
    ∃ A : SchwartzBruhat G →L[ℂ] (W →L[ℂ] W), ∀ (f : SchwartzBruhat G) u,
      HasPettisIntegral (.positive μ) (fun g ↦
        (f g * (Real.exp (b * Real.log ((m g).val : ℝ)) : ℂ)⁻¹) •
          hardySobolevTranslation μ m b b s le_rfl hs g u) (A f u) := by
  intro W
  let τ := hardySobolevTranslation μ m b b s le_rfl hs
  let t (g : G) := Real.log ((m g).val : ℝ)
  let d (g : G) := Real.exp (b * t g)
  let w (g : G) := (1 + |t g|) ^ (s / 2)
  let T (g : G) : W →L[ℂ] W := (d g : ℂ)⁻¹ • τ g
  have hcont : Continuous (fun g ↦ (d g : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_logModule' m)))).inv₀ (fun _ ↦
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  have hT (u : W) : Continuous (fun g ↦ T g u) :=
    hcont.smul ((exists_hardySobolevTranslation μ m b b s le_rfl hs).choose_spec.2.comp
      (Continuous.prodMk_left u))
  have hB (g) : ‖T g‖ ≤ w g := by
    have h0 := norm_hardySobolevTranslation_le μ m b b s le_rfl hs g
    rw [max_self] at h0
    change ‖(d g : ℂ)⁻¹ • τ g‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm (w g)] using h0)
  let j : SchwartzBruhat G →ₗ[ℂ] (G → ℂ) := (schwartzBruhatSubmodule G).subtype
  have hi := integrable_schwartz_log_weight μ m
  let hq := schwartz_integral_seminorm μ w (fun g ↦ Real.rpow_nonneg (by positivity) _)
    (fun f ↦ hi f (s / 2))
  let h := integrated_kernel_family μ j T (fun f ↦ continuous_schwartzBruhat f) hT w hB
    (fun f ↦ hi f (s / 2)) hq.choose hq.choose_spec.1 hq.choose_spec.2
  refine ⟨h.choose, fun f u ↦ ?_⟩
  have he (g) : j f g • T g u = (f g * (d g : ℂ)⁻¹) • τ g u := (mul_smul _ _ _).symm
  let P (z : G → W) := HasPettisIntegral (.positive μ) z (h.choose f u)
  exact Eq.subst (motive := P) (funext he) (h.choose_spec f u)

/-- Paper: Lemma 10.3.2.1, p. 576. On the zero line there is a unique
operator-norm-continuous extension from test functions to Schwartz–Bruhat kernels,
given on each vector by integration of its left translates. -/
theorem existsUnique_schwartzBruhat_zeroLineAction (s : ℝ) (hs : 0 ≤ s) :
    let W := CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) 0 0 s
    ∃! A : SchwartzBruhat G →L[ℂ] (W →L[ℂ] W),
      ∀ φ u, HasPettisIntegral (.positive μ)
        (fun g ↦ φ.val g • hardySobolevTranslation μ m 0 0 s le_rfl hs g u) (A φ u) := by
  intro W
  let h := exists_normalized_line_action μ m 0 s hs
  have hA (f : SchwartzBruhat G) (u : W) :
      HasPettisIntegral (.positive μ) (fun g ↦ f.val g •
        hardySobolevTranslation μ m 0 0 s le_rfl hs g u) (h.choose f u) := by
    simpa only [zero_mul, Real.exp_zero, Complex.ofReal_one, inv_one, mul_one] using h.choose_spec f u
  exact ⟨h.choose, hA, fun A hA' ↦ ContinuousLinearMap.ext fun f ↦
    ContinuousLinearMap.ext fun u ↦ (hA' f u).unique (hA f u)⟩

/-- Paper: Lemma 10.3.2.1, p. 576. On the b-line, kernels whose b-twist is
Schwartz act continuously and extend the test action. -/
theorem existsUnique_singletonDecay_lineAction (hm : IsModulation m) (hms : Surjective m)
    (b s : ℝ) (hs : 0 ≤ s) :
    let W := CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) b b s
    ∃! A : ModulatedExponentialDecay m {b} →L[ℂ] (W →L[ℂ] W),
      (∀ φ u, HasPettisIntegral (.positive μ)
        (fun g ↦ φ.val g • hardySobolevTranslation μ m b b s le_rfl hs g u) (A φ u)) ∧
      ∀ (φ : BruhatCompactSupport G) u,
        A (bruhatCompactSupportToModulatedExponentialDecay m {b} hm hms φ) u =
          hardySobolevTestAction μ m b b s le_rfl hs φ u := by
  intro W
  let h := exists_normalized_line_action μ m b s hs
  let e := (modulatedExponentialDecay_singleton_schwartz m hm hms b).choose
  have he := (modulatedExponentialDecay_singleton_schwartz m hm hms b).choose_spec
  let A := h.choose.comp e.toContinuousLinearMap
  have hA (f : ModulatedExponentialDecay m {b}) (u : W) :
      HasPettisIntegral (.positive μ) (fun g ↦ f.val g •
        hardySobolevTranslation μ m b b s le_rfl hs g u) (A f u) := by
    have hpoint (g : G) : e f g * (Real.exp (b * Real.log ((m g).val : ℝ)) : ℂ)⁻¹ = f.val g := by
      have hval := congrFun (he f) g
      change e f g = ((((m g).val : ℝ) ^ b : ℝ) : ℂ) * f.val g at hval
      rw [hval, Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)), mul_comm (Real.log _)]
      field_simp
    have eqf := funext fun g ↦ congrArg (· • hardySobolevTranslation μ m b b s le_rfl hs g u) (hpoint g)
    let P (z : G → W) := HasPettisIntegral (.positive μ) z (h.choose (e f) u)
    exact Eq.subst (motive := P) eqf (h.choose_spec (e f) u)
  refine ⟨A, ⟨hA, fun φ u ↦ ?_⟩, fun B hB ↦ ?_⟩
  · exact (hA (bruhatCompactSupportToModulatedExponentialDecay m {b} hm hms φ) u).unique
      (bruhatRegularizedAction_apply μ _ _ φ u)
  · exact ContinuousLinearMap.ext fun f ↦ ContinuousLinearMap.ext fun u ↦ (hB.1 f u).unique (hA f u)

/-- Paper: Lemma 10.3.2.1, p. 576. Agreement on the compactly supported tests uniquely
determines the continuous extension to the single-line decay space. -/
theorem singletonDecay_lineAction_unique_extension (hm : IsModulation m) (hms : Surjective m)
    (b s : ℝ) (hs : 0 ≤ s) :
    let W := CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) b b s
    ∃! A : ModulatedExponentialDecay m {b} →L[ℂ] (W →L[ℂ] W),
      ∀ (φ : BruhatCompactSupport G) u,
        A (bruhatCompactSupportToModulatedExponentialDecay m {b} hm hms φ) u =
          hardySobolevTestAction μ m b b s le_rfl hs φ u := by
  intro V
  obtain ⟨A, hA, -⟩ := existsUnique_singletonDecay_lineAction μ m hm hms b s hs
  refine ⟨A, hA.2, fun B hB ↦ ?_⟩
  let j := bruhatCompactSupportToModulatedExponentialDecay m {b} hm hms
  have hj : DenseRange j :=
    bruhatCompactSupport_dense_modulatedExponentialDecay m {b} hm hms ordConnected_singleton
      (singleton_nonempty b)
  apply ContinuousLinearMap.ext
  intro f
  apply ContinuousLinearMap.ext
  intro u
  have he : (fun k ↦ B k u) = fun k ↦ A k u := by
    refine Continuous.ext_on hj ((ContinuousLinearMap.apply ℂ V u).continuous.comp B.continuous)
      ((ContinuousLinearMap.apply ℂ V u).continuous.comp A.continuous) ?_
    rintro _ ⟨φ, rfl⟩
    exact (hB φ u).trans (hA.2 φ u).symm
  exact congrFun he f

/-- Paper: Remark 10.3.2.2, p. 577. For a countable orthonormal basis the projections
onto nonempty initial spans have norm one and approximate the identity strongly. -/
theorem hilbertBasis_initialProjections {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis ι ℂ H)
    (index : ι → ℕ) (hi : Injective index) :
    ∃ P : ℕ → H →L[ℂ] H, (∀ n, IsStarProjection (P n) ∧
      (P n).toLinearMap.range = Submodule.span ℂ (e '' {i | index i ≤ n}) ∧
      ((∃ i, index i ≤ n) → ‖P n‖ = 1)) ∧
      ∀ u, Tendsto (fun n ↦ P n u) atTop (𝓝 u) := by
  classical
  let U (n : ℕ) := Submodule.span ℂ (e '' {i | index i ≤ n})
  have hfin (n : ℕ) : (e '' {i | index i ≤ n}).Finite :=
    (Set.Finite.preimage (f := index) hi.injOn (Set.finite_Iic n)).image _
  let (n : ℕ) : FiniteDimensional ℂ (U n) := FiniteDimensional.span_of_finite ℂ (hfin n)
  let (n : ℕ) : (U n).HasOrthogonalProjection := inferInstance
  have hmono : Monotone U := fun _ _ h ↦ Submodule.span_mono
    (image_mono fun _ hi' ↦ hi'.trans h)
  refine ⟨fun n ↦ (U n).starProjection, fun n ↦ ⟨isStarProjection_starProjection,
    (U n).range_starProjection, ?_⟩, fun u ↦ Submodule.starProjection_tendsto_self U hmono u ?_⟩
  · rintro ⟨i, hi'⟩
    have hm : e i ∈ U n := Submodule.subset_span ⟨i, hi', rfl⟩
    have hfix := (U n).starProjection_eq_self_iff.mpr hm
    have h := (U n).starProjection.le_opNorm (e i)
    rw [hfix, e.orthonormal.norm_eq_one i, mul_one] at h
    exact le_antisymm (U n).starProjection_norm_le h
  · rw [← e.dense_span]
    apply Submodule.topologicalClosure_mono
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hm : e i ∈ U (index i) := Submodule.subset_span ⟨i, Nat.le_refl (index i), rfl⟩
    exact (le_iSup U (index i)) hm

/-- Paper: Remark 10.3.2.2, p. 577. Finite-rank contractions approximate the identity
uniformly on every compact subset of the Hilbert space. -/
theorem hardySobolev_metricApproximation (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    let H := CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) a b s
    ∀ (K : Set H), IsCompact K → ∀ ε > (0 : ℝ), ∃ T : H →L[ℂ] H,
      Module.Finite ℂ T.toLinearMap.range ∧ ‖T‖ ≤ 1 ∧ ∀ u ∈ K, ‖T u - u‖ < ε := by
  intro H K hK ε hε
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded ε hε
  let U := Submodule.span ℂ t
  haveI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ ht
  refine ⟨U.starProjection, ?_, U.starProjection_norm_le, fun u hu ↦ ?_⟩
  · rw [U.range_starProjection]
    infer_instance
  · obtain ⟨v, hv, huv⟩ := mem_iUnion₂.mp (hcover hu)
    rw [← dist_eq_norm, dist_comm, U.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hv : v ∈ U)).trans_lt huv

/-- Paper: Corollary 10.3.2.3(1), p. 578. The frequency band attached to a character
consists of its twists by imaginary powers of the module with exponents in the given interval. -/
def modulatedFrequencyBand (m : G →ₜ* ℝ≥0ˣ) (χ : PontryaginDual G) (α β : ℝ) :
    Set (PontryaginDual G) :=
  {ψ | ∃ t ∈ Icc α β, ∀ g, ψ g = χ g * Circle.exp (t * Real.log ((m g).val : ℝ))}

/-- Paper: Corollary 10.3.2.3(1), p. 578. A band consisting of exponent zero
contains exactly its starting character.
Deviation: Sanity check on the frequency band. -/
theorem modulatedFrequencyBand_zero (χ : PontryaginDual G) :
    modulatedFrequencyBand m χ 0 0 = {χ} := by
  ext ψ
  simp only [modulatedFrequencyBand, Icc_self, mem_singleton_iff, mem_ofPred_eq,
    exists_eq_left, zero_mul, Circle.exp_zero, mul_one]
  exact ⟨fun h ↦ ContinuousMonoidHom.ext h, fun h ↦ h ▸ fun _ ↦ rfl⟩

/-- Paper: Corollary 10.3.2.3(1), p. 578. Inclusion of circle characters
into complex quasi-characters identifies the band with the imaginary
norm twists of §3.1.1. -/
theorem mem_modulatedFrequencyBand_iff_normTwist (χ ψ : PontryaginDual G) (α β : ℝ) :
    let j : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    ψ ∈ modulatedFrequencyBand m χ α β ↔ ∃ t ∈ Icc α β,
      j.comp ψ = quasiCharacterNormTwist m.toMonoidHom m.continuous (j.comp χ) ((t : ℂ) * Complex.I) :=
  by
  intro j
  have key : ∀ (g : G) (t : ℝ), ((((m g).val : ℝ≥0) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) =
      ((Circle.exp (t * Real.log ((m g).val : ℝ)) : Circle) : ℂ) := by
    intro g t
    have hpos : (0 : ℝ) < (((m g).val : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hv : ∀ (c : QuasiCharacter G) (z : ℂ) (g : G),
      (quasiCharacterNormTwist m.toMonoidHom m.continuous c z) g =
        c g * ((((m g).val : ℝ≥0) : ℝ) : ℂ) ^ z := fun _ _ _ => rfl
  have hg : ∀ (t : ℝ), j.comp ψ = quasiCharacterNormTwist m.toMonoidHom m.continuous (j.comp χ)
      ((t : ℂ) * Complex.I) ↔ ∀ g, ψ g = χ g * Circle.exp (t * Real.log ((m g).val : ℝ)) := by
    intro t
    constructor
    · intro h g
      have := DFunLike.congr_fun h g
      rw [hv, key] at this
      apply Subtype.ext
      rw [Circle.coe_mul]
      exact this
    · intro h
      ext g
      rw [hv, key]
      have := congrArg (fun z : Circle => (z : ℂ)) (h g)
      rw [Circle.coe_mul] at this
      exact this
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (hg t).2 h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (hg t).1 h⟩

/-- Compact Fourier support is dense in the Schwartz topology on the positive
real group. In logarithmic frequency coordinates this is the usual density
of compactly supported Schwartz functions on the real line. -/
private theorem dense_bandlimited_profiles (η : Measure ℝ≥0ˣ) [η.IsHaarMeasure] :
    Dense {f : SchwartzBruhat ℝ≥0ˣ | HasCompactSupport (lcaFourier η f)} := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : LocallyCompactSpace ℝ≥0ˣ := positiveRealLogEquiv.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let R := exists_realPontryaginDualEquiv.choose
  let d : PontryaginDual ℝ≥0ˣ ≃ₜ* PontryaginDual (Multiplicative ℝ) :=
    { toFun := PontryaginDual.map (positiveRealLogEquiv.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
      invFun := PontryaginDual.map (positiveRealLogEquiv : ℝ≥0ˣ →ₜ* Multiplicative ℝ)
      map_mul' := (PontryaginDual.map _).map_mul
      left_inv := fun χ ↦ PontryaginDual.ext fun x ↦ congrArg χ (positiveRealLogEquiv.symm_apply_apply x)
      right_inv := fun χ ↦ PontryaginDual.ext fun x ↦ congrArg χ (positiveRealLogEquiv.apply_symm_apply x)
      continuous_toFun := (PontryaginDual.map _).continuous
      continuous_invFun := (PontryaginDual.map _).continuous }
  let c := d.trans R.symm
  let U := (schwartzBruhat_realCoordinate_equiv c).choose
  have hU := (schwartzBruhat_realCoordinate_equiv c).choose_spec
  let F := (schwartzBruhat_fourier_equiv η).choose
  have hF := (schwartzBruhat_fourier_equiv η).choose_spec
  let L := U.trans F.symm
  have hd := L.surjective.denseRange.dense_image L.continuous
    (SchwartzMap.dense_hasCompactSupport (E := ℝ) (F := ℂ))
  apply hd.mono
  rintro _ ⟨f, hf, rfl⟩
  have he (χ) : lcaFourier η (L f) χ = f (c χ).toAdd :=
    ((hF (L f)).2 χ).symm.trans ((congrArg (fun v : SchwartzBruhat (PontryaginDual ℝ≥0ˣ) ↦ v χ)
      (F.apply_symm_apply (U f))).trans (hU f χ))
  change HasCompactSupport _
  rw [funext he]
  exact hf.comp_homeomorph (c.toHomeomorph.trans (Homeomorph.refl ℝ))

/-- A character times a pulled-back profile has Fourier support on the
corresponding translated line. On that line its transform is the transform
of the profile for the pushforward Haar measure. -/
private theorem support_fourier_character_profile (j : ℝ≥0ˣ →ₜ* G) (hj : RightInverse j m)
    (χ : PontryaginDual G) (f : ℝ≥0ˣ → ℂ) (hf : Continuous f) :
    support (lcaFourier μ (fun g ↦ (χ g : ℂ) * f (m g))) ⊆
      (fun ξ : PontryaginDual ℝ≥0ˣ ↦ χ * PontryaginDual.map m ξ) ''
        support (lcaFourier (μ.map m) f) := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  intro γ hγ
  let δ := χ⁻¹ * γ
  let v (x : G) := f (m x) * star (δ x : ℂ)
  have hv (x) : (χ x : ℂ) * f (m x) * star (γ x : ℂ) = v x := by
    change _ = f (m x) * star (((χ x)⁻¹ * γ x : Circle) : ℂ)
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, ← Complex.star_def, star_mul, star_star]
    ring
  have hz : (∫ x, v x ∂μ) ≠ 0 := by
    change (∫ x, (χ x : ℂ) * f (m x) * star (γ x : ℂ) ∂μ) ≠ 0 at hγ
    simpa only [hv] using hγ
  have hk (k : m.toMonoidHom.ker) : δ (k : G) = 1 := by
    have heq (x) : v ((k : G) * x) = v x * star (δ (k : G) : ℂ) := by
      simp [v, map_mul, show m k = 1 from k.property, Circle.coe_mul, mul_comm, mul_left_comm]
    have hi := integral_mul_left_eq_self v (k : G) (μ := μ)
    simp_rw [heq, integral_mul_const] at hi
    have h1 := mul_left_cancel₀ hz (hi.trans (mul_one _).symm)
    exact Circle.coe_eq_one.mp (by simpa only [star_star, star_one] using congrArg star h1)
  let ξ := PontryaginDual.map j δ
  have hj' (x) : δ x = ξ (m x) := by
    have h : x / j (m x) ∈ m.toMonoidHom.ker := by change m (x / j (m x)) = 1; rw [map_div, hj, div_self']
    exact div_eq_one.mp ((map_div δ ..).symm.trans (hk ⟨_, h⟩))
  refine ⟨ξ, ?_, ?_⟩
  · change (∫ t, f t * star (ξ t : ℂ) ∂(μ.map m)) ≠ 0
    have hct : Continuous (fun t ↦ f t * star (ξ t : ℂ)) :=
      hf.mul (continuous_subtype_val.comp ξ.continuous).star
    rw [integral_map (φ := (m : G → ℝ≥0ˣ)) m.continuous.measurable.aemeasurable hct.aestronglyMeasurable]
    simpa only [v, hj'] using hz
  · exact PontryaginDual.ext fun x ↦ by
      change χ x * ξ (m x) = γ x
      rw [← hj']; exact mul_inv_cancel_left _ _

/-- Character multiplication of a profile on the modulus is a continuous
linear map on Schwartz–Bruhat spaces. -/
private theorem exists_character_profile_lift (hm : IsModulation m)
    (j : ℝ≥0ˣ →ₜ* G) (hj : RightInverse j m) (χ : PontryaginDual G) :
    ∃ L : SchwartzBruhat ℝ≥0ˣ →L[ℂ] SchwartzBruhat G,
      ∀ f x, L f x = (χ x : ℂ) * f (m x) := by
  let K := m.toMonoidHom.ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let κ : Measure K := Measure.haar
  have h := schwartzBruhat_positiveReal_isotype_equiv m hm κ j hj (1 : PontryaginDual K)
  let L := h.choose
  have hval := h.choose_spec.choose_spec.1
  let M := (exists_schwartzBruhat_characterEquiv χ).choose
  have hM := (exists_schwartzBruhat_characterEquiv χ).choose_spec
  have hval' (f : SchwartzBruhat ℝ≥0ˣ) (k : K) (t : ℝ≥0ˣ) :
      L f ((k : G) * j t) = f t := (hval f k t).trans (by change star (1 : ℂ) * f t = f t; rw [star_one, one_mul])
  refine ⟨M.toContinuousLinearMap.comp L, fun f x ↦ (hM (L f) x).trans (congrArg ((χ x : ℂ) * ·) ?_)⟩
  let k : K := ⟨x / j (m x), by change m (x / j (m x)) = 1; rw [map_div, hj, div_self']⟩
  exact (congrArg (fun z : G ↦ L f z) (div_mul_cancel x (j (m x)))).symm.trans (hval' f k (m x))

open scoped Pointwise in
/-- The restrictions of group characters span a dense subspace of the
continuous functions on any compact subset. -/
private theorem dense_characters_on_compact (K : Set G) [CompactSpace K]
    (r : PontryaginDual G →* C(K, ℂ)) (hr : ∀ χ x, r χ x = (χ x.val : ℂ)) :
    (Submodule.span ℂ (range r)).topologicalClosure = ⊤ := by
  let S := MonoidHom.mrange r
  let A := StarAlgebra.adjoin ℂ (S : Set C(K, ℂ))
  have hstar : star (S : Set C(K, ℂ)) ⊆ S := by
    rw [Set.star_subset]
    rintro _ ⟨ψ, rfl⟩
    exact ⟨ψ⁻¹, ContinuousMap.ext fun x ↦ (hr _ x).trans
      ((Circle.coe_inv_eq_conj (ψ x.val)).trans (congrArg star (hr ψ x).symm))⟩
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨ψ, hψ⟩ := exists_pontryaginDual_apply_ne_one (div_ne_one.mpr (Subtype.val_injective.ne hxy))
    refine ⟨_, ⟨r ψ, StarAlgebra.subset_adjoin ℂ (S : Set C(K, ℂ)) ⟨ψ, rfl⟩, rfl⟩, ?_⟩
    change r ψ x ≠ r ψ y
    rw [hr, hr, Ne, Circle.coe_inj]
    exact fun h ↦ hψ ((map_div ψ _ _).trans (div_eq_one.mpr h))
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range r) := by
    rw [StarAlgebra.adjoin_eq_span, Set.union_eq_left.mpr hstar, S.closure_eq]
    rfl
  rw [← hspan]
  exact congrArg (fun A : StarSubalgebra ℂ C(K, ℂ) ↦ A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep)

/-- Finite character polynomials lift log profiles continuously to the group
and preserve compact Fourier support. -/
private theorem polynomial_profile_lift (hm : IsModulation m)
    (j : ℝ≥0ˣ →ₜ* G) (hj : RightInverse j m) (K : Set G) [CompactSpace K]
    (r : PontryaginDual G →* C(K, ℂ)) (hr : ∀ χ x, r χ x = (χ x.val : ℂ))
    (p : C(K, ℂ)) (hp : p ∈ Submodule.span ℂ (range r)) :
    ∃ L : SchwartzBruhat ℝ≥0ˣ →L[ℂ] SchwartzBruhat G,
      (∀ f (x : K), L f x.val = p x * f (m x.val)) ∧
      (∀ (f : SchwartzBruhat ℝ≥0ˣ) x, f (m x) = 0 → L f x = 0) ∧
      ∀ (f : SchwartzBruhat ℝ≥0ˣ), HasCompactSupport (lcaFourier (μ.map m) f) → HasCompactSupport (lcaFourier μ (L f)) := by
  classical
  let : ContinuousSMul ℂ (SchwartzBruhat G) := (withGeneratingSeminorms_spec _ _).continuousSMul
  let A (χ : PontryaginDual G) := (exists_character_profile_lift m hm j hj χ).choose
  have hA (χ : PontryaginDual G) (f : SchwartzBruhat ℝ≥0ˣ) (x : G) :
      A χ f x = (χ x : ℂ) * f (m x) := (exists_character_profile_lift m hm j hj χ).choose_spec f x
  let c := (Finsupp.mem_span_range_iff_exists_finsupp.mp hp).choose
  have hcp : (∑ χ ∈ c.support, c χ • r χ) = p :=
    (Finsupp.mem_span_range_iff_exists_finsupp.mp hp).choose_spec
  let L := ∑ χ ∈ c.support, c χ • A χ
  let ev (x : G) : SchwartzBruhat G →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (schwartzBruhatSubmodule G).subtype
  let eval (f : SchwartzBruhat ℝ≥0ˣ) : (SchwartzBruhat ℝ≥0ˣ →L[ℂ] SchwartzBruhat G) →ₗ[ℂ] SchwartzBruhat G :=
    { toFun := fun B ↦ B f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsum (f : SchwartzBruhat ℝ≥0ˣ) (x : G) :
      L f x = (∑ χ ∈ c.support, c χ * (χ x : ℂ)) * f (m x) := by
    let π := (ev x).comp (eval f)
    have hterm (χ) : π (c χ • A χ) = (c χ * (χ x : ℂ)) * f (m x) :=
      (congrArg (c χ * ·) (hA χ f x)).trans (mul_assoc (c χ) (χ x : ℂ) (f (m x))).symm
    exact (map_sum π (fun χ ↦ c χ • A χ) c.support).trans ((Finset.sum_congr rfl
      (fun χ _ ↦ hterm χ)).trans (Finset.sum_mul c.support (fun χ ↦ c χ * (χ x : ℂ)) (f (m x))).symm)
  refine ⟨L, fun f x ↦ (hsum f x.val).trans ?_, fun f x hx ↦ (hsum f x).trans (by rw [hx, mul_zero]), ?_⟩
  · have hcx := congrArg (fun g : C(K, ℂ) ↦ g x) hcp
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, hr, smul_eq_mul] at hcx
    exact congrArg (· * f (m x.val)) hcx
  · intro f hf
    let F := (schwartzBruhat_fourier_equiv μ).choose
    have hF (u : SchwartzBruhat G) : (F u : PontryaginDual G → ℂ) = lcaFourier μ u :=
      funext ((schwartzBruhat_fourier_equiv μ).choose_spec u).2
    have hb (χ : PontryaginDual G) : HasCompactSupport (lcaFourier μ (A χ f)) := by
      apply HasCompactSupport.of_support_subset_isCompact (hf.image
        (f := fun ξ ↦ χ * PontryaginDual.map m ξ) (continuous_const.mul (PontryaginDual.map m).continuous))
      have hpt := funext (hA χ f)
      rw [hpt]
      exact (support_fourier_character_profile μ m j hj χ _ (continuous_schwartzBruhat f)).trans
        (image_mono (subset_tsupport _))
    let V := ((schwartzBruhatSubmodule (PontryaginDual G)).subtype.comp F.toLinearMap)
    have hV (u : SchwartzBruhat G) : V u = lcaFourier μ u := hF u
    let π := V.comp (eval f)
    have hsum : lcaFourier μ (L f) = ∑ χ ∈ c.support, π (c χ • A χ) :=
      (hV (L f)).symm.trans (map_sum π _ _)
    rw [hsum]
    have hterm (χ) : HasCompactSupport (π (c χ • A χ)) := by
      have hχ : π (c χ • A χ) = c χ • lcaFourier μ (A χ f) :=
        (map_smul π _ _).trans (congrArg (c χ • ·) (hV (A χ f)))
      rw [hχ]
      exact (hb χ).comp_left (show (c χ • (0 : ℂ)) = 0 from smul_zero _)
    have hs (s : Finset (PontryaginDual G)) : HasCompactSupport (∑ χ ∈ s, π (c χ • A χ)) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (show HasCompactSupport (0 : PontryaginDual G → ℂ) by simp [HasCompactSupport])
      | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hterm i).add ih
    exact hs _

/-- Uniformly approximating two kernels on a common compact support
controls the difference of their integrated operators. -/
private theorem compact_kernel_integral_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : G → E →L[ℂ] E) (hT : ∀ u, Continuous (fun g ↦ T g u))
    {K : Set G} (hK : IsCompact K) {c ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ x ∈ K, ‖T x‖ ≤ c)
    {v k : G → ℂ} (hv : Continuous v) (hk : Continuous k)
    (hvo : ∀ x ∉ K, v x = 0) (hko : ∀ x ∉ K, k x = 0) (hd : ∀ x ∈ K, ‖v x - k x‖ ≤ ε) (u : E) :
    ‖(∫ x, v x • T x u ∂μ) - ∫ x, k x • T x u ∂μ‖ ≤ (ε * (c * μ.real K)) * ‖u‖ := by
  let D (x : G) := (v x - k x) • T x u
  have hs (f : G → ℂ) (hf : Continuous f) (ho : ∀ x ∉ K, f x = 0) :
      Integrable (fun x ↦ f x • T x u) μ :=
    let hc := HasCompactSupport.intro hK ho
    integrable_smul_orbit μ (hf.integrable_of_hasCompactSupport hc) hc (hT u)
  have he : (∫ x, v x • T x u ∂μ) - (∫ x, k x • T x u ∂μ) = ∫ x in K, D x ∂μ := by
    refine (integral_sub (hs v hv hvo) (hs k hk hko)).symm.trans ?_
    simp only [D, sub_smul]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hvo x hx, hko x hx]
  rw [he]
  have hb {x} (hx : x ∈ K) : ‖D x‖ ≤ ε * (c * ‖u‖) := by
    change ‖(v x - k x) • T x u‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hd x hx) (((T x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))) (norm_nonneg _) hε
  exact (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (fun x hx ↦ hb hx)).trans_eq (by ring)

/-- A smooth log profile equal to one on a given compact set vanishes outside
a larger compact set by properness of the modulation. -/
private theorem exists_profile_plateau (hm : IsModulation m) {S : Set G} (hS : IsCompact S) :
    ∃ (f : SchwartzBruhat ℝ≥0ˣ) (K : Set G), IsCompact K ∧ S ⊆ K ∧
      (∀ x ∈ S, f (m x) = 1) ∧ (∀ x ∉ K, f (m x) = 0) ∧ ∀ x, ‖f (m x)‖ ≤ 1 := by
  let e : ℝ≥0ˣ ≃ₜ ℝ := positiveRealLogEquiv.toHomeomorph
  let t (x : G) := e (m x)
  have ht : Continuous t := e.continuous.comp m.continuous
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn ht.continuousOn
  let r := max M 0 + 1
  let B : ContDiffBump (0 : ℝ) := ⟨r, r + 1, by dsimp [r]; positivity, by linarith⟩
  let b : 𝓢(ℝ, ℂ) := (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp B.contDiff)
  let U := (schwartzBruhat_realCoordinate_equiv positiveRealLogEquiv).choose
  have hU := (schwartzBruhat_realCoordinate_equiv positiveRealLogEquiv).choose_spec
  let K := m ⁻¹' (e ⁻¹' Metric.closedBall 0 (r + 1))
  have hK : IsCompact K := hm.1.isCompact_preimage
    (e.isCompact_preimage.mpr (isCompact_closedBall _ _))
  have hin {x} (hx : x ∈ S) : dist (t x) 0 ≤ r :=
    ((dist_zero_right (t x)).trans_le (hM x hx)).trans (by dsimp [r]; linarith [le_max_left M 0])
  have hval (x) : U b (m x) = (B (t x) : ℂ) := hU b (m x)
  refine ⟨U b, K, hK, fun x hx ↦ (hin hx).trans (by linarith : r ≤ r + 1), fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [hval, B.one_of_mem_closedBall (hin hx), Complex.ofReal_one]
  · rw [hval, B.zero_of_le_dist (le_of_not_ge hx), Complex.ofReal_zero]
  · rw [hval, Complex.norm_real, Real.norm_of_nonneg B.nonneg]
    exact B.le_one

/-- Approximate a compact kernel first by a character polynomial times a
smooth log cutoff, then approximate the cutoff by band-limited log profiles
in the Schwartz topology. -/
private theorem approximate_compact_kernel_by_profiles {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (hm : IsModulation m) (j : ℝ≥0ˣ →ₜ* G) (hj : RightInverse j m)
    (T : G → E →L[ℂ] E) (hT : ∀ u, Continuous (fun g ↦ T g u)) (w : G → ℝ)
    (hw : Continuous w) (hB : ∀ g, ‖T g‖ ≤ w g)
    (A : SchwartzBruhat G →L[ℂ] (E →L[ℂ] E))
    (hA : ∀ (f : SchwartzBruhat G), HasCompactSupport (f : G → ℂ) →
      ∀ u, A f u = ∫ g, f g • T g u ∂μ)
    {k : G → ℂ} (hc : Continuous k) (hkc : HasCompactSupport k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : SchwartzBruhat G, HasCompactSupport (lcaFourier μ f) ∧
      ∀ u, ‖A f u - ∫ g, k g • T g u ∂μ‖ ≤ δ * ‖u‖ := by
  classical
  let H := exists_profile_plateau m hm hkc
  let b := H.choose
  let K := H.choose_spec.choose
  have hK : IsCompact K := H.choose_spec.choose_spec.1
  have hsub : tsupport k ⊆ K := H.choose_spec.choose_spec.2.1
  have hone : ∀ x ∈ tsupport k, b (m x) = 1 := H.choose_spec.choose_spec.2.2.1
  have hout : ∀ x ∉ K, b (m x) = 0 := H.choose_spec.choose_spec.2.2.2.1
  have hle : ∀ x, ‖b (m x)‖ ≤ 1 := H.choose_spec.choose_spec.2.2.2.2
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let r : PontryaginDual G →* C(K, ℂ) :=
    { toFun := fun χ ↦ ⟨fun x ↦ (χ x.val : ℂ), continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let cb := hK.exists_bound_of_continuousOn hw.continuousOn
  let C := cb.choose
  have hC := cb.choose_spec
  let c := max C 0
  have hBound {x} (hx : x ∈ K) : ‖T x‖ ≤ c :=
    (hB x).trans ((le_abs_self _).trans ((hC x hx).trans (le_max_left _ _)))
  let ε := δ / (2 * (1 + c * μ.real K))
  have hc0 : 0 ≤ c := le_max_right _ _
  have hm0 : 0 ≤ μ.real K := measureReal_nonneg
  have hden : 0 < 1 + c * μ.real K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc0 hm0)
  have hε : 0 < ε := div_pos hδ (mul_pos (by norm_num) hden)
  let g : C(K, ℂ) := ⟨fun x ↦ k x.val, hc.comp continuous_subtype_val⟩
  have hd : Dense ((Submodule.span ℂ (range r) : Submodule ℂ C(K, ℂ)) : Set C(K, ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, dense_characters_on_compact K r (fun _ _ ↦ rfl)]
    rfl
  let pp := hd.exists_mem_open (Metric.isOpen_ball (x := g) (ε := ε))
    ⟨g, Metric.mem_ball_self hε⟩
  let p := pp.choose
  have hp := pp.choose_spec.1
  have hdist := pp.choose_spec.2
  let hl := polynomial_profile_lift μ m hm j hj K r (fun _ _ ↦ rfl) p hp
  let L := hl.choose
  have hL := hl.choose_spec
  let η := μ.map m
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : η.IsHaarMeasure := Measure.isHaarMeasure_map μ m.toMonoidHom m.continuous hj.surjective
    (isProperMap_iff_tendsto_cocompact.mp hm.1).2
  let F := A.comp L
  have hBall : IsOpen {z | ‖F z - F b‖ < δ / 2} :=
    isOpen_lt ((F.continuous.sub continuous_const).norm) continuous_const
  let vv := (dense_bandlimited_profiles η).exists_mem_open hBall
    ⟨b, by change ‖F b - F b‖ < δ / 2; rw [sub_self, norm_zero]; exact half_pos hδ⟩
  let v := vv.choose
  have hv := vv.choose_spec.1
  have hclose := vv.choose_spec.2
  refine ⟨L v, hL.2.2 v hv, fun u ↦ ?_⟩
  have ho {x} (hx : x ∉ K) : L b x = 0 := hL.2.1 b x (hout x hx)
  have hkout {x} (hx : x ∉ K) : k x = 0 := image_eq_zero_of_notMem_tsupport (fun hy ↦ hx (hsub hy))
  have hpb : HasCompactSupport (L b : G → ℂ) := HasCompactSupport.intro hK fun _ ↦ ho
  have hdiff {x} (hx : x ∈ K) : ‖L b x - k x‖ ≤ ε := by
    have hpg : ‖p ⟨x, hx⟩ - k x‖ ≤ ε := (ContinuousMap.norm_coe_le_norm (p - g) ⟨x, hx⟩).trans
      (le_of_lt (show ‖p - g‖ < ε from (dist_eq_norm p g) ▸ (Metric.mem_ball.mp hdist)))
    have hk (x) : k x * b (m x) = k x := by
      by_cases hx : x ∈ tsupport k
      · rw [hone x hx, mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    apply le_of_eq_of_le (congrArg norm (congrArg₂ (· - ·) (hL.1 b ⟨x, hx⟩) (hk x).symm))
    change ‖p ⟨x, hx⟩ * b (m x) - k x * b (m x)‖ ≤ _
    rw [← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hle x) (norm_nonneg _)).trans ((mul_one _).le.trans hpg)
  have hUb := hA (L b) hpb u
  have hΔ : ‖A (L b) u - ∫ g, k g • T g u ∂μ‖ ≤ δ / 2 * ‖u‖ := by
    rw [hUb]
    apply (compact_kernel_integral_sub_le μ T hT hK hε.le (fun _ hx ↦ hBound hx)
      (continuous_schwartzBruhat _) hc (fun _ hx ↦ ho hx) (fun _ hx ↦ hkout hx)
      (fun _ hx ↦ hdiff hx) u).trans
    have hcoeff : ε * (c * μ.real K) ≤ δ / 2 := by
      calc
        _ ≤ ε * (1 + c * μ.real K) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε.le
        _ = _ := by
          change δ / (2 * (1 + c * μ.real K)) * (1 + c * μ.real K) = δ / 2
          rw [← div_div, div_mul_cancel₀ _ hden.ne']
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg u)
  have he := (F v - F b).le_opNorm u
  change ‖A (L v) u - A (L b) u‖ ≤ ‖F v - F b‖ * ‖u‖ at he
  have hb := he.trans (mul_le_mul_of_nonneg_right (le_of_lt hclose) (norm_nonneg u))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A (L b) u) _).trans
    ((add_le_add hb hΔ).trans_eq (by rw [← add_mul, add_halves]))

/-- Nonnegative continuous unit-mass kernels can be supported in an arbitrary
shrinking identity neighborhood basis on which a continuous weight is small. -/
private theorem exists_shrinking_mass_one (w : G → ℝ) (hw : Continuous w) (hw₁ : w 1 = 1) :
    ∃ k : ℕ → G → ℝ, (∀ n, Continuous (k n) ∧ HasCompactSupport (k n) ∧
      (∀ x, 0 ≤ k n x) ∧ (∫ x, k n x ∂μ) = 1 ∧
      ∀ x ∈ tsupport (k n), w x < 3 / 2) ∧
      ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, tsupport (k n) ⊆ U := by
  obtain ⟨B, hB⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hV : {x | w x < 3 / 2} ∈ 𝓝 (1 : G) :=
    (isOpen_lt hw continuous_const).mem_nhds (by simp [hw₁]; norm_num)
  have h (n : ℕ) : ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧ (∫ x, f x ∂μ) = 1 ∧ tsupport f ⊆ B n ∩ {x | w x < 3 / 2} := by
    obtain ⟨U, hU, ho, h₁⟩ := mem_nhds_iff.mp (inter_mem (hB.mem n) hV)
    obtain ⟨f, he, hK, hsub, hval⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := (1 : G))) ho (singleton_subset_iff.mpr h₁)
    let c := ∫ x, f x ∂μ
    have hc : 0 < c := f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hK
      (fun x ↦ (hval x).1) ((he (mem_singleton _)).trans_ne one_ne_zero)
    let k := fun x ↦ c⁻¹ * f x
    have hk : tsupport k ⊆ tsupport (f : G → ℝ) := tsupport_mul_subset_right
    refine ⟨k, continuous_const.mul f.continuous, hK.of_isClosed_subset (isClosed_tsupport _) hk,
      fun x ↦ mul_nonneg (inv_nonneg.mpr hc.le) (hval x).1, ?_, hk.trans (hsub.trans hU)⟩
    rw [show (∫ x, k x ∂μ) = c⁻¹ * c from integral_const_mul .., inv_mul_cancel₀ hc.ne']
  choose k hc hs hpos hi hk using h
  exact ⟨k, fun n ↦ ⟨hc n, hs n, hpos n, hi n, fun x hx ↦ ((hk n hx).2)⟩,
    fun U hU ↦ (hB.eventually_subset hU).mono fun n hn ↦ (hk n).trans (inter_subset_left.trans hn)⟩

/-- Operator-norm approximation of compact kernels transfers a shrinking
unit-mass family to a uniformly bounded strong approximate identity. -/
private theorem approximate_identity_of_kernel_approx {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : V → E →L[ℂ] E) (P : V → Prop)
    (T : G → E →L[ℂ] E) (hT : ∀ u, Continuous (fun g ↦ T g u)) (h₁ : ∀ u, T 1 u = u)
    (w : G → ℝ) (hw : Continuous w) (hw₁ : w 1 = 1) (hB : ∀ g, ‖T g‖ ≤ w g)
    (happrox : ∀ (k : G → ℂ), Continuous k → HasCompactSupport k → ∀ δ : ℝ, 0 < δ →
      ∃ v, P v ∧ ∀ u, ‖A v u - ∫ g, k g • T g u ∂μ‖ ≤ δ * ‖u‖) :
    ∃ v : ℕ → V, (∀ n, ‖A (v n)‖ ≤ 2 ∧ P (v n)) ∧
      ∀ u, Tendsto (fun n ↦ A (v n) u) atTop (𝓝 u) := by
  obtain ⟨k, hk, hshrink⟩ := exists_shrinking_mass_one μ w hw hw₁
  let δ (n : ℕ) := ((n : ℝ) + 3)⁻¹
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  have hδ' (n) : δ n ≤ 1 / 2 := by
    dsimp [δ]; rw [← one_div]; apply one_div_le_one_div_of_le (by norm_num); linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  let I (n : ℕ) (u : E) := ∫ g, (k n g : ℂ) • T g u ∂μ
  have hi (n : ℕ) (u : E) : Integrable (fun g ↦ (k n g : ℂ) • T g u) μ :=
    integrable_smul_orbit μ ((Complex.continuous_ofReal.comp (hk n).1).integrable_of_hasCompactSupport
      ((hk n).2.1.comp_left Complex.ofReal_zero)) ((hk n).2.1.comp_left Complex.ofReal_zero) (hT u)
  choose v hv he using fun n ↦ happrox (fun g ↦ (k n g : ℂ))
    (Complex.continuous_ofReal.comp (hk n).1) ((hk n).2.1.comp_left Complex.ofReal_zero) (δ n) (hδ n)
  have hiBound (n : ℕ) (u : E) : ‖I n u‖ ≤ 3 / 2 * ‖u‖ := by
    calc
      _ ≤ ∫ g, k n g * (3 / 2 * ‖u‖) ∂μ := by
        apply (norm_integral_le_integral_norm _).trans
        apply integral_mono (hi n u).norm (((hk n).1.integrable_of_hasCompactSupport (hk n).2.1).mul_const _)
        intro g
        change ‖(k n g : ℂ) • T g u‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ((hk n).2.2.1 g)]
        by_cases hg : k n g = 0
        · simp [hg]
        · exact mul_le_mul_of_nonneg_left (((T g).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right ((hB g).trans ((hk n).2.2.2.2 g (subset_tsupport _ hg)).le)
              (norm_nonneg _))) ((hk n).2.2.1 _)
      _ = _ := by rw [integral_mul_const, (hk n).2.2.2.1, one_mul]
  refine ⟨v, fun n ↦ ⟨(A (v n)).opNorm_le_bound (by norm_num) (fun u ↦ ?_), hv n⟩, fun u ↦ ?_⟩
  · have hh := norm_le_norm_sub_add (A (v n) u) (I n u)
    have := he n u; change ‖A (v n) u - I n u‖ ≤ _ at this
    nlinarith [hiBound n u, mul_le_mul_of_nonneg_right (hδ' n) (norm_nonneg u)]
  · have ht : Tendsto (fun n ↦ I n u) atTop (𝓝 u) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hne : {g | ‖T g u - u‖ < ε / 2} ∈ 𝓝 (1 : G) :=
        (isOpen_lt (((hT u).sub continuous_const).norm) continuous_const).mem_nhds
          (by change ‖T 1 u - u‖ < ε / 2; rw [h₁, sub_self, norm_zero]; exact half_pos hε)
      filter_upwards [hshrink _ hne] with n hn
      have hki := (hk n).1.integrable_of_hasCompactSupport (μ := μ) (hk n).2.1
      have hconst : (∫ g, (k n g : ℂ) • u ∂μ) = u := by
        rw [integral_smul_const, integral_complex_ofReal, (hk n).2.2.2.1, Complex.ofReal_one, one_smul]
      rw [dist_eq_norm, show I n u - u = ∫ g, (k n g : ℂ) • (T g u - u) ∂μ from by
        conv_lhs => rhs; rw [← hconst]
        change (∫ g, _ ∂μ) - (∫ g, _ ∂μ) = _
        refine (integral_sub (hi n u) (hki.ofReal.smul_const u)).symm.trans ?_
        exact integral_congr_ae (.of_forall fun g ↦ (smul_sub (k n g : ℂ) (T g u) u).symm)]
      apply lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) (half_lt_self hε)
      calc
        _ ≤ ∫ g, k n g * (ε / 2) ∂μ := by
          apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hki.mul_const _)
          refine .of_forall fun g ↦ ?_
          change ‖(k n g : ℂ) • (T g u - u)‖ ≤ _
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ((hk n).2.2.1 g)]
          by_cases hg : k n g = 0
          · simp [hg]
          · exact mul_le_mul_of_nonneg_left (le_of_lt (hn (subset_tsupport _ hg))) ((hk n).2.2.1 _)
        _ = _ := by rw [integral_mul_const, (hk n).2.2.2.1, one_mul]
    apply ht.congr_dist
    have hd (n : ℕ) : dist (I n u) (A (v n) u) ≤ δ n * ‖u‖ := by
      simpa only [dist_comm (I n u), dist_eq_norm] using he n u
    apply squeeze_zero (fun _ ↦ dist_nonneg) hd
    simpa using hδlim.mul_const ‖u‖

/-- Evaluation of the inverse singleton twist divides by the endpoint character. -/
private theorem inverse_singleton_twist_value (b : ℝ)
    (e : ModulatedExponentialDecay m {b} ≃L[ℂ] SchwartzBruhat G)
    (he : ∀ v, (e v : G → ℂ) = modulationWeight m b v.val)
    (f : SchwartzBruhat G) (g : G) :
    f g * (Real.exp (b * Real.log ((m g).val : ℝ)) : ℂ)⁻¹ = (e.symm f).val g := by
  let d := Real.exp (b * Real.log ((m g).val : ℝ))
  have hval := (congrArg (fun z : SchwartzBruhat G ↦ z g) (e.apply_symm_apply f)).symm.trans (congrFun (he (e.symm f)) g)
  change f g = ((((m g).val : ℝ) ^ b : ℝ) : ℂ) * (e.symm f).val g at hval
  have hpow : (((m g).val : ℝ) ^ b) = Real.exp (b * Real.log ((m g).val : ℝ)) :=
    (Real.rpow_def_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)) b).trans
      (congrArg Real.exp (mul_comm _ _))
  have hval' : f g = (d : ℂ) * (e.symm f).val g := hval.trans
    (congrArg (fun r : ℝ ↦ (r : ℂ) * (e.symm f).val g) hpow)
  have hne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let y := (e.symm f).val g
  have cancel (a z : ℂ) (ha : a ≠ 0) : (a * z) * a⁻¹ = z :=
    (mul_right_comm a z a⁻¹).trans ((congrArg (· * z) (mul_inv_cancel₀ ha)).trans (one_mul z))
  exact (congrArg (· * (d : ℂ)⁻¹) hval').trans (cancel _ y hne)

/-- After the singleton twist the translation bound has polynomial growth
in the log coordinate. On kernel translates the normalizing factor cancels. -/
private theorem normalized_line_kernel_model (hm : IsModulation m) (hms : Surjective m)
    (b s : ℝ) (hs : 0 ≤ s) :
    let W := CompactIntervalSobolev μ (fun g ↦ Real.log ((m g).val : ℝ)) b b s
    let τ := hardySobolevTranslation μ m b b s le_rfl hs
    let A := (existsUnique_singletonDecay_lineAction μ m hm hms b s hs).exists.choose
    ∃ (e : ModulatedExponentialDecay m {b} ≃L[ℂ] SchwartzBruhat G) (T : G → W →L[ℂ] W)
      (w : G → ℝ), (∀ v, (e v : G → ℂ) = modulationWeight m b v.val) ∧
      (∀ u, Continuous (fun g ↦ T g u)) ∧ (∀ u, T 1 u = u) ∧ Continuous w ∧ w 1 = 1 ∧
      (∀ g, ‖T g‖ ≤ w g) ∧ (∀ k : m.toMonoidHom.ker, ‖τ k.val‖ ≤ 1) ∧
      (∀ (k : m.toMonoidHom.ker) g u, T (k.val * g) u = T g (τ k.val u)) ∧
      ∀ (f : SchwartzBruhat G) u, A (e.symm f) u = ∫ g, f g • T g u ∂μ := by
  intro W τ A
  let d (g : G) := Real.exp (b * Real.log ((m g).val : ℝ))
  let t (g : G) := Real.log ((m g).val : ℝ)
  let w (g : G) := (1 + |t g|) ^ (s / 2)
  let T (g : G) : W →L[ℂ] W := (d g : ℂ)⁻¹ • τ g
  let e := (modulatedExponentialDecay_singleton_schwartz m hm hms b).choose
  have he := (modulatedExponentialDecay_singleton_schwartz m hm hms b).choose_spec
  have htc : Continuous t := continuous_logModule' m
  have hw : Continuous w := (continuous_const.add htc.abs).rpow_const
    fun x ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + |t x|))
  have hw₁ : w 1 = 1 := by simp [w, t]
  have hd : Continuous (fun g ↦ (d g : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul htc))).inv₀
      fun g ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hT (u : W) : Continuous (fun g ↦ T g u) := hd.smul
    ((exists_hardySobolevTranslation μ m b b s le_rfl hs).choose_spec.2.comp (Continuous.prodMk_left u))
  have hB (g) : ‖T g‖ ≤ w g := by
    have h0 := norm_hardySobolevTranslation_le μ m b b s le_rfl hs g
    rw [max_self] at h0
    change ‖(d g : ℂ)⁻¹ • τ g‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm (w g)] using h0)
  refine ⟨e, T, w, he, hT, fun u ↦ ?_, hw, hw₁, hB, fun k ↦ ?_, fun k g u ↦ ?_, fun f u ↦ ?_⟩
  · change ((d 1 : ℂ)⁻¹) • (τ 1 u) = u
    have h : d 1 = 1 := by simp [d]
    rw [h, Complex.ofReal_one, inv_one, one_smul, map_one τ]; rfl
  · have hk : m k.val = 1 := k.property
    have h := norm_hardySobolevTranslation_le μ m b b s le_rfl hs k.val
    simpa only [hk, Units.val_one, NNReal.coe_one, Real.log_one, mul_zero, Real.exp_zero, max_self, abs_zero, add_zero, Real.one_rpow, mul_one] using h
  · have hk : m k.val = 1 := k.property
    change ((d (k.val * g) : ℂ)⁻¹) • (τ (k.val * g) u) = (d g : ℂ)⁻¹ • τ g (τ k.val u)
    have hkd : d (k.val * g) = d g := by simp [d, hk]
    rw [hkd, mul_comm, map_mul, mul_apply_eq_comp]
  · have hP := (existsUnique_singletonDecay_lineAction μ m hm hms b s hs).exists.choose_spec.1 (e.symm f) u
    have hpt (g) : (f g * (d g : ℂ)⁻¹) = (e.symm f).val g := inverse_singleton_twist_value m b e he f g
    have hi : Integrable (fun g ↦ f g • T g u) μ := by
      refine ((integrable_schwartz_log_weight μ m f (s / 2)).mul_const ‖u‖).mono'
        ((continuous_schwartzBruhat f).smul (hT u)).aestronglyMeasurable (.of_forall fun g ↦ ?_)
      change ‖f g • T g u‖ ≤ (‖f g‖ * w g) * ‖u‖
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (((T g).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB g) (norm_nonneg _))) (norm_nonneg _)
    have heq (g) : f g • T g u = (e.symm f).val g • τ g u := by
      change f g • ((d g : ℂ)⁻¹ • τ g u) = _
      exact (mul_smul _ _ _).symm.trans (congrArg (· • τ g u) (hpt g))
    exact hP.unique (Eq.subst (motive := fun F ↦ HasPettisIntegral (.positive μ) F _)
      (funext heq) (Integrable.hasPettisIntegral hi))

/-- This sequence with arbitrary compact Fourier supports is used in Sec3 for the single-isotype
approximation and the proof of Fourier-compact density. -/
theorem exists_singletonDecay_approximation_prev (hm : IsModulation m) (hms : Surjective m)
    (b s : ℝ) (hs : 0 ≤ s) :
    let A := (existsUnique_singletonDecay_lineAction μ m hm hms b s hs).exists.choose
    ∃ φ : ℕ → ModulatedExponentialDecay m {b},
      (∀ n, ‖A (φ n)‖ ≤ 2 ∧ HasCompactSupport (lcaFourier μ (modulationWeight m b (φ n).val))) ∧
      ∀ u, Tendsto (fun n ↦ A (φ n) u) atTop (𝓝 u) := by
  intro A
  let H := normalized_line_kernel_model μ m hm hms b s hs
  let e := H.choose
  let T := H.choose_spec.choose
  let w := H.choose_spec.choose_spec.choose
  have he := H.choose_spec.choose_spec.choose_spec.1
  have ht := H.choose_spec.choose_spec.choose_spec.2
  let B := A.comp e.symm.toContinuousLinearMap
  let j := (exists_fullModulationSection m hm hms).choose
  have hj := (exists_fullModulationSection m hm hms).choose_spec
  let P (f : SchwartzBruhat G) := HasCompactSupport (lcaFourier μ f)
  have happ := approximate_identity_of_kernel_approx μ B P T ht.1 ht.2.1 w ht.2.2.1 ht.2.2.2.1
    ht.2.2.2.2.1 (fun k hk hkc δ hδ ↦ approximate_compact_kernel_by_profiles μ m hm j hj T ht.1
      w ht.2.2.1 ht.2.2.2.2.1 B (fun f _ u ↦ ht.2.2.2.2.2.2.2 f u) hk hkc hδ)
  let f := happ.choose
  have h := happ.choose_spec
  refine ⟨fun n ↦ e.symm (f n), fun n ↦ ⟨(h.1 n).1, ?_⟩, h.2⟩
  have hval : modulationWeight m b (e.symm (f n)).val = (f n : G → ℂ) :=
    (he (e.symm (f n))).symm.trans (congrArg (fun z : SchwartzBruhat G ↦ (z : G → ℂ)) (e.apply_symm_apply _))
  exact Eq.subst (motive := fun v : G → ℂ ↦ HasCompactSupport (lcaFourier μ v)) hval.symm (h.1 n).2

open Classical in
/-- Fourier evaluation of the compact-kernel average retains exactly the
characters whose restriction gives the inverse translation eigencharacter. -/
private theorem fourier_isotypic_average (K : Subgroup G) [CompactSpace K]
    (κ : Measure K) [κ.IsHaarMeasure] [IsProbabilityMeasure κ] (ξ : PontryaginDual K)
    (P : SchwartzBruhat G →L[ℂ] SchwartzBruhat G)
    (hP : IsPettisIsotypicAverageOn κ univ ((schwartzBruhatTranslationAction (G := G)).comp K.subtype) ξ P)
    (f : SchwartzBruhat G) (γ : PontryaginDual G) :
    lcaFourier μ (P f) γ =
      if ξ = (γ⁻¹).comp ⟨K.subtype, continuous_subtype_val⟩ then lcaFourier μ f γ else 0 := by
  classical
  let F := (schwartzBruhat_fourier_equiv μ).choose
  let δ : SchwartzBruhat (PontryaginDual G) →L[ℂ] ℂ :=
    ⟨(LinearMap.proj γ).comp (schwartzBruhatSubmodule _).subtype, continuous_schwartzBruhat_eval γ⟩
  let d := δ.comp F.toContinuousLinearMap
  have hd (z : SchwartzBruhat G) : d z = lcaFourier μ z γ :=
    ((schwartzBruhat_fourier_equiv μ).choose_spec z).2 γ
  let η : PontryaginDual K := (γ⁻¹).comp ⟨K.subtype, continuous_subtype_val⟩
  have he (k : K) : d (star (ξ k : ℂ) • schwartzBruhatTranslationAction (G := G) k.val f) =
      (star (ξ k : ℂ) * (η k : ℂ)) * lcaFourier μ f γ := by
    rw [map_smul, hd, smul_eq_mul]
    have hz := funext fun x ↦ schwartzBruhatTranslationAction_apply k.val x f
    rw [hz, lcaFourier_translate, map_inv, mul_assoc]
    rfl
  have hi := pettisIntegral_univ_eval (hP f) d
  calc
    lcaFourier μ (P f) γ = d (P f) := (hd _).symm
    _ = ∫ k, (star (ξ k : ℂ) * (η k : ℂ)) * lcaFourier μ f γ ∂κ :=
      hi.trans (integral_congr_ae (.of_forall he))
    _ = _ := by
      rw [integral_mul_const, integral_character_pair κ ξ η]
      change (if ξ = η then (κ.real univ : ℂ) else 0) * lcaFourier μ f γ =
        (if ξ = η then lcaFourier μ f γ else 0)
      by_cases h : ξ = η <;> simp [h]

/-- The characters trivial on the compact kernel form an open real line. Its
coordinate is normalized so the character at t is exp(i t log m). -/
private theorem exists_frequency_line (hm : IsModulation m) (hms : Surjective m) :
    ∃ e : Multiplicative ℝ ≃ₜ* lcaAnnihilator m.toMonoidHom.ker,
      ∀ (t : ℝ) g, (e (Multiplicative.ofAdd t)).val g = Circle.exp (t * Real.log ((m g).val : ℝ)) := by
  obtain ⟨j, hj⟩ := exists_fullModulationSection m hm hms
  let ℓ := (positiveRealLogEquiv : ℝ≥0ˣ →ₜ* Multiplicative ℝ).comp m
  let i := j.comp (positiveRealLogEquiv.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  have hli (t : Multiplicative ℝ) : ℓ (i t) = t := by
    change positiveRealLogEquiv (m (j _)) = t
    rw [hj]
    exact positiveRealLogEquiv.apply_symm_apply t
  let L := lcaAnnihilator m.toMonoidHom.ker
  let f (χ : PontryaginDual (Multiplicative ℝ)) : L := ⟨PontryaginDual.map ℓ χ,
    (mem_lcaAnnihilator_iff _ _).mpr fun k ↦ by
      change χ (positiveRealLogEquiv (m k)) = 1
      rw [show m k = 1 from k.property, map_one, map_one]⟩
  let d : PontryaginDual (Multiplicative ℝ) ≃ₜ* L :=
    { toFun := f
      invFun := fun ξ ↦ PontryaginDual.map i ξ.val
      map_mul' := fun χ ψ ↦ Subtype.ext ((PontryaginDual.map ℓ).map_mul χ ψ)
      left_inv := fun χ ↦ PontryaginDual.ext fun t ↦ congrArg χ (hli t)
      right_inv := fun ξ ↦ Subtype.ext (PontryaginDual.ext fun g ↦ by
        have hk : g / i (ℓ g) ∈ m.toMonoidHom.ker := by
          change m (g / j (positiveRealLogEquiv.symm (positiveRealLogEquiv (m g)))) = 1
          rw [map_div, hj, positiveRealLogEquiv.symm_apply_apply, div_self']
        have h := (mem_lcaAnnihilator_iff _ _).mp ξ.property ⟨_, hk⟩
        exact ((div_eq_one.mp ((map_div ξ.val _ _).symm.trans h))).symm)
      continuous_toFun := (PontryaginDual.map ℓ).continuous.subtype_mk _
      continuous_invFun := (PontryaginDual.map i).continuous.comp continuous_subtype_val }
  obtain ⟨R, hR⟩ := exists_realPontryaginDualEquiv
  let c : ℝ := 2 * Real.pi
  have hc : c ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let scale : Multiplicative ℝ ≃ₜ* Multiplicative ℝ :=
    ContinuousMulEquiv.mk' (show ℝ ≃ₜ ℝ from Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc)) fun x y ↦ mul_add _ x.toAdd y.toAdd
  refine ⟨scale.trans (R.trans d), fun t g ↦ ?_⟩
  change R (Multiplicative.ofAdd (c⁻¹ * t)) (ℓ g) = _
  rw [show ℓ g = Multiplicative.ofAdd (Real.log ((m g).val : ℝ)) from
    congrArg Multiplicative.ofAdd (positiveRealLogEquiv_apply (m g)), hR]
  congr 1
  change c * (c⁻¹ * t * _) = _
  rw [mul_assoc c⁻¹, mul_inv_cancel_left₀ hc]

/-- The annihilator of a surjective modulation's kernel is a real frequency line.
The character at `t` evaluates to `exp(i t log m(g))`. -/
theorem exists_modulatedFrequencyLine (hm : IsModulation m) (hms : Surjective m) :
    ∃ e : Multiplicative ℝ ≃ₜ* lcaAnnihilator m.toMonoidHom.ker,
      ∀ (t : ℝ) g, (e (Multiplicative.ofAdd t)).val g = Circle.exp (t * Real.log ((m g).val : ℝ)) :=
  exists_frequency_line m hm hms

/-- A compact set of frequencies with a fixed restriction to the kernel
lies in a bounded interval in the corresponding real frequency line. -/
private theorem compact_subset_frequency_band (hm : IsModulation m) (hms : Surjective m)
    (χ : PontryaginDual G) (S : Set (PontryaginDual G)) (hS : IsCompact S)
    (hline : ∀ γ ∈ S, χ⁻¹ * γ ∈ lcaAnnihilator m.toMonoidHom.ker) :
    ∃ N : ℕ, S ⊆ modulatedFrequencyBand m χ (-(N : ℝ)) N := by
  let L := lcaAnnihilator m.toMonoidHom.ker
  let e := (exists_frequency_line m hm hms).choose
  have he := (exists_frequency_line m hm hms).choose_spec
  let q (γ : S) : L := ⟨χ⁻¹ * γ.val, hline γ.val γ.property⟩
  let t (γ : S) : ℝ := (e.symm (q γ)).toAdd
  have ht : Continuous t := e.symm.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, fun γ hγ ↦ ?_⟩
  let z : S := ⟨γ, hγ⟩
  have hn := abs_le.mp ((hC z (mem_univ _)).trans hN)
  refine ⟨t z, hn, fun g ↦ ?_⟩
  have hq := congrArg (fun a : L ↦ a.val g) (e.apply_symm_apply (q z))
  calc
    γ g = χ g * (q z).val g := (mul_inv_cancel_left (χ g) (γ g)).symm
    _ = _ := congrArg (χ g * ·) (hq.symm.trans (he (t z) g))

/-- Reindex a sequence with arbitrary finite bandwidths to fit the prescribed
integer bandwidth, starting once the first member fits. -/
private theorem exists_band_reindex (k : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ n, k 0 ≤ n → k (r n) ≤ n := by
  let r n := Nat.findGreatest (fun i ↦ k i ≤ n) n
  refine ⟨r, tendsto_atTop.mpr (fun i ↦ ?_), fun n hn ↦ Nat.findGreatest_spec (P := fun i ↦ k i ≤ n) (Nat.zero_le n) hn⟩
  filter_upwards [eventually_ge_atTop (max i (k i))] with n hn
  exact Nat.le_findGreatest (P := fun l ↦ k l ≤ n) ((le_max_left ..).trans hn) ((le_max_right ..).trans hn)

/-- Averaging translated kernels is contractive on operators. On matching
input eigenvectors the character cancels and the average acts as the
original convolution. -/
private theorem averaged_action_on_isotype {K S E : Type*}
    [CommGroup K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup S] [Module ℂ S] [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousSMul ℂ S]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (κ : Measure K) [IsProbabilityMeasure κ] (ξ : PontryaginDual K)
    (σ : K →* (S →L[ℂ] S)) (τ : K →* (E →L[ℂ] E)) (B : S →L[ℂ] (E →L[ℂ] E))
    (P : S →L[ℂ] S) (hP : IsPettisIsotypicAverageOn κ univ σ ξ P)
    (hc : ∀ u, Continuous (fun k ↦ τ k u)) (ht : ∀ k, ‖τ k‖ ≤ 1)
    (hB : ∀ k f u, B (σ k f) u = B f (τ k u)) (f : S) :
    ‖B (P f)‖ ≤ ‖B f‖ ∧ ∀ u ∈ actionIsotype τ ξ, B (P f) u = B f u := by
  let F (u : E) (k : K) := star (ξ k : ℂ) • B f (τ k u)
  have hi (u : E) : Integrable (F u) κ :=
    (((continuous_subtype_val.comp ξ.continuous).star.smul ((B f).continuous.comp (hc u))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have he (u : E) : B (P f) u = ∫ k, F u k ∂κ := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro δ
    let l := δ.comp ((ContinuousLinearMap.apply ℂ E u).comp B)
    have h := pettisIntegral_univ_eval (hP f) l
    refine h.trans ((integral_congr_ae (.of_forall fun k ↦ ?_)).trans (δ.integral_comp_comm (hi u)))
    change l (star (ξ k : ℂ) • σ k f) = δ (star (ξ k : ℂ) • B f (τ k u))
    rw [map_smul, map_smul]
    exact congrArg (fun z ↦ star (ξ k : ℂ) • δ z) (hB k f u)
  refine ⟨(B (P f)).opNorm_le_bound (norm_nonneg _) (fun u ↦ ?_), fun u hu ↦ ?_⟩
  · rw [he]
    have hnorm (k : K) : ‖F u k‖ ≤ ‖B f‖ * ‖u‖ := by
      change ‖star (ξ k : ℂ) • B f (τ k u)‖ ≤ _
      rw [norm_smul, norm_star, Circle.norm_coe, one_mul]
      exact ((B f).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((τ k).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (ht k) (norm_nonneg _)).trans_eq (one_mul _)))
        (norm_nonneg _))
    exact (norm_integral_le_of_norm_le_const (.of_forall hnorm)).trans_eq (by simp)
  · have hval := (mem_actionIsotype τ ξ u).mp hu
    have hfixed (k : K) : F u k = B f u := by
      change star (ξ k : ℂ) • B f (τ k u) = B f u
      rw [hval, map_smul, smul_smul]
      have hunit : star (ξ k : ℂ) * (ξ k : ℂ) = 1 := by
        have h : star (ξ k : ℂ) = (ξ k : ℂ)⁻¹ := (Circle.coe_inv_eq_conj (ξ k)).symm
        exact (congrArg (· * (ξ k : ℂ)) h).trans (inv_mul_cancel₀ (Circle.coe_ne_zero _))
      rw [hunit, one_smul]
    rw [he, funext hfixed, integral_const]
    simp

/-- Translating a normalized kernel by a member of the compact kernel
translates the input of its integrated operator. -/
private theorem normalized_action_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (K : Subgroup G) (τ : K →* (E →L[ℂ] E))
    (T : G → E →L[ℂ] E) (hT : ∀ (k : K) g u, T (k.val * g) u = T g (τ k u))
    (B : SchwartzBruhat G →L[ℂ] (E →L[ℂ] E)) (hB : ∀ (f : SchwartzBruhat G) u,
      B f u = ∫ g, f g • T g u ∂μ) (k : K) (f : SchwartzBruhat G) (u : E) :
    B (schwartzBruhatTranslationAction (G := G) k.val f) u = B f (τ k u) := by
  let F (g : G) := schwartzBruhatTranslationAction (G := G) k.val f g • T g u
  refine (hB _ u).trans ((integral_mul_left_eq_self F k.val (μ := μ)).symm.trans
    ((integral_congr_ae (.of_forall fun g ↦ ?_)).trans (hB f (τ k u)).symm))
  change schwartzBruhatTranslationAction (G := G) k.val f (k.val * g) • T (k.val * g) u = _
  rw [schwartzBruhatTranslationAction_apply, inv_mul_cancel_left, hT]

open Classical in
/-- Projecting a Schwartz kernel with compact Fourier support onto a kernel
isotype cuts its spectrum down to a bounded segment of one frequency line. -/
private theorem projected_frequency_band (hm : IsModulation m) (hms : Surjective m)
    (χ : PontryaginDual G) (f z : SchwartzBruhat G) (hf : HasCompactSupport (lcaFourier μ f))
    (hF : ∀ γ, lcaFourier μ z γ =
      if (χ⁻¹).comp ⟨m.toMonoidHom.ker.subtype, continuous_subtype_val⟩ =
        (γ⁻¹).comp ⟨m.toMonoidHom.ker.subtype, continuous_subtype_val⟩ then lcaFourier μ f γ else 0) :
    ∃ N : ℕ, tsupport (lcaFourier μ z) ⊆ modulatedFrequencyBand m χ (-(N : ℝ)) N := by
  classical
  let K := m.toMonoidHom.ker
  let i : K →ₜ* G := ⟨K.subtype, continuous_subtype_val⟩
  let r (γ : PontryaginDual G) := PontryaginDual.map i γ⁻¹
  have hr : Continuous r := (PontryaginDual.map i).continuous.comp continuous_inv
  have h (γ) : lcaFourier μ z γ = if r χ = r γ then lcaFourier μ f γ else 0 := hF γ
  have hsub : support (lcaFourier μ z) ⊆ support (lcaFourier μ f) ∩ {γ | r χ = r γ} := by
    intro γ hγ
    by_cases he : r χ = r γ
    · exact ⟨fun hz ↦ hγ ((h γ).trans ((ite_eq_left he).trans hz)), he⟩
    · exact False.elim (hγ ((h γ).trans (ite_eq_right he)))
  have hc : tsupport (lcaFourier μ z) ⊆ tsupport (lcaFourier μ f) :=
    closure_mono (hsub.trans inter_subset_left)
  have hl := closure_minimal (hsub.trans inter_subset_right) (isClosed_eq continuous_const hr)
  apply compact_subset_frequency_band m hm hms χ _ (hf.of_isClosed_subset (isClosed_tsupport _) hc)
  intro γ hγ
  apply (mem_lcaAnnihilator_iff ..).mpr
  intro k
  have hrestr := congrArg (fun a : PontryaginDual K ↦ a k) (hl hγ)
  change (χ k.val)⁻¹ = (γ k.val)⁻¹ at hrestr
  change (χ k.val)⁻¹ * γ k.val = 1
  rw [inv_injective hrestr, inv_mul_cancel]

/-- Contractive projection on the compact kernel preserves the convolution
on eigenvectors and produces homogeneous kernels in a bounded frequency band. -/
private theorem exists_projected_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hm : IsModulation m) (hms : Surjective m) (χ : PontryaginDual G)
    (τ : m.toMonoidHom.ker →* (E →L[ℂ] E)) (hc : ∀ u, Continuous (fun k ↦ τ k u))
    (ht : ∀ k, ‖τ k‖ ≤ 1) (T : G → E →L[ℂ] E)
    (hT : ∀ (k : m.toMonoidHom.ker) g u, T (k.val * g) u = T g (τ k u))
    (B : SchwartzBruhat G →L[ℂ] (E →L[ℂ] E)) (hB : ∀ (f : SchwartzBruhat G) u,
      B f u = ∫ g, f g • T g u ∂μ) (f : SchwartzBruhat G) (hf : HasCompactSupport (lcaFourier μ f)) :
    ∃ (z : SchwartzBruhat G) (N : ℕ), ‖B z‖ ≤ ‖B f‖ ∧
      (∀ (k : m.toMonoidHom.ker) x, z (k.val⁻¹ * x) = star (χ k.val : ℂ) * z x) ∧
      tsupport (lcaFourier μ z) ⊆ modulatedFrequencyBand m χ (-(N : ℝ)) N ∧
      ∀ u ∈ actionIsotype τ ((χ⁻¹).comp ⟨m.toMonoidHom.ker.subtype, continuous_subtype_val⟩), B z u = B f u := by
  let K := m.toMonoidHom.ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let κ : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  let : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  let ξ : PontryaginDual K := (χ⁻¹).comp ⟨K.subtype, continuous_subtype_val⟩
  let σ := (schwartzBruhatTranslationAction (G := G)).comp K.subtype
  let P := schwartzBruhatIsotypicProjector m hm.1 κ ξ
  let H := schwartzBruhat_modulation_source_projector m hm κ ξ
  let : ContinuousSMul ℂ (SchwartzBruhat G) := (withGeneratingSeminorms_spec _ _).continuousSMul
  have hmass : κ.real univ = 1 := by simp
  have hP : IsPettisIsotypicAverageOn κ univ σ ξ P := by
    have h := H.1
    simpa only [hmass, one_smul] using h
  have hcov (k : K) (v : SchwartzBruhat G) (u : E) : B (σ k v) u = B v (τ k u) :=
    normalized_action_translate μ K τ T hT B hB k v u
  have hbound := averaged_action_on_isotype κ ξ σ τ B P hP hc ht hcov f
  let hb := projected_frequency_band μ m hm hms χ f (P f) hf (fourier_isotypic_average μ K κ ξ P hP f)
  refine ⟨P f, hb.choose, hbound.1, fun k x ↦ ?_, hb.choose_spec, hbound.2⟩
  have he := congrArg (fun z : SchwartzBruhat G ↦ z x) ((mem_actionIsotype σ ξ (P f)).mp (H.2.1 f) k)
  exact (schwartzBruhatTranslationAction_apply k.val x (P f)).symm.trans
    (he.trans (congrArg (· * P f x) (Circle.coe_inv_eq_conj (χ k.val))))

/-- Project a full approximate identity and reindex its spectra to obtain
the prescribed bands. The zero kernel fills the finitely many initial slots. -/
private theorem projected_approximate_identity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (hm : IsModulation m) (hms : Surjective m) (χ : PontryaginDual G)
    (τ : m.toMonoidHom.ker →* (E →L[ℂ] E)) (hc : ∀ u, Continuous (fun k ↦ τ k u))
    (ht : ∀ k, ‖τ k‖ ≤ 1) (T : G → E →L[ℂ] E)
    (hT : ∀ (k : m.toMonoidHom.ker) g u, T (k.val * g) u = T g (τ k u))
    (B : SchwartzBruhat G →L[ℂ] (E →L[ℂ] E)) (hB : ∀ (f : SchwartzBruhat G) u,
      B f u = ∫ g, f g • T g u ∂μ) (f : ℕ → SchwartzBruhat G)
    (hf : ∀ i, ‖B (f i)‖ ≤ 2 ∧ HasCompactSupport (lcaFourier μ (f i)))
    (hlim : ∀ u, Tendsto (fun i ↦ B (f i) u) atTop (𝓝 u)) :
    ∃ z : ℕ → SchwartzBruhat G, (∀ n, ‖B (z n)‖ ≤ 2) ∧
      (∀ n (k : m.toMonoidHom.ker) x, z n (k.val⁻¹ * x) = star (χ k.val : ℂ) * z n x) ∧
      (∀ n, tsupport (lcaFourier μ (z n)) ⊆ modulatedFrequencyBand m χ (-(n : ℝ)) n) ∧
      ∀ u ∈ actionIsotype τ ((χ⁻¹).comp ⟨m.toMonoidHom.ker.subtype, continuous_subtype_val⟩),
        Tendsto (fun n ↦ B (z n) u) atTop (𝓝 u) := by
  let h i := exists_projected_kernel μ m hm hms χ τ hc ht T hT B hB (f i) (hf i).2
  let v i := (h i).choose
  let N i := (h i).choose_spec.choose
  have hv i := (h i).choose_spec.choose_spec
  let r := (exists_band_reindex N).choose
  have hr := (exists_band_reindex N).choose_spec
  let z (n : ℕ) : SchwartzBruhat G := if N 0 ≤ n then v (r n) else 0
  have hzero {n} (hn : ¬ N 0 ≤ n) : z n = 0 := ite_eq_right hn
  have hval {n} (hn : N 0 ≤ n) : z n = v (r n) := ite_eq_left hn
  refine ⟨z, fun n ↦ ?_, fun n k x ↦ ?_, fun n ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases hn : N 0 ≤ n
    · exact (congrArg (fun y ↦ ‖B y‖) (hval hn)).le.trans ((hv (r n)).1.trans (hf (r n)).1)
    · exact ((congrArg norm ((congrArg B (hzero hn)).trans (map_zero B))).trans norm_zero).le.trans
        (by norm_num : (0 : ℝ) ≤ 2)
  · by_cases hn : N 0 ≤ n
    · exact Eq.subst (motive := fun y : SchwartzBruhat G ↦ y (k.val⁻¹ * x) = star (χ k.val : ℂ) * y x)
        (hval hn).symm ((hv (r n)).2.1 k x)
    · exact Eq.subst (motive := fun y : SchwartzBruhat G ↦ y (k.val⁻¹ * x) = star (χ k.val : ℂ) * y x)
        (hzero hn).symm (mul_zero _).symm
  · by_cases hn : N 0 ≤ n
    · have hle : (N (r n) : ℝ) ≤ n := Nat.cast_le.mpr (hr.2 n hn)
      have hmon : modulatedFrequencyBand m χ (-(N (r n) : ℝ)) (N (r n)) ⊆
          modulatedFrequencyBand m χ (-(n : ℝ)) n := fun _ ⟨t, ht, heq⟩ ↦
        ⟨t, ⟨(neg_le_neg hle).trans ht.1, ht.2.trans hle⟩, heq⟩
      exact Eq.subst (motive := fun y : SchwartzBruhat G ↦ tsupport (lcaFourier μ y) ⊆ _)
        (hval hn).symm (((hv (r n)).2.2.1).trans hmon)
    · have hF : lcaFourier μ ((0 : SchwartzBruhat G) : G → ℂ) = 0 := by
        funext γ
        change (∫ x, (0 : ℂ) * star (γ x : ℂ) ∂μ) = 0
        simp
      have hs : tsupport (lcaFourier μ (z n)) = ∅ :=
        (congrArg (fun y : SchwartzBruhat G ↦ tsupport (lcaFourier μ y)) (hzero hn)).trans
          ((congrArg tsupport hF).trans tsupport_zero)
      exact hs.subset.trans (empty_subset _)
  · refine ((hlim u).comp hr.1).congr' ?_
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact ((hv (r n)).2.2.2 u hu).symm.trans (congrArg (fun y ↦ B y u) (hval hn).symm)

/-- Paper: Lemma 10.3.2.1, p. 576. Each isotype has a bounded sequence of convolutions
with the specified twisted Fourier support, converging strongly to the identity on that isotype. -/
theorem exists_singletonDecay_isotype_approximation (hm : IsModulation m) (hms : Surjective m)
    (b s : ℝ) (hs : 0 ≤ s) (χ : PontryaginDual G) :
    let τ := hardySobolevTranslation μ m b b s le_rfl hs
    let A := (existsUnique_singletonDecay_lineAction μ m hm hms b s hs).exists.choose
    let Eχ := actionIsotype (τ.comp m.toMonoidHom.ker.subtype)
      ((χ⁻¹).comp ⟨m.toMonoidHom.ker.subtype, continuous_subtype_val⟩)
    ∃ φ : ℕ → ModulatedExponentialDecay m {b},
      (∀ n, ‖A (φ n)‖ ≤ 2) ∧
      (∀ (n : ℕ) (k : m.toMonoidHom.ker) x,
        (φ n).val ((k : G)⁻¹ * x) = star (χ (k : G) : ℂ) * (φ n).val x) ∧
      (∀ n, tsupport (lcaFourier μ (modulationWeight m b (φ n).val)) ⊆
        modulatedFrequencyBand m χ (-(n : ℝ)) n) ∧
      ∀ u : Eχ, Tendsto (fun n ↦ A (φ n) u.val) atTop (𝓝 u.val) := by
  intro τ A Eχ
  let H := normalized_line_kernel_model μ m hm hms b s hs
  let e := H.choose
  let T := H.choose_spec.choose
  have he := H.choose_spec.choose_spec.choose_spec.1
  have hT := H.choose_spec.choose_spec.choose_spec.2
  have hker := hT.2.2.2.2.2.1
  have hcov := hT.2.2.2.2.2.2.1
  have hact := hT.2.2.2.2.2.2.2
  let B := A.comp e.symm.toContinuousLinearMap
  let v := (exists_singletonDecay_approximation_prev μ m hm hms b s hs).choose
  have hv := (exists_singletonDecay_approximation_prev μ m hm hms b s hs).choose_spec
  let f n := e (v n)
  have hval (n : ℕ) : B (f n) = A (v n) := congrArg A (e.symm_apply_apply (v n))
  have hf n : ‖B (f n)‖ ≤ 2 ∧ HasCompactSupport (lcaFourier μ (f n)) :=
    ⟨(congrArg norm (hval n)).le.trans (hv.1 n).1,
     Eq.subst (motive := fun g ↦ HasCompactSupport (lcaFourier μ g)) (he (v n)).symm (hv.1 n).2⟩
  have hlim u := (hv.2 u).congr (fun n ↦ congrArg (fun z ↦ z u) (hval n).symm)
  have hc u := (((exists_hardySobolevTranslation μ m b b s le_rfl hs).choose_spec.2.comp
    (Continuous.prodMk_left u)).comp (continuous_subtype_val (p := (· ∈ m.toMonoidHom.ker))))
  let h := projected_approximate_identity μ m hm hms χ (τ.comp m.toMonoidHom.ker.subtype) hc
    hker T hcov B hact f hf hlim
  let z := h.choose
  have hz := h.choose_spec
  have htwist n : modulationWeight m b (e.symm (z n)).val = (z n : G → ℂ) :=
    (he _).symm.trans (congrArg (fun y : SchwartzBruhat G ↦ (y : G → ℂ)) (e.apply_symm_apply _))
  refine ⟨fun n ↦ e.symm (z n), hz.1, fun n k x ↦ ?_, fun n ↦
    Eq.subst (motive := fun g ↦ tsupport (lcaFourier μ g) ⊆ _) (htwist n).symm (hz.2.2.1 n),
    fun u ↦ hz.2.2.2 u.val u.property⟩
  let c (y : G) : ℂ := (Real.exp (b * Real.log ((m y).val : ℝ)) : ℂ)⁻¹
  have hc : c (k.val⁻¹ * x) = c x := by
    simp only [c, map_mul, map_inv, show m k.val = 1 from k.property, inv_one, one_mul]
  have twist (y : G) : z n y * c y = (e.symm (z n)).val y := inverse_singleton_twist_value m b e he (z n) y
  exact (twist _).symm.trans ((congrArg₂ (· * ·) (hz.2.1 n k x) hc).trans
    ((mul_assoc _ _ _).trans (congrArg (star (χ k.val : ℂ) * ·) (twist x))))

/-- A compact second-countable abelian group with a continuous surjection from a
second-countable dual has countable Pontryagin dual. -/
private theorem countable_pontryaginDual_ker (hm : IsModulation m)
    (χ : PontryaginDual m.toMonoidHom.ker → PontryaginDual G)
    (hχ : ∀ ξ (k : m.toMonoidHom.ker), χ ξ k = ξ k) :
    Countable (PontryaginDual m.toMonoidHom.ker) := by
  classical
  let K := m.toMonoidHom.ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let κ : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have : IsProbabilityMeasure κ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual G) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap G Circle).secondCountableTopology
  let res : PontryaginDual G → PontryaginDual K :=
    PontryaginDual.map ⟨K.subtype, continuous_subtype_val⟩
  have hres_surj : Surjective res := fun ξ ↦ ⟨χ ξ, PontryaginDual.ext fun k ↦ hχ ξ k⟩
  have : TopologicalSpace.SeparableSpace (PontryaginDual K) :=
    hres_surj.denseRange.separableSpace (PontryaginDual.map _).continuous
  let j : PontryaginDual K → C(K, ℂ) := fun ξ ↦
    ⟨fun k ↦ (ξ k : ℂ), continuous_subtype_val.comp ξ.continuous⟩
  have hj : Continuous j :=
    (ContinuousMap.continuous_postcomp ⟨Subtype.val, continuous_subtype_val⟩).comp
      (ContinuousMonoidHom.isInducing_toContinuousMap K Circle).continuous
  have hsep : ∀ ξ η : PontryaginDual K, ξ ≠ η → 1 ≤ dist (j ξ) (j η) := by
    intro ξ η hne
    by_contra hlt
    push Not at hlt
    have hpt (k : K) : ‖(ξ k : ℂ) - (η k : ℂ)‖ ^ 2 ≤ 1 := by
      have h1 : ‖(ξ k : ℂ) - (η k : ℂ)‖ ≤ dist (j ξ) (j η) := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (f := j ξ) (g := j η) k
      have h2 : ‖(ξ k : ℂ) - (η k : ℂ)‖ ≤ 1 := h1.trans hlt.le
      nlinarith [norm_nonneg ((ξ k : ℂ) - (η k : ℂ))]
    have hsq (k : K) :
        ‖(ξ k : ℂ) - (η k : ℂ)‖ ^ 2 = 2 - 2 * (star (ξ k : ℂ) * (η k : ℂ)).re := by
      rw [@norm_sub_sq ℂ, Circle.norm_coe, Circle.norm_coe]
      have hin : inner ℂ (ξ k : ℂ) (η k : ℂ) = star (ξ k : ℂ) * (η k : ℂ) := by
        simp [RCLike.inner_apply, mul_comm]
      rw [RCLike.re_to_complex, hin]
      ring
    have hint1 : Integrable (fun k : K ↦ ‖(ξ k : ℂ) - (η k : ℂ)‖ ^ 2) κ :=
      (((continuous_subtype_val.comp ξ.continuous).sub
        (continuous_subtype_val.comp η.continuous)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun k : K ↦ (star (ξ k : ℂ) * (η k : ℂ)).re) κ :=
      (Complex.continuous_re.comp (((continuous_subtype_val.comp ξ.continuous).star).mul
        (continuous_subtype_val.comp η.continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hval : ∫ k : K, ‖(ξ k : ℂ) - (η k : ℂ)‖ ^ 2 ∂κ = 2 := by
      simp_rw [hsq]
      rw [integral_sub (integrable_const _) (hint2.const_mul 2), integral_const_mul]
      have hpair : (∫ k : K, (star (ξ k : ℂ) * (η k : ℂ)).re ∂κ) = 0 := by
        have h0 : ∫ k : K, star (ξ k : ℂ) * (η k : ℂ) ∂κ = 0 := by
          simpa [hne] using integral_character_pair κ ξ η
        have hintc : Integrable (fun k : K ↦ star (ξ k : ℂ) * (η k : ℂ)) κ :=
          (((continuous_subtype_val.comp ξ.continuous).star).mul
            (continuous_subtype_val.comp η.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change ∫ k : K, Complex.reCLM (star (ξ k : ℂ) * (η k : ℂ)) ∂κ = 0
        rw [Complex.reCLM.integral_comp_comm hintc, h0, map_zero]
      rw [hpair]
      simp
    have hle : ∫ k : K, ‖(ξ k : ℂ) - (η k : ℂ)‖ ^ 2 ∂κ ≤ ∫ _ : K, (1 : ℝ) ∂κ :=
      integral_mono hint1 (integrable_const _) hpt
    rw [hval] at hle
    simp at hle
  have hdisj : Pairwise fun ξ η : PontryaginDual K ↦
      Disjoint (j ⁻¹' Metric.ball (j ξ) (1 / 2)) (j ⁻¹' Metric.ball (j η) (1 / 2)) := by
    intro ξ η hne
    rw [Set.disjoint_left]
    intro ζ h1 h2
    have h3 : dist (j ξ) (j η) ≤ dist (j ξ) (j ζ) + dist (j ζ) (j η) := dist_triangle ..
    rw [Set.mem_preimage, Metric.mem_ball, dist_comm] at h1
    rw [Set.mem_preimage, Metric.mem_ball] at h2
    linarith [hsep ξ η hne]
  exact hdisj.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball.preimage hj)
    (fun ξ ↦ ⟨ξ, Metric.mem_ball_self (by norm_num)⟩)

/-- Orthogonal isotypic decomposition for the unitary action of the compact modulation
kernel on the single-line Hardy–Sobolev Hilbert space. -/
private theorem exists_hardySobolev_ker_isotypic_projections (hm : IsModulation m)
    (b s : ℝ) (hs : 0 ≤ s) :
    let K := m.toMonoidHom.ker
    let W := CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) b b s
    let τ := hardySobolevTranslation μ m b b s le_rfl hs
    ∃ P : PontryaginDual K → W → W,
      (∀ ξ u, P ξ u ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹) ∧
      (∀ ξ u, u ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹ → P ξ u = u) ∧
      (∀ ξ u v, inner ℂ u (P ξ v) = inner ℂ (P ξ u) v) ∧
      (∀ ξ η, ξ ≠ η → ∀ u v, u ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹ →
        v ∈ actionIsotype (τ.comp K.subtype) η⁻¹ → inner ℂ u v = 0) ∧
      (∀ (D : Finset (PontryaginDual K)) (v : PontryaginDual K → W),
        (∀ ξ ∈ D, v ξ ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹) →
        ‖∑ ξ ∈ D, v ξ‖ ^ 2 = ∑ ξ ∈ D, ‖v ξ‖ ^ 2) ∧
      (∀ (D : Finset (PontryaginDual K)) u, ∑ ξ ∈ D, ‖P ξ u‖ ^ 2 ≤ ‖u‖ ^ 2) ∧
      (∀ (L : W →L[ℂ] W) ξ, (∀ k : K, ∀ u, L (τ k.val u) = (ξ⁻¹ k : ℂ) • L u) →
        ∀ u, L (P ξ u) = L u) ∧
      Dense {v : W | ∃ D : Finset (PontryaginDual K), v = ∑ ξ ∈ D, P ξ v} := by
  classical
  intro K W τ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let κ : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have : IsProbabilityMeasure κ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  let wMeas : Measure G :=
    intervalSobolevMeasure μ (fun x ↦ Real.log ((m x).val : ℝ)) b b s
  have hdens_meas : Measurable fun x : G ↦
      ENNReal.ofReal (intervalSobolevDensity b b s (Real.log ((m x).val : ℝ))) :=
    ((continuous_intervalSobolevDensity b b s).comp (continuous_logModule' m)).measurable.ennreal_ofReal
  have hmp_K (k : K) : MeasurePreserving (fun x : G ↦ (k : G)⁻¹ * x) wMeas wMeas := by
    refine ⟨measurable_const_mul _, Measure.ext fun t ht ↦ ?_⟩
    rw [Measure.map_apply (measurable_const_mul _) ht]
    change (μ.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity b b s (Real.log ((m x).val : ℝ))))
      ((fun x ↦ (k : G)⁻¹ * x) ⁻¹' t) =
      (μ.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity b b s (Real.log ((m x).val : ℝ)))) t
    rw [withDensity_apply _ (measurable_const_mul _ ht), withDensity_apply _ ht]
    have h1 := (measurePreserving_mul_left μ (k : G)⁻¹).setLIntegral_comp_preimage ht hdens_meas
    refine (setLIntegral_congr_fun (measurable_const_mul _ ht) fun x _ ↦ ?_).trans h1
    simp only [map_mul, map_inv, show m (k : G) = 1 from k.property, inv_one, one_mul]
  have hτ_unitary (k : K) (u v : W) : inner ℂ (τ k.val u) (τ k.val v) = inner ℂ u v := by
    rw [L2.inner_def, L2.inner_def]
    change (∫ a, inner ℂ ((τ k.val u : G → ℂ) a) ((τ k.val v : G → ℂ) a) ∂wMeas) =
      ∫ a, inner ℂ ((u : G → ℂ) a) ((v : G → ℂ) a) ∂wMeas
    have h1 : ∀ᵐ x ∂wMeas, inner ℂ ((τ k.val u : G → ℂ) x) ((τ k.val v : G → ℂ) x) =
        inner ℂ ((u : G → ℂ) ((k : G)⁻¹ * x)) ((v : G → ℂ) ((k : G)⁻¹ * x)) := by
      have hac : wMeas ≪ μ := withDensity_absolutelyContinuous μ _
      filter_upwards [hac.ae_le (hardySobolevTranslation_apply μ m b b s le_rfl hs k.val u),
        hac.ae_le (hardySobolevTranslation_apply μ m b b s le_rfl hs k.val v)] with x hu hv
      rw [hu, hv]
    rw [integral_congr_ae h1]
    exact (hmp_K k).integral_comp (MeasurableEquiv.mulLeft (k : G)⁻¹).measurableEmbedding
      (fun x ↦ inner ℂ ((u : G → ℂ) x) ((v : G → ℂ) x))
  have hτ_adj (k : K) (u v : W) : inner ℂ u (τ k.val v) = inner ℂ (τ (k⁻¹).val u) v := by
    have h := hτ_unitary k (τ (k⁻¹).val u) v
    have hinv : τ k.val (τ (k⁻¹).val u) = u := by
      rw [← mul_apply_eq_comp, ← map_mul,
        show k.val * (k⁻¹).val = 1 from mul_inv_cancel k.val, map_one]
      rfl
    rw [hinv] at h
    exact h
  have hτ_cont (u : W) : Continuous (fun k : K ↦ τ k.val u) :=
    ((exists_hardySobolevTranslation μ m b b s le_rfl hs).choose_spec.2.comp
      (Continuous.prodMk_left u)).comp continuous_subtype_val
  let P (ξ : PontryaginDual K) (u : W) : W := ∫ k : K, (ξ k : ℂ) • τ k.val u ∂κ
  have hP_int (ξ : PontryaginDual K) (u : W) :
      Integrable (fun k : K ↦ (ξ k : ℂ) • τ k.val u) κ :=
    ((continuous_subtype_val.comp ξ.continuous).smul (hτ_cont u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hP_mem (ξ : PontryaginDual K) (u : W) :
      P ξ u ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹ := by
    apply (mem_actionIsotype _ _ _).mpr
    intro h
    change τ h.val (∫ k : K, (ξ k : ℂ) • τ k.val u ∂κ) =
      (ξ⁻¹ h : ℂ) • ∫ k : K, (ξ k : ℂ) • τ k.val u ∂κ
    rw [← (τ h.val).integral_comp_comm (hP_int ξ u),
      ← integral_mul_left_eq_self (μ := κ) _ h⁻¹, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [map_smul, ← mul_apply_eq_comp, ← map_mul]
    have hmul : h.val * (h⁻¹ * k).val = k.val := by
      change h.val * (h.val⁻¹ * k.val) = k.val
      rw [mul_inv_cancel_left]
    rw [hmul, map_mul, map_inv, Circle.coe_mul, mul_smul]
    rfl
  have hP_inner (ξ : PontryaginDual K) (u v : W) :
      inner ℂ u (P ξ v) = ∫ k : K, (ξ k : ℂ) * inner ℂ u (τ k.val v) ∂κ := by
    change innerSL ℂ u (∫ k : K, (ξ k : ℂ) • τ k.val v ∂κ) = _
    rw [← (innerSL ℂ u).integral_comp_comm (hP_int ξ v)]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    simp
  have hP_sa (ξ : PontryaginDual K) (u v : W) : inner ℂ u (P ξ v) = inner ℂ (P ξ u) v := by
    rw [hP_inner]
    have hstar : inner ℂ (P ξ u) v = star (inner ℂ v (P ξ u)) := (inner_conj_symm _ _).symm
    rw [hstar, hP_inner, Complex.star_def, ← integral_conj]
    rw [← integral_inv_eq_self (μ := κ)]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [map_mul, ← Circle.coe_inv_eq_conj, inner_conj_symm, hτ_adj k⁻¹ u v, inv_inv, map_inv]
  have hP_of_mem {ξ : PontryaginDual K} {u : W}
      (hu : u ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹) : P ξ u = u := by
    have hact := (mem_actionIsotype _ _ _).mp hu
    have hconst : (fun k : K ↦ (ξ k : ℂ) • τ k.val u) = fun _ ↦ u := by
      funext k
      change (ξ k : ℂ) • (τ.comp K.subtype) k u = u
      rw [hact k, smul_smul]
      have h1 : (ξ k : ℂ) * (ξ⁻¹ k : ℂ) = 1 := by
        change (ξ k : ℂ) * ((ξ k)⁻¹ : Circle) = 1
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      rw [h1, one_smul]
    simp only [P, hconst, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hIso_orth {ξ η : PontryaginDual K} (hne : ξ ≠ η) {u v : W}
      (hu : u ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹)
      (hv : v ∈ actionIsotype (τ.comp K.subtype) η⁻¹) : inner ℂ u v = 0 := by
    have hactu := (mem_actionIsotype _ _ _).mp hu
    have hactv := (mem_actionIsotype _ _ _).mp hv
    have hconst (k : K) : inner ℂ u v = (star (ξ⁻¹ k : ℂ) * (η⁻¹ k : ℂ)) * inner ℂ u v := by
      calc inner ℂ u v = inner ℂ (τ k.val u) (τ k.val v) := (hτ_unitary k u v).symm
        _ = inner ℂ ((ξ⁻¹ k : ℂ) • u) ((η⁻¹ k : ℂ) • v) := by
            change inner ℂ ((τ.comp K.subtype) k u) ((τ.comp K.subtype) k v) = _
            rw [hactu k, hactv k]
        _ = (star (ξ⁻¹ k : ℂ) * (η⁻¹ k : ℂ)) * inner ℂ u v := by
            rw [inner_smul_left, inner_smul_right, Complex.star_def]; ring
    have hint : ∫ _ : K, inner ℂ u v ∂κ =
        (∫ k : K, star (ξ⁻¹ k : ℂ) * (η⁻¹ k : ℂ) ∂κ) * inner ℂ u v := by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ hconst)
    have hne' : ξ⁻¹ ≠ η⁻¹ := fun h ↦ hne (inv_injective h)
    have h0 : ∫ k : K, star (ξ⁻¹ k : ℂ) * (η⁻¹ k : ℂ) ∂κ = 0 := by
      simpa [hne'] using integral_character_pair κ ξ⁻¹ η⁻¹
    rw [h0, zero_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul] at hint
    exact hint
  have hP_norm_sq_sum (D : Finset (PontryaginDual K)) (v : PontryaginDual K → W)
      (hv : ∀ ξ ∈ D, v ξ ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹) :
      ‖∑ ξ ∈ D, v ξ‖ ^ 2 = ∑ ξ ∈ D, ‖v ξ‖ ^ 2 := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert ξ D hξ ih =>
      rw [Finset.sum_insert hξ, Finset.sum_insert hξ]
      have horth : inner ℂ (v ξ) (∑ η ∈ D, v η) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun η hη ↦ ?_
        have hne : ξ ≠ η := fun h ↦ hξ (h ▸ hη)
        exact hIso_orth hne (hv ξ (Finset.mem_insert_self _ _))
          (hv η (Finset.mem_insert_of_mem hη))
      rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero,
        ih (fun η hη ↦ hv η (Finset.mem_insert_of_mem hη))]
  have hBessel (D : Finset (PontryaginDual K)) (u : W) :
      ∑ ξ ∈ D, ‖P ξ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    let S := ∑ ξ ∈ D, P ξ u
    have hS_norm : ‖S‖ ^ 2 = ∑ ξ ∈ D, ‖P ξ u‖ ^ 2 :=
      hP_norm_sq_sum D (fun ξ ↦ P ξ u) (fun ξ _ ↦ hP_mem ξ u)
    have horth : inner ℂ S (u - S) = 0 := by
      rw [inner_sub_right, sum_inner, sum_inner]
      have h1 : ∑ ξ ∈ D, inner ℂ (P ξ u) u = ∑ ξ ∈ D, inner ℂ (P ξ u) (P ξ u) := by
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        calc inner ℂ (P ξ u) u = inner ℂ (P ξ (P ξ u)) u := by rw [hP_of_mem (hP_mem ξ u)]
          _ = inner ℂ (P ξ u) (P ξ u) := (hP_sa ξ (P ξ u) u).symm
      have h2 : ∑ ξ ∈ D, inner ℂ (P ξ u) S = ∑ ξ ∈ D, inner ℂ (P ξ u) (P ξ u) := by
        refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single ξ]
        · intro η _ hne
          exact hIso_orth hne.symm (hP_mem ξ u) (hP_mem η u)
        · intro h; exact absurd hξ h
      rw [h1, h2, sub_self]
    have hpyth : ‖u‖ ^ 2 = ‖S‖ ^ 2 + ‖u - S‖ ^ 2 := by
      conv_lhs => rw [show u = S + (u - S) by abel]
      rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖u - S‖, hS_norm]
  have hFactor (L : W →L[ℂ] W) (ξ : PontryaginDual K)
      (hL : ∀ k : K, ∀ u, L (τ k.val u) = (ξ⁻¹ k : ℂ) • L u) (u : W) :
      L (P ξ u) = L u := by
    rw [← L.integral_comp_comm (hP_int ξ u)]
    have hconst : (fun k : K ↦ L ((ξ k : ℂ) • τ k.val u)) = fun _ ↦ L u := by
      funext k
      rw [map_smul, hL k u, smul_smul]
      have h1 : (ξ k : ℂ) * (ξ⁻¹ k : ℂ) = 1 := by
        change (ξ k : ℂ) * ((ξ k)⁻¹ : Circle) = 1
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      rw [h1, one_smul]
    rw [hconst, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  let S : Submodule ℂ W := ⨆ ξ : PontryaginDual K, actionIsotype (τ.comp K.subtype) ξ⁻¹
  have hS_dense : Dense (S : Set W) := by
    have horth : S.topologicalClosureᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_bot]
      have hP0 (ξ : PontryaginDual K) : P ξ u = 0 := by
        have hmem : P ξ u ∈ S.topologicalClosure :=
          Submodule.le_topologicalClosure S
            (le_iSup (fun η : PontryaginDual K ↦ actionIsotype (τ.comp K.subtype) η⁻¹) ξ
              (hP_mem ξ u))
        have hin : inner ℂ (P ξ u) u = 0 := hu (P ξ u) hmem
        have hsq : inner ℂ (P ξ u) (P ξ u) = 0 := by
          calc inner ℂ (P ξ u) (P ξ u) = inner ℂ (P ξ (P ξ u)) u := hP_sa ξ (P ξ u) u
            _ = inner ℂ (P ξ u) u := by rw [hP_of_mem (hP_mem ξ u)]
            _ = 0 := hin
        exact inner_self_eq_zero.mp hsq
      let f (k : K) : ℂ := inner ℂ u (τ k.val u)
      have hf_cont : Continuous f := continuous_const.inner (hτ_cont u)
      have hf_mem : MemLp f 2 κ :=
        hf_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hf_zero : f =ᵐ[κ] 0 := by
        refine ae_eq_zero_of_character_integral_eq_zero κ hf_mem fun ξ ↦ ?_
        have h1 : ∫ k : K, star (ξ k : ℂ) * f k ∂κ = inner ℂ u (P ξ⁻¹ u) := by
          rw [hP_inner]
          refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
          dsimp only
          congr 1
          change (starRingEnd ℂ) (ξ k : ℂ) = ((ξ k)⁻¹ : Circle)
          exact (Circle.coe_inv_eq_conj (ξ k)).symm
        rw [h1, hP0 ξ⁻¹, inner_zero_right]
      have hfeq : f = 0 := Measure.eq_of_ae_eq hf_zero hf_cont continuous_const
      have h1 : f 1 = 0 := congrFun hfeq 1
      change inner ℂ u (τ (1 : G) u) = 0 at h1
      rw [map_one] at h1
      exact inner_self_eq_zero.mp h1
    have : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
    have hcl : S.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal S.topologicalClosure, horth]
      exact Submodule.bot_orthogonal_eq_top
    intro u
    change u ∈ (S.topologicalClosure : Set W)
    rw [hcl]
    trivial
  have hS_sub : (S : Set W) ⊆ {v : W | ∃ D : Finset (PontryaginDual K), v = ∑ ξ ∈ D, P ξ v} := by
    let M : Submodule ℂ W :=
      { carrier := {w | ∃ D : Finset (PontryaginDual K), w = ∑ ξ ∈ D, P ξ w}
        zero_mem' := ⟨∅, by simp⟩
        add_mem' := by
          rintro x y ⟨Dx, hx⟩ ⟨Dy, hy⟩
          refine ⟨Dx ∪ Dy, ?_⟩
          have hP_add (ξ : PontryaginDual K) : P ξ (x + y) = P ξ x + P ξ y := by
            simp only [P, map_add, smul_add]
            exact integral_add (hP_int ξ x) (hP_int ξ y)
          have hP_zero (w : W) (Dw : Finset (PontryaginDual K)) (hw : w = ∑ η ∈ Dw, P η w)
              {ξ : PontryaginDual K} (hξ : ξ ∉ Dw) : P ξ w = 0 := by
            have hin : inner ℂ (P ξ w) w = 0 := by
              conv_lhs => rhs; rw [hw]
              rw [inner_sum]
              refine Finset.sum_eq_zero fun η hη ↦
                hIso_orth (by intro h; subst h; exact hξ hη) (hP_mem ξ w) (hP_mem η w)
            have hsq : inner ℂ (P ξ w) (P ξ w) = 0 := by
              calc inner ℂ (P ξ w) (P ξ w) = inner ℂ (P ξ (P ξ w)) w := hP_sa ξ (P ξ w) w
                _ = inner ℂ (P ξ w) w := by rw [hP_of_mem (hP_mem ξ w)]
                _ = 0 := hin
            exact inner_self_eq_zero.mp hsq
          simp_rw [hP_add, Finset.sum_add_distrib]
          have h1 : ∑ ξ ∈ Dx ∪ Dy, P ξ x = ∑ ξ ∈ Dx, P ξ x :=
            (Finset.sum_subset Finset.subset_union_left fun ξ _ hξ ↦ hP_zero x Dx hx hξ).symm
          have h2 : ∑ ξ ∈ Dx ∪ Dy, P ξ y = ∑ ξ ∈ Dy, P ξ y :=
            (Finset.sum_subset Finset.subset_union_right fun ξ _ hξ ↦ hP_zero y Dy hy hξ).symm
          rw [h1, h2, ← hx, ← hy]
        smul_mem' := by
          rintro c x ⟨Dx, hx⟩
          refine ⟨Dx, ?_⟩
          have hP_smul (ξ : PontryaginDual K) : P ξ (c • x) = c • P ξ x := by
            simp only [P, map_smul, smul_comm (ξ _ : ℂ) c]
            exact integral_smul c _
          simp_rw [hP_smul, ← Finset.smul_sum, ← hx] }
    have hle : S ≤ M := by
      refine iSup_le fun ξ x hx ↦ ⟨{ξ}, ?_⟩
      simp [hP_of_mem hx]
    exact hle
  exact ⟨P, hP_mem, fun _ _ hu ↦ hP_of_mem hu, hP_sa, fun _ _ hne _ _ hu hv ↦ hIso_orth hne hu hv,
    hP_norm_sq_sum, hBessel, hFactor, hS_dense.mono hS_sub⟩

/-- Paper: Lemma 10.3.2.1, p. 576. For any choice of extending characters, one family
of homogeneous kernels gives the indicated bands and converges on each isotype. The
operators of all finite sums at a common index have norm at most two, and their strong
closure contains the identity. -/
theorem exists_singletonDecay_approximation (hm : IsModulation m) (hms : Surjective m)
    (b s : ℝ) (hs : 0 ≤ s)
    (χ : PontryaginDual m.toMonoidHom.ker → PontryaginDual G)
    (hχ : ∀ ξ (k : m.toMonoidHom.ker), χ ξ k = ξ k) :
    let W := CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) b b s
    let τ := hardySobolevTranslation μ m b b s le_rfl hs
    let A := (existsUnique_singletonDecay_lineAction μ m hm hms b s hs).exists.choose
    ∃ φ : ℕ → PontryaginDual m.toMonoidHom.ker → ModulatedExponentialDecay m {b},
      (range (fun p : ℕ × PontryaginDual m.toMonoidHom.ker ↦ φ p.1 p.2)).Countable ∧
      (∀ n ξ (k : m.toMonoidHom.ker) x, (φ n ξ).val ((k : G) * x) =
        (ξ k : ℂ) * (φ n ξ).val x) ∧
      (∀ n ξ, tsupport (lcaFourier μ (modulationWeight m b (φ n ξ).val)) ⊆
        modulatedFrequencyBand m (χ ξ) (-(n : ℝ)) n) ∧
      (∀ ξ, ∀ u : actionIsotype (τ.comp m.toMonoidHom.ker.subtype) ξ⁻¹,
        Tendsto (fun n ↦ A (φ n ξ) u.val) atTop (𝓝 u.val)) ∧
      (∀ n (D : Finset (PontryaginDual m.toMonoidHom.ker)), ‖A (∑ ξ ∈ D, φ n ξ)‖ ≤ 2) ∧
      (id : W → W) ∈ closure {T | ∃ (n : ℕ) (D : Finset (PontryaginDual m.toMonoidHom.ker)),
        T = ⇑(A (∑ ξ ∈ D, φ n ξ))} := by
  classical
  intro W τ A
  let K := m.toMonoidHom.ker
  have : Countable (PontryaginDual K) := countable_pontryaginDual_ker m hm χ hχ
  have hchar_eq (ξ : PontryaginDual K) :
      ((χ ξ)⁻¹).comp ⟨K.subtype, continuous_subtype_val⟩ = ξ⁻¹ := by
    apply PontryaginDual.ext
    intro k
    change ((χ ξ k.val)⁻¹ : Circle) = (ξ k)⁻¹
    rw [hχ ξ k]
  choose φ_raw hφ_raw using fun ξ : PontryaginDual K ↦
    exists_singletonDecay_isotype_approximation μ m hm hms b s hs (χ ξ)
  let φ (n : ℕ) (ξ : PontryaginDual K) : ModulatedExponentialDecay m {b} := φ_raw ξ n
  have hφ_norm (n : ℕ) (ξ : PontryaginDual K) : ‖A (φ n ξ)‖ ≤ 2 := (hφ_raw ξ).1 n
  have hφ_hom_inv (n : ℕ) (ξ : PontryaginDual K) (k : K) (x : G) :
      (φ n ξ).val ((k : G)⁻¹ * x) = (ξ⁻¹ k : ℂ) * (φ n ξ).val x := by
    have h := (hφ_raw ξ).2.1 n k x
    rw [hχ ξ k] at h
    rw [h]
    congr 1
    exact (Circle.coe_inv_eq_conj (ξ k)).symm
  have hφ_hom (n : ℕ) (ξ : PontryaginDual K) (k : K) (x : G) :
      (φ n ξ).val ((k : G) * x) = (ξ k : ℂ) * (φ n ξ).val x := by
    have h := hφ_hom_inv n ξ k⁻¹ x
    change (φ n ξ).val (((k : G)⁻¹)⁻¹ * x) = (((ξ k⁻¹)⁻¹ : Circle) : ℂ) * (φ n ξ).val x at h
    rw [inv_inv, map_inv, inv_inv] at h
    exact h
  have hφ_band (n : ℕ) (ξ : PontryaginDual K) :
      tsupport (lcaFourier μ (modulationWeight m b (φ n ξ).val)) ⊆
        modulatedFrequencyBand m (χ ξ) (-(n : ℝ)) n := (hφ_raw ξ).2.2.1 n
  have hφ_lim (ξ : PontryaginDual K) (u : actionIsotype (τ.comp K.subtype) ξ⁻¹) :
      Tendsto (fun n ↦ A (φ n ξ) u.val) atTop (𝓝 u.val) := by
    have hu' : u.val ∈ actionIsotype (τ.comp K.subtype)
        (((χ ξ)⁻¹).comp ⟨K.subtype, continuous_subtype_val⟩) := by
      rw [hchar_eq ξ]
      exact u.property
    exact (hφ_raw ξ).2.2.2 ⟨u.val, hu'⟩
  obtain ⟨P, hP_mem, hP_of_mem, hP_sa, hIso_orth, hP_norm_sq_sum, hBessel, hFactor, hS_dense⟩ :=
    exists_hardySobolev_ker_isotypic_projections μ m hm b s hs
  have hA_pettis := (existsUnique_singletonDecay_lineAction μ m hm hms b s hs).exists.choose_spec.1
  have hA_comm (n : ℕ) (ξ : PontryaginDual K) (k : K) (u : W) :
      τ k.val (A (φ n ξ) u) = (ξ⁻¹ k : ℂ) • A (φ n ξ) u ∧
      A (φ n ξ) (τ k.val u) = (ξ⁻¹ k : ℂ) • A (φ n ξ) u := by
    constructor
    · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro δ
      have h1 := eval_pettis_positive μ (hA_pettis (φ n ξ) u) (δ.comp (τ k.val))
      have h2 := eval_pettis_positive μ (hA_pettis (φ n ξ) u) δ
      rw [map_smul, h2]
      change (δ.comp (τ k.val)) (A (φ n ξ) u) = _
      rw [h1]
      have heq1 : (fun g ↦ (δ.comp (τ k.val)) ((φ n ξ).val g • τ g u)) =
          fun g ↦ (φ n ξ).val g * δ (τ (k.val * g) u) := by
        funext g
        simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, map_mul,
          mul_apply_eq_comp]
      rw [heq1, ← integral_mul_left_eq_self (μ := μ) _ k.val⁻¹, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only
      rw [hφ_hom_inv n ξ k g, mul_inv_cancel_left]
      simp [map_smul, mul_assoc]
      exact Or.inl rfl
    · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro δ
      have h1 := eval_pettis_positive μ (hA_pettis (φ n ξ) (τ k.val u)) δ
      have h2 := eval_pettis_positive μ (hA_pettis (φ n ξ) u) δ
      rw [map_smul, h1, h2]
      have heq1 : (fun g ↦ δ ((φ n ξ).val g • τ g (τ k.val u))) =
          fun g ↦ (φ n ξ).val g * δ (τ (k.val * g) u) := by
        funext g
        rw [map_smul, smul_eq_mul, ← mul_apply_eq_comp, ← map_mul, mul_comm g k.val]
      rw [heq1, ← integral_mul_left_eq_self (μ := μ) _ k.val⁻¹, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only
      rw [hφ_hom_inv n ξ k g, mul_inv_cancel_left]
      simp [map_smul, mul_assoc]
      exact Or.inl rfl
  have hA_mem (n : ℕ) (ξ : PontryaginDual K) (u : W) :
      A (φ n ξ) u ∈ actionIsotype (τ.comp K.subtype) ξ⁻¹ :=
    (mem_actionIsotype _ _ _).mpr fun k ↦ (hA_comm n ξ k u).1
  have hA_proj (n : ℕ) (ξ : PontryaginDual K) (u : W) :
      A (φ n ξ) (P ξ u) = A (φ n ξ) u :=
    hFactor (A (φ n ξ)) ξ (fun k v ↦ (hA_comm n ξ k v).2) u
  have hSum_norm (n : ℕ) (D : Finset (PontryaginDual K)) : ‖A (∑ ξ ∈ D, φ n ξ)‖ ≤ 2 := by
    refine (A (∑ ξ ∈ D, φ n ξ)).opNorm_le_bound (by norm_num) fun u ↦ ?_
    have hsq : ‖A (∑ ξ ∈ D, φ n ξ) u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply,
        hP_norm_sq_sum D (fun ξ ↦ A (φ n ξ) u) (fun ξ _ ↦ hA_mem n ξ u)]
      calc ∑ ξ ∈ D, ‖A (φ n ξ) u‖ ^ 2
          = ∑ ξ ∈ D, ‖A (φ n ξ) (P ξ u)‖ ^ 2 :=
            Finset.sum_congr rfl fun ξ _ ↦ by rw [hA_proj n ξ u]
        _ ≤ ∑ ξ ∈ D, (2 * ‖P ξ u‖) ^ 2 := by
            refine Finset.sum_le_sum fun ξ _ ↦ ?_
            have hb1 : ‖A (φ n ξ) (P ξ u)‖ ≤ 2 * ‖P ξ u‖ :=
              ((A (φ n ξ)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hφ_norm n ξ) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) hb1 2
        _ = 4 * ∑ ξ ∈ D, ‖P ξ u‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]; norm_num
        _ ≤ 4 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left (hBessel D u) (by norm_num)
        _ = (2 * ‖u‖) ^ 2 := by ring
    nlinarith [norm_nonneg (A (∑ ξ ∈ D, φ n ξ) u), norm_nonneg u]
  refine ⟨φ, Set.countable_range _, hφ_hom, hφ_band, hφ_lim, hSum_norm, ?_⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hU
  have hballs (u : W) : ∃ r > (0 : ℝ), Metric.ball u r ⊆ t u :=
    Metric.mem_nhds_iff.mp (ht u)
  choose r hr_pos hr_sub using hballs
  let F : Finset W := hIfin.toFinset
  have happrox (u : W) : ∃ v, (∃ Du : Finset (PontryaginDual K), v = ∑ ξ ∈ Du, P ξ v) ∧
      dist v u < r u / 4 := by
    obtain ⟨v, hvS, hdist⟩ :=
      Metric.mem_closure_iff.mp (hS_dense u) (r u / 4) (div_pos (hr_pos u) (by norm_num))
    exact ⟨v, hvS, by rwa [dist_comm]⟩
  choose v hvfin hvdist using happrox
  choose Du hDu using hvfin
  let D : Finset (PontryaginDual K) := F.biUnion Du
  have hP_zero_out (w : W) (Dw : Finset (PontryaginDual K)) (hw : w = ∑ η ∈ Dw, P η w)
      {ξ : PontryaginDual K} (hξ : ξ ∉ Dw) : P ξ w = 0 := by
    have hin : inner ℂ (P ξ w) w = 0 := by
      conv_lhs => rhs; rw [hw]
      rw [inner_sum]
      refine Finset.sum_eq_zero fun η hη ↦
        hIso_orth ξ η (by intro h; subst h; exact hξ hη) (P ξ w) (P η w) (hP_mem ξ w) (hP_mem η w)
    have hsq : inner ℂ (P ξ w) (P ξ w) = 0 := by
      calc inner ℂ (P ξ w) (P ξ w) = inner ℂ (P ξ (P ξ w)) w := hP_sa ξ (P ξ w) w
        _ = inner ℂ (P ξ w) w := by rw [hP_of_mem ξ (P ξ w) (hP_mem ξ w)]
        _ = 0 := hin
    exact inner_self_eq_zero.mp hsq
  have hv_sum (u : W) (hu : u ∈ F) : v u = ∑ ξ ∈ D, P ξ (v u) := by
    conv_lhs => rw [hDu u]
    exact Finset.sum_subset (Finset.subset_biUnion_of_mem Du hu) fun ξ _ hξ ↦
      hP_zero_out (v u) (Du u) (hDu u) hξ
  have hlim_v (u : W) (hu : u ∈ F) :
      Tendsto (fun n ↦ A (∑ ξ ∈ D, φ n ξ) (v u)) atTop (𝓝 (v u)) := by
    have heq (n : ℕ) : A (∑ ξ ∈ D, φ n ξ) (v u) = ∑ ξ ∈ D, A (φ n ξ) (P ξ (v u)) := by
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun ξ _ ↦ (hA_proj n ξ (v u)).symm
    simp_rw [heq]
    conv_rhs => rw [hv_sum u hu]
    clear heq hv_sum
    induction D using Finset.induction_on with
    | empty => simp
    | @insert ξ D' hξ ih =>
      simp_rw [Finset.sum_insert hξ]
      exact (hφ_lim ξ ⟨P ξ (v u), hP_mem ξ (v u)⟩).add ih
  have hev : ∀ᶠ n in atTop, ∀ u ∈ F, dist (A (∑ ξ ∈ D, φ n ξ) (v u)) (v u) < r u / 4 := by
    rw [eventually_all_finset]
    intro u hu
    exact (Metric.tendsto_nhds.mp (hlim_v u hu)) (r u / 4) (div_pos (hr_pos u) (by norm_num))
  obtain ⟨n, hn⟩ := hev.exists
  let T := A (∑ ξ ∈ D, φ n ξ)
  refine ⟨⇑T, hsub fun u hu ↦ ?_, n, D, rfl⟩
  have huF : u ∈ F := hIfin.mem_toFinset.mpr hu
  apply hr_sub u
  rw [Metric.mem_ball, dist_eq_norm]
  have hsplit : T u - u = T (u - v u) + (T (v u) - v u) + (v u - u) := by
    rw [map_sub]
    abel
  have h1 : ‖T (u - v u)‖ ≤ 2 * ‖u - v u‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hSum_norm n D) (norm_nonneg _))
  have h2 : ‖u - v u‖ < r u / 4 := by
    rw [← dist_eq_norm, dist_comm]
    exact hvdist u
  have h3 : ‖v u - u‖ < r u / 4 := by
    rw [← dist_eq_norm]
    exact hvdist u
  have h4 : ‖T (v u) - v u‖ < r u / 4 := by
    rw [← dist_eq_norm]
    exact hn u huF
  have htri : ‖T u - u‖ ≤ ‖T (u - v u)‖ + ‖T (v u) - v u‖ + ‖v u - u‖ := by
    rw [hsplit]
    linarith [norm_add_le (T (u - v u) + (T (v u) - v u)) (v u - u),
      norm_add_le (T (u - v u)) (T (v u) - v u)]
  linarith

local instance instDualMeasurableSpaceSec3 : MeasurableSpace (PontryaginDual G) := borel _

variable (ν : Measure (PontryaginDual G)) (hν : IsLCAPlancherelMeasure μ ν)

set_option quotPrecheck false in
local notation "Fourier" => (lcaFourier_unitary μ ν hν).exists.choose

/-- Extend a real Schwartz profile by zero from an open real line in a group
whose trivial subgroup is good. This is one elementary Schwartz stage. -/
private theorem schwartz_open_line {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    (L : Subgroup H) (ho : IsOpen (L : Set H)) (hgood : IsBruhatGoodSubgroup (⊥ : Subgroup H))
    (e : Multiplicative ℝ ≃ₜ* L) (f : 𝓢(ℝ, ℂ)) :
    ∃ v : SchwartzBruhat H, (∀ t : ℝ, v ((e (Multiplicative.ofAdd t)).val) = f t) ∧
      ∀ g ∉ L, v g = 0 := by
  let a : BruhatStructuralPair H := ⟨(L, OrderDual.toDual ⊥), ho,
    isCompactlyGeneratedGroup_of_continuousMulEquiv e isCompactlyGeneratedGroup_real, hgood, bot_le⟩
  let p := (QuotientGroup.mk' _ : L →* a.quotient)
  have hp : IsOpenQuotientMap p := QuotientGroup.isOpenQuotientMap_mk
  have hinj : Injective p := (MonoidHom.ker_eq_bot_iff p).mp (le_antisymm (fun x hx ↦ by
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    exact (a.quotient_mk_eq_one x).mp hx) bot_le)
  let q := (MulEquiv.ofBijective p ⟨hinj, hp.surjective⟩).toContinuousMulEquiv
    (fun _ ↦ hp.isQuotientMap.isOpen_preimage)
  let : Unique ((Fin 0 → AddCircle (1 : ℝ)) × (Fin 0 → ℤ) × PUnit) := uniqueOfSubsingleton 0
  let line := (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let l : Multiplicative (ElementaryLieGroup 1 0 0 PUnit) ≃ₜ* Multiplicative ℝ :=
    ContinuousMulEquiv.mk' ((Homeomorph.prodUnique _ _).trans line.toHomeomorph)
      (fun x y ↦ line.map_add x.toAdd.1 y.toAdd.1)
  let E : ElementaryLCAPresentation a.quotient := ⟨1, 0, 0, PUnit, q.symm.trans (e.symm.trans l.symm)⟩
  let u := elementarySchwartz_line_equiv.choose (schwartzChangeVariable ℂ line f)
  refine ⟨schwartzBruhatStageInclusion a E u, fun t ↦ ?_, fun g hg ↦ ?_⟩
  · rw [schwartzBruhatStageInclusion_apply, schwartzBruhatStageRealization_apply,
      dite_eq_left (e (Multiplicative.ofAdd t)).property, elementarySchwartz_line_equiv.choose_spec]
    apply congrArg f
    change (l (l.symm (e.symm (q.symm (q (e (Multiplicative.ofAdd t))))))).toAdd = t
    rw [q.symm_apply_apply, e.symm_apply_apply, l.apply_symm_apply]
    rfl
  · rw [schwartzBruhatStageInclusion_apply, schwartzBruhatStageRealization_apply, dite_eq_right hg]

/-- Compact generation on the original group makes the trivial subgroup of the dual good. -/
private theorem good_bot_dual_of_compactlyGenerated (hG : IsCompactlyGeneratedGroup G) :
    IsBruhatGoodSubgroup (⊥ : Subgroup (PontryaginDual G)) := by
  obtain ⟨b, _⟩ := pontryaginDual_bidual (G := G)
  let H := PontryaginDual (PontryaginDual G)
  let topE : H ≃ₜ* (⊤ : Subgroup H) :=
    ⟨Subgroup.topEquiv.symm, continuous_id.subtype_mk _, continuous_subtype_val⟩
  have ht : lcaAnnihilator (⊥ : Subgroup (PontryaginDual G)) = ⊤ := by
    refine eq_top_iff.mpr fun χ _ ↦ (mem_lcaAnnihilator_iff _ _).mpr fun k ↦ ?_
    rw [Subgroup.mem_bot.mp k.2, map_one]
  refine ⟨by simpa only [Subgroup.coe_bot] using isClosed_singleton, ?_, ?_⟩
  · rw [ht, Subgroup.coe_top]
    exact isOpen_univ
  · rw [ht]
    exact isCompactlyGeneratedGroup_of_continuousMulEquiv (b.trans topE) hG

/-- The frequency band is the compact image of a real interval in the translate
of the annihilator of the kernel. -/
private theorem frequencyBand_eq_image (χ : PontryaginDual G)
    (e : Multiplicative ℝ ≃ₜ* lcaAnnihilator m.toMonoidHom.ker)
    (he : ∀ (t : ℝ) g, (e (Multiplicative.ofAdd t)).val g = Circle.exp (t * Real.log ((m g).val : ℝ)))
    (α β : ℝ) : modulatedFrequencyBand m χ α β =
      (fun t : ℝ ↦ χ * (e (Multiplicative.ofAdd t)).val) '' Icc α β := by
  ext ψ
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, ht, PontryaginDual.ext fun g ↦ (congrArg (χ g * ·) (he t g)).trans (hp g).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, fun g ↦ congrArg (χ g * ·) (he t g)⟩

/-- A smooth bump on the real frequency line, extended by zero and translated
by the starting character, gives a Schwartz cutoff on the full dual. -/
private theorem schwartz_frequency_cutoff (hm : IsModulation m) (hms : Surjective m)
    (χ : PontryaginDual G) (α β ε : ℝ) (hε : 0 < ε) (hband : α + ε < β - ε) :
    ∃ v : SchwartzBruhat (PontryaginDual G),
      tsupport (v : PontryaginDual G → ℂ) ⊆ modulatedFrequencyBand m χ α β ∧
      EqOn (v : PontryaginDual G → ℂ) 1 (modulatedFrequencyBand m χ (α + ε) (β - ε)) := by
  let L := lcaAnnihilator m.toMonoidHom.ker
  obtain ⟨e, he⟩ := exists_frequency_line m hm hms
  let center := (α + β) / 2
  let radius := (β - α) / 2
  let B : ContDiffBump center := ⟨radius - ε, radius, by dsimp [radius]; linarith, by linarith⟩
  let b := fun t : ℝ ↦ (B t : ℂ)
  let f : 𝓢(ℝ, ℂ) := (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp B.contDiff)
  obtain ⟨v, hv, hzero⟩ := schwartz_open_line L (isOpen_lcaAnnihilator _ hm.isCompact_ker)
    (good_bot_dual_of_compactlyGenerated (compactlyGenerated_of_surjective_modulation m hm hms)) e f
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual G) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap G Circle).secondCountableTopology
  let V := schwartzBruhatTranslationAction (G := PontryaginDual G) χ v
  let k (t : ℝ) := χ * (e (Multiplicative.ofAdd t)).val
  have hk : Continuous k := continuous_const.mul (continuous_subtype_val.comp e.continuous)
  have hvk (t : ℝ) : V (k t) = b t := by
    rw [show V (k t) = v (χ⁻¹ * k t) from schwartzBruhatTranslationAction_apply ..]
    change v (χ⁻¹ * (χ * _)) = _
    rw [inv_mul_cancel_left]
    exact hv t
  have him (a b : ℝ) : modulatedFrequencyBand m χ a b = k '' Icc a b :=
    frequencyBand_eq_image m χ e he a b
  refine ⟨V, ?_, ?_⟩
  · rw [him]
    apply closure_minimal _ (isCompact_Icc.image hk).isClosed
    intro ψ hψ
    have hmL : χ⁻¹ * ψ ∈ L := by
      by_contra h
      exact hψ ((schwartzBruhatTranslationAction_apply χ ψ v).trans (hzero _ h))
    let t := (e.symm ⟨_, hmL⟩).toAdd
    have ht : k t = ψ := by
      change χ * (e (e.symm ⟨_, hmL⟩)).val = ψ
      rw [e.apply_symm_apply, mul_inv_cancel_left]
    have hsupp : t ∈ support B := fun h ↦ hψ (by rw [← ht, hvk]; exact congrArg Complex.ofReal h)
    rw [B.support_eq, Metric.mem_ball, Real.dist_eq] at hsupp
    obtain ⟨h1, h2⟩ := abs_lt.mp hsupp
    change -radius < t - center at h1
    change t - center < radius at h2
    refine ⟨t, ⟨?_, ?_⟩, ht⟩ <;> dsimp [center, radius] at h1 h2 <;> linarith
  · rw [him]
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    rw [hvk]
    change (B t : ℂ) = 1
    exact_mod_cast (B.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(radius - ε) ≤ t - center ∧ t - center ≤ radius - ε
      dsimp [center, radius]
      constructor <;> linarith) : B t = 1)

/-- An ordinary Schwartz–Bruhat function belongs to every nonnegative
logarithmically weighted L² space. -/
private theorem schwartz_mem_modulatedSobolev (f : SchwartzBruhat G) (s : ℝ) (hs : 0 ≤ s) :
    MemLp (f : G → ℂ) 2 (sobolevMeasure μ (modulatedSobolevWeight m) s) := by
  apply schwartzBruhat_memLp_two_of_integrable
  let t (x : G) := Real.log ((m x).val : ℝ)
  let d (x : G) := (1 + |t x| ^ 2) ^ (s / 2)
  have hd : Continuous d := (continuous_const.add ((continuous_logModule' m).abs.pow 2)).rpow_const
    fun x ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + |t x| ^ 2))
  have hp (x) : 0 ≤ d x := Real.rpow_nonneg (by positivity) _
  change Integrable (f : G → ℂ) (μ.withDensity fun x ↦ ENNReal.ofReal (d x))
  apply (integrable_withDensity_iff_integrable_smul' hd.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
  apply (integrable_schwartz_log_weight μ m f s).mono'
  · exact (hd.measurable.ennreal_ofReal.ennreal_toReal.smul (continuous_schwartzBruhat f).measurable).aestronglyMeasurable
  · refine .of_forall fun x ↦ ?_
    change ‖(ENNReal.ofReal (d x)).toReal • f x‖ ≤ _
    rw [norm_smul, ENNReal.toReal_ofReal (hp x), Real.norm_of_nonneg (hp x), mul_comm (d x)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      d x ≤ ((1 + |t x|) ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg (t x)]) (by linarith)
      _ = _ := by rw [← Real.rpow_natCast (1 + |t x|) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring

/-- Schwartz–Bruhat functions are square-integrable with every nonnegative power of the
logarithmic Sobolev weight of a modulation. -/
theorem SchwartzBruhat.memLp_modulatedSobolev (f : SchwartzBruhat G) (s : ℝ) (hs : 0 ≤ s) :
    MemLp (f : G → ℂ) 2 (sobolevMeasure μ (modulatedSobolevWeight m) s) :=
  schwartz_mem_modulatedSobolev μ m f s hs

/-- Paper: Corollary 10.3.2.3(1), p. 578. There is a Sobolev function whose
Fourier transform has a smooth representative supported in the outer frequency band
and equal to one in the inner band. -/
theorem exists_modulatedSobolev_fourierCutoff
    (_hm : IsModulation m) (_hms : Surjective m)
    (s : ℝ) (_hs : 0 ≤ s) (χ : PontryaginDual G) (α β ε : ℝ)
    (_hαβ : α < β) (_hε : 0 < ε) (_hband : α + ε < β - ε) :
    ∃ (u : Lp ℂ 2 μ) (v : PontryaginDual G → ℂ),
      MemLp (u : G → ℂ) 2 (sobolevMeasure μ (modulatedSobolevWeight m) s) ∧
      (Fourier u : PontryaginDual G → ℂ) =ᵐ[ν] v ∧
      IsBruhatSmooth v ∧ tsupport v ⊆ modulatedFrequencyBand m χ α β ∧
      EqOn v 1 (modulatedFrequencyBand m χ (α + ε) (β - ε)) := by
  obtain ⟨v, hvs, hvone⟩ := schwartz_frequency_cutoff m _hm _hms χ α β ε _hε _hband
  let F := (schwartzBruhat_fourier_equiv μ).choose
  have hF := (schwartzBruhat_fourier_equiv μ).choose_spec
  let f := F.symm v
  have hi := (hF f).1
  have h₂ := schwartzBruhat_memLp_two_of_integrable f hi
  have hmem := schwartz_mem_modulatedSobolev μ m f s _hs
  refine ⟨h₂.toLp f, v, hmem.ae_eq ((withDensity_absolutelyContinuous μ _).ae_eq h₂.coeFn_toLp.symm), ?_,
    schwartzBruhat_isBruhatSmooth v, hvs, hvone⟩
  apply ((lcaFourier_unitary μ ν hν).exists.choose_spec _ hi h₂).trans
  exact .of_forall fun ψ ↦ ((hF f).2 ψ).symm.trans
    (congrArg (fun z : SchwartzBruhat (PontryaginDual G) ↦ z ψ) (F.apply_symm_apply v))

/-- Forgetting a larger measure preserves representatives in the smaller L² space. -/
private theorem exists_L2_restriction {X : Type*} [MeasurableSpace X] (ν μ : Measure X) (h : μ ≤ ν) :
    ∃ J : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, ∀ u, (J u : X → ℂ) =ᵐ[μ] (u : X → ℂ) := by
  have hle : μ ≤ (1 : ℝ≥0∞) • ν := by simpa only [one_smul] using h
  let L := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.one_ne_top hle
  have hL (u : Lp ℂ 2 ν) := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℂ) ENNReal.one_ne_top hle u
  refine ⟨{ toFun := L, map_add' := L.map_add, map_smul' := ?_, cont := L.continuous }, hL⟩
  intro c u
  exact Lp.ext ((hL (c • u)).trans (Filter.EventuallyEq.trans (ae_mono h (Lp.coeFn_smul c u))
    (((hL u).symm.fun_comp (c • ·)).trans (Lp.coeFn_smul c (L u)).symm)))

/-- An integrable kernel acting by a Pettis integral on a weighted space gives
ordinary Haar convolution after passage to unweighted L². -/
private theorem pettis_convolution_haar_L2 {w : Measure G}
    (J : Lp ℂ 2 w →L[ℂ] Lp ℂ 2 μ) (hJ : ∀ u, (J u : G → ℂ) =ᵐ[μ] (u : G → ℂ))
    (τ : G →* (Lp ℂ 2 w →L[ℂ] Lp ℂ 2 w))
    (hτ : ∀ g u, (τ g u : G → ℂ) =ᵐ[μ] fun x ↦ u (g⁻¹ * x))
    (hcτ : Continuous (fun z : G × Lp ℂ 2 w ↦ τ z.1 z.2))
    (φ : G → ℂ) (hφ : Integrable φ μ) (u v : Lp ℂ 2 w)
    (hv : HasPettisIntegral (.positive μ) (fun g ↦ φ g • τ g u) v) :
    (J v : G → ℂ) =ᵐ[μ] lcaConvolution μ φ u := by
  let O (g : G) := J (τ g u)
  have hO : Continuous O := J.continuous.comp (hcτ.comp (Continuous.prodMk_left u))
  have hrep (g : G) : (O g : G → ℂ) =ᵐ[μ] fun x ↦ u (g⁻¹ * x) := (hJ _).trans (hτ g u)
  have hnorm (g : G) : ‖O g‖ = ‖J u‖ := by
    let T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (fun x : G ↦ g⁻¹ * x) (measurePreserving_mul_left μ g⁻¹)
    have heq : O g = T (J u) := by
      apply Lp.ext
      exact (hrep g).trans (((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
        (hJ u).symm).trans (Lp.coeFn_compMeasurePreserving (J u) (measurePreserving_mul_left μ g⁻¹)).symm)
    exact heq ▸ T.norm_map _
  have hi : Integrable (fun g ↦ φ g • O g) μ := by
    apply (hφ.norm.mul_const ‖J u‖).mono' (hφ.1.smul hO.aestronglyMeasurable)
    exact .of_forall fun g ↦ by change ‖φ g • O g‖ ≤ _; rw [norm_smul, hnorm]
  have heq : J v = ∫ g, φ g • O g ∂μ := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
    intro δ
    calc
      δ (J v) = ∫ g, (δ.comp J) (φ g • τ g u) ∂μ := eval_pettis_positive μ hv (δ.comp J)
      _ = ∫ g, δ (φ g • O g) ∂μ := integral_congr_ae (.of_forall fun g ↦ by simp [O])
      _ = δ _ := (eval_pettis_positive μ (Integrable.hasPettisIntegral hi) δ).symm
  rw [heq]
  apply (integral_L2_representative hi (f := fun z : G × G ↦ φ z.1 * u (z.1⁻¹ * z.2)) ?_ ?_).mono
    (fun x hx ↦ hx.2)
  · exact hφ.1.comp_fst.mul ((Lp.stronglyMeasurable u).comp_measurable
      (measurable_fst.inv.mul measurable_snd)).aestronglyMeasurable
  · refine .of_forall fun g ↦ ?_
    filter_upwards [Lp.coeFn_smul (φ g) (O g), hrep g] with x hx hx'
    rw [hx, Pi.smul_apply, hx', smul_eq_mul]

/-- Paper: Corollary 10.3.2.3(2), p. 578. Functions whose Plancherel transform has
a compactly supported representative are dense in the logarithmically weighted Sobolev norm.
Deviation: A Haar L² class sharing the weighted class's representative is made explicit. -/
theorem dense_modulatedSobolev_fourierCompactSupport
    (_hm : IsModulation m) (_hms : Surjective m) (s : ℝ) (_hs : 0 ≤ s) :
    Dense {f : ModulatedSobolev m μ s | ∃ (u : Lp ℂ 2 μ) (v : PontryaginDual G → ℂ),
      (u : G → ℂ) =ᵐ[μ] (f : G → ℂ) ∧
      (Fourier u : PontryaginDual G → ℂ) =ᵐ[ν] v ∧ HasCompactSupport v} := by
  classical
  let w := μ.withDensity fun x ↦ ENNReal.ofReal
    (intervalSobolevDensity 0 0 s (Real.log ((m x).val : ℝ)))
  have hw : w = sobolevMeasure μ (modulatedSobolevWeight m) s := intervalSobolev_zero_eq_sobolevMeasure ..
  change Dense {f : Lp ℂ 2 (sobolevMeasure μ (modulatedSobolevWeight m) s) |
    ∃ (u : Lp ℂ 2 μ) (v : PontryaginDual G → ℂ), (u : G → ℂ) =ᵐ[μ] (f : G → ℂ) ∧
      (Fourier u : PontryaginDual G → ℂ) =ᵐ[ν] v ∧ HasCompactSupport v}
  rw [← hw]
  have hle : μ ≤ w := by
    calc
      μ = μ.withDensity 1 := withDensity_one.symm
      _ ≤ _ := withDensity_mono (.of_forall fun x ↦ by
        change 1 ≤ ENNReal.ofReal (intervalSobolevDensity 0 0 s _)
        rw [ENNReal.one_le_ofReal]
        simpa [intervalSobolevDensity] using Real.one_le_rpow
          (le_add_of_nonneg_right (sq_nonneg _)) (by linarith : 0 ≤ s / 2))
  obtain ⟨J, hJ⟩ := exists_L2_restriction w μ hle
  let τ := hardySobolevTranslation μ m 0 0 s le_rfl _hs
  let A := (existsUnique_singletonDecay_lineAction μ m _hm _hms 0 s _hs).exists.choose
  have hA := (existsUnique_singletonDecay_lineAction μ m _hm _hms 0 s _hs).exists.choose_spec.1
  let approx := exists_singletonDecay_approximation_prev μ m _hm _hms 0 s _hs
  let φ := approx.choose
  have hφ := approx.choose_spec
  have htw (n : ℕ) : modulationWeight m 0 (φ n).val = (φ n).val := by
    funext x
    simp [modulationWeight]
  have hkernel (n : ℕ) : Integrable (φ n).val μ := by
    let ψ := modulatedExponentialDecayTwist m {(0 : ℝ)} ⟨0, rfl⟩ (φ n)
    have ht : (ψ : G → ℂ) = (φ n).val := htw n
    rw [← ht]
    exact ((schwartzBruhat_fourier_equiv μ).choose_spec ψ).1
  have hψ (n : ℕ) : HasCompactSupport (lcaFourier μ (φ n).val) := htw n ▸ ((hφ.1 n).2)
  let D := {u : Lp ℂ 2 w | Integrable (u : G → ℂ) μ}
  have hD : Dense D := by
    have : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal
      ((continuous_intervalSobolevDensity 0 0 s).comp (continuous_logModule' m))
    intro u
    apply EMetric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r, hr, hlt⟩ := exists_between hε
    obtain ⟨f, hc, he, hf, hm⟩ := (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by simp) hr.ne'
    refine ⟨hm.toLp f, (hf.integrable_of_hasCompactSupport hc).congr (ae_mono hle hm.coeFn_toLp.symm), ?_⟩
    rw [Lp.edist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub hm.coeFn_toLp)]
    exact he.trans_lt hlt
  apply Dense.of_closure (hD.mono ?_)
  intro u hu
  apply mem_closure_of_tendsto (hφ.2 u)
  refine .of_forall fun n ↦ ?_
  let v := A (φ n) u
  let f := lcaConvolution μ (φ n).val u
  have hv : (J v : G → ℂ) =ᵐ[μ] f := pettis_convolution_haar_L2 μ J hJ τ
    (hardySobolevTranslation_apply μ m 0 0 s le_rfl _hs)
    (exists_hardySobolevTranslation μ m 0 0 s le_rfl _hs).choose_spec.2
    _ (hkernel n) u v (hA (φ n) u)
  have hf : MemLp f 2 μ := (Lp.memLp (J v)).ae_eq hv
  have heq : J v = hf.toLp f := Lp.ext (hv.trans hf.coeFn_toLp.symm)
  refine ⟨J v, lcaFourier μ f, hJ v, heq ▸
    (lcaFourier_unitary μ ν hν).exists.choose_spec f (lcaConvolution_integrable μ (hkernel n) hu).2.1 hf, ?_⟩
  rw [show lcaFourier μ f = _ from lcaFourier_convolution μ (hkernel n) hu]
  exact (hψ n).mul_right

section StripJets

variable (hm : IsModulation m) (χ : PontryaginDual G) (hms : Surjective m)
include hms

set_option quotPrecheck false in
local notation "logMod" => (fun x ↦ Real.log ((m x).val : ℝ))
set_option quotPrecheck false in
local notation "component" => (fun (f : ModulatedExponentialDecay m univ) (z : ℂ) ↦
  modulatedFourierMellin m univ hm (canonicalModulatedHaar m hm) f
    ⟨quasiCharacterNormTwist m.toMonoidHom m.continuous
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z, mem_univ _⟩)

/-- The log-module sends canonical modulated Haar measure to Lebesgue measure on `ℝ`. -/
private theorem canonicalModulatedHaar_log_preserving :
    MeasurePreserving logMod (canonicalModulatedHaar m hm) volume := by
  obtain ⟨τ, hτ⟩ := exists_fullModulationSection m hm hms
  let K := m.toMonoidHom.ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let μ₁ : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  have : IsProbabilityMeasure μ₁ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  have hcan := canonicalModulatedHaar_eq_map_prod m hm τ hτ μ₁ Measure.haarMeasure_self
  have hL : Continuous logMod := continuous_logModule' m
  refine ⟨hL.measurable, ?_⟩
  rw [hcan, Measure.map_map hL.measurable (by fun_prop)]
  have hcomp : logMod ∘ (fun z : K × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) =
      (fun t : ℝ≥0ˣ ↦ Real.log (t.val : ℝ)) ∘ Prod.snd := by
    funext ⟨k, t⟩
    simp only [comp_apply, map_mul, show m (k : G) = 1 from k.property, one_mul, hτ t]
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun t : ℝ≥0ˣ ↦ Real.log (t.val : ℝ))
    measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  let e (x : ℝ) := Units.mk0 (Real.exp x).toNNReal (by positivity)
  have he : Measurable e :=
    measurable_comap_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp).measurable
  change (volume.map e).map (fun t : ℝ≥0ˣ ↦ Real.log (t.val : ℝ)) = volume
  rw [Measure.map_map (by fun_prop) he]
  have hid : (fun t : ℝ≥0ˣ ↦ Real.log (t.val : ℝ)) ∘ e = id := by
    funext x
    simp only [comp_apply, id_eq, e, Units.val_mk0, Real.coe_toNNReal _ (Real.exp_pos x).le,
      Real.log_exp]
  rw [hid, Measure.map_id]

omit hms in
/-- Integral representation of the `χ`-Mellin component in exponential coordinates. -/
private theorem component_eq_integral (f : ModulatedExponentialDecay m univ) (z : ℂ) :
    component f z =
      ∫ g, f.val g * (χ g : ℂ) * Complex.exp (z * (logMod g : ℂ)) ∂canonicalModulatedHaar m hm := by
  have : (canonicalModulatedHaar m hm).IsHaarMeasure :=
    (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  dsimp only
  rw [modulatedFourierMellin_apply]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  have hpos : (0 : ℝ) < ((m g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt (m g))
  change f.val g * ((χ g : ℂ) * (((m g).val : ℝ) : ℂ) ^ z) =
    f.val g * (χ g : ℂ) * Complex.exp (z * (logMod g : ℂ))
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm _ z, mul_assoc]

omit hms in
/-- Every globally exponentially decaying function is integrable against every real power of `m`. -/
private theorem decay_norm_mul_exp_integrable (f : ModulatedExponentialDecay m univ) (σ : ℝ) :
    Integrable (fun g ↦ ‖f.val g‖ * Real.exp (σ * logMod g)) (canonicalModulatedHaar m hm) := by
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let T : SchwartzBruhat G := modulatedExponentialDecayTwist m univ ⟨σ, mem_univ _⟩ f
  have hT : Integrable (fun g ↦ ‖T g‖) ν := ((schwartzBruhat_fourier_equiv ν).choose_spec T).1.norm
  refine hT.congr (ae_of_all _ fun g ↦ ?_)
  have hpos : (0 : ℝ) < ((m g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt (m g))
  change ‖((((m g).val : ℝ) ^ σ : ℝ) : ℂ) * f.val g‖ = ‖f.val g‖ * Real.exp (σ * Real.log ((m g).val : ℝ))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.rpow_def_of_pos hpos, mul_comm (Real.log _), mul_comm]

omit hms in
/-- Underlying functions in `ModulatedExponentialDecay` are a.e. strongly measurable. -/
private theorem aestronglyMeasurable_decay_val (f : ModulatedExponentialDecay m univ) :
    AEStronglyMeasurable f.val (canonicalModulatedHaar m hm) := by
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let T : SchwartzBruhat G := modulatedExponentialDecayTwist m univ ⟨0, mem_univ _⟩ f
  have hT : Integrable (fun g ↦ T g) ν := ((schwartzBruhat_fourier_equiv ν).choose_spec T).1
  refine hT.aestronglyMeasurable.congr (ae_of_all _ fun g ↦ ?_)
  change ((((m g).val : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) * f.val g = f.val g
  simp

omit hms in
/-- Each `χ`-Mellin component of a globally decaying function is entire, with iterated
derivatives given by differentiating under the integral sign. -/
private theorem component_hasDerivAt_and_iteratedDeriv (f : ModulatedExponentialDecay m univ) :
    AnalyticOnNhd ℂ (component f) univ ∧
      ∀ (k : ℕ) (z : ℂ),
        Integrable (fun g ↦ f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k *
          Complex.exp (z * (logMod g : ℂ))) (canonicalModulatedHaar m hm) ∧
        iteratedDeriv k (component f) z =
          ∫ g, f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k *
            Complex.exp (z * (logMod g : ℂ)) ∂canonicalModulatedHaar m hm := by
  let ν := canonicalModulatedHaar m hm
  have hL : Continuous logMod := continuous_logModule' m
  have hfmeas : AEStronglyMeasurable f.val ν := aestronglyMeasurable_decay_val m hm f
  have hstep : ∀ (k : ℕ) (z : ℂ),
      Integrable (fun g ↦ f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k *
        Complex.exp (z * (logMod g : ℂ))) ν ∧
      HasDerivAt (fun w : ℂ ↦ ∫ g, f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k *
        Complex.exp (w * (logMod g : ℂ)) ∂ν)
        (∫ g, f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ (k + 1) *
          Complex.exp (z * (logMod g : ℂ)) ∂ν) z := by
    intro k z
    have hpow_le (n : ℕ) (t : ℝ) : |t| ^ n ≤ (n.factorial : ℝ) * Real.exp |t| := by
      have h := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) n
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp h |>.trans_eq (mul_comm _ _)
    have hexp_le (z₀ w : ℂ) (hw : w ∈ Metric.ball z₀ 1) (t : ℝ) :
        Real.exp (w.re * t + |t|) ≤ Real.exp ((z₀.re + 2) * t) + Real.exp ((z₀.re - 2) * t) := by
      have hw' : |w.re - z₀.re| ≤ 1 := by
        have h1 : ‖w - z₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
        have h2 := Complex.abs_re_le_norm (w - z₀)
        simpa only [Complex.sub_re] using h2.trans h1.le
      obtain ⟨hlo, hhi⟩ := abs_le.mp hw'
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
        nlinarith
      · rw [abs_of_nonpos ht]
        refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
        nlinarith
    have hint_at (n : ℕ) (w : ℂ) :
        Integrable (fun g ↦ f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ n *
          Complex.exp (w * (logMod g : ℂ))) ν := by
      have hdom : Integrable (fun g ↦ (n.factorial : ℝ) *
          (‖f.val g‖ * Real.exp ((w.re + 2) * logMod g) +
           ‖f.val g‖ * Real.exp ((w.re - 2) * logMod g))) ν :=
        ((decay_norm_mul_exp_integrable m hm f (w.re + 2)).add
          (decay_norm_mul_exp_integrable m hm f (w.re - 2))).const_mul _
      have hfac_cont : Continuous (fun g ↦ (χ g : ℂ) * (logMod g : ℂ) ^ n *
          Complex.exp (w * (logMod g : ℂ))) :=
        ((continuous_subtype_val.comp χ.continuous).mul ((Complex.continuous_ofReal.comp hL).pow n)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hL)))
      have hmeas : AEStronglyMeasurable (fun g ↦ f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ n *
          Complex.exp (w * (logMod g : ℂ))) ν := by
        refine (hfmeas.mul hfac_cont.aestronglyMeasurable).congr (ae_of_all _ fun g ↦ ?_)
        dsimp only [Pi.mul_apply]
        ring
      refine hdom.mono' hmeas (ae_of_all _ fun g ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp, show (w * (logMod g : ℂ)).re = w.re * logMod g by simp]
      calc ‖f.val g‖ * |logMod g| ^ n * Real.exp (w.re * logMod g)
          ≤ ‖f.val g‖ * ((n.factorial : ℝ) * Real.exp |logMod g|) * Real.exp (w.re * logMod g) := by
            gcongr; exact hpow_le n (logMod g)
        _ = (n.factorial : ℝ) * (‖f.val g‖ * Real.exp (w.re * logMod g + |logMod g|)) := by
            rw [Real.exp_add]; ring
        _ ≤ (n.factorial : ℝ) * (‖f.val g‖ * (Real.exp ((w.re + 2) * logMod g) +
            Real.exp ((w.re - 2) * logMod g))) := by
            gcongr
            exact hexp_le w w (Metric.mem_ball_self zero_lt_one) (logMod g)
        _ = _ := by ring
    let bound (g : G) : ℝ := ((k + 1).factorial : ℝ) *
      (‖f.val g‖ * Real.exp ((z.re + 2) * logMod g) +
       ‖f.val g‖ * Real.exp ((z.re - 2) * logMod g))
    have hbound_int : Integrable bound ν :=
      ((decay_norm_mul_exp_integrable m hm f (z.re + 2)).add
        (decay_norm_mul_exp_integrable m hm f (z.re - 2))).const_mul _
    refine ⟨hint_at k z, ?_⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (bound := bound)
      (F := fun w g ↦ f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k * Complex.exp (w * (logMod g : ℂ)))
      (F' := fun w g ↦ f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ (k + 1) * Complex.exp (w * (logMod g : ℂ)))
      (Metric.ball_mem_nhds z zero_lt_one)
      (.of_forall fun w ↦ (hint_at k w).aestronglyMeasurable)
      (hint_at k z)
      (hint_at (k + 1) z).aestronglyMeasurable
      (ae_of_all _ fun g w hw ↦ ?_) hbound_int
      (ae_of_all _ fun g w _ ↦ ?_)).2
    · rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp, show (w * (logMod g : ℂ)).re = w.re * logMod g by simp]
      calc ‖f.val g‖ * |logMod g| ^ (k + 1) * Real.exp (w.re * logMod g)
          ≤ ‖f.val g‖ * (((k + 1).factorial : ℝ) * Real.exp |logMod g|) *
              Real.exp (w.re * logMod g) := by
            gcongr; exact hpow_le (k + 1) (logMod g)
        _ = ((k + 1).factorial : ℝ) * (‖f.val g‖ * Real.exp (w.re * logMod g + |logMod g|)) := by
            rw [Real.exp_add]; ring
        _ ≤ ((k + 1).factorial : ℝ) * (‖f.val g‖ * (Real.exp ((z.re + 2) * logMod g) +
            Real.exp ((z.re - 2) * logMod g))) := by
            gcongr; exact hexp_le z w hw (logMod g)
        _ = bound g := by dsimp [bound]; ring
    · have h1 := (((hasDerivAt_id w).mul_const (logMod g : ℂ)).cexp).const_mul
        (f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k)
      refine h1.congr_deriv ?_
      simp only [id_eq, one_mul, pow_succ]
      ring
  have hiter : ∀ k : ℕ, iteratedDeriv k (component f) =
      fun z ↦ ∫ g, f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k *
        Complex.exp (z * (logMod g : ℂ)) ∂ν := by
    intro k
    induction k with
    | zero =>
      funext z
      rw [iteratedDeriv_zero, component_eq_integral]
      simp [ν]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      exact (hstep k z).2.deriv
  have hdiff : Differentiable ℂ (component f) := fun z ↦ by
    have h0 := (hstep 0 z).2.differentiableAt
    refine h0.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
    rw [component_eq_integral]
    simp [ν]
  exact ⟨hdiff.differentiableOn.analyticOnNhd isOpen_univ,
    fun k z ↦ ⟨(hstep k z).1, congrFun (hiter k) z⟩⟩

/-- Paper: Lemma 10.3.2.4, p. 579. A polynomial bound for the disk maximum relative to
the nonzero value at the moving center gives a logarithmic bound for the total multiplicity
of the zeros in the height-one box, at both ends of the strip. -/
theorem mellinComponent_zeroCount (φ : ModulatedExponentialDecay m univ)
    (l u a r R : ℝ) (hlu : l < u) (hr : 0 < r) (hrR : r < R) :
    let H := component φ
    let box := fun T : ℝ ↦ {z : ℂ | z.re ∈ Icc l u ∧ z.im ∈ Icc T (T + 1)}
    let center := fun T : ℝ ↦ (a : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * Complex.I
    (∀ T, box T ⊆ Metric.closedBall (center T) r) →
    (∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ T in comap abs atTop,
      H (center T) ≠ 0 ∧ ∀ z ∈ Metric.closedBall (center T) R,
        ‖H z‖ / ‖H (center T)‖ ≤ C * (2 + |T|) ^ A) →
    (fun T ↦ ∑ᶠ z ∈ box T, (analyticOrderNatAt H z : ℝ)) =O[comap abs atTop]
      (fun T : ℝ ↦ Real.log (2 + |T|)) := by
  have _ := hlu
  intro H box center hbox ⟨C, hC, A, hA, hbound⟩
  have hH_ana : AnalyticOnNhd ℂ H univ := (component_hasDerivAt_and_iteratedDeriv m hm χ φ).1
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K : ℝ := (|Real.log C| / Real.log 2 + A) / Real.log (R / r)
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, ?_⟩
  filter_upwards [hbound] with T ⟨hHne, hM⟩
  have h2T : 2 ≤ 2 + |T| := le_add_of_nonneg_right (abs_nonneg T)
  have h2T_pos : 0 < 2 + |T| := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log (2 + |T|) := Real.log_le_log (by norm_num) h2T
  have hlog_pos : 0 < Real.log (2 + |T|) := hlog2.trans_le hlog_ge
  let M : ℝ := C * (2 + |T|) ^ A
  have h1M : 1 ≤ M := by
    have h0 := hM (center T) (Metric.mem_closedBall_self (hr.trans hrR).le)
    rwa [div_self (norm_ne_zero_iff.mpr hHne)] at h0
  let g (z : ℂ) : ℂ := H z / H (center T)
  have hg_ana : AnalyticOnNhd ℂ g univ :=
    fun z hz ↦ (hH_ana z hz).div analyticAt_const hHne
  have hg_c : g (center T) = 1 := div_self hHne
  have hg_c_ne : g (center T) ≠ 0 := by rw [hg_c]; exact one_ne_zero
  have hg_bound : ∀ z ∈ Metric.sphere (center T) |R|, ‖g z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (hr.trans hrR)] at hz
    simpa only [g, norm_div] using hM z (Metric.sphere_subset_closedBall hz)
  have hjensen := (hg_ana.mono (subset_univ (Metric.closedBall (center T) |R|))).sum_divisor_le
    (r := r) (R := R) (M := M) (by rwa [abs_of_pos hr])
    (by rwa [abs_of_pos hr, abs_of_pos (hr.trans hrR)]) h1M hg_c_ne hg_bound
  rw [hg_c, norm_one, div_one] at hjensen
  have hH_ord_ne_top (z : ℂ) : analyticOrderAt H z ≠ ⊤ := by
    intro htop
    have hev : H =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
    have hzero : EqOn H 0 univ :=
      hH_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) hev
    exact hHne (hzero (mem_univ (center T)))
  have hdiv_eq (z : ℂ) (hz : z ∈ Metric.closedBall (center T) |r|) :
      (MeromorphicOn.divisor g (Metric.closedBall (center T) |r|) z : ℝ) =
        (analyticOrderNatAt H z : ℝ) := by
    have ha := MeromorphicOn.AnalyticOnNhd.divisor_apply (hg_ana.mono (subset_univ _)) hz
    rw [ha]
    have hord_g : analyticOrderAt g z = analyticOrderAt H z := by
      have hgc : g = (fun _ ↦ (H (center T))⁻¹) * H := by
        funext w; simp [g, div_eq_inv_mul]
      rw [hgc, analyticOrderAt_mul analyticAt_const (hH_ana z (mem_univ z)),
        (analyticAt_const (v := (H (center T))⁻¹)).analyticOrderAt_eq_zero.mpr (inv_ne_zero hHne),
        zero_add]
    rw [hord_g]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hH_ord_ne_top z)
    simp [analyticOrderNatAt, ← hn]
  have hdiv_nonneg (z : ℂ) :
      0 ≤ (MeromorphicOn.divisor g (Metric.closedBall (center T) |r|) z : ℝ) := by
    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hg_ana.mono (subset_univ _)) z
  have hdiv_fin : (Function.support fun z ↦
      (MeromorphicOn.divisor g (Metric.closedBall (center T) |r|) z : ℝ)).Finite := by
    refine ((MeromorphicOn.divisor g (Metric.closedBall (center T) |r|)).finiteSupport
      (isCompact_closedBall _ _)).subset fun z hz ↦ ?_
    simp only [Function.mem_support, ne_eq, Int.cast_eq_zero] at hz ⊢
    exact hz
  have hsum_le : (∑ᶠ z ∈ box T, (analyticOrderNatAt H z : ℝ)) ≤
      ∑ᶠ z, (MeromorphicOn.divisor g (Metric.closedBall (center T) |r|) z : ℝ) := by
    rw [finsum_mem_def]
    refine finsum_le_finsum ?_ hdiv_fin fun z ↦ ?_
    · refine hdiv_fin.subset fun z hz ↦ ?_
      simp only [Function.mem_support, ne_eq] at hz ⊢
      have hzbox : z ∈ box T := by
        by_contra hnot
        exact hz (indicator_of_notMem hnot _)
      have hzball : z ∈ Metric.closedBall (center T) |r| := by
        rw [abs_of_pos hr]
        exact hbox T hzbox
      rw [indicator_of_mem hzbox] at hz
      rwa [hdiv_eq z hzball]
    · by_cases hz : z ∈ box T
      · rw [indicator_of_mem hz, hdiv_eq z (by rw [abs_of_pos hr]; exact hbox T hz)]
      · rw [indicator_of_notMem hz]
        exact hdiv_nonneg z
  have hsum_cast : (∑ᶠ z, (MeromorphicOn.divisor g (Metric.closedBall (center T) |r|) z : ℝ)) =
      ((∑ᶠ z, MeromorphicOn.divisor g (Metric.closedBall (center T) |r|) z : ℤ) : ℝ) :=
    (map_finsum (Int.castRingHom ℝ)
      ((MeromorphicOn.divisor g (Metric.closedBall (center T) |r|)).finiteSupport
        (isCompact_closedBall _ _))).symm
  have hlogM : Real.log M ≤ (|Real.log C| / Real.log 2 + A) * Real.log (2 + |T|) := by
    have h1 : Real.log M = Real.log C + A * Real.log (2 + |T|) := by
      dsimp only [M]
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos h2T_pos A).ne', Real.log_rpow h2T_pos]
    rw [h1, add_mul]
    have h2 : Real.log C ≤ |Real.log C| / Real.log 2 * Real.log (2 + |T|) := by
      calc Real.log C ≤ |Real.log C| := le_abs_self _
        _ = |Real.log C| / Real.log 2 * Real.log 2 := by field_simp
        _ ≤ |Real.log C| / Real.log 2 * Real.log (2 + |T|) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith
  have hnonneg : 0 ≤ ∑ᶠ z ∈ box T, (analyticOrderNatAt H z : ℝ) :=
    finsum_nonneg fun z ↦ finsum_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hlog_pos.le]
  calc ∑ᶠ z ∈ box T, (analyticOrderNatAt H z : ℝ)
      ≤ Real.log M / Real.log (R / r) := hsum_le.trans (hsum_cast ▸ hjensen)
    _ ≤ ((|Real.log C| / Real.log 2 + A) * Real.log (2 + |T|)) / Real.log (R / r) :=
        div_le_div_of_nonneg_right hlogM hlogRr.le
    _ = K * Real.log (2 + |T|) := by dsimp [K]; ring

/-- Each Mellin derivative at an interior point `z` of the strip `(a, b)` extends to a
continuous linear functional on the weighted Hardy–Sobolev Hilbert space `W(a, b, s)`. -/
private theorem weighted_jet_functional (a b s : ℝ) (_hab : a < b) (hs : 0 ≤ s)
    (z : ℂ) (hz : z.re ∈ Ioo a b) (k : ℕ) :
    ∃ Λ : ModulatedIntervalSobolev m hm a b s →L[ℂ] ℂ,
      ∀ (f : ModulatedExponentialDecay m univ) (u : ModulatedIntervalSobolev m hm a b s),
        (u : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] f.val →
        Λ u = iteratedDeriv k (component f) z := by
  let ν := canonicalModulatedHaar m hm
  let w (g : G) : ℝ := intervalSobolevDensity a b s (logMod g)
  let wMeas : Measure G := intervalSobolevMeasure ν logMod a b s
  have hL : Continuous logMod := continuous_logModule' m
  have hw_cont : Continuous w := (continuous_intervalSobolevDensity a b s).comp hL
  have hw_pos (g : G) : 0 < w g := intervalSobolevDensity_pos' a b s (logMod g)
  have hmp : MeasurePreserving logMod ν volume := canonicalModulatedHaar_log_preserving m hm hms
  let δ : ℝ := min (b - z.re) (z.re - a)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)
  let F (t : ℝ) : ℝ := (intervalSobolevDensity a b s t)⁻¹ * |t| ^ (2 * k) * Real.exp (2 * z.re * t)
  have hF_int : Integrable F volume := by
    let C : ℝ := ((2 * k).factorial : ℝ) * (δ⁻¹) ^ (2 * k)
    have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-δ * |t|)) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-δ * |t|)) (Ioi (0 : ℝ)) volume := by
        refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).congr_fun (fun t ht ↦ ?_)
          measurableSet_Ioi
        rw [abs_of_pos (mem_Ioi.mp ht)]
      have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-δ * |t|)) (Iic (0 : ℝ)) volume := by
        refine (integrableOn_exp_mul_Iic hδ 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
        rw [abs_of_nonpos (mem_Iic.mp ht), mul_neg, neg_mul, neg_neg]
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact h2.union h1
    have hF_cont : Continuous F :=
      (((continuous_intervalSobolevDensity a b s).inv₀ fun t ↦
        (intervalSobolevDensity_pos' a b s t).ne').mul
        (continuous_abs.pow (2 * k))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    refine (hexp_int.const_mul C).mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    have hF_nonneg : 0 ≤ F t := by
      dsimp only [F]
      have := (intervalSobolevDensity_pos' a b s t).le
      positivity
    rw [Real.norm_of_nonneg hF_nonneg]
    have hpoly : |t| ^ (2 * k) ≤ C * Real.exp (δ * |t|) := by
      have h := Real.pow_div_factorial_le_exp (δ * |t|) (mul_nonneg hδ.le (abs_nonneg t)) (2 * k)
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))] at h
      have hδp : 0 < δ ^ (2 * k) := pow_pos hδ _
      calc |t| ^ (2 * k) = (δ⁻¹) ^ (2 * k) * (δ ^ (2 * k) * |t| ^ (2 * k)) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
        _ ≤ (δ⁻¹) ^ (2 * k) * (Real.exp (δ * |t|) * ((2 * k).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = C * Real.exp (δ * |t|) := by dsimp [C]; ring
    have hdens : Real.exp (2 * z.re * t) / intervalSobolevDensity a b s t ≤ Real.exp (-2 * δ * |t|) := by
      rw [div_le_iff₀ (intervalSobolevDensity_pos' a b s t)]
      have hs1 : (1 : ℝ) ≤ (1 + t ^ 2) ^ (s / 2) :=
        Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg t)) (by linarith)
      have hexp_bound : Real.exp (2 * z.re * t) ≤
          Real.exp (-2 * δ * |t|) * max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) := by
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hδb : δ ≤ b - z.re := min_le_left _ _
          nlinarith
        · rw [abs_of_nonpos ht]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hδa : δ ≤ z.re - a := min_le_right _ _
          nlinarith
      calc Real.exp (2 * z.re * t)
          ≤ Real.exp (-2 * δ * |t|) * max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) := hexp_bound
        _ = Real.exp (-2 * δ * |t|) * (max (Real.exp (2 * a * t)) (Real.exp (2 * b * t)) * 1) := by ring
        _ ≤ Real.exp (-2 * δ * |t|) * intervalSobolevDensity a b s t := by
            unfold intervalSobolevDensity
            gcongr
    calc F t = |t| ^ (2 * k) * (Real.exp (2 * z.re * t) / intervalSobolevDensity a b s t) := by
          dsimp [F]; ring
      _ ≤ (C * Real.exp (δ * |t|)) * Real.exp (-2 * δ * |t|) :=
          mul_le_mul hpoly hdens (div_nonneg (Real.exp_pos _).le (intervalSobolevDensity_pos' a b s t).le)
            (by dsimp [C]; positivity)
      _ = C * Real.exp (-δ * |t|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let ψ (g : G) : ℂ :=
    (w g : ℂ)⁻¹ * star ((χ g : ℂ) * (logMod g : ℂ) ^ k * Complex.exp (z * (logMod g : ℂ)))
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (fun g ↦ (w g : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.comp hw_cont).inv₀ fun g ↦ Complex.ofReal_ne_zero.mpr (hw_pos g).ne'
    have h2 : Continuous (fun g ↦ (χ g : ℂ) * (logMod g : ℂ) ^ k * Complex.exp (z * (logMod g : ℂ))) :=
      ((continuous_subtype_val.comp χ.continuous).mul ((Complex.continuous_ofReal.comp hL).pow k)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hL)))
    exact h1.mul h2.star
  have hψ_sq (g : G) : w g * ‖ψ g‖ ^ 2 = F (logMod g) := by
    dsimp only [ψ, F]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw_pos g).le,
      norm_star, norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp, show (z * (logMod g : ℂ)).re = z.re * logMod g by simp,
      mul_pow, inv_pow, mul_pow, ← pow_mul, mul_comm k 2, ← Real.exp_nat_mul]
    have hwne : w g ≠ 0 := (hw_pos g).ne'
    change w g * ((w g ^ 2)⁻¹ * (|logMod g| ^ (2 * k) * Real.exp (↑(2 : ℕ) * (z.re * logMod g)))) =
      (w g)⁻¹ * |logMod g| ^ (2 * k) * Real.exp (2 * z.re * logMod g)
    push_cast
    rw [show 2 * (z.re * logMod g) = 2 * z.re * logMod g by ring]
    field_simp [hwne]
  have hψ_mem : MemLp ψ 2 wMeas := by
    rw [memLp_two_iff_integrable_sq_norm hψ_cont.aestronglyMeasurable]
    let wN (g : G) : ℝ≥0 := (w g).toNNReal
    change Integrable (fun g ↦ ‖ψ g‖ ^ 2) (ν.withDensity fun g ↦ (wN g : ℝ≥0∞))
    rw [integrable_withDensity_iff_integrable_smul hw_cont.measurable.real_toNNReal]
    refine (hmp.integrable_comp_of_integrable hF_int).congr (ae_of_all _ fun g ↦ ?_)
    change F (logMod g) = wN g • ‖ψ g‖ ^ 2
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hw_pos g).le, smul_eq_mul, hψ_sq]
  refine ⟨innerSL ℂ (hψ_mem.toLp ψ), fun f u hu ↦ ?_⟩
  change inner ℂ (hψ_mem.toLp ψ) u = iteratedDeriv k (component f) z
  rw [L2.inner_def, (component_hasDerivAt_and_iteratedDeriv m hm χ f).2 k z |>.2]
  have h1 : ∀ᵐ g ∂wMeas, inner ℂ ((hψ_mem.toLp ψ : G → ℂ) g) (u g) =
      star (ψ g) * f.val g := by
    have hac : wMeas ≪ ν := withDensity_absolutelyContinuous ν _
    filter_upwards [hψ_mem.coeFn_toLp, hac.ae_le hu] with g hψg hug
    rw [hψg, hug, RCLike.inner_apply, mul_comm]
    rfl
  rw [integral_congr_ae h1]
  let wN (g : G) : ℝ≥0 := (w g).toNNReal
  change (∫ g, star (ψ g) * f.val g ∂(ν.withDensity fun g ↦ (wN g : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hw_cont.measurable.real_toNNReal]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hw_pos g).le, Complex.real_smul]
  dsimp only [ψ]
  rw [star_mul', star_star, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hwne : (w g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos g).ne'
  field_simp [hwne]

omit hms in
/-- Linear independence of exponential polynomials on `ℝ`. -/
private theorem exp_poly_sum_eq_zero {Z : Finset ℂ} (P : ℂ → Polynomial ℂ)
    (h : ∀ t : ℝ, ∑ z ∈ Z, (P z).eval (t : ℂ) * Complex.exp (z * (t : ℂ)) = 0) :
    ∀ z ∈ Z, P z = 0 := by
  classical
  have hderiv_poly (Q : Polynomial ℂ) (t : ℝ) :
      HasDerivAt (fun x : ℝ ↦ Q.eval (x : ℂ)) ((Polynomial.derivative Q).eval (t : ℂ)) t := by
    have h1 : HasDerivAt (fun w : ℂ ↦ Q.eval w) ((Polynomial.derivative Q).eval (t : ℂ)) (t : ℂ) := by
      simpa using Q.hasDerivAt (t : ℂ)
    exact h1.comp_ofReal
  have hderiv_term (Q : Polynomial ℂ) (c : ℂ) (t : ℝ) :
      HasDerivAt (fun x : ℝ ↦ Q.eval (x : ℂ) * Complex.exp (c * (x : ℂ)))
        ((Polynomial.derivative Q + Polynomial.C c * Q).eval (t : ℂ) * Complex.exp (c * (t : ℂ))) t := by
    have h1 := hderiv_poly Q t
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := by
      have ha : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      exact ha.cexp
    refine (h1.mul h2).congr_deriv ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hD_inj {c : ℂ} (hc : c ≠ 0) {Q : Polynomial ℂ}
      (hQ : Polynomial.derivative Q + Polynomial.C c * Q = 0) : Q = 0 := by
    by_contra hne
    have hdegC : (Polynomial.C c * Q).natDegree = Q.natDegree :=
      Polynomial.natDegree_C_mul hc
    by_cases h0 : Q.natDegree = 0
    · obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
      rw [Polynomial.derivative_C, zero_add] at hQ
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hne hQ
    · have hlt : (Polynomial.derivative Q).natDegree < (Polynomial.C c * Q).natDegree := by
        rw [hdegC]
        exact Polynomial.natDegree_derivative_lt h0
      have hdeg := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
      rw [hQ, Polynomial.natDegree_zero, hdegC] at hdeg
      exact h0 hdeg.symm
  induction Z using Finset.induction_on generalizing P with
  | empty => intro z hz; exact absurd hz (Finset.notMem_empty z)
  | @insert z₀ Z hnot ih =>
    have hshift : ∀ t : ℝ, (P z₀).eval (t : ℂ) +
        ∑ z ∈ Z, (P z).eval (t : ℂ) * Complex.exp ((z - z₀) * (t : ℂ)) = 0 := by
      intro t
      have ht := congrArg (· * Complex.exp (-z₀ * (t : ℂ))) (h t)
      rw [zero_mul, Finset.sum_insert hnot, add_mul, Finset.sum_mul] at ht
      have h0 : (P z₀).eval (t : ℂ) * Complex.exp (z₀ * (t : ℂ)) * Complex.exp (-z₀ * (t : ℂ)) =
          (P z₀).eval (t : ℂ) := by
        rw [mul_assoc, ← Complex.exp_add]
        have : z₀ * (t : ℂ) + -z₀ * (t : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, mul_one]
      rw [h0] at ht
      have hsum : ∑ z ∈ Z, (P z).eval (t : ℂ) * Complex.exp ((z - z₀) * (t : ℂ)) =
          ∑ z ∈ Z, (P z).eval (t : ℂ) * Complex.exp (z * (t : ℂ)) * Complex.exp (-z₀ * (t : ℂ)) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [mul_assoc, ← Complex.exp_add, show (z - z₀) * (t : ℂ) = z * (t : ℂ) + -z₀ * (t : ℂ) by ring]
      exact (congrArg ((P z₀).eval (t : ℂ) + ·) hsum).trans ht
    let D (c : ℂ) (Q : Polynomial ℂ) : Polynomial ℂ := Polynomial.derivative Q + Polynomial.C c * Q
    have hiter : ∀ (n : ℕ) (t : ℝ), (Polynomial.derivative^[n] (P z₀)).eval (t : ℂ) +
        ∑ z ∈ Z, ((D (z - z₀))^[n] (P z)).eval (t : ℂ) * Complex.exp ((z - z₀) * (t : ℂ)) = 0 := by
      intro n
      induction n with
      | zero => exact hshift
      | succ n ihn =>
        intro t
        have hhd : HasDerivAt (fun x : ℝ ↦ (Polynomial.derivative^[n] (P z₀)).eval (x : ℂ) +
            ∑ z ∈ Z, ((D (z - z₀))^[n] (P z)).eval (x : ℂ) * Complex.exp ((z - z₀) * (x : ℂ)))
            ((Polynomial.derivative^[n + 1] (P z₀)).eval (t : ℂ) +
              ∑ z ∈ Z, ((D (z - z₀))^[n + 1] (P z)).eval (t : ℂ) * Complex.exp ((z - z₀) * (t : ℂ))) t := by
          have h1 := hderiv_poly (Polynomial.derivative^[n] (P z₀)) t
          have h2 := HasDerivAt.fun_sum (u := Z) fun z _ ↦ hderiv_term ((D (z - z₀))^[n] (P z)) (z - z₀) t
          simpa only [Function.iterate_succ_apply'] using h1.fun_add h2
        have hfun : (fun x : ℝ ↦ (Polynomial.derivative^[n] (P z₀)).eval (x : ℂ) +
            ∑ z ∈ Z, ((D (z - z₀))^[n] (P z)).eval (x : ℂ) * Complex.exp ((z - z₀) * (x : ℂ))) = 0 :=
          funext ihn
        have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) 0 t := hasDerivAt_const t (0 : ℂ)
        rw [hfun] at hhd
        exact hhd.unique h0
    let N := (P z₀).natDegree + 1
    have hP0_zero : Polynomial.derivative^[N] (P z₀) = 0 :=
      Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)
    have hrest : ∀ t : ℝ, ∑ z ∈ Z, ((D (z - z₀))^[N] (P z)).eval (t : ℂ) *
        Complex.exp (z * (t : ℂ)) = 0 := by
      intro t
      have ht := hiter N t
      rw [hP0_zero, Polynomial.eval_zero, zero_add] at ht
      have ht' := congrArg (· * Complex.exp (z₀ * (t : ℂ))) ht
      rw [zero_mul, Finset.sum_mul] at ht'
      have hsum : ∑ z ∈ Z, ((D (z - z₀))^[N] (P z)).eval (t : ℂ) * Complex.exp (z * (t : ℂ)) =
          ∑ z ∈ Z, ((D (z - z₀))^[N] (P z)).eval (t : ℂ) *
            Complex.exp ((z - z₀) * (t : ℂ)) * Complex.exp (z₀ * (t : ℂ)) := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [mul_assoc, ← Complex.exp_add, show z * (t : ℂ) = (z - z₀) * (t : ℂ) + z₀ * (t : ℂ) by ring]
      exact hsum.trans ht'
    have hD_iter_inj {c : ℂ} (hc : c ≠ 0) :
        ∀ (m : ℕ) (Q : Polynomial ℂ), (D c)^[m] Q = 0 → Q = 0 := by
      intro m
      induction m with
      | zero => intro Q hQ; simpa using hQ
      | succ k ihk =>
        intro Q hQ
        rw [Function.iterate_succ_apply'] at hQ
        exact ihk Q (hD_inj hc hQ)
    have hZ0 : ∀ z ∈ Z, P z = 0 := by
      intro z hz
      have hDz : (D (z - z₀))^[N] (P z) = 0 := ih (fun w ↦ (D (w - z₀))^[N] (P w)) hrest z hz
      have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hnot (heq ▸ hz))
      exact hD_iter_inj hne N (P z) hDz
    intro z hz
    rcases Finset.mem_insert.mp hz with hzz₀ | hz'
    · subst hzz₀
      have heval : ∀ t : ℝ, (P z).eval (t : ℂ) = 0 := by
        intro t
        have ht := hshift t
        have hsum0 : ∑ w ∈ Z, (P w).eval (t : ℂ) * Complex.exp ((w - z) * (t : ℂ)) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ by rw [hZ0 w hw, Polynomial.eval_zero, zero_mul]
        rwa [hsum0, add_zero] at ht
      by_contra hne
      have hinf : (Set.range (fun t : ℝ ↦ (t : ℂ))).Infinite :=
        Set.infinite_range_of_injective Complex.ofReal_injective
      have hsub : Set.range (fun t : ℝ ↦ (t : ℂ)) ⊆ (P z).roots.toFinset := by
        rintro _ ⟨t, rfl⟩
        dsimp only
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        exact heval t
      exact hinf ((P z).roots.toFinset.finite_toSet.subset hsub)
    · exact hZ0 z hz'

/-- Paper: Lemma 10.3.2.5, p. 579. At a finite selection of zeros the Mellin derivative
evaluations are the coordinates of the quotient by their common kernel. The jet map has a
continuous linear right inverse. -/
theorem mellinComponent_finiteJets (φ : ModulatedExponentialDecay m univ)
    (a b : ℝ) (hab : a < b) (Z : Finset ℂ) :
    let H := component φ
    H ≠ 0 → (∀ z, H z = 0 → z.re ∈ Ioo a b) → (∀ z ∈ Z, H z = 0) →
    let J := (z : Z) → Fin (analyticOrderNatAt H z) → ℂ
    ∃ jet : ModulatedExponentialDecay m univ →L[ℂ] J,
      (∀ f z k, jet f z k = iteratedDeriv k.val (component f) z.val) ∧
      (∃ lift : J →L[ℂ] ModulatedExponentialDecay m univ, RightInverse lift jet) ∧
      ∃ coordinates : ((ModulatedExponentialDecay m univ) ⧸ jet.ker) ≃ₗ[ℂ] J,
        ∀ f, coordinates (jet.ker.mkQ f) = jet f := by
  classical
  intro H hHne hHstrip hZ J
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  obtain ⟨inc, -, -, hinc⟩ := modulatedIntervalSobolev_dense_prev m hm a b 0 hab.le le_rfl
    univ isOpen_univ ordConnected_univ (subset_univ _)
  choose Λ hΛ using fun (z : Z) (k : Fin (analyticOrderNatAt H z)) ↦
    weighted_jet_functional m hm χ hms a b 0 hab le_rfl z.val (hHstrip z.val (hZ z.val z.property)) k.val
  let jet : ModulatedExponentialDecay m univ →L[ℂ] J :=
    ContinuousLinearMap.pi fun z ↦ ContinuousLinearMap.pi fun k ↦ (Λ z k).comp inc
  have hjet (f : ModulatedExponentialDecay m univ) (z : Z) (k : Fin (analyticOrderNatAt H z)) :
      jet f z k = iteratedDeriv k.val (component f) z.val :=
    hΛ z k f (inc f) (hinc f)
  have hsurj : Surjective jet := by
    by_contra hnot
    have hlt : jet.toLinearMap.range < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hnot (LinearMap.range_eq_top.mp htop)
    obtain ⟨ℓ, hℓne, hℓker⟩ := Submodule.exists_le_ker_of_lt_top jet.toLinearMap.range hlt
    let c (z : Z) (k : Fin (analyticOrderNatAt H z)) : ℂ :=
      ℓ (Pi.single z (Pi.single k 1))
    have hℓ_eq (x : J) : ℓ x = ∑ z : Z, ∑ k : Fin (analyticOrderNatAt H z), c z k * x z k := by
      have hx : x = ∑ z : Z, ∑ k : Fin (analyticOrderNatAt H z),
          x z k • Pi.single z (Pi.single k (1 : ℂ)) := by
        ext z k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single z
          (fun w _ hw ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hw.symm])
          (fun hz ↦ absurd (Finset.mem_univ z) hz)]
        rw [Finset.sum_eq_single k
          (fun j _ hj ↦ by simp [hj.symm])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    let P (z : ℂ) : Polynomial ℂ :=
      if hz : z ∈ Z then ∑ k : Fin (analyticOrderNatAt H z), Polynomial.C (c ⟨z, hz⟩ k) * Polynomial.X ^ k.val
      else 0
    let F (t : ℝ) : ℂ := ∑ z : Z, ∑ k : Fin (analyticOrderNatAt H z),
      c z k * (t : ℂ) ^ k.val * Complex.exp (z.val * (t : ℂ))
    have hF_eq (t : ℝ) : F t = ∑ z ∈ Z, (P z).eval (t : ℂ) * Complex.exp (z * (t : ℂ)) := by
      dsimp only [F]
      rw [← Finset.sum_coe_sort Z]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [P, z.property, ↓reduceDIte]
      change _ = (Polynomial.evalRingHom (t : ℂ))
          (∑ k : Fin (analyticOrderNatAt H z), Polynomial.C (c z k) * Polynomial.X ^ k.val) *
          Complex.exp (z.val * (t : ℂ))
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Polynomial.coe_evalRingHom]
    have hF_ne : ∃ t₀ : ℝ, F t₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hP0 := exp_poly_sum_eq_zero P (fun t ↦ by rw [← hF_eq t]; exact hall t)
      apply hℓne
      apply LinearMap.ext
      intro x
      rw [hℓ_eq x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hPz := hP0 z.val z.property
      simp only [P, z.property, ↓reduceDIte] at hPz
      have hcoeff := congrArg (fun q : Polynomial ℂ ↦ Polynomial.lcoeff ℂ k.val q) hPz
      rw [map_sum, map_zero] at hcoeff
      have hterm (j : Fin (analyticOrderNatAt H z)) :
          Polynomial.lcoeff ℂ k.val (Polynomial.C (c z j) * Polynomial.X ^ j.val) =
            if j = k then c z j else 0 := by
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : k.val ≠ j.val := fun h ↦ hjk (Fin.ext h.symm)
          simp [hjk, hne]
      simp_rw [hterm] at hcoeff
      rw [Finset.sum_ite_eq' Finset.univ k (fun j ↦ c z j)] at hcoeff
      simp only [Finset.mem_univ, ↓reduceIte] at hcoeff
      rw [hcoeff, zero_mul]
    obtain ⟨t₀, ht₀⟩ := hF_ne
    have hF_cont : Continuous F := by
      dsimp only [F]
      fun_prop
    have hpos0 : 0 < (star (F t₀) * F t₀).re := by
      have h1 : star (F t₀) * F t₀ = ((‖F t₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, Complex.ofReal_re]
      exact sq_pos_of_pos (norm_pos_iff.mpr ht₀)
    have hopen : IsOpen {t : ℝ | 0 < (star (F t₀) * F t).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hF_cont))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hpos0
    let B : ContDiffBump t₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    let ψ (t : ℝ) : ℂ := star (F t₀) * (B t : ℂ)
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp B.contDiff)
    have hψ_supp : HasCompactSupport ψ :=
      (B.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
    let f_fun (g : G) : ℂ := ((χ⁻¹ g : Circle) : ℂ) * ψ (logMod g)
    have hf_mem : f_fun ∈ modulatedExponentialDecaySubmodule m univ := by
      obtain ⟨Mχ, hMχ⟩ := schwartzBruhat_mul_unitaryCharacter (A := G) χ⁻¹
      show f_fun ∈ ⨅ d : (univ : Set ℝ), (schwartzBruhatSubmodule G).comap (modulationWeight m d)
      rw [Submodule.mem_iInf]
      rintro ⟨d, _⟩
      rw [Submodule.mem_comap]
      let rad (g : G) : ℂ := (((m g).val : ℝ) ^ d : ℝ) * ψ (logMod g)
      have hrad_smooth : IsBruhatSmooth rad := by
        have hprof : ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.exp (d * t) : ℂ) * ψ t) :=
          (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
            hψ_smooth
        have heq : rad = fun g ↦ (Real.exp (d * logMod g) : ℂ) * ψ (logMod g) := by
          funext g
          have hpos : (0 : ℝ) < ((m g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt (m g))
          dsimp only [rad]
          rw [Real.rpow_def_of_pos hpos, mul_comm (Real.log _)]
        rw [heq]
        let χ₀ : QuasiCharacter G :=
          { toFun := fun x ↦ ((m x).val : ℝ)
            map_one' := by simp
            map_mul' := fun x y ↦ by simp
            continuous_toFun := Complex.continuous_ofReal.comp
              (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)) }
        intro p
        obtain ⟨k, hk, hinv, hdesc⟩ :=
          (mem_bruhatSmoothSubmodule_iff _).1 (quasiCharacter_mem_bruhatSmooth χ₀) p
        refine ⟨k, hk, fun h x ↦ congrArg (fun z : ℂ ↦ (Real.exp (d * Real.log z.re) : ℂ) * ψ (Real.log z.re)) (hinv h x), ?_⟩
        intro a ha
        obtain ⟨q, hq, hdiff⟩ := hdesc a ha
        have hpos (y : a.quotient) : 0 < (q y).re := by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
          rw [hq]
          exact NNReal.coe_pos.mpr (Units.zero_lt _)
        refine ⟨fun y ↦ (Real.exp (d * Real.log (q y).re) : ℂ) * ψ (Real.log (q y).re),
          fun x ↦ congrArg (fun z : ℂ ↦ (Real.exp (d * Real.log z.re) : ℂ) * ψ (Real.log z.re)) (hq x), ?_⟩
        intro e z b
        exact (hprof.of_le (by simp)).comp
          ((Complex.reCLM.contDiff.comp (hdiff e z b)).log fun x ↦ (hpos _).ne')
      have hrad_supp : HasCompactSupport rad := by
        have hproper : IsProperMap logMod := by
          have h1 : logMod = (fun t : ℝ≥0ˣ ↦ Real.log (t.val : ℝ)) ∘ m := rfl
          rw [h1]
          have hhomeo : IsHomeomorph (fun t : ℝ≥0ˣ ↦ Real.log (t.val : ℝ)) := by
            let e : ℝ≥0ˣ ≃ₜ ℝ := (Nonneg.unitsHomeomorphPos ℝ).trans
              { toFun := fun x ↦ Real.log x.val
                invFun := fun t ↦ ⟨Real.exp t, Real.exp_pos t⟩
                left_inv := fun x ↦ Subtype.ext (Real.exp_log x.property)
                right_inv := fun t ↦ Real.log_exp t
                continuous_toFun := Real.continuousOn_log.comp_continuous continuous_subtype_val
                  fun x ↦ x.property.ne'
                continuous_invFun := Real.continuous_exp.subtype_mk _ }
            exact e.isHomeomorph
          exact hhomeo.isProperMap.comp hm.1
        have hsub : tsupport rad ⊆ logMod ⁻¹' tsupport ψ := by
          refine closure_minimal (fun g hg ↦ ?_)
            ((isClosed_tsupport ψ).preimage (continuous_logModule' m))
          have hne : ψ (logMod g) ≠ 0 := fun h0 ↦ hg (by simp [rad, h0])
          exact subset_tsupport ψ hne
        exact (hproper.isCompact_preimage hψ_supp).of_isClosed_subset (isClosed_tsupport rad) hsub
      have hrad_S : rad ∈ schwartzBruhatSubmodule G := by
        rw [← modulatedExponentialDecaySubmodule_singleton_zero m]
        exact bruhatCompactSupport_le_modulatedExponentialDecay m {0} hm hms
          ⟨(mem_bruhatSmoothSubmodule_iff rad).mpr hrad_smooth, hrad_supp⟩
      let v : SchwartzBruhat G := ⟨rad, hrad_S⟩
      have heq : modulationWeight m d f_fun = (Mχ v : G → ℂ) := by
        funext g
        rw [hMχ v g]
        change ((((m g).val : ℝ) ^ d : ℝ) : ℂ) * (((χ⁻¹ g : Circle) : ℂ) * ψ (logMod g)) =
          ((χ⁻¹ g : Circle) : ℂ) * ((((m g).val : ℝ) ^ d : ℝ) * ψ (logMod g))
        ring
      rw [heq]
      exact (Mχ v).property
    let f : ModulatedExponentialDecay m univ := ⟨f_fun, hf_mem⟩
    have hmp := canonicalModulatedHaar_log_preserving m hm hms
    have hjet_f (z : Z) (k : Fin (analyticOrderNatAt H z)) :
        jet f z k = ∫ t : ℝ, ψ t * (t : ℂ) ^ k.val * Complex.exp (z.val * (t : ℂ)) ∂volume := by
      rw [hjet f z k, (component_hasDerivAt_and_iteratedDeriv m hm χ f).2 k.val z.val |>.2]
      have heq (g : G) : f.val g * (χ g : ℂ) * (logMod g : ℂ) ^ k.val *
          Complex.exp (z.val * (logMod g : ℂ)) =
          ψ (logMod g) * (logMod g : ℂ) ^ k.val * Complex.exp (z.val * (logMod g : ℂ)) := by
        have hfv : f.val g = ((χ⁻¹ g : Circle) : ℂ) * ψ (logMod g) := rfl
        rw [hfv]
        have h1 : ((χ⁻¹ g : Circle) : ℂ) * (χ g : ℂ) = 1 := by
          change (((χ g)⁻¹ : Circle) : ℂ) * (χ g : ℂ) = 1
          rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        calc ((χ⁻¹ g : Circle) : ℂ) * ψ (logMod g) * (χ g : ℂ) *
              (logMod g : ℂ) ^ k.val * Complex.exp (z.val * (logMod g : ℂ))
            = (((χ⁻¹ g : Circle) : ℂ) * (χ g : ℂ)) *
              (ψ (logMod g) * (logMod g : ℂ) ^ k.val * Complex.exp (z.val * (logMod g : ℂ))) := by ring
          _ = _ := by rw [h1, one_mul]
      simp_rw [heq]
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ ↦ ψ t * (t : ℂ) ^ k.val * Complex.exp (z.val * (t : ℂ))) volume :=
        ((hψ_smooth.continuous.mul (Complex.continuous_ofReal.pow k.val)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hmeas)).symm.trans
        (by rw [hmp.map_eq])
    have hℓf0 : ℓ (jet f) = 0 := hℓker ⟨f, rfl⟩
    have hℓf_eq : ℓ (jet f) = ∫ t : ℝ, ψ t * F t ∂volume := by
      rw [hℓ_eq]
      simp_rw [hjet_f]
      have hint_term (z : Z) (k : Fin (analyticOrderNatAt H z)) :
          Integrable (fun t : ℝ ↦ c z k * (ψ t * (t : ℂ) ^ k.val * Complex.exp (z.val * (t : ℂ)))) volume :=
        ((continuous_const.mul ((hψ_smooth.continuous.mul (Complex.continuous_ofReal.pow k.val)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))).integrable_of_hasCompactSupport
          (((hψ_supp.mul_right).mul_right).mul_left)
      simp_rw [← integral_const_mul]
      have hinner (z : Z) :
          ∑ k : Fin (analyticOrderNatAt H z),
              ∫ t : ℝ, c z k * (ψ t * (t : ℂ) ^ k.val * Complex.exp (z.val * (t : ℂ))) ∂volume =
            ∫ t : ℝ, ∑ k : Fin (analyticOrderNatAt H z),
              c z k * (ψ t * (t : ℂ) ^ k.val * Complex.exp (z.val * (t : ℂ))) ∂volume :=
        (integral_finsetSum _ fun k _ ↦ hint_term z k).symm
      simp_rw [hinner]
      rw [← integral_finsetSum _ fun z _ ↦ integrable_finsetSum _ fun k _ ↦ hint_term z k]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hψF_int : Integrable (fun t : ℝ ↦ ψ t * F t) volume :=
      (hψ_smooth.continuous.mul hF_cont).integrable_of_hasCompactSupport hψ_supp.mul_right
    have hre_eq : (∫ t : ℝ, ψ t * F t ∂volume).re =
        ∫ t : ℝ, B t * (star (F t₀) * F t).re ∂volume := by
      change Complex.reCLM (∫ t : ℝ, ψ t * F t ∂volume) = _
      rw [← Complex.reCLM.integral_comp_comm hψF_int]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      change (star (F t₀) * (B t : ℂ) * F t).re = B t * (star (F t₀) * F t).re
      have : star (F t₀) * (B t : ℂ) * F t = (B t : ℂ) * (star (F t₀) * F t) := by ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    let g (t : ℝ) : ℝ := B t * (star (F t₀) * F t).re
    have hg_cont : Continuous g :=
      B.continuous.mul (Complex.continuous_re.comp (continuous_const.mul hF_cont))
    have hg_int : Integrable g volume :=
      hg_cont.integrable_of_hasCompactSupport B.hasCompactSupport.mul_right
    have hg_nonneg : 0 ≤ g := fun t ↦ by
      change 0 ≤ B t * (star (F t₀) * F t).re
      by_cases ht : t ∈ Function.support B
      · have hball_t : t ∈ Metric.ball t₀ ε := by
          rw [← B.support_eq]
          exact ht
        exact mul_nonneg B.nonneg (hball hball_t).le
      · rw [Function.notMem_support.mp ht, zero_mul]
    have hg_pos0 : 0 < g t₀ := by
      dsimp only [g]
      rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε).le), one_mul]
      exact hpos0
    have hpos_int : 0 < ∫ t : ℝ, g t ∂volume := by
      rw [integral_pos_iff_support_of_nonneg hg_nonneg hg_int]
      have hopen_supp : IsOpen (Function.support g) :=
        (isOpen_ne (x := (0 : ℝ))).preimage hg_cont
      exact hopen_supp.measure_pos volume ⟨t₀, hg_pos0.ne'⟩
    have hre0 : (∫ t : ℝ, ψ t * F t ∂volume).re = 0 := by
      rw [← hℓf_eq, hℓf0, Complex.zero_re]
    linarith [hre_eq]
  choose basisLift hbasisLift using fun (z : Z) (k : Fin (analyticOrderNatAt H z)) ↦
    hsurj (Pi.single z (Pi.single k (1 : ℂ)))
  have : ContinuousSMul ℂ (ModulatedExponentialDecay m univ) :=
    PolynormableSpace.continuousSMul ℂ _
  let lift_lin : J →ₗ[ℂ] ModulatedExponentialDecay m univ :=
    { toFun := fun x ↦ ∑ z : Z, ∑ k : Fin (analyticOrderNatAt H z), x z k • basisLift z k
      map_add' := fun x y ↦ by
        change ∑ z : Z, ∑ k : Fin (analyticOrderNatAt H z), (x z k + y z k) • basisLift z k = _
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        change ∑ z : Z, ∑ k : Fin (analyticOrderNatAt H z), (c * x z k) • basisLift z k = _
        simp only [RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hlift_cont : Continuous lift_lin := by
    change Continuous (fun x : J ↦ ∑ z : Z, ∑ k : Fin (analyticOrderNatAt H z), x z k • basisLift z k)
    fun_prop
  let lift : J →L[ℂ] ModulatedExponentialDecay m univ := ⟨lift_lin, hlift_cont⟩
  have hlift_ri : RightInverse lift jet := by
    intro x
    ext z k
    change (jet (∑ w : Z, ∑ j : Fin (analyticOrderNatAt H w), x w j • basisLift w j)) z k = x z k
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    have hterm (w : Z) :
        jet (∑ j : Fin (analyticOrderNatAt H w), x w j • basisLift w j) z k =
          ∑ j : Fin (analyticOrderNatAt H w),
            x w j * (Pi.single w (Pi.single j (1 : ℂ)) : J) z k := by
      rw [map_sum, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hbasisLift]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_eq_single z
      (fun w _ hw ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp only [Pi.single_eq_of_ne hw.symm, Pi.zero_apply, mul_zero])
      (fun hz ↦ absurd (Finset.mem_univ z) hz)]
    rw [Finset.sum_eq_single k
      (fun j _ hj ↦ by
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hj.symm, mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [Pi.single_eq_same, mul_one]
  let coordinates : ((ModulatedExponentialDecay m univ) ⧸ jet.ker) ≃ₗ[ℂ] J :=
    jet.toLinearMap.quotKerEquivOfSurjective hsurj
  exact ⟨jet, hjet, ⟨lift, hlift_ri⟩, ⟨coordinates, fun f ↦ rfl⟩⟩

/-- Paper: Theorem 10.3.2.6, p. 580. The projections onto the kernels of the jets up
to height T converge strongly to the common-kernel projection. Their complements have
rank equal to the truncated zero multiplicity and approximate the identity on its
orthogonal complement. Adding the common-kernel projection gives orthogonal projections
converging to the identity on the whole space. -/
theorem hardySobolevJetKernelProjection_tendsto (φ : ModulatedExponentialDecay m univ)
    (a b s : ℝ) (hab : a < b) (hs : 0 ≤ s) :
    let W := ModulatedIntervalSobolev m hm a b s
    let H := component φ
    H ≠ 0 → (∀ z, H z = 0 → z.re ∈ Ioo a b) →
    let Z := {z : ℂ // H z = 0}
    ∃ jet : (z : Z) → Fin (analyticOrderNatAt H z) → W →L[ℂ] ℂ,
      (∀ z k (f : ModulatedExponentialDecay m univ) (u : W),
        (u : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] f.val →
        jet z k u = iteratedDeriv k.val (component f) z.val) ∧
      ∃ (P : ℝ → W →L[ℂ] W) (Q : W →L[ℂ] W),
        (∀ T > 0, IsStarProjection (P T) ∧
          range (P T) = {u | ∀ z : Z, |z.val.im| ≤ T → ∀ k, jet z k u = 0}) ∧
        (IsStarProjection Q ∧ range Q = {u | ∀ z k, jet z k u = 0}) ∧
        (∀ u, Tendsto (fun T ↦ P T u) atTop (𝓝 (Q u))) ∧
        (∀ T > 0, IsStarProjection (1 - P T + Q)) ∧
        (∀ u, Tendsto (fun T ↦ (1 - P T + Q) u) atTop (𝓝 u)) ∧
        (∀ T > 0, Module.Finite ℂ ((1 - P T).toLinearMap.range) ∧
          Module.finrank ℂ ((1 - P T).toLinearMap.range) =
            ∑ᶠ z ∈ {z : ℂ | |z.im| ≤ T}, analyticOrderNatAt H z) ∧
        ∀ u ∈ Q.toLinearMap.range.orthogonal,
          Tendsto (fun T ↦ (1 - P T) u) atTop (𝓝 u) := by
  classical
  intro W H hHne hHstrip Z
  choose jet hjet using fun (z : Z) (k : Fin (analyticOrderNatAt H z)) ↦
    weighted_jet_functional m hm χ hms a b s hab hs z.val (hHstrip z.val z.property) k.val
  let K (T : ℝ) : Submodule ℂ W :=
    ⨅ (z : Z) (_ : |z.val.im| ≤ T) (k : Fin (analyticOrderNatAt H z)), (jet z k).ker
  let Kinf : Submodule ℂ W :=
    ⨅ (z : Z) (k : Fin (analyticOrderNatAt H z)), (jet z k).ker
  have hK_closed (T : ℝ) : IsClosed (K T : Set W) := by
    have hset : (K T : Set W) = ⋂ (z : Z) (_ : |z.val.im| ≤ T) (k : Fin (analyticOrderNatAt H z)),
        ((jet z k).ker : Set W) := by
      ext u; simp [K]
    rw [hset]
    exact isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun k ↦ (jet z k).isClosed_ker
  have hKinf_closed : IsClosed (Kinf : Set W) := by
    have hset : (Kinf : Set W) = ⋂ (z : Z) (k : Fin (analyticOrderNatAt H z)),
        ((jet z k).ker : Set W) := by
      ext u; simp [Kinf]
    rw [hset]
    exact isClosed_iInter fun z ↦ isClosed_iInter fun k ↦ (jet z k).isClosed_ker
  have : ∀ (T : ℝ), CompleteSpace (K T) := fun T ↦ (hK_closed T).completeSpace_coe
  have : CompleteSpace Kinf := hKinf_closed.completeSpace_coe
  let P (T : ℝ) : W →L[ℂ] W := (K T).starProjection
  let Q : W →L[ℂ] W := Kinf.starProjection
  have hmem_KT (T : ℝ) (u : W) :
      u ∈ K T ↔ ∀ z : Z, |z.val.im| ≤ T → ∀ k, jet z k u = 0 := by
    simp [K]
  have hmem_Kinf (u : W) : u ∈ Kinf ↔ ∀ z k, jet z k u = 0 := by
    simp [Kinf]
  have hK_anti : Antitone K := by
    intro T₁ T₂ hle u hu
    rw [hmem_KT] at hu ⊢
    intro z hz k
    exact hu z (hz.trans hle) k
  have hKinf_le (T : ℝ) : Kinf ≤ K T := by
    intro u hu
    rw [hmem_Kinf] at hu
    rw [hmem_KT]
    intro z _ k
    exact hu z k
  have hP_proj (T : ℝ) : IsStarProjection (P T) :=
    ⟨(K T).isIdempotentElem_starProjection, isSelfAdjoint_starProjection (K T)⟩
  have hQ_proj : IsStarProjection Q :=
    ⟨Kinf.isIdempotentElem_starProjection, isSelfAdjoint_starProjection Kinf⟩
  have hP_range (T : ℝ) : range (P T) = {u | ∀ z : Z, |z.val.im| ≤ T → ∀ k, jet z k u = 0} := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact (hmem_KT T (P T v)).mp (Submodule.starProjection_apply_mem (K T) v)
    · intro hu
      exact ⟨u, Submodule.starProjection_eq_self_iff.mpr ((hmem_KT T u).mpr hu)⟩
  have hQ_range : range Q = {u | ∀ z k, jet z k u = 0} := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact (hmem_Kinf (Q v)).mp (Submodule.starProjection_apply_mem Kinf v)
    · intro hu
      exact ⟨u, Submodule.starProjection_eq_self_iff.mpr ((hmem_Kinf u).mpr hu)⟩
  have hP_comp_of_le {T₁ T₂ : ℝ} (hle : T₁ ≤ T₂) (u : W) :
      P T₁ (P T₂ u) = P T₂ u ∧ P T₂ (P T₁ u) = P T₂ u := by
    have h1 : P T₁ (P T₂ u) = P T₂ u :=
      Submodule.starProjection_eq_self_iff.mpr (hK_anti hle (Submodule.starProjection_apply_mem (K T₂) u))
    have h2 : P T₂ (P T₁ u) = P T₂ u := by
      have horth : u - P T₁ u ∈ (K T₂)ᗮ :=
        Submodule.orthogonal_le (hK_anti hle) (Submodule.sub_starProjection_mem_orthogonal u)
      have h0 : P T₂ (u - P T₁ u) = 0 :=
        LinearMap.mem_ker.mp ((Submodule.ker_starProjection (K T₂)).symm ▸ horth)
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    exact ⟨h1, h2⟩
  have hPQ (T : ℝ) : P T * Q = Q ∧ Q * P T = Q := by
    constructor
    · apply ContinuousLinearMap.ext
      intro u
      rw [mul_apply_eq_comp]
      exact Submodule.starProjection_eq_self_iff.mpr
        (hKinf_le T (Submodule.starProjection_apply_mem Kinf u))
    · apply ContinuousLinearMap.ext
      intro u
      rw [mul_apply_eq_comp]
      have horth : u - P T u ∈ Kinfᗮ :=
        Submodule.orthogonal_le (hKinf_le T) (Submodule.sub_starProjection_mem_orthogonal u)
      have h0 : Q (u - P T u) = 0 :=
        LinearMap.mem_ker.mp ((Submodule.ker_starProjection Kinf).symm ▸ horth)
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
  have hpyth {T₁ T₂ : ℝ} (hle : T₁ ≤ T₂) (u : W) :
      ‖P T₁ u - P T₂ u‖ ^ 2 = ‖P T₁ u‖ ^ 2 - ‖P T₂ u‖ ^ 2 := by
    have hmem : P T₂ u ∈ K T₂ := Submodule.starProjection_apply_mem (K T₂) u
    have horth : P T₁ u - P T₂ u ∈ (K T₂)ᗮ := by
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := K T₂) (P T₁ u)
      rwa [(hP_comp_of_le hle u).2] at hsub
    have hinner : inner ℂ (P T₂ u) (P T₁ u - P T₂ u) = 0 := horth (P T₂ u) hmem
    have hsum : P T₂ u + (P T₁ u - P T₂ u) = P T₁ u := by abel
    have hsq := @norm_add_sq ℂ _ _ _ _ (P T₂ u) (P T₁ u - P T₂ u)
    rw [hsum, hinner, map_zero, mul_zero, add_zero] at hsq
    linarith
  have hP_tendsto (u : W) : Tendsto (fun T ↦ P T u) atTop (𝓝 (Q u)) := by
    let f (T : ℝ) : ℝ := ‖P T u‖ ^ 2
    have hf_anti : Antitone f := by
      intro T₁ T₂ hle
      have h := hpyth hle u
      have hnn : 0 ≤ ‖P T₁ u - P T₂ u‖ ^ 2 := sq_nonneg _
      dsimp only [f]
      linarith
    have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨T, rfl⟩; exact sq_nonneg _⟩
    let L : ℝ := ⨅ T : ℝ, f T
    have hf_tendsto : Tendsto f atTop (𝓝 L) := tendsto_atTop_ciInf hf_anti hf_bdd
    have hL_le (T : ℝ) : L ≤ f T := ciInf_le hf_bdd T
    have hcauchy : CauchySeq (fun n : ℕ ↦ P (n : ℝ) u) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ : 0 < ε ^ 2 := sq_pos_of_pos hε
      obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hf_tendsto) (ε ^ 2) hδ
      obtain ⟨N, hN⟩ := exists_nat_ge T₀
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hdist_le {a b : ℝ} (ha : T₀ ≤ a) (hab : a ≤ b) : ‖P a u - P b u‖ < ε := by
        have haL : f a - L < ε ^ 2 := by
          have := hT₀ a ha
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le a))] at this
          exact this
        have hsq : ‖P a u - P b u‖ ^ 2 < ε ^ 2 := by
          rw [hpyth hab u]
          have := hL_le b
          dsimp only [f] at haL this
          linarith
        nlinarith [norm_nonneg (P a u - P b u)]
      rcases le_total m n with hmn | hnm
      · exact hdist_le (hN.trans (Nat.cast_le.mpr hm)) (Nat.cast_le.mpr hmn)
      · rw [norm_sub_rev]
        exact hdist_le (hN.trans (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr hnm)
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hP_to_v : Tendsto (fun T : ℝ ↦ P T u) atTop (𝓝 v) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hv) (ε / 2) (half_pos hε)
      obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hf_tendsto) ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge T₀
      let N := max N₁ N₂
      refine ⟨(N : ℝ), fun T hT ↦ ?_⟩
      have hNT₀ : T₀ ≤ (N : ℝ) := hN₂.trans (Nat.cast_le.mpr (le_max_right _ _))
      have h1 : dist (P T u) (P (N : ℝ) u) < ε / 2 := by
        rw [dist_eq_norm, norm_sub_rev]
        have hsq : ‖P (N : ℝ) u - P T u‖ ^ 2 < (ε / 2) ^ 2 := by
          rw [hpyth hT u]
          have hNL := hT₀ (N : ℝ) hNT₀
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le (N : ℝ)))] at hNL
          have hTL := hL_le T
          dsimp only [f] at hNL hTL
          linarith
        nlinarith [norm_nonneg (P (N : ℝ) u - P T u)]
      have h2 : dist (P (N : ℝ) u) v < ε / 2 := hN₁ N (le_max_left _ _)
      linarith [dist_triangle (P T u) (P (N : ℝ) u) v]
    have hv_mem : v ∈ Kinf := by
      rw [hmem_Kinf]
      intro z k
      have hzero : Tendsto (fun T : ℝ ↦ jet z k (P T u)) atTop (𝓝 (jet z k v)) :=
        ((jet z k).continuous.tendsto v).comp hP_to_v
      have hev : (fun T : ℝ ↦ jet z k (P T u)) =ᶠ[atTop] fun _ ↦ (0 : ℂ) := by
        filter_upwards [eventually_ge_atTop |z.val.im|] with T hT
        exact (hmem_KT T (P T u)).mp (Submodule.starProjection_apply_mem (K T) u) z hT k
      exact tendsto_nhds_unique hzero (tendsto_const_nhds.congr' hev.symm)
    have huv_orth : u - v ∈ Kinfᗮ := by
      intro w hw
      have hzero : Tendsto (fun T : ℝ ↦ inner ℂ w (u - P T u)) atTop (𝓝 (inner ℂ w (u - v))) := by
        have hsub : Tendsto (fun T : ℝ ↦ u - P T u) atTop (𝓝 (u - v)) :=
          tendsto_const_nhds.sub hP_to_v
        exact ((innerSL ℂ w).continuous.tendsto (u - v)).comp hsub
      have hev : (fun T : ℝ ↦ inner ℂ w (u - P T u)) =ᶠ[atTop] fun _ ↦ (0 : ℂ) := by
        refine .of_forall fun T ↦ ?_
        exact Submodule.sub_starProjection_mem_orthogonal (K := K T) u w (hKinf_le T hw)
      exact tendsto_nhds_unique hzero (tendsto_const_nhds.congr' hev.symm)
    have hv_eq : v = Q u := by
      have h1 : Q v = v := Submodule.starProjection_eq_self_iff.mpr hv_mem
      have h2 : Q (u - v) = 0 :=
        LinearMap.mem_ker.mp ((Submodule.ker_starProjection Kinf).symm ▸ huv_orth)
      rw [map_sub, sub_eq_zero] at h2
      exact (h2.trans h1).symm
    rwa [← hv_eq]
  have h1PQ_proj (T : ℝ) : IsStarProjection (1 - P T + Q) := by
    refine ⟨?_, ?_⟩
    · change (1 - P T + Q) * (1 - P T + Q) = 1 - P T + Q
      have hPP : P T * P T = P T := (hP_proj T).isIdempotentElem
      have hQQ : Q * Q = Q := hQ_proj.isIdempotentElem
      have hPQ1 : P T * Q = Q := (hPQ T).1
      have hQP1 : Q * P T = Q := (hPQ T).2
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hPP, hQQ, hPQ1, hQP1]
      abel
    · change star (1 - P T + Q) = 1 - P T + Q
      rw [star_add, star_sub, star_one, (hP_proj T).isSelfAdjoint.star_eq,
        hQ_proj.isSelfAdjoint.star_eq]
  have h1PQ_tendsto (u : W) : Tendsto (fun T ↦ (1 - P T + Q) u) atTop (𝓝 u) := by
    have heq : (fun T ↦ (1 - P T + Q) u) = fun T ↦ (u - P T u) + Q u := by
      funext T
      simp only [add_apply, sub_apply, one_apply_eq_self]
    rw [heq]
    simpa only [sub_add_cancel] using
      ((tendsto_const_nhds (x := u)).sub (hP_tendsto u)).add (tendsto_const_nhds (x := Q u))
  have horth_tendsto (u : W) (hu : u ∈ Q.toLinearMap.range.orthogonal) :
      Tendsto (fun T ↦ (1 - P T) u) atTop (𝓝 u) := by
    have huK : u ∈ Kinfᗮ := by
      intro w hw
      have hwR : w ∈ Q.toLinearMap.range :=
        ⟨w, Submodule.starProjection_eq_self_iff.mpr hw⟩
      exact hu w hwR
    have hQu : Q u = 0 :=
      LinearMap.mem_ker.mp ((Submodule.ker_starProjection Kinf).symm ▸ huK)
    have heq : (fun T ↦ (1 - P T) u) = fun T ↦ u - P T u := by
      funext T; simp
    rw [heq]
    simpa only [hQu, sub_zero] using (tendsto_const_nhds (x := u)).sub (hP_tendsto u)
  have hH_ana : AnalyticOnNhd ℂ H univ := (component_hasDerivAt_and_iteratedDeriv m hm χ φ).1
  have hrank (T : ℝ) (_hT : 0 < T) :
      Module.Finite ℂ ((1 - P T).toLinearMap.range) ∧
      Module.finrank ℂ ((1 - P T).toLinearMap.range) =
        ∑ᶠ z ∈ {z : ℂ | |z.im| ≤ T}, analyticOrderNatAt H z := by
    let S : Set ℂ := {z : ℂ | H z = 0 ∧ |z.im| ≤ T}
    have hS_fin : S.Finite := by
      by_contra hinf
      let box : Set ℂ := Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-T) T)
      have hbox_comp : IsCompact box :=
        (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
      have hS_sub : S ⊆ box := by
        intro z ⟨hz0, hzim⟩
        refine ⟨(z.re, z.im), ⟨⟨(hHstrip z hz0).1.le, (hHstrip z hz0).2.le⟩, abs_le.mp hzim⟩, ?_⟩
        exact Complex.equivRealProdCLM.symm_apply_apply z
      obtain ⟨z₀, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hbox_comp hS_sub
      have hfreq : ∃ᶠ z in 𝓝[≠] z₀, H z = 0 := by
        rw [frequently_nhdsWithin_iff]
        rw [accPt_iff_frequently] at hacc
        exact hacc.mono fun z ⟨hne, hz⟩ ↦ ⟨hz.1, hne⟩
      have hzero : EqOn H 0 univ :=
        hH_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z₀) hfreq
      exact hHne (funext fun z ↦ hzero (mem_univ z))
    let ZT : Finset ℂ := hS_fin.toFinset
    have hZT_mem (z : ℂ) : z ∈ ZT ↔ H z = 0 ∧ |z.im| ≤ T := hS_fin.mem_toFinset
    let JT := (z : ZT) → Fin (analyticOrderNatAt H z) → ℂ
    let jetT : W →L[ℂ] JT :=
      ContinuousLinearMap.pi fun z ↦ ContinuousLinearMap.pi fun k ↦
        jet ⟨z.val, (hZT_mem z.val).mp z.property |>.1⟩ k
    have hker_eq : (1 - P T).toLinearMap.ker = jetT.ker := by
      ext u
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        one_apply_eq_self, sub_eq_zero]
      constructor
      · intro hu
        have huK : u ∈ K T := Submodule.starProjection_eq_self_iff.mp hu.symm
        ext z k
        exact (hmem_KT T u).mp huK ⟨z.val, (hZT_mem z.val).mp z.property |>.1⟩
          ((hZT_mem z.val).mp z.property).2 k
      · intro hu
        have huK : u ∈ K T := by
          rw [hmem_KT]
          intro z hz k
          have hzT : z.val ∈ ZT := (hZT_mem z.val).mpr ⟨z.property, hz⟩
          have h := congrFun (congrFun hu ⟨z.val, hzT⟩) k
          exact h
        exact (Submodule.starProjection_eq_self_iff.mpr huK).symm
    have hsurjT : Surjective jetT := by
      obtain ⟨jet₀, hjet₀, ⟨lift, hlift⟩, -⟩ :=
        mellinComponent_finiteJets m hm χ hms φ a b hab ZT hHne hHstrip
          (fun z hz ↦ ((hZT_mem z).mp hz).1)
      obtain ⟨inc, -, -, hinc⟩ := modulatedIntervalSobolev_dense_prev m hm a b s hab.le hs
        univ isOpen_univ ordConnected_univ (subset_univ _)
      intro x
      refine ⟨inc (lift x), ?_⟩
      ext z k
      change jet ⟨z.val, _⟩ k (inc (lift x)) = x z k
      rw [hjet ⟨z.val, _⟩ k (lift x) (inc (lift x)) (hinc (lift x)),
        ← hjet₀ (lift x) z k, hlift x]
    let e1 : (W ⧸ (1 - P T).toLinearMap.ker) ≃ₗ[ℂ] (1 - P T).toLinearMap.range :=
      (1 - P T).toLinearMap.quotKerEquivRange
    let e2 : (W ⧸ jetT.ker) ≃ₗ[ℂ] JT := jetT.toLinearMap.quotKerEquivOfSurjective hsurjT
    let e3 : (W ⧸ (1 - P T).toLinearMap.ker) ≃ₗ[ℂ] (W ⧸ jetT.ker) :=
      Submodule.quotEquivOfEq _ _ hker_eq
    let e : (1 - P T).toLinearMap.range ≃ₗ[ℂ] JT := e1.symm.trans (e3.trans e2)
    have hfin : Module.Finite ℂ ((1 - P T).toLinearMap.range) := Module.Finite.equiv e.symm
    have hdim : Module.finrank ℂ ((1 - P T).toLinearMap.range) =
        ∑ z ∈ ZT, analyticOrderNatAt H z := by
      rw [e.finrank_eq]
      dsimp only [JT]
      rw [Module.finrank_pi_fintype]
      have hcard (z : ZT) : Module.finrank ℂ (Fin (analyticOrderNatAt H z) → ℂ) =
          analyticOrderNatAt H z := by
        rw [Module.finrank_pi_fintype]
        simp
      simp_rw [hcard]
      exact Finset.sum_coe_sort ZT (fun z ↦ analyticOrderNatAt H z)
    have hfinsum : (∑ᶠ z ∈ {z : ℂ | |z.im| ≤ T}, analyticOrderNatAt H z) =
        ∑ z ∈ ZT, analyticOrderNatAt H z := by
      rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := ZT)]
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [indicator_of_mem ((hZT_mem z).mp hz).2]
      · intro z hz
        rw [Function.mem_support] at hz
        have hzim : |z.im| ≤ T := by
          by_contra hnot
          exact hz (indicator_of_notMem hnot _)
        rw [indicator_of_mem hzim] at hz
        have hHz : H z = 0 := by
          by_contra hne
          have h0 : analyticOrderAt H z = 0 :=
            (hH_ana z (mem_univ z)).analyticOrderAt_eq_zero.mpr hne
          have h0' : analyticOrderNatAt H z = 0 := by simp [analyticOrderNatAt, h0]
          exact hz h0'
        exact (hZT_mem z).mpr ⟨hHz, hzim⟩
    exact ⟨hfin, hdim.trans hfinsum.symm⟩
  exact ⟨jet, hjet, P, Q,
    fun T _ ↦ ⟨hP_proj T, hP_range T⟩,
    ⟨hQ_proj, hQ_range⟩,
    hP_tendsto,
    fun T _ ↦ h1PQ_proj T,
    h1PQ_tendsto,
    hrank,
    horth_tendsto⟩

end StripJets

end ApproximateUnits

section Trace

variable [SecondCountableTopology G]
variable (μ : Measure G) [μ.IsHaarMeasure]
variable (m : G →ₜ* ℝ≥0ˣ)

set_option quotPrecheck false in
local notation "weightDensity" => (fun a b s x ↦
  intervalSobolevDensity a b s (Real.log ((m x).val : ℝ)))
local notation "weightedMeasure" => (fun a b s ↦
  μ.withDensity (fun x ↦ ENNReal.ofReal (weightDensity a b s x)))
set_option quotPrecheck false in
local notation "W" => (fun a b s ↦
  CompactIntervalSobolev μ (fun x ↦ Real.log ((m x).val : ℝ)) a b s)

/-- Paper: §10.3.3.1, p. 580. A bounded Haar-measurable compactly supported kernel
acts by convolution on each compact Hardy–Sobolev stage. -/
theorem exists_hardySobolevConvolution (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s)
    (φ : G → ℂ) (_hφ : AEMeasurable φ μ) (_hc : HasCompactSupport φ)
    (_hb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    ∃ A : W a b s →L[ℂ] W a b s, ∀ u,
      ∀ᵐ x ∂μ, Integrable (fun g ↦ φ g * u (g⁻¹ * x)) μ ∧
        A u x = lcaConvolution μ φ u x := by
  let V := W a b s
  let τ := hardySobolevTranslation μ m a b s _hab _hs
  have hτ := (exists_hardySobolevTranslation μ m a b s _hab _hs).choose_spec.2
  obtain ⟨M, hM⟩ := _hb
  have htop := memLp_top_of_bound _hφ.aestronglyMeasurable M (.of_forall hM)
  have hi : Integrable φ μ :=
    memLp_one_iff_integrable.mp (htop.mono_exponent_of_measure_support_ne_top
      (fun _ ↦ image_eq_zero_of_notMem_tsupport) _hc.measure_lt_top.ne le_top)
  have horbit (u : V) : Integrable (fun g ↦ φ g • τ g u) μ :=
    integrable_smul_orbit μ hi _hc (hτ.comp (Continuous.prodMk_left u))
  let L : V →ₗ[ℂ] V :=
    { toFun := fun u ↦ ∫ g, φ g • τ g u ∂μ
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add]
        exact integral_add (horbit u) (horbit v)
      map_smul' := fun c u ↦ by simp only [map_smul, smul_comm (φ _) c, integral_smul, RingHom.id_apply] }
  let logm (g : G) := Real.log ((m g).val : ℝ)
  let B (g : G) := max (Real.exp (a * logm g)) (Real.exp (b * logm g)) * (1 + |logm g|) ^ (s / 2)
  have hlog : Continuous logm :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).log
      fun x ↦ NNReal.coe_ne_zero.mpr (m x).ne_zero
  have hB : Continuous B := by
    refine Continuous.mul ((Real.continuous_exp.comp (continuous_const.mul hlog)).max
      (Real.continuous_exp.comp (continuous_const.mul hlog))) ?_
    exact (continuous_const.add hlog.abs).rpow_const fun g ↦ Or.inl
      (ne_of_gt (by positivity : 0 < 1 + |logm g|))
  obtain ⟨C, hC⟩ := _hc.exists_bound_of_continuousOn hB.continuousOn
  refine ⟨L.mkContinuous ((∫ g, ‖φ g‖ ∂μ) * C) (fun u ↦ ?_), fun u ↦
    hardySobolev_orbit_integral μ m a b s _hab _hs hi _hc u⟩
  calc ‖∫ g, φ g • τ g u ∂μ‖ ≤ ∫ g, ‖φ g • τ g u‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g, ‖φ g‖ * (C * ‖u‖) ∂μ := by
      apply integral_mono (horbit u).norm (hi.norm.mul_const _)
      intro g
      change ‖φ g • τ g u‖ ≤ ‖φ g‖ * (C * ‖u‖)
      rw [norm_smul]
      by_cases hg : φ g = 0
      · simp [hg]
      · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply ((τ g).le_opNorm u).trans
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_hardySobolevTranslation_le μ m a b s _hab _hs g).trans
          ((le_abs_self (B g)).trans (hC g (subset_tsupport _ hg)))
    _ = _ := by rw [integral_mul_const, mul_assoc]

/-- Paper: §10.3.3.1, p. 580. The integrated regular representation for a bounded
measurable compactly supported symbol is the operator given by convolution. -/
def hardySobolevConvolution (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (φ : G → ℂ) (hφ : AEMeasurable φ μ) (hc : HasCompactSupport φ)
    (hb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    W a b s →L[ℂ] W a b s :=
  (exists_hardySobolevConvolution μ m a b s hab hs φ hφ hc hb).choose

/-- Paper: §10.3.3.1, p. 580. Applying the integrated operator gives the stated
convolution integral almost everywhere, with integrability of the integrand. -/
theorem hardySobolevConvolution_apply (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (φ : G → ℂ) (hφ : AEMeasurable φ μ) (hc : HasCompactSupport φ)
    (hb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) (u : W a b s) :
    ∀ᵐ x ∂μ, Integrable (fun g ↦ φ g * u (g⁻¹ * x)) μ ∧
      hardySobolevConvolution μ m a b s hab hs φ hφ hc hb u x = lcaConvolution μ φ u x :=
  (exists_hardySobolevConvolution μ m a b s hab hs φ hφ hc hb).choose_spec u

/-- Paper: §10.3.3.1, p. 580. On a test function the operator used for the
trace is the regularized action of Definition 10.3.1.1. -/
theorem hardySobolevConvolution_eq_testAction (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport G) (hφ : AEMeasurable φ.val μ)
    (hb : ∃ C : ℝ, ∀ x, ‖φ.val x‖ ≤ C) :
    hardySobolevConvolution μ m a b s hab hs φ.val hφ φ.property.2 hb =
      hardySobolevTestAction μ m a b s hab hs φ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  apply (withDensity_absolutelyContinuous μ _).ae_eq
  filter_upwards [hardySobolevConvolution_apply μ m a b s hab hs φ.val hφ φ.property.2 hb u,
    hardySobolevTestAction_apply μ m a b s hab hs φ u] with x hx hy
  exact hx.2.trans hy.symm

/-- Paper: §10.3.3.1, p. 580. For a point of the interval the twisted decay tests are
dense in the untwisted weighted Hilbert space. Membership is expressed using a common
almost-everywhere representative. -/
theorem dense_modulationWeight_modulatedExponentialDecay (hm : IsModulation m)
    (hms : Surjective m) (I : Set ℝ) (hI : OrdConnected I) (c : ℝ) (hc : c ∈ I)
    (s : ℝ) (hs : 0 ≤ s) :
    Dense {u : W 0 0 s | ∃ f : ModulatedExponentialDecay m I,
      (u : G → ℂ) =ᵐ[μ] modulationWeight m c f.val} := by
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  obtain ⟨j, -, hjd, hj⟩ := modulatedIntervalSobolev_dense_prev m hm 0 0 s le_rfl hs
    univ isOpen_univ ordConnected_univ (subset_univ _)
  obtain ⟨e, he, -, -, -⟩ := modulatedIntervalSobolevFamily_changeHaar μ m hm s hs hms 0 0 le_rfl
  have hμν : μ ≪ ν :=
    Measure.absolutelyContinuous_of_le_smul (Measure.isMulLeftInvariant_eq_smul μ ν).le
  have hdense : Dense (range (e ∘ j)) := e.surjective.denseRange.comp hjd e.continuous
  refine hdense.mono ?_
  rintro _ ⟨f, rfl⟩
  have htw (a b : ℝ) (g : G → ℂ) :
      modulationWeight m a (modulationWeight m b g) = modulationWeight m (a + b) g := by
    ext x
    change (((m x).val : ℝ) ^ a : ℝ) * ((((m x).val : ℝ) ^ b : ℝ) * g x) =
      (((m x).val : ℝ) ^ (a + b) : ℝ) * g x
    rw [← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add (NNReal.coe_pos.mpr (Units.zero_lt (m x)))]
  have hmem : modulationWeight m (-c) f.val ∈ modulatedExponentialDecaySubmodule m I := by
    show modulationWeight m (-c) f.val ∈
      ⨅ a : I, (schwartzBruhatSubmodule G).comap (modulationWeight m a)
    rw [Submodule.mem_iInf]
    rintro ⟨a, _⟩
    rw [Submodule.mem_comap, htw]
    exact modulationWeight_mem_schwartzBruhat m univ ⟨a + (-c), mem_univ _⟩ f
  refine ⟨⟨modulationWeight m (-c) f.val, hmem⟩, ?_⟩
  rw [htw, add_neg_cancel, modulationWeight_zero]
  exact (he (j f)).trans (hμν.ae_eq (hj f))

section Cutoffs

set_option quotPrecheck false in
local notation "moduleValue" => (fun x ↦ ((m x).val : ℝ))

/-- Paper: Definition 10.3.3.1, p. 581. A cutoff is an inversion-symmetric
nonnegative radial function with supremum one, supported in the outer annulus and
equal to one on the inner annulus of positive width. Its profile is smooth off a
finite set with finite one-sided limits of every derivative. -/
structure IsModulatedCutoff (Λ ε : ℝ) (ρ : G → ℝ) : Prop where
  one_lt_radius : 1 < Λ
  width_pos : 0 < ε
  plateau_nonempty : Λ⁻¹ + ε < Λ - ε
  nonneg : ∀ x, 0 ≤ ρ x
  abs_le_one : ∀ x, |ρ x| ≤ 1
  sup_eq_one : sSup (range ρ) = 1
  profile : ∃ (q : ℝ → ℝ) (jumps : Finset ℝ),
    (∀ x, ρ x = q (moduleValue x)) ∧ (↑jumps : Set ℝ) ⊆ Ioi 0 ∧
    ContDiffOn ℝ ∞ q (Ioi 0 \ (↑jumps : Set ℝ)) ∧
    ∀ c ∈ jumps, ∀ n : ℕ, ∃ l r : ℝ,
      Tendsto (iteratedDeriv n q) (𝓝[<] c) (𝓝 l) ∧
      Tendsto (iteratedDeriv n q) (𝓝[>] c) (𝓝 r)
  inv_eq : ∀ x, ρ x = ρ x⁻¹
  support_subset : tsupport ρ ⊆ moduleValue ⁻¹' Icc Λ⁻¹ Λ
  eq_one : EqOn ρ 1 (moduleValue ⁻¹' Icc (Λ⁻¹ + ε) (Λ - ε))

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
/-- The outer radius of a cutoff is positive. -/
theorem IsModulatedCutoff.radius_pos {Λ ε : ℝ} {ρ : G → ℝ}
    (h : IsModulatedCutoff m Λ ε ρ) : 0 < Λ :=
  zero_lt_one.trans h.one_lt_radius

/-- Paper: Definition 10.3.3.1, p. 581. A cutoff equals one at the identity
whenever the inner module band contains one.
Deviation: Sanity check on the plateau condition. -/
theorem IsModulatedCutoff.apply_one {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) (_h₁ : Λ⁻¹ + ε ≤ 1) (_h₂ : 1 ≤ Λ - ε) :
    ρ 1 = 1 :=
  hρ.eq_one (by
    change ((m 1).val : ℝ) ∈ Icc (Λ⁻¹ + ε) (Λ - ε)
    rw [map_one, Units.val_one, NNReal.coe_one]
    exact ⟨_h₁, _h₂⟩)

/-- Paper: Definition 10.3.3.1, p. 581. The piecewise smooth profile gives a
measurable function on the group.
Deviation: This is the measurability needed to act on weighted L². -/
theorem IsModulatedCutoff.measurable {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    Measurable ρ := by
  obtain ⟨q, jumps, hfactor, _, hq, _⟩ := hρ.profile
  have hmeas : Measurable (fun t : Ioi (0 : ℝ) ↦ q t.val) := by
    apply ContinuousOn.measurable_of_countable_compl (s := (Subtype.val ⁻¹' (jumps : Set ℝ))ᶜ)
    · exact hq.continuousOn.comp continuous_subtype_val.continuousOn
        fun t ht ↦ ⟨t.property, ht⟩
    · rw [compl_compl]
      exact jumps.finite_toSet.countable.preimage Subtype.val_injective
  let modulePos (x : G) : Ioi (0 : ℝ) := ⟨(m x).val, NNReal.coe_pos.mpr (Units.zero_lt _)⟩
  have hmodule : Continuous modulePos :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).subtype_mk _
  rw [funext hfactor]
  exact hmeas.comp hmodule.measurable

/-- Paper: Definition 10.3.3.1, p. 581. A smooth cutoff is a cutoff whose
complex-valued realization on the group is Bruhat smooth. -/
def IsSmoothModulatedCutoff (Λ ε : ℝ) (ρ : G → ℝ) : Prop :=
  IsModulatedCutoff m Λ ε ρ ∧ IsBruhatSmooth (fun x ↦ (ρ x : ℂ))

/-- Paper: Definition 10.3.3.1, p. 581. A smooth cutoff is continuous on the
group, including at module values where the piecewise smooth definition permits jumps.
Deviation: Sanity check on the smoothness requirement. -/
theorem IsSmoothModulatedCutoff.continuous {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsSmoothModulatedCutoff m Λ ε ρ) :
    Continuous ρ := by
  obtain ⟨k, hk, _, hDescend⟩ := hρ.2 0
  have hkCompact : IsCompact (k : Set G) := by
    let A : OpenCompactlyGeneratedSubgroups (PontryaginDual G) := ⟨lcaAnnihilator k, hk.2⟩
    obtain ⟨_, _, _, hker, hCompact⟩ := lca_dualSubgroup_quotient A
    rwa [hker, show lcaDualAnnihilator A.val = k from lcaDualAnnihilator_annihilator k hk.1]
      at hCompact
  rw [continuous_iff_continuousAt]
  intro x
  -- Use a compact generating set containing the point, a neighborhood, and the good subgroup.
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds (1 : G)
  let L := insert x (U ∪ (k : Set G))
  let H := Subgroup.closure L
  have hLH : L ⊆ (H : Set G) := Subgroup.subset_closure
  have hL : L ∈ 𝓝 (1 : G) :=
    mem_of_superset hU (subset_union_left.trans (subset_insert _ _))
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds (mem_of_superset hL hLH)
  have hGen : IsCompactlyGeneratedGroup H :=
    ⟨Subtype.val ⁻¹' L, continuous_subtype_val.continuousAt.preimage_mem_nhds hL,
      (H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal.isCompact_preimage
        ((hUc.union hkCompact).insert x), Subgroup.closure_preimage_eq_top L⟩
  let p : BruhatStructuralPair G :=
    ⟨(H, OrderDual.toDual k), hH, hGen, hk,
      subset_union_right.trans ((subset_insert _ _).trans hLH)⟩
  obtain ⟨e⟩ := p.elementary
  obtain ⟨f₀, hf₀, hSmooth⟩ := hDescend p rfl
  let RealCoords := EuclideanSpace ℝ (Fin e.realDim)
  let TorusCover := EuclideanSpace ℝ (Fin e.torusDim)
  let DiscreteCoords := (Fin e.latticeRank → ℤ) × e.finiteFactor
  let Elementary := ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor
  let cover : (RealCoords × TorusCover) × DiscreteCoords → Elementary := fun u ↦ elementaryCover u.1 u.2.1 u.2.2
  have hq : IsOpenQuotientMap (fun u : TorusCover ↦ fun i ↦ (u i : AddCircle (1 : ℝ))) :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
      (PiLp.homeomorph 2 (fun _ : Fin e.torusDim ↦ ℝ)).isOpenQuotientMap
  have hCover : IsOpenQuotientMap cover :=
    (Homeomorph.prodAssoc RealCoords (Fin e.torusDim → AddCircle (1 : ℝ)) DiscreteCoords).isOpenQuotientMap.comp
      ((IsOpenQuotientMap.id.prodMap hq).prodMap IsOpenQuotientMap.id)
  let g : Elementary → ℂ := fun y ↦ f₀ (e.equiv.symm (Multiplicative.ofAdd y))
  have hg : Continuous g := by
    apply hCover.continuous_comp_iff.mp
    exact continuous_prod_of_discrete_right.mpr fun d ↦ (hSmooth e d.1 d.2).continuous
  have hf₀c : Continuous f₀ := by
    have hc : Continuous (fun y : p.quotient ↦ g (e.equiv y).toAdd) := hg.comp e.equiv.continuous
    simpa only [g, ofAdd_toAdd, e.equiv.symm_apply_apply] using hc
  have hlocal : Continuous (fun y : H ↦ ρ y.val) := by
    have hc : Continuous (fun y : H ↦ (f₀ (QuotientGroup.mk y)).re) :=
      Complex.continuous_re.comp (hf₀c.comp QuotientGroup.continuous_mk)
    simpa only [hf₀, Complex.ofReal_re] using hc
  exact hH.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
    (hlocal.continuousAt (x := (⟨x, hLH (mem_insert _ _)⟩ : H)))

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
/-- A smooth function of the logarithmic module is Bruhat smooth. On each
structural quotient, compose the descended positive quasi-character with log. -/
theorem isBruhatSmooth_logProfile (m : G →ₜ* ℝ≥0ˣ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    IsBruhatSmooth (fun x ↦ (f (Real.log ((m x).val : ℝ)) : ℂ)) := by
  let χ : QuasiCharacter G :=
    { toFun := fun x ↦ ((m x).val : ℝ)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp
      continuous_toFun := Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)) }
  intro p
  obtain ⟨k, hk, hinv, hdesc⟩ :=
    (mem_bruhatSmoothSubmodule_iff _).1 (quasiCharacter_mem_bruhatSmooth χ) p
  refine ⟨k, hk, fun h x ↦ congrArg (fun z : ℂ ↦ (f (Real.log z.re) : ℂ)) (hinv h x), ?_⟩
  intro a ha
  obtain ⟨q, hq, hdiff⟩ := hdesc a ha
  have hpos (y : a.quotient) : 0 < (q y).re := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hq]
    exact NNReal.coe_pos.mpr (Units.zero_lt _)
  refine ⟨fun y ↦ (f (Real.log (q y).re) : ℂ),
    fun x ↦ congrArg (fun z : ℂ ↦ (f (Real.log z.re) : ℂ)) (hq x), ?_⟩
  intro e z b
  exact (hf.of_le (by simp)).comp
    ((Complex.reCLM.contDiff.comp (hdiff e z b)).log fun x ↦ (hpos _).ne')

/-- Paper: Definition 10.3.3.1, p. 581. On the positive module axis the radial profile
takes values in the unit interval, is invariant under inversion, vanishes outside the
outer band, and is one on the inner band. All derivatives have finite one-sided limits
at its finitely many possible jumps. Values outside the positive axis are immaterial. -/
structure IsModulatedCutoffProfile (Λ ε : ℝ) (q : ℝ → ℝ) : Prop where
  one_lt_radius : 1 < Λ
  width_pos : 0 < ε
  plateau_nonempty : Λ⁻¹ + ε < Λ - ε
  unit_interval : ∀ t > 0, q t ∈ Icc 0 1
  symmetric : ∀ t > 0, q t = q t⁻¹
  vanishes : ∀ t > 0, t ∉ Icc Λ⁻¹ Λ → q t = 0
  plateau : EqOn q 1 (Icc (Λ⁻¹ + ε) (Λ - ε))
  regularity : ∃ D : Finset ℝ, (D : Set ℝ) ⊆ Ioi 0 ∧
    ContDiffOn ℝ ∞ q (Ioi 0 \ (D : Set ℝ)) ∧
    ∀ c ∈ D, ∀ n : ℕ, ∃ l r : ℝ,
      Tendsto (iteratedDeriv n q) (𝓝[<] c) (𝓝 l) ∧
      Tendsto (iteratedDeriv n q) (𝓝[>] c) (𝓝 r)

/-- Paper: Definition 10.3.3.1, p. 581. For a surjective module the group cutoffs
are exactly the pullbacks of radial cutoff profiles. -/
theorem isModulatedCutoff_iff_profile (hms : Surjective m) (Λ ε : ℝ) (ρ : G → ℝ) :
    IsModulatedCutoff m Λ ε ρ ↔
      ∃ q : ℝ → ℝ, IsModulatedCutoffProfile Λ ε q ∧
        ρ = fun x ↦ q (moduleValue x) := by
  have hlift : ∀ t > (0 : ℝ), ∃ x : G, moduleValue x = t := fun t ht ↦ by
    obtain ⟨x, hx⟩ := hms (Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne'))
    exact ⟨x, by show ((m x).val : ℝ) = t; rw [hx]; rfl⟩
  have hr : Continuous moduleValue :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)
  have hpos (x : G) : 0 < moduleValue x := NNReal.coe_pos.mpr (Units.zero_lt (m x))
  have hinv (x : G) : moduleValue x⁻¹ = (moduleValue x)⁻¹ := by
    simp [map_inv]
  constructor
  · intro h
    obtain ⟨q, jumps, hfactor, hjumps, hdiff, hlim⟩ := h.profile
    refine ⟨q, ⟨h.one_lt_radius, h.width_pos, h.plateau_nonempty, ?_, ?_, ?_, ?_,
      ⟨jumps, hjumps, hdiff, hlim⟩⟩, funext hfactor⟩
    · intro t ht
      obtain ⟨x, rfl⟩ := hlift t ht
      rw [← hfactor x]
      exact ⟨h.nonneg x, (le_abs_self _).trans (h.abs_le_one x)⟩
    · intro t ht
      obtain ⟨x, rfl⟩ := hlift t ht
      rw [← hinv x, ← hfactor x, ← hfactor x⁻¹]
      exact h.inv_eq x
    · intro t ht hnot
      obtain ⟨x, rfl⟩ := hlift t ht
      rw [← hfactor x]
      exact image_eq_zero_of_notMem_tsupport fun hx ↦ hnot (h.support_subset hx)
    · intro t ht
      have htp : 0 < t := (add_pos (inv_pos.mpr h.radius_pos) h.width_pos).trans_le ht.1
      obtain ⟨x, rfl⟩ := hlift t htp
      rw [← hfactor x]
      exact h.eq_one ht
  · rintro ⟨q, hq, rfl⟩
    have hΛ : 0 < Λ := zero_lt_one.trans hq.one_lt_radius
    refine ⟨hq.one_lt_radius, hq.width_pos, hq.plateau_nonempty,
      fun x ↦ (hq.unit_interval _ (hpos x)).1,
      fun x ↦ abs_le.mpr ⟨by linarith [(hq.unit_interval _ (hpos x)).1],
        (hq.unit_interval _ (hpos x)).2⟩,
      ?_, ?_, ?_, ?_, fun x hx ↦ hq.plateau hx⟩
    · obtain ⟨x, hx⟩ := hlift (Λ⁻¹ + ε) (add_pos (inv_pos.mpr hΛ) hq.width_pos)
      have h1 : q (moduleValue x) = 1 := by
        rw [hx]
        exact hq.plateau ⟨le_rfl, hq.plateau_nonempty.le⟩
      exact IsGreatest.csSup_eq ⟨⟨x, h1⟩,
        forall_mem_range.mpr fun y ↦ (hq.unit_interval _ (hpos y)).2⟩
    · obtain ⟨D, hD, hdiff, hlim⟩ := hq.regularity
      exact ⟨q, D, fun _ ↦ rfl, hD, hdiff, hlim⟩
    · intro x
      rw [hinv x]
      exact hq.symmetric _ (hpos x)
    · refine closure_minimal (fun x hx ↦ ?_) (isClosed_Icc.preimage hr)
      by_contra hnot
      exact hx (hq.vanishes _ (hpos x) hnot)

/-- Paper: Definition 10.3.3.1, p. 581. Every admissible radius and width admit a
smooth radial cutoff. Pulling the profile back along the module gives the smooth symbol. -/
theorem exists_smoothModulatedCutoff (hm : IsModulation m) (hms : Surjective m)
    (Λ ε : ℝ) (hΛ : 1 < Λ) (hε : 0 < ε) (hband : Λ⁻¹ + ε < Λ - ε) :
    ∃ q : ℝ → ℝ, IsModulatedCutoffProfile Λ ε q ∧ ContDiffOn ℝ ∞ q (Ioi 0) ∧
      IsBruhatSmooth (fun x ↦ (q (moduleValue x) : ℂ)) := by
  have hΛpos : 0 < Λ := zero_lt_one.trans hΛ
  have hlo_pos : 0 < Λ⁻¹ + ε := add_pos (inv_pos.mpr hΛpos) hε
  have hhi_pos : 0 < Λ - ε := hlo_pos.trans hband
  let a := Real.log (Λ⁻¹ + ε)
  let b := Real.log (Λ - ε)
  let rOut := Real.log Λ
  let rIn := max |a| |b|
  have hab : a < b := Real.log_lt_log hlo_pos hband
  have ha_lo : -rOut < a := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (inv_pos.mpr hΛpos) (lt_add_of_pos_right _ hε)
  have hb_hi : b < rOut := Real.log_lt_log hhi_pos (sub_lt_self _ hε)
  have hrIn_pos : 0 < rIn := by
    by_contra hle
    push Not at hle
    have ha0 : a = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
    have hb0 : b = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hle)
    linarith
  have hrIn_lt : rIn < rOut :=
    max_lt (abs_lt.mpr ⟨ha_lo, hab.trans hb_hi⟩) (abs_lt.mpr ⟨ha_lo.trans hab, hb_hi⟩)
  let B : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let q (t : ℝ) : ℝ := B (Real.log t)
  have hsmooth : ContDiffOn ℝ ∞ q (Ioi 0) :=
    B.contDiff.comp_contDiffOn fun x hx ↦
      (Real.contDiffAt_log.mpr (mem_Ioi.mp hx).ne').contDiffWithinAt
  refine ⟨q, ⟨hΛ, hε, hband, fun _ _ ↦ ⟨B.nonneg, B.le_one⟩, fun t _ ↦ ?_,
    fun t ht hnot ↦ ?_, fun t ht ↦ ?_, ⟨∅, by simp, by simpa using hsmooth, by simp⟩⟩,
    hsmooth, isBruhatSmooth_logProfile m (Complex.ofRealCLM.contDiff.comp B.contDiff)⟩
  · change B (Real.log t) = B (Real.log t⁻¹)
    rw [Real.log_inv, B.neg]
  · change B (Real.log t) = 0
    by_contra hne
    have hmem : Real.log t ∈ Metric.ball (0 : ℝ) rOut := B.support_eq ▸ hne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    obtain ⟨hl, hu⟩ := abs_lt.mp hmem
    apply hnot
    refine ⟨?_, ?_⟩
    · rw [← Real.log_le_log_iff (inv_pos.mpr hΛpos) ht, Real.log_inv]
      exact hl.le
    · rw [← Real.log_le_log_iff ht hΛpos]
      exact hu.le
  · apply B.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    have htp : 0 < t := hlo_pos.trans_le ht.1
    have h1 : a ≤ Real.log t := Real.log_le_log hlo_pos ht.1
    have h2 : Real.log t ≤ b := Real.log_le_log htp ht.2
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      h2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- A smooth group cutoff at radius two and width one quarter. -/
theorem exists_smoothModulatedCutoff_radius_two (_hm : IsModulation m) (_hms : Surjective m) :
    ∃ ρ : G → ℝ, IsSmoothModulatedCutoff m 2 (1 / 4) ρ := by
  let B : ContDiffBump (0 : ℝ) :=
    ⟨Real.log (7 / 4), Real.log 2, Real.log_pos (by norm_num),
      Real.log_lt_log (by norm_num) (by norm_num)⟩
  let r (x : G) : ℝ := (m x).val
  have hr : Continuous r := NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)
  have hpos (x : G) : 0 < r x := NNReal.coe_pos.mpr (Units.zero_lt _)
  let ρ (x : G) := B (Real.log (r x))
  have h1 : ρ 1 = 1 := by
    apply B.one_of_mem_closedBall
    simp [r, B.rIn_pos.le]
  refine ⟨ρ, ⟨by norm_num, by norm_num, by norm_num,
    fun _ ↦ B.nonneg, fun x ↦ (abs_of_nonneg (B.nonneg (x := Real.log (r x)))) ▸ B.le_one,
    ?_, ?_, ?_, ?_, ?_⟩, isBruhatSmooth_logProfile m (Complex.ofRealCLM.contDiff.comp B.contDiff)⟩
  · exact IsGreatest.csSup_eq ⟨⟨1, h1⟩, forall_mem_range.mpr fun _ ↦ B.le_one⟩
  · refine ⟨fun t ↦ B (Real.log t), ∅, fun _ ↦ rfl, by simp, ?_, by simp⟩
    simp only [Finset.coe_empty, sdiff_empty]
    exact B.contDiff.comp_contDiffOn (fun x hx ↦ (Real.contDiffAt_log.mpr (mem_Ioi.mp hx).ne').contDiffWithinAt)
  · intro x
    change B (Real.log ((m x).val : ℝ)) = B (Real.log ((m x⁻¹).val : ℝ))
    rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv, B.neg]
  · apply closure_minimal _ (isClosed_Icc.preimage hr)
    intro x hx
    have hmem : Real.log (r x) ∈ support B := hx
    rw [B.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    obtain ⟨hl, hu⟩ := abs_lt.mp hmem
    change (2 : ℝ)⁻¹ ≤ r x ∧ r x ≤ 2
    rw [← Real.log_le_log_iff (by norm_num) (hpos x), Real.log_inv,
      ← Real.log_le_log_iff (hpos x) (by norm_num)]
    exact ⟨hl.le, hu.le⟩
  · intro x hx
    apply B.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    change -Real.log (7 / 4) ≤ _ ∧ _ ≤ Real.log (7 / 4)
    rw [← Real.log_inv, Real.log_le_log_iff (by norm_num) (hpos x),
      Real.log_le_log_iff (hpos x) (by norm_num)]
    change (2 : ℝ)⁻¹ + 1 / 4 ≤ r x ∧ r x ≤ 2 - 1 / 4 at hx
    constructor <;> linarith [hx.1, hx.2]

/-- Paper: Remark 10.3.3.2, p. 582. Multiplication by a measurable symbol
bounded in absolute value by one defines a contractive endomorphism.
Deviation: This uses an arbitrary L² measure so the same construction applies to each
Hardy–Sobolev weight. -/
theorem exists_lpCutoffMultiplier (ν : Measure G) (ρ : G → ℝ) (_hm : Measurable ρ)
    (_hb : ∀ x, |ρ x| ≤ 1) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, ‖T‖ ≤ 1 ∧
      ∀ u, (T u : G → ℂ) =ᵐ[ν] fun x ↦ (ρ x : ℂ) * u x := by
  let symbol (x : G) : ℂ := ρ x
  have hbound (x : G) : ‖symbol x‖ ≤ 1 := by
    simpa only [symbol, Complex.norm_real, Real.norm_eq_abs] using _hb x
  have hsymbol : MemLp symbol ∞ ν :=
    memLp_top_of_bound (Complex.measurable_ofReal.comp _hm).aestronglyMeasurable
      1 (.of_forall hbound)
  let multiply := ContinuousLinearMap.mul ℂ ℂ
  let T := multiply.holderL ν ∞ 2 2 (hsymbol.toLp symbol)
  have hT (u : Lp ℂ 2 ν) : (T u : G → ℂ) =ᵐ[ν] fun x ↦ symbol x * u x :=
    (multiply.coeFn_holder (r := 2) (hsymbol.toLp symbol) u).trans <|
      hsymbol.coeFn_toLp.mono fun x hx ↦ congrArg (· * u x) hx
  refine ⟨T, T.opNorm_le_bound zero_le_one (fun u ↦ ?_), hT⟩
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hT u] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbound x)

/-- Paper: Definition 10.3.3.1, p. 581. The cutoff operator is pointwise multiplication
on the space of square-integrable classes.
Deviation: Its measure is a parameter. Applying the operator to the weighted
measure gives the Hardy–Sobolev cutoff. -/
def lpCutoffMultiplier (ν : Measure G) (ρ : G → ℝ) (hm : Measurable ρ)
    (hb : ∀ x, |ρ x| ≤ 1) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (exists_lpCutoffMultiplier ν ρ hm hb).choose

/-- Paper: (10.3.3.2), p. 581. Representatives of the cutoff operator agree
almost everywhere with the product by the symbol. -/
theorem lpCutoffMultiplier_apply (ν : Measure G) (ρ : G → ℝ) (hm : Measurable ρ)
    (hb : ∀ x, |ρ x| ≤ 1) (u : Lp ℂ 2 ν) :
    (lpCutoffMultiplier ν ρ hm hb u : G → ℂ) =ᵐ[ν] fun x ↦ (ρ x : ℂ) * u x :=
  (exists_lpCutoffMultiplier ν ρ hm hb).choose_spec.2 u

/-- Paper: Definition 10.3.3.1, p. 581. A cutoff gives a truncation operator
on square-integrable classes for the chosen measure. -/
def modulatedCutoffOperator (ν : Measure G) {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  lpCutoffMultiplier ν ρ hρ.measurable hρ.abs_le_one

/-- Paper: (10.3.3.2), p. 581. The truncation multiplies by the cutoff on almost
every representative value. -/
theorem modulatedCutoffOperator_apply (ν : Measure G) {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) (u : Lp ℂ 2 ν) :
    (modulatedCutoffOperator m ν hρ u : G → ℂ) =ᵐ[ν]
      fun x ↦ (ρ x : ℂ) * u x :=
  lpCutoffMultiplier_apply ν ρ hρ.measurable hρ.abs_le_one u

/-- Paper: Remark 10.3.3.2, p. 582. A nonnegative cutoff acts by a
positive self-adjoint operator on weighted L². -/
theorem modulatedCutoffOperator_isPositive (ν : Measure G) {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    (modulatedCutoffOperator m ν hρ).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff_complex _).2
  intro u
  have hinner : inner ℂ (modulatedCutoffOperator m ν hρ u) u =
      ((∫ x, ρ x * ‖u x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [modulatedCutoffOperator_apply m ν hρ u] with x hx
    rw [hx, ← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp
  rw [hinner]
  exact ⟨rfl, integral_nonneg fun x ↦ mul_nonneg (hρ.nonneg x) (sq_nonneg _)⟩

/-- Paper: Remark 10.3.3.2, p. 582. The multiplier norm is the essential
supremum of its symbol for a sigma-finite measure. -/
theorem modulatedCutoffOperator_norm (ν : Measure G) [SigmaFinite ν] {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    ‖modulatedCutoffOperator m ν hρ‖ = (eLpNorm ρ ∞ ν).toReal := by
  let T := modulatedCutoffOperator m ν hρ
  change ‖T‖ = _
  have hmul (u : Lp ℂ 2 ν) : ∀ᵐ x ∂ν, ‖(T u) x‖ = ‖ρ x‖ * ‖u x‖ := by
    filter_upwards [modulatedCutoffOperator_apply m ν hρ u] with x hx
    rw [hx, norm_mul, Complex.norm_real]
  have htop : MemLp ρ ∞ ν :=
    memLp_top_of_bound hρ.measurable.aestronglyMeasurable 1 (.of_forall hρ.abs_le_one)
  apply le_antisymm
  · apply T.opNorm_le_bound ENNReal.toReal_nonneg
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hmul u, ae_le_lpNorm_exponent_top htop] with x hTu hx
    exact hTu.trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hc₀ : 0 ≤ c := (norm_nonneg T).trans hc.le
    apply ENNReal.toReal_le_of_le_ofReal hc₀
    rw [eLpNorm_exponent_top htop.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    rw [ae_iff]
    simp only [not_le]
    by_contra hnonzero
    -- Test the operator on a finite-measure subset where the cutoff exceeds c.
    obtain ⟨s, hs, hsub, hpos, hfin⟩ := Measure.exists_subset_measure_lt_top
      (measurableSet_lt measurable_const hρ.measurable.norm) (pos_iff_ne_zero.mpr hnonzero)
    let u : Lp ℂ 2 ν := indicatorConstLp 2 hs hfin.ne 1
    have hu : 0 < ‖u‖ := by
      dsimp only [u]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _
    have hlow : c * ‖u‖ ≤ ‖T u‖ := by
      rw [← Real.norm_of_nonneg hc₀, ← norm_smul]
      apply Lp.norm_le_norm_of_ae_le
      have hout : ∀ᵐ x ∂ν, x ∉ s → u x = 0 := indicatorConstLp_coeFn_notMem
      filter_upwards [Lp.coeFn_smul c u, hmul u, hout] with x hcu hTu hxout
      rw [hcu, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc₀, hTu]
      by_cases hx : x ∈ s
      · exact mul_le_mul_of_nonneg_right (hsub hx).le (norm_nonneg _)
      · simp [hxout hx]
    exact (mul_lt_mul_of_pos_right hc hu).not_ge (hlow.trans (T.le_opNorm u))

/-- Reflecting the logarithmic coordinate exchanges the base interval with its negative. -/
private theorem intervalSobolevDensity_neg (a b s t : ℝ) :
    intervalSobolevDensity a b s (-t) = intervalSobolevDensity (-b) (-a) s t := by
  have ha : 2 * a * -t = 2 * -a * t := by ring
  have hb : 2 * b * -t = 2 * -b * t := by ring
  unfold intervalSobolevDensity
  rw [max_comm, neg_sq, ha, hb]

/-- Inversion carries the measure with the reflected density to the measure with the
original density, for an inversion-invariant base measure. -/
private theorem measurePreserving_inv_withDensity {H : Type*} [Group H] [MeasurableSpace H]
    [MeasurableInv H] (ν : Measure H) [ν.IsInvInvariant] {f : H → ℝ≥0∞} (hf : Measurable f) :
    MeasurePreserving Inv.inv (ν.withDensity fun x ↦ f x⁻¹) (ν.withDensity f) := by
  refine ⟨measurable_inv, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply measurable_inv ht, withDensity_apply _ (measurable_inv ht),
    withDensity_apply _ ht]
  exact (Measure.measurePreserving_inv ν).setLIntegral_comp_preimage ht hf

/-- Composition with inversion is an isometric isomorphism between the square-integrable
classes of two measures that inversion exchanges. -/
private theorem exists_lpInversion {H : Type*} [InvolutiveInv H] [MeasurableSpace H]
    {ν₁ ν₂ : Measure H} (h₁ : MeasurePreserving Inv.inv ν₂ ν₁)
    (h₂ : MeasurePreserving Inv.inv ν₁ ν₂) :
    ∃ J : Lp ℂ 2 ν₁ ≃ₗᵢ[ℂ] Lp ℂ 2 ν₂, ∀ u, (J u : H → ℂ) =ᵐ[ν₂] fun x ↦ u x⁻¹ := by
  let F : Lp ℂ 2 ν₁ →ₗᵢ[ℂ] Lp ℂ 2 ν₂ := Lp.compMeasurePreservingₗᵢ ℂ Inv.inv h₁
  let B : Lp ℂ 2 ν₂ →ₗᵢ[ℂ] Lp ℂ 2 ν₁ := Lp.compMeasurePreservingₗᵢ ℂ Inv.inv h₂
  have hF (u : Lp ℂ 2 ν₁) : (F u : H → ℂ) =ᵐ[ν₂] fun x ↦ u x⁻¹ :=
    Lp.coeFn_compMeasurePreserving u h₁
  have hB (v : Lp ℂ 2 ν₂) : (B v : H → ℂ) =ᵐ[ν₁] fun x ↦ v x⁻¹ :=
    Lp.coeFn_compMeasurePreserving v h₂
  have hBF (u : Lp ℂ 2 ν₁) : B (F u) = u := by
    apply Lp.ext
    filter_upwards [hB (F u), h₂.quasiMeasurePreserving.ae_eq_comp (hF u)] with x hx hx'
    rw [hx]
    simpa only [comp_apply, inv_inv] using hx'
  have hFB (v : Lp ℂ 2 ν₂) : F (B v) = v := by
    apply Lp.ext
    filter_upwards [hF (B v), h₁.quasiMeasurePreserving.ae_eq_comp (hB v)] with x hx hx'
    rw [hx]
    simpa only [comp_apply, inv_inv] using hx'
  exact ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap F.toLinearMap B.toLinearMap
            (LinearMap.ext hFB) (LinearMap.ext hBF)
           norm_map' := F.norm_map }, hF⟩

/-- An isometry acting by inversion on representatives intertwines the multipliers
of an inversion-invariant symbol. -/
private theorem lpCutoffMultiplier_inversion {ν₁ ν₂ : Measure G}
    (h₁ : MeasurePreserving Inv.inv ν₂ ν₁) (J : Lp ℂ 2 ν₁ ≃ₗᵢ[ℂ] Lp ℂ 2 ν₂)
    (hJ : ∀ u, (J u : G → ℂ) =ᵐ[ν₂] fun x ↦ u x⁻¹) (ρ : G → ℝ) (hm : Measurable ρ)
    (hb : ∀ x, |ρ x| ≤ 1) (hinv : ∀ x, ρ x = ρ x⁻¹) (u : Lp ℂ 2 ν₁) :
    J (lpCutoffMultiplier ν₁ ρ hm hb u) = lpCutoffMultiplier ν₂ ρ hm hb (J u) := by
  apply Lp.ext
  filter_upwards [hJ (lpCutoffMultiplier ν₁ ρ hm hb u),
    h₁.quasiMeasurePreserving.ae_eq_comp (lpCutoffMultiplier_apply ν₁ ρ hm hb u),
    lpCutoffMultiplier_apply ν₂ ρ hm hb (J u), hJ u] with x hx₁ hx₂ hx₃ hx₄
  rw [hx₁, hx₃, hx₄, hinv x]
  exact hx₂

/-- Paper: (10.3.3.3), p. 582. Inversion interchanges the two reflected
interval spaces and intertwines their cutoff multipliers. -/
theorem modulatedCutoffOperator_inversion (a b s : ℝ) (_hab : a ≤ b) (_hs : 0 ≤ s)
    {Λ ε : ℝ} {ρ : G → ℝ} (hρ : IsModulatedCutoff m Λ ε ρ) :
    ∃ J : W a b s ≃ₗᵢ[ℂ] W (-b) (-a) s,
      (∀ u, (J u : G → ℂ) =ᵐ[μ] fun x ↦ u x⁻¹) ∧
      ∀ u, J (modulatedCutoffOperator m (weightedMeasure a b s) hρ u) =
        modulatedCutoffOperator m (weightedMeasure (-b) (-a) s) hρ (J u) := by
  have hmeas (a b : ℝ) : Measurable fun x : G ↦
      ENNReal.ofReal (intervalSobolevDensity a b s (Real.log ((m x).val : ℝ))) := by
    have hlog : Measurable fun x : G ↦ Real.log ((m x).val : ℝ) :=
      Real.measurable_log.comp
        (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable
    have hdensity : Measurable (intervalSobolevDensity a b s) := by
      unfold intervalSobolevDensity
      fun_prop
    exact (hdensity.comp hlog).ennreal_ofReal
  have hpres (a b : ℝ) : MeasurePreserving Inv.inv
      (μ.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity (-b) (-a) s (Real.log ((m x).val : ℝ))))
      (μ.withDensity fun x ↦
        ENNReal.ofReal (intervalSobolevDensity a b s (Real.log ((m x).val : ℝ)))) := by
    have hreflect : (fun x : G ↦
        ENNReal.ofReal (intervalSobolevDensity (-b) (-a) s (Real.log ((m x).val : ℝ)))) =
        fun x ↦ ENNReal.ofReal (intervalSobolevDensity a b s (Real.log ((m x⁻¹).val : ℝ))) := by
      funext x
      rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv,
        intervalSobolevDensity_neg]
    have h := measurePreserving_inv_withDensity μ (hmeas a b)
    rw [hreflect]
    exact h
  have h₁ := hpres a b
  have h₂ := hpres (-b) (-a)
  rw [neg_neg, neg_neg] at h₂
  obtain ⟨J, hJ⟩ := exists_lpInversion h₁ h₂
  refine ⟨J, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine (withDensity_absolutelyContinuous' (hmeas (-b) (-a)).aemeasurable
      (.of_forall fun x ↦ ?_)).ae_eq (hJ u)
    have hpos : 0 < intervalSobolevDensity (-b) (-a) s (Real.log ((m x).val : ℝ)) := by
      unfold intervalSobolevDensity
      exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  · exact lpCutoffMultiplier_inversion h₁ J hJ ρ hρ.measurable hρ.abs_le_one hρ.inv_eq u

/-- Paper: Definition 10.3.3.3, p. 582. The absolute cutoff associated to a set
of module values is the indicator of its inverse image.
Deviation: Use the same formula for the positive, negative and two-sided cutoffs
with `Ici Λ⁻¹`, `Iic Λ`, and `Icc Λ⁻¹ Λ`, respectively. -/
def modulatedAbsoluteCutoff (J : Set ℝ) : G → ℝ :=
  (moduleValue ⁻¹' J).indicator 1

/-- Paper: (10.3.3.4)–(10.3.3.5), p. 582. The two-sided absolute cutoff is the
product of the two one-sided cutoffs. -/
theorem modulatedAbsoluteCutoff_Icc (Λ : ℝ) :
    modulatedAbsoluteCutoff m (Icc Λ⁻¹ Λ) =
      modulatedAbsoluteCutoff m (Ici Λ⁻¹) * modulatedAbsoluteCutoff m (Iic Λ) := by
  ext x
  simp only [modulatedAbsoluteCutoff, Pi.mul_apply, indicator, mem_preimage, mem_Icc, mem_Ici,
    mem_Iic, Pi.one_apply]
  split_ifs <;> simp_all

/-- Paper: Definition 10.3.3.3, p. 582. The two-sided cutoff of radius two
takes value one at the identity.
Deviation: Sanity check at a point inside the band. -/
theorem modulatedAbsoluteCutoff_radius_two_apply_one :
    modulatedAbsoluteCutoff m (Icc (1 / 2) 2) 1 = 1 := by
  simp only [modulatedAbsoluteCutoff, map_one, Units.val_one]
  exact indicator_of_mem (by norm_num) _

/-- Paper: Definition 10.3.3.3, p. 582. Each measurable module band has a
measurable indicator with values bounded in absolute value by one.
Deviation: These are the side conditions for applying the common multiplier. -/
theorem modulatedAbsoluteCutoff_measurable_bounded (J : Set ℝ) (_hJ : MeasurableSet J) :
    Measurable (modulatedAbsoluteCutoff m J) ∧ ∀ x, |modulatedAbsoluteCutoff m J x| ≤ 1 := by
  refine ⟨measurable_const.indicator
    (_hJ.preimage (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable),
    fun x ↦ ?_⟩
  simp only [modulatedAbsoluteCutoff, indicator]
  split_ifs <;> simp

/-- Paper: Definition 10.3.3.3, p. 582. The absolute cutoff operator is
multiplication by the indicator of the chosen set of module values. -/
def modulatedAbsoluteCutoffOperator (ν : Measure G) (J : Set ℝ) (hJ : MeasurableSet J) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (hardySobolevCutoff_spec (μ := ν) (U := moduleValue ⁻¹' J)
    (hJ.preimage (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable)).choose

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Paper: Definition 10.3.3.3, p. 582. The band operator agrees with
the measurable-set projection used in §10.2 on every input. -/
theorem modulatedAbsoluteCutoffOperator_eq_hardySobolevCutoff (ν : Measure G)
    (J : Set ℝ) (hJ : MeasurableSet J) (u : Lp ℂ 2 ν) :
    modulatedAbsoluteCutoffOperator m ν J hJ u =
      hardySobolevCutoff (U := moduleValue ⁻¹' J)
        (hJ.preimage (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable) u :=
  (((hardySobolevCutoff_spec (μ := ν) _).choose_spec.2) u).2.1

/-- Paper: (10.3.3.6)–(10.3.3.7), p. 582. The absolute cutoff retains the input
on the chosen band and vanishes outside it, as an identity of L² representatives. -/
theorem modulatedAbsoluteCutoffOperator_apply (ν : Measure G) (J : Set ℝ)
    (hJ : MeasurableSet J) (u : Lp ℂ 2 ν) :
    (modulatedAbsoluteCutoffOperator m ν J hJ u : G → ℂ) =ᵐ[ν]
      fun x ↦ (modulatedAbsoluteCutoff m J x : ℂ) * u x := by
  have h := (((hardySobolevCutoff_spec (μ := ν) (U := moduleValue ⁻¹' J)
    (hJ.preimage (NNReal.continuous_coe.comp
      (Units.continuous_val.comp m.continuous)).measurable)).choose_spec.2) u).2.2
  refine h.trans (Eventually.of_forall fun x ↦ ?_)
  simp only [modulatedAbsoluteCutoff, indicator]
  split_ifs <;> simp

/-- Paper: Remark 10.3.3.4, p. 583. Every absolute band cutoff is an
orthogonal projection with closed range, including the zero projection. -/
theorem modulatedAbsoluteCutoffOperator_projection (ν : Measure G) (J : Set ℝ)
    (hJ : MeasurableSet J) :
    IsStarProjection (modulatedAbsoluteCutoffOperator m ν J hJ) ∧
      IsClosed (range (modulatedAbsoluteCutoffOperator m ν J hJ)) := by
  have hU : MeasurableSet (moduleValue ⁻¹' J) :=
    hJ.preimage (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable
  obtain ⟨hclosed, hP⟩ := (hardySobolevCutoff_spec (μ := ν) hU).choose_spec
  refine ⟨⟨ContinuousLinearMap.ext fun u ↦ (hP u).1, ?_⟩, hclosed⟩
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
  intro u v
  rw [ContinuousLinearMap.coe_coe, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [modulatedAbsoluteCutoffOperator_apply m ν J hJ u,
    modulatedAbsoluteCutoffOperator_apply m ν J hJ v] with x hu hv
  rw [hu, hv]
  simp only [modulatedAbsoluteCutoff, indicator]
  split_ifs <;> simp

section CutoffRanges

variable (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
include hab hs
local notation "ν" => weightedMeasure a b s
local notation "mult" => lpCutoffMultiplier ν

omit hab hs in
/-- The compact-interval weighted measure is locally finite. -/
private theorem weightedMeasure_isLocallyFinite : IsLocallyFiniteMeasure ν :=
  IsLocallyFiniteMeasure.withDensity_ofReal
    ((continuous_intervalSobolevDensity a b s).comp (continuous_logModule' m))

omit hab hs in
/-- Every nonempty open positive module interval has a measurable preimage subset
of positive finite weighted measure. -/
private theorem weightedMeasure_exists_subset_Ioo (hms : Surjective m) {l r : ℝ}
    (hl : 0 < l) (hlr : l < r) :
    ∃ t : Set G, MeasurableSet t ∧ t ⊆ moduleValue ⁻¹' Ioo l r ∧ 0 < ν t ∧ ν t < ⊤ := by
  have : IsLocallyFiniteMeasure ν := weightedMeasure_isLocallyFinite μ m a b s
  let U : Set G := moduleValue ⁻¹' Ioo l r
  have hUopen : IsOpen U :=
    isOpen_Ioo.preimage (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous))
  have hmid : 0 < (l + r) / 2 := by linarith
  obtain ⟨x₀, hx₀⟩ := hms (Units.mk0 ⟨(l + r) / 2, hmid.le⟩ (NNReal.coe_ne_zero.mp hmid.ne'))
  have hUne : U.Nonempty := ⟨x₀, by
    show ((m x₀).val : ℝ) ∈ Ioo l r
    rw [hx₀]
    change (l + r) / 2 ∈ Ioo l r
    exact ⟨by linarith, by linarith⟩⟩
  have hμpos : 0 < μ U := hUopen.measure_pos μ hUne
  have hνpos : 0 < ν U := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hμpos.ne' ?_
    exact intervalSobolev_base_ac μ m a b s h0
  exact Measure.exists_subset_measure_lt_top hUopen.measurableSet hνpos

omit hab hs in
/-- A single module fibre has Haar measure zero for a surjective modulation. -/
private theorem measure_moduleValue_singleton_eq_zero (hm : IsModulation m) (hms : Surjective m)
    (c : ℝ) : μ (moduleValue ⁻¹' {c}) = 0 := by
  by_cases hc : 0 < c
  · let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
    let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
    let η := μ.map m
    have : η.IsHaarMeasure := Measure.isHaarMeasure_map μ m.toMonoidHom m.continuous hms
      (isProperMap_iff_tendsto_cocompact.mp hm.1).2
    have : positiveRealHaar.IsHaarMeasure := positiveRealHaar_isHaarMeasure
    have hscale : η = (Measure.haarScalarFactor η positiveRealHaar : ℝ≥0∞) • positiveRealHaar :=
      Measure.isMulLeftInvariant_eq_smul η positiveRealHaar
    let u : ℝ≥0ˣ := Units.mk0 ⟨c, hc.le⟩ (NNReal.coe_ne_zero.mp hc.ne')
    have hset : moduleValue ⁻¹' {c} = m ⁻¹' {u} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hx
        exact Units.ext (NNReal.coe_injective hx)
      · intro hx
        show ((m x).val : ℝ) = c
        rw [hx]
        rfl
    let e (x : ℝ) := Units.mk0 (Real.exp x).toNNReal (by positivity)
    have he : Measurable e :=
      measurable_comap_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp).measurable
    have hpre : e ⁻¹' {u} = {Real.log c} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hx
        have h' := congrArg (fun t : ℝ≥0ˣ ↦ (t.val : ℝ)) hx
        dsimp only [e, u, Units.val_mk0] at h'
        rw [Real.coe_toNNReal _ (Real.exp_pos x).le] at h'
        change Real.exp x = c at h'
        rw [← h', Real.log_exp]
      · intro hx
        subst hx
        apply Units.ext
        apply NNReal.coe_injective
        dsimp only [e, u, Units.val_mk0]
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
        exact Real.exp_log hc
    have hzero : positiveRealHaar {u} = 0 := by
      change (volume.map e) {u} = 0
      rw [Measure.map_apply he (measurableSet_singleton u), hpre, Real.volume_singleton]
    have hmap : η {u} = μ (m ⁻¹' {u}) :=
      Measure.map_apply m.continuous.measurable (measurableSet_singleton u)
    rw [hset, ← hmap, hscale, smul_apply, hzero, smul_zero]
  · have hemp : moduleValue ⁻¹' {c} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hx
      exact hc (hx ▸ NNReal.coe_pos.mpr (Units.zero_lt (m x)))
    rw [hemp, measure_empty]

/-- Paper: Remark 10.3.3.2, p. 582. A measurable contractive symbol which is nonzero
almost everywhere gives an injective multiplier on the weighted Hilbert space. -/
theorem lpCutoffMultiplier_injective_of_ae_ne_zero (r : G → ℝ) (hr : Measurable r)
    (hb : ∀ x, |r x| ≤ 1) (hz : ∀ᵐ x ∂μ, r x ≠ 0) : Injective (mult r hr hb) := by
  intro u v huv
  apply Lp.ext
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ _
  have hEq' : (mult r hr hb u : G → ℂ) =ᵐ[ν] (mult r hr hb v : G → ℂ) := by rw [huv]
  have hEq : (fun x ↦ (r x : ℂ) * u x) =ᵐ[ν] fun x ↦ (r x : ℂ) * v x :=
    (lpCutoffMultiplier_apply ν r hr hb u).symm.trans
      (hEq'.trans (lpCutoffMultiplier_apply ν r hr hb v))
  filter_upwards [hEq, hνμ.ae_le hz] with x hx hrx
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hrx) hx

/-- Paper: Remark 10.3.3.2, p. 582. Every defining compact-stage multiplier has norm one
because the radial plateau contains a nonempty open interval. -/
theorem modulatedCutoffOperator_norm_one (hm : IsModulation m) (hms : Surjective m)
    {Λ ε : ℝ} {ρ : G → ℝ} (hρ : IsModulatedCutoff m Λ ε ρ) :
    ‖modulatedCutoffOperator m ν hρ‖ = 1 := by
  have _ := hm
  let T := modulatedCutoffOperator m ν hρ
  have hle : ‖T‖ ≤ 1 :=
    (exists_lpCutoffMultiplier ν ρ hρ.measurable hρ.abs_le_one).choose_spec.1
  obtain ⟨t, ht, htsub, hpos, hfin⟩ := weightedMeasure_exists_subset_Ioo μ m a b s hms
    (add_pos (inv_pos.mpr hρ.radius_pos) hρ.width_pos) hρ.plateau_nonempty
  let u : Lp ℂ 2 ν := indicatorConstLp 2 ht hfin.ne (1 : ℂ)
  have hu_pos : 0 < ‖u‖ := by
    dsimp only [u]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _
  have hTu : T u = u := by
    apply Lp.ext
    filter_upwards [modulatedCutoffOperator_apply m ν hρ u,
      indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hfin.ne) (c := (1 : ℂ))] with x hx hux
    rw [hx]
    by_cases hxt : x ∈ t
    · have h1 : ρ x = 1 := hρ.eq_one (Ioo_subset_Icc_self (htsub hxt))
      rw [h1, Complex.ofReal_one, one_mul]
    · rw [hux, indicator_of_notMem hxt, mul_zero]
  have hge : 1 ≤ ‖T‖ := by
    have h := T.le_opNorm u
    rw [hTu] at h
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) hu_pos
  exact le_antisymm hle hge

/-- Paper: Remark 10.3.3.2, p. 582. A cutoff multiplier is idempotent precisely when its
symbol is zero or one almost everywhere. -/
theorem modulatedCutoffOperator_idempotent_iff {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    let M := modulatedCutoffOperator m ν hρ
    M * M = M ↔ ∀ᵐ x ∂ν, ρ x = 0 ∨ ρ x = 1 := by
  intro M
  have : IsLocallyFiniteMeasure ν := weightedMeasure_isLocallyFinite μ m a b s
  have hM2 (u : Lp ℂ 2 ν) :
      ((M * M) u : G → ℂ) =ᵐ[ν] fun x ↦ ((ρ x * ρ x : ℝ) : ℂ) * u x := by
    filter_upwards [modulatedCutoffOperator_apply m ν hρ (M u),
      modulatedCutoffOperator_apply m ν hρ u] with x hx1 hx2
    change (M (M u) : G → ℂ) x = _
    rw [hx1, hx2, Complex.ofReal_mul, mul_assoc]
  constructor
  · intro hM
    rw [ae_iff]
    by_contra hne
    let S : Set G := {x | ¬ (ρ x = 0 ∨ ρ x = 1)}
    have hρm : Measurable ρ := hρ.measurable
    have hS : MeasurableSet S :=
      ((hρm (measurableSet_singleton 0)).union (hρm (measurableSet_singleton 1))).compl
    obtain ⟨t, ht, htsub, hpos, hfin⟩ :=
      Measure.exists_subset_measure_lt_top hS (pos_iff_ne_zero.mpr hne)
    let u : Lp ℂ 2 ν := indicatorConstLp 2 ht hfin.ne (1 : ℂ)
    have hEq' : ((M * M) u : G → ℂ) =ᵐ[ν] (M u : G → ℂ) := by rw [hM]
    have hEq : (fun x ↦ ((ρ x * ρ x : ℝ) : ℂ) * u x) =ᵐ[ν] fun x ↦ (ρ x : ℂ) * u x :=
      (hM2 u).symm.trans (hEq'.trans (modulatedCutoffOperator_apply m ν hρ u))
    have hnull : ∀ᵐ x ∂ν, x ∉ t := by
      filter_upwards [hEq,
        indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hfin.ne) (c := (1 : ℂ))]
        with x hx hux hxt
      rw [hux, indicator_of_mem hxt, mul_one, mul_one] at hx
      have hreal : ρ x * ρ x = ρ x := Complex.ofReal_injective hx
      have h01 : ρ x = 0 ∨ ρ x = 1 := by
        have hfac : ρ x * (ρ x - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      exact htsub hxt h01
    have ht0 : ν t = 0 := by
      convert ae_iff.mp hnull using 2
      ext x
      simp
    exact hpos.ne' ht0
  · intro h01
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [hM2 u, modulatedCutoffOperator_apply m ν hρ u, h01] with x hx1 hx2 hρx
    rw [hx1, hx2]
    rcases hρx with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Paper: Remark 10.3.3.2, p. 582. The range is closed exactly when the symbol is
essentially bounded away from zero wherever it is nonzero. -/
theorem modulatedCutoffOperator_closedRange_iff {Λ ε : ℝ} {ρ : G → ℝ}
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    let M := modulatedCutoffOperator m ν hρ
    IsClosed (range M) ↔ ∃ c > (0 : ℝ), ∀ᵐ x ∂ν, ρ x ≠ 0 → c ≤ |ρ x| := by
  intro M
  have : IsLocallyFiniteMeasure ν := weightedMeasure_isLocallyFinite μ m a b s
  have hρm : Measurable ρ := hρ.measurable
  constructor
  · intro hclosed
    let K : Submodule ℂ (Lp ℂ 2 ν) := M.kerᗮ
    let f : K →L[ℂ] Lp ℂ 2 ν := M.comp K.subtypeL
    have hfinj : Injective f := by
      intro u v huv
      apply Subtype.ext
      have hmem : u.val - v.val ∈ M.ker ⊓ M.kerᗮ := by
        refine ⟨?_, K.sub_mem u.property v.property⟩
        change M (u.val - v.val) = 0
        rw [map_sub, sub_eq_zero]
        exact huv
      rw [Submodule.inf_orthogonal_eq_bot] at hmem
      exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hmem)
    have hfrange : range f = range M := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨u.val, rfl⟩
      · rintro ⟨w, rfl⟩
        have : CompleteSpace M.ker := M.isClosed_ker.completeSpace_coe
        have : M.ker.HasOrthogonalProjection := inferInstance
        let p := M.ker.starProjection w
        have hp : p ∈ M.ker := M.ker.starProjection_apply_mem w
        have hsub : w - p ∈ K := Submodule.sub_starProjection_mem_orthogonal w
        refine ⟨⟨w - p, hsub⟩, ?_⟩
        change M (w - p) = M w
        rw [map_sub, show M p = 0 from hp, sub_zero]
    obtain ⟨C, hC⟩ := f.antilipschitz_of_injective_of_isClosed_range hfinj
      (hfrange.symm ▸ hclosed)
    let c : ℝ := ((C : ℝ) + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr (by positivity)
    have hbelow (u : K) : c * ‖u.val‖ ≤ ‖M u.val‖ := by
      have h1 : ‖u‖ ≤ (C : ℝ) * ‖f u‖ := by
        simpa only [dist_zero_right, map_zero] using hC.le_mul_dist u 0
      have h2 : ‖u.val‖ ≤ ((C : ℝ) + 1) * ‖M u.val‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (C : ℝ) + 1)).mpr h2
    refine ⟨c / 2, half_pos hc, ?_⟩
    rw [ae_iff]
    by_contra hne
    let S : Set G := {x | ¬ (ρ x ≠ 0 → c / 2 ≤ |ρ x|)}
    have hS : MeasurableSet S := by
      have hEq : S = (ρ ⁻¹' {0})ᶜ ∩ {x | |ρ x| < c / 2} := by
        ext x
        simp [S]
      rw [hEq]
      exact (hρm (measurableSet_singleton 0)).compl.inter
        (measurableSet_lt hρm.norm measurable_const)
    obtain ⟨t, ht, htsub, hpos, hfin⟩ :=
      Measure.exists_subset_measure_lt_top hS (pos_iff_ne_zero.mpr hne)
    let u : Lp ℂ 2 ν := indicatorConstLp 2 ht hfin.ne (1 : ℂ)
    have hu_pos : 0 < ‖u‖ := by
      dsimp only [u]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _
    have huK : u ∈ K := by
      intro z hz
      rw [L2.inner_def]
      have hz0 : ∀ᵐ x ∂ν, (ρ x : ℂ) * z x = 0 :=
        (modulatedCutoffOperator_apply m ν hρ z).symm.trans (hz ▸ Lp.coeFn_zero ℂ 2 ν)
      have hint0 : (fun x ↦ inner ℂ (z x) (u x)) =ᵐ[ν] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hz0,
          indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hfin.ne) (c := (1 : ℂ))]
          with x hzx hux
        by_cases hxt : x ∈ t
        · have hρx : ρ x ≠ 0 := by
            have := htsub hxt
            simp only [S, mem_ofPred_eq, not_imp] at this
            exact this.1
          have hzx0 : z x = 0 := (mul_eq_zero.mp hzx).resolve_left (Complex.ofReal_ne_zero.mpr hρx)
          simp [hzx0]
        · rw [hux, indicator_of_notMem hxt]
          simp
      rw [integral_congr_ae hint0, integral_zero]
    have hupper : ‖M u‖ ≤ (c / 2) * ‖u‖ := by
      rw [← Real.norm_of_nonneg (half_pos hc).le, ← norm_smul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [modulatedCutoffOperator_apply m ν hρ u,
        Lp.coeFn_smul (c / 2) u,
        indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hfin.ne) (c := (1 : ℂ))]
        with x hMx hcu hux
      rw [hMx, hcu, Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_smul, Real.norm_of_nonneg (half_pos hc).le]
      by_cases hxt : x ∈ t
      · have hlt : |ρ x| < c / 2 := by
          have := htsub hxt
          simp only [S, mem_ofPred_eq, not_imp, not_le] at this
          exact this.2
        exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
      · rw [hux, indicator_of_notMem hxt, norm_zero, mul_zero, mul_zero]
    have hlow := hbelow ⟨u, huK⟩
    nlinarith
  · rintro ⟨c, hc, hbound⟩
    refine IsSeqClosed.isClosed fun seq v hseq hlim ↦ ?_
    choose u hu using hseq
    have hvZ : ∀ᵐ x ∂ν, ρ x = 0 → v x = 0 := by
      let Z : Set G := ρ ⁻¹' {0}
      have hZ : MeasurableSet Z := hρm (measurableSet_singleton 0)
      have hZmeas : Measurable (Z.indicator (1 : G → ℝ)) := measurable_const.indicator hZ
      have hZb : ∀ x, |Z.indicator (1 : G → ℝ) x| ≤ 1 := fun x ↦ by
        simp only [indicator]; split_ifs <;> simp
      let P := lpCutoffMultiplier ν (Z.indicator 1) hZmeas hZb
      have hPzero (n : ℕ) : P (seq n) = 0 := by
        rw [← hu n]
        apply Lp.ext
        refine (lpCutoffMultiplier_apply ν _ hZmeas hZb (M (u n))).trans ?_
        filter_upwards [modulatedCutoffOperator_apply m ν hρ (u n),
          Lp.coeFn_zero ℂ 2 ν] with x hMx h0
        rw [hMx, h0, Pi.zero_apply]
        by_cases hx : x ∈ Z
        · have hρ0 : ρ x = 0 := hx
          simp [hρ0]
        · simp [indicator_of_notMem hx]
      have hPv : P v = 0 :=
        tendsto_nhds_unique (P.continuous.tendsto v |>.comp hlim)
          (by simpa only [comp_def, hPzero] using tendsto_const_nhds)
      filter_upwards [(lpCutoffMultiplier_apply ν _ hZmeas hZb v).symm.trans
        (hPv ▸ Lp.coeFn_zero ℂ 2 ν)] with x hx hρ0
      have hxZ : x ∈ Z := hρ0
      simpa [indicator_of_mem hxZ] using hx
    let g (x : G) : ℂ := (ρ x : ℂ)⁻¹ * v x
    have hg_meas : AEStronglyMeasurable g ν :=
      (Complex.measurable_ofReal.comp hρm).inv.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v)
    have hg_mem : MemLp g 2 ν := by
      refine ((Lp.memLp v).norm.const_mul c⁻¹).mono' hg_meas ?_
      filter_upwards [hbound] with x hx
      by_cases hρ0 : ρ x = 0
      · simp only [g, hρ0, Complex.ofReal_zero, inv_zero, zero_mul, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
      · have hcle : c ≤ |ρ x| := hx hρ0
        simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hcle) (norm_nonneg _)
    refine ⟨hg_mem.toLp g, Lp.ext ?_⟩
    filter_upwards [modulatedCutoffOperator_apply m ν hρ (hg_mem.toLp g),
      hg_mem.coeFn_toLp, hvZ] with x hMw hgx hv0
    rw [hMw, hgx]
    by_cases hρ0 : ρ x = 0
    · simp [hρ0, hv0 hρ0]
    · simp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ0), one_mul]

/-- Paper: Remark 10.3.3.4, p. 583. A band projection kills exactly the classes vanishing
on its band and its range consists exactly of the classes vanishing off the band. -/
theorem modulatedAbsoluteCutoffOperator_support (J : Set ℝ) (hJ : MeasurableSet J) :
    let M := modulatedAbsoluteCutoffOperator m ν J hJ
    (∀ u, M u = 0 ↔ ∀ᵐ x ∂ν, moduleValue x ∈ J → u x = 0) ∧
      ∀ u, u ∈ range M ↔ ∀ᵐ x ∂ν, moduleValue x ∉ J → u x = 0 := by
  intro M
  constructor
  · intro u
    constructor
    · intro h0
      filter_upwards [(modulatedAbsoluteCutoffOperator_apply m ν J hJ u).symm.trans
        (h0 ▸ Lp.coeFn_zero ℂ 2 ν)] with x hx hxJ
      have hmem : x ∈ moduleValue ⁻¹' J := hxJ
      rw [modulatedAbsoluteCutoff, indicator_of_mem hmem, Pi.one_apply,
        Complex.ofReal_one, one_mul] at hx
      exact hx
    · intro h
      apply Lp.ext
      filter_upwards [modulatedAbsoluteCutoffOperator_apply m ν J hJ u,
        Lp.coeFn_zero ℂ 2 ν, h] with x hx h0 hu
      rw [hx, h0, Pi.zero_apply]
      by_cases hxJ : moduleValue x ∈ J
      · rw [hu hxJ, mul_zero]
      · have hnot : x ∉ moduleValue ⁻¹' J := hxJ
        rw [modulatedAbsoluteCutoff, indicator_of_notMem hnot, Complex.ofReal_zero, zero_mul]
  · intro u
    have hidem : M * M = M := (modulatedAbsoluteCutoffOperator_projection m ν J hJ).1.isIdempotentElem
    have hmem : u ∈ range M ↔ M u = u :=
      ⟨by rintro ⟨v, rfl⟩; exact congrArg (fun T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν ↦ T v) hidem,
       fun h ↦ ⟨u, h⟩⟩
    rw [hmem]
    constructor
    · intro h
      have hEq : (M u : G → ℂ) =ᵐ[ν] (u : G → ℂ) := by rw [h]
      filter_upwards [(modulatedAbsoluteCutoffOperator_apply m ν J hJ u).symm.trans hEq]
        with x hx hxJ
      have hnot : x ∉ moduleValue ⁻¹' J := hxJ
      rw [modulatedAbsoluteCutoff, indicator_of_notMem hnot, Complex.ofReal_zero, zero_mul] at hx
      exact hx.symm
    · intro h
      apply Lp.ext
      filter_upwards [modulatedAbsoluteCutoffOperator_apply m ν J hJ u, h] with x hx hu
      rw [hx]
      by_cases hxJ : moduleValue x ∈ J
      · have hmem' : x ∈ moduleValue ⁻¹' J := hxJ
        rw [modulatedAbsoluteCutoff, indicator_of_mem hmem', Pi.one_apply,
          Complex.ofReal_one, one_mul]
      · rw [hu hxJ, mul_zero]

/-- Paper: Remark 10.3.3.4, p. 583. Each sharp cutoff kills a nonzero vector on each
compact Hilbert stage, for every positive radius. -/
theorem modulatedAbsoluteCutoffOperator_not_injective (hm : IsModulation m) (hms : Surjective m)
    (Λ : ℝ) (hΛ : 0 < Λ) (J : Set ℝ) (hJ : MeasurableSet J)
    (hband : J = Ici Λ⁻¹ ∨ J = Iic Λ ∨ J = Icc Λ⁻¹ Λ) :
    ¬ Injective (modulatedAbsoluteCutoffOperator m ν J hJ) := by
  have _ := hm
  intro hinj
  have hex : ∃ l r : ℝ, 0 < l ∧ l < r ∧ Disjoint (Ioo l r) J := by
    rcases hband with rfl | rfl | rfl
    · refine ⟨Λ⁻¹ / 2, Λ⁻¹, half_pos (inv_pos.mpr hΛ), half_lt_self (inv_pos.mpr hΛ),
        Set.disjoint_left.mpr fun t ht hJ' ↦ not_le.mpr ht.2 hJ'⟩
    · refine ⟨Λ, 2 * Λ, hΛ, by linarith,
        Set.disjoint_left.mpr fun t ht hJ' ↦ not_le.mpr ht.1 hJ'⟩
    · refine ⟨Λ⁻¹ / 2, Λ⁻¹, half_pos (inv_pos.mpr hΛ), half_lt_self (inv_pos.mpr hΛ),
        Set.disjoint_left.mpr fun t ht hJ' ↦ not_le.mpr ht.2 hJ'.1⟩
  obtain ⟨l, r, hl, hlr, hdisj⟩ := hex
  obtain ⟨t, ht, htsub, hpos, hfin⟩ := weightedMeasure_exists_subset_Ioo μ m a b s hms hl hlr
  let u : Lp ℂ 2 ν := indicatorConstLp 2 ht hfin.ne (1 : ℂ)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hn : ‖u‖ = 0 := by rw [h0, norm_zero]
    have hupos : 0 < ‖u‖ := by
      dsimp only [u]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _
    exact hupos.ne' hn
  have hkill : modulatedAbsoluteCutoffOperator m ν J hJ u = 0 := by
    apply (modulatedAbsoluteCutoffOperator_support μ m a b s hab hs J hJ).1 u |>.mpr
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hfin.ne) (c := (1 : ℂ))]
      with x hux hxJ
    rw [hux, indicator_of_notMem]
    intro hxt
    exact Set.disjoint_left.mp hdisj (htsub hxt) hxJ
  exact hu_ne (hinj (hkill.trans (map_zero _).symm))

/-- Paper: Remark 10.3.3.4, p. 583. Both one-sided sharp cutoffs have norm one.
The two-sided projection has norm one above radius one and is zero at smaller or equal radii. -/
theorem modulatedAbsoluteCutoffOperator_norm (hm : IsModulation m) (hms : Surjective m)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    ‖modulatedAbsoluteCutoffOperator m ν (Ici Λ⁻¹) measurableSet_Ici‖ = 1 ∧
    ‖modulatedAbsoluteCutoffOperator m ν (Iic Λ) measurableSet_Iic‖ = 1 ∧
    ‖modulatedAbsoluteCutoffOperator m ν (Icc Λ⁻¹ Λ) measurableSet_Icc‖ =
      (if 1 < Λ then 1 else 0) := by
  have hnorm_one : ∀ (J : Set ℝ) (hJ : MeasurableSet J) (l r : ℝ),
      0 < l → l < r → Ioo l r ⊆ J → ‖modulatedAbsoluteCutoffOperator m ν J hJ‖ = 1 := by
    intro J hJ l r hl hlr hsub
    let M := modulatedAbsoluteCutoffOperator m ν J hJ
    have hle : ‖M‖ ≤ 1 := by
      refine M.opNorm_le_bound zero_le_one fun u ↦ ?_
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [modulatedAbsoluteCutoffOperator_apply m ν J hJ u] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((modulatedAbsoluteCutoff_measurable_bounded m J hJ).2 x)
    obtain ⟨t, ht, htsub, hpos, hfin⟩ := weightedMeasure_exists_subset_Ioo μ m a b s hms hl hlr
    let u : Lp ℂ 2 ν := indicatorConstLp 2 ht hfin.ne (1 : ℂ)
    have hupos : 0 < ‖u‖ := by
      dsimp only [u]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _
    have hMu : M u = u := by
      apply Lp.ext
      filter_upwards [modulatedAbsoluteCutoffOperator_apply m ν J hJ u,
        indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hfin.ne) (c := (1 : ℂ))] with x hx hux
      rw [hx]
      by_cases hxt : x ∈ t
      · have hmem' : x ∈ moduleValue ⁻¹' J := hsub (htsub hxt)
        rw [modulatedAbsoluteCutoff, indicator_of_mem hmem', Pi.one_apply,
          Complex.ofReal_one, one_mul]
      · rw [hux, indicator_of_notMem hxt, mul_zero]
    have hge : 1 ≤ ‖M‖ := by
      have h := M.le_opNorm u
      rw [hMu] at h
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) hupos
    exact le_antisymm hle hge
  refine ⟨hnorm_one _ measurableSet_Ici Λ⁻¹ (Λ⁻¹ + 1) (inv_pos.mpr hΛ) (by linarith)
      (fun t ht ↦ ht.1.le),
    hnorm_one _ measurableSet_Iic (Λ / 2) Λ (half_pos hΛ) (half_lt_self hΛ)
      (fun t ht ↦ ht.2.le), ?_⟩
  split_ifs with h1
  · exact hnorm_one _ measurableSet_Icc Λ⁻¹ Λ (inv_pos.mpr hΛ)
      ((inv_lt_one_of_one_lt₀ h1).trans h1) Ioo_subset_Icc_self
  · have hzero : modulatedAbsoluteCutoffOperator m ν (Icc Λ⁻¹ Λ) measurableSet_Icc = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      apply (modulatedAbsoluteCutoffOperator_support μ m a b s hab hs (Icc Λ⁻¹ Λ)
        measurableSet_Icc).1 u |>.mpr
      have hnull : ν (moduleValue ⁻¹' Icc Λ⁻¹ Λ) = 0 := by
        rcases lt_or_eq_of_le (not_lt.mp h1) with hlt | rfl
        · have hemp : Icc Λ⁻¹ Λ = ∅ := Icc_eq_empty_of_lt (hlt.trans (one_lt_inv₀ hΛ |>.mpr hlt))
          rw [hemp, preimage_empty, measure_empty]
        · rw [inv_one, Icc_self]
          exact withDensity_absolutelyContinuous μ _
            (measure_moduleValue_singleton_eq_zero μ m hm hms 1)
      have hnot : ∀ᵐ x ∂ν, x ∉ moduleValue ⁻¹' Icc Λ⁻¹ Λ := by
        rw [ae_iff]
        convert hnull using 2
        ext x
        simp
      filter_upwards [hnot] with x hx hmem
      exact absurd hmem hx
    rw [hzero, norm_zero]

end CutoffRanges

end Cutoffs

section FourierKernels

open UniformSpace
open scoped TensorProduct InnerProductSpace ComplexConjugate

attribute [local instance] instDualMeasurableSpaceSec3

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul in
/-- An absolutely integrable superposition of rank-one operators is nuclear.
Its trace norm is controlled by the integrated cost of the rank-one operators. -/
private theorem integral_rankOne_nuclear_bound {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) (f : X → ℂ) (hf : Integrable f ν)
    (a : X → H) (b : X → StrongDual ℂ H) (ha : Continuous a) (hb : Continuous b)
    (C : ℝ) (hC : ∀ x, ‖b x‖ * ‖a x‖ ≤ C) :
    ∃ (T : H →L[ℂ] H) (hT : IsNuclearOperator T),
      traceNorm ⟨T,hT⟩ ≤ C * ∫ x, ‖f x‖ ∂ν ∧
      (∀ u, Integrable (fun x ↦ (f x * b x u) • a x) ν ∧
        T u = ∫ x, (f x * b x u) • a x ∂ν) ∧
      hilbertTrace ⟨T, hT⟩ = ∫ x, f x * b x (a x) ∂ν := by
  let TensorModel := WithLocalSeminorm (banachProjectiveSeminorm (X := StrongDual ℂ H) (Y := H))
  let M : Completion TensorModel →L[ℂ] (H →L[ℂ] H) := projectiveModelToOperator
  have hM (z : Completion TensorModel) : IsNuclearOperator (M z) :=
    (isNuclearOperator_iff_isBanachNuclear _).mpr ((isBanachNuclear_iff_mem_range _).mpr
      ⟨fromProjectiveSeminorm.completion z, rfl⟩)
  let N := M.toLinearMap.codRestrict (nuclearEndomorphisms H) hM
  let τ := (hilbertTrace_linear (H := H)).choose
  have hτ := (hilbertTrace_linear (H := H)).choose_spec
  have hcost (z : Completion TensorModel) : traceNorm (N z) ≤ ‖z‖ := by
    rw [← schattenNorm_one_eq_traceNorm]
    obtain ⟨d, hd⟩ := projectiveModel_singular_sum z
    change (∑' n, approximationNumber (M z) n ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ ‖z‖
    simpa [d.coeff_eq_approximationNumber, M] using hd.tsum_eq.le
  have htrace (z : Completion TensorModel) : ‖τ (N z)‖ ≤ 1 * ‖z‖ := by
    rw [one_mul, hτ]
    exact (norm_hilbertTrace_le _).trans (hcost z)
  let tr := (τ.comp N).mkContinuous 1 htrace
  let tm (p : StrongDual ℂ H × H) : TensorModel := p.1 ⊗ₜ[ℂ] p.2
  have htm : Continuous tm := by
    apply IsBoundedBilinearMap.continuous (𝕜 := ℂ)
    exact ⟨TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_add,
      TensorProduct.tmul_smul, 1, one_pos, fun φ v ↦ (projectiveSeminorm_tmul_le φ v).trans_eq (by rw [one_mul])⟩
  let K (x : X) : Completion TensorModel := (tm (b x, a x) : TensorModel)
  have hK : Continuous K := (Completion.continuous_coe (α := TensorModel)).comp (htm.comp (hb.prodMk ha))
  have hKN (x : X) : ‖f x • K x‖ ≤ ‖f x‖ * C := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((Completion.norm_coe _).le.trans
      ((projectiveSeminorm_tmul_le _ _).trans (hC x))) (norm_nonneg _)
  have hKI : Integrable (fun x ↦ f x • K x) ν :=
    (hf.norm.mul_const C).mono' (hf.1.smul hK.aestronglyMeasurable) (.of_forall hKN)
  let z := ∫ x, f x • K x ∂ν
  have hR (x) : M (K x) = (b x).smulRight (a x) := projectiveModelToOperator_coe _
  refine ⟨M z, hM z, ?_, fun u ↦ ?_, ?_⟩
  · apply (hcost z).trans
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hKI.norm (hf.norm.mul_const C) hKN).trans_eq ?_)
    rw [integral_mul_const,mul_comm]
  · let ev := (ContinuousLinearMap.apply ℂ H u).comp M
    have heq (x) : ev (f x • K x) = (f x * b x u) • a x := by
      change M (f x • K x) u = _
      rw [map_smul, smul_apply, hR, ContinuousLinearMap.smulRight_apply, mul_smul]
    exact ⟨(ev.integrable_comp hKI).congr (.of_forall heq),
      (ev.integral_comp_comm hKI).symm.trans (integral_congr_ae (.of_forall heq))⟩
  · change hilbertTrace (N z) = _
    rw [← hτ]
    change tr z = _
    refine (tr.integral_comp_comm hKI).symm.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
    change tr (f x • K x) = _
    rw [map_smul]
    change f x * τ (N (K x)) = _
    apply congrArg (f x * ·)
    rw [hτ]
    exact (congrArg hilbertTrace (Subtype.ext (hR x))).trans (hilbertTrace_smulRight (b x) (a x))

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul in
/-- An absolutely integrable superposition of rank-one operators is nuclear.
Its trace integrates the rank-one traces. -/
private theorem integral_rankOne_nuclear {H X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) (f : X → ℂ) (hf : Integrable f ν)
    (a : X → H) (b : X → StrongDual ℂ H) (ha : Continuous a) (hb : Continuous b)
    (C : ℝ) (hC : ∀ x, ‖b x‖ * ‖a x‖ ≤ C) :
    ∃ (T : H →L[ℂ] H) (hT : IsNuclearOperator T),
      (∀ u, Integrable (fun x ↦ (f x * b x u) • a x) ν ∧
        T u = ∫ x, (f x * b x u) • a x ∂ν) ∧
      hilbertTrace ⟨T, hT⟩ = ∫ x, f x * b x (a x) ∂ν := by
  obtain ⟨T,hT,_,hrep,htr⟩ := integral_rankOne_nuclear_bound ν f hf a b ha hb C hC
  exact ⟨T,hT,hrep,htr⟩

/-- Multiplication by a unitary character acts continuously in the character
on each fixed L² vector, preserving its norm. -/
private theorem character_modulations_L2 (ν : Measure G) {k : G → ℂ} (hk : MemLp k 2 ν)
    [FirstCountableTopology (PontryaginDual G)] :
    ∃ v : PontryaginDual G → Lp ℂ 2 ν, Continuous v ∧
      (∀ χ, (v χ : G → ℂ) =ᵐ[ν] fun x ↦ (χ x : ℂ) * k x) ∧
      ∀ χ, ‖v χ‖ = ‖hk.toLp k‖ := by
  let q (χ : PontryaginDual G) (x : G) := (χ x : ℂ) * k x
  have hq (χ : PontryaginDual G) : MemLp (q χ) 2 ν := by
    apply hk.congr_norm ((continuous_subtype_val.comp χ.continuous).aestronglyMeasurable.mul hk.aestronglyMeasurable)
    exact .of_forall fun x ↦ by change ‖k x‖ = ‖(χ x : ℂ) * k x‖; simp
  let v (χ : PontryaginDual G) := (hq χ).toLp (q χ)
  have hrep (χ) : (v χ : G → ℂ) =ᵐ[ν] q χ := (hq χ).coeFn_toLp
  refine ⟨v, ?_, hrep, fun χ ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    intro γ
    let D (χ : PontryaginDual G) (x : G) := ‖q χ x - q γ x‖ ^ 2
    have ht : Tendsto (fun χ ↦ ∫ x, D χ x ∂ν) (𝓝 γ) (𝓝 (∫ _ : G, (0 : ℝ) ∂ν)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ 4 * ‖k x‖ ^ 2)
      · exact .of_forall fun χ ↦ ((hq χ).aestronglyMeasurable.sub (hq γ).aestronglyMeasurable).norm.pow 2
      · exact .of_forall fun χ ↦ .of_forall fun x ↦ by
          change ‖‖q χ x - q γ x‖ ^ 2‖ ≤ _
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          calc
            _ ≤ (‖q χ x‖ + ‖q γ x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
            _ = _ := by simp [q]; ring
      · exact hk.norm.integrable_sq.const_mul 4
      · refine .of_forall fun x ↦ ?_
        have hc : Continuous (fun χ : PontryaginDual G ↦ q χ x) :=
          (continuous_subtype_val.comp (pontryaginDual_eval x).continuous).mul continuous_const
        have hd : Continuous (fun χ ↦ D χ x) := ((hc.sub (continuous_const (y := q γ x))).norm.pow 2)
        simpa [D] using hd.tendsto γ
    have hsq (χ) : ‖v χ - v γ‖ ^ 2 = ∫ x, D χ x ∂ν := by
      rw [← L2.integral_sq_norm (𝕜 := ℂ)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (v χ) (v γ), hrep χ, hrep γ] with x hx hy hz
      simp only [hx, Pi.sub_apply, hy, hz, D]
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [integral_zero, comp_def, ← hsq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]
      using (Real.continuous_sqrt.tendsto _).comp ht
  · change ‖(hq χ).toLp _‖ = _
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_congr_norm_ae (hq χ).aestronglyMeasurable hk.aestronglyMeasurable (.of_forall fun x ↦ by simp [q] : ∀ᵐ x ∂ν, ‖q χ x‖ = ‖k x‖)]

/-- Fourier inversion of a smooth compactly supported kernel is absolute and
pointwise for the Plancherel measure. -/
private theorem smooth_kernel_fourier_integral (hm : IsModulation m) (hms : Surjective m)
    {φ : G → ℂ} (hc : HasCompactSupport φ) (hs : IsBruhatSmooth φ)
    (η : Measure (PontryaginDual G)) (hη : IsLCAPlancherelMeasure μ η) :
    ∃ f : PontryaginDual G → ℂ, Integrable f η ∧
      ∀ x, φ x = ∫ χ, f χ * (χ x : ℂ) ∂η := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : η.IsHaarMeasure := hη.1
  let : η.Regular := hη.2.1
  have hφS : φ ∈ schwartzBruhatSubmodule G := by
    rw [← modulatedExponentialDecaySubmodule_singleton_zero m]
    exact bruhatCompactSupport_le_modulatedExponentialDecay m {0} hm hms
      ⟨(mem_bruhatSmoothSubmodule_iff _).mpr hs, hc⟩
  let u : SchwartzBruhat G := (⟨φ, hφS⟩ : schwartzBruhatSubmodule G)
  obtain ⟨T, hT⟩ := schwartzBruhat_fourier_equiv μ
  obtain ⟨_, hT'⟩ := schwartzBruhat_fourier_equiv η
  let f := T u
  have hfi : Integrable (f : PontryaginDual G → ℂ) η := (hT' f).1
  have hφc : Continuous φ := continuous_of_bruhatSmooth hs
  have h₂ := hφc.memLp_of_hasCompactSupport (μ := μ) (p := 2) hc
  have hF : ((lcaFourier_unitary μ η hη).exists.choose (h₂.toLp φ) : PontryaginDual G → ℂ)
      =ᵐ[η] (f : PontryaginDual G → ℂ) :=
    ((lcaFourier_unitary μ η hη).exists.choose_spec _ (hT u).1 h₂).trans
      (.of_forall fun χ ↦ ((hT u).2 χ).symm)
  obtain ⟨K, hK, hp⟩ := lcaInverseFourier_zeroAtInfty μ η hη (h₂.toLp φ) f hfi hF
  have heq := Measure.eq_of_ae_eq (hK.trans h₂.coeFn_toLp) K.continuous hφc
  exact ⟨f, hfi, fun x ↦ (congrFun heq x).symm.trans (hp x)⟩

/-- Absolute Fourier inversion can be integrated against any L¹ input. -/
private theorem fourier_kernel_exchange (η : Measure (PontryaginDual G)) (ν : Measure G)
    [SFinite η] [SFinite ν] [BorelSpace (PontryaginDual G)]
    [SecondCountableTopology (PontryaginDual G)] {f : PontryaginDual G → ℂ}
    (hf : Integrable f η) {φ : G → ℂ} (hφ : ∀ z, φ z = ∫ χ, f χ * (χ z : ℂ) ∂η)
    {v : G → ℂ} (hv : Integrable v ν) (x : G) :
    (∫ χ, f χ * (χ x : ℂ) * (∫ y, star (χ y : ℂ) * v y ∂ν) ∂η) =
      ∫ y, φ (x * y⁻¹) * v y ∂ν := by
  let Q (χ : PontryaginDual G) (y : G) := (f χ * (χ (x * y⁻¹) : ℂ)) * v y
  have he : Continuous (fun p : PontryaginDual G × G ↦ (p.1 (x * p.2⁻¹) : ℂ)) :=
    continuous_subtype_val.comp ((continuous_eval (F := C(G, Circle))).comp
      (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_fst).prodMk (continuous_const.mul continuous_snd.inv)))
  have hQ : Integrable (Function.uncurry Q) (η.prod ν) := by
    apply (hf.mul_prod hv).norm.mono' ((hf.1.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul he.aestronglyMeasurable |>.mul
      (hv.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    exact .of_forall fun p ↦ by simp
  calc
    _ = ∫ χ, ∫ y, Q χ y ∂ν ∂η := by
      congr with χ
      rw [← integral_const_mul]
      congr with y
      simp only [Q, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
      ring
    _ = ∫ y, ∫ χ, Q χ y ∂η ∂ν := integral_integral_swap hQ
    _ = _ := by simp only [Q, integral_mul_const, ← hφ]

/-- An inverse Fourier integral masked on both sides by L² functions gives a
nuclear kernel. Its trace norm is bounded by the product of the two mask norms
and the absolute Fourier mass. Its diagonal trace separates into a Fourier mass and a pairing. -/
theorem masked_fourier_kernel_traceNorm_le (η : Measure (PontryaginDual G)) (ν : Measure G)
    [SFinite η] [SigmaFinite ν] [BorelSpace (PontryaginDual G)]
    [SecondCountableTopology (PontryaginDual G)] {f : PontryaginDual G → ℂ}
    (hf : Integrable f η) {φ : G → ℂ} (hφ : ∀ z, φ z = ∫ χ, f χ * (χ z : ℂ) ∂η)
    {a b : G → ℂ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    ∃ (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hn : IsNuclearOperator T),
      traceNorm ⟨T,hn⟩ ≤ (‖hb.toLp b‖ * ‖ha.toLp a‖) * ∫ χ, ‖f χ‖ ∂η ∧
      (∀ u, ∀ᵐ x ∂ν, T u x = ∫ y, a x * φ (x * y⁻¹) * star (b y) * u y ∂ν) ∧
      hilbertTrace ⟨T, hn⟩ = φ 1 * ∫ y, star (b y) * a y ∂ν := by
  obtain ⟨A, hAc, hA, hAn⟩ := character_modulations_L2 ν ha
  obtain ⟨B, hBc, hB, hBn⟩ := character_modulations_L2 ν hb
  let L (χ : PontryaginDual G) := innerSL ℂ (B χ)
  have hLc : Continuous L := (innerSL ℂ).continuous.comp hBc
  obtain ⟨T, hn, hcost, hT, htr⟩ := integral_rankOne_nuclear_bound η f hf A L hAc hLc
    (‖hb.toLp b‖ * ‖ha.toLp a‖) (fun χ ↦ by simp only [L, innerSL_apply_norm, hAn, hBn, le_refl])
  have hL (χ) (u : Lp ℂ 2 ν) :
      L χ u = ∫ y, star (χ y : ℂ) * (star (b y) * u y) ∂ν := by
    rw [show L χ u = inner ℂ (B χ) u from rfl, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hB χ] with y hy
    simp only [RCLike.inner_apply, hy, map_mul, Complex.star_def]
    ring
  refine ⟨T, hn, hcost, fun u ↦ ?_, ?_⟩
  · let C (χ : PontryaginDual G) := f χ * L χ u
    have hC : AEStronglyMeasurable C η :=
      hf.1.mul (((ContinuousLinearMap.apply ℂ ℂ u).continuous.comp hLc).aestronglyMeasurable)
    have hE : Continuous (fun p : PontryaginDual G × G ↦ (p.1 p.2 : ℂ)) :=
      continuous_subtype_val.comp ((continuous_eval (F := C(G, Circle))).comp
        (((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
          continuous_fst).prodMk continuous_snd))
    have hrep := integral_L2_representative (hT u).1 (f := fun p ↦ C p.1 * ((p.1 p.2 : ℂ) * a p.2))
      ((hC.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hE.aestronglyMeasurable.mul (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))) (.of_forall fun χ ↦ by
        filter_upwards [Lp.coeFn_smul (C χ) (A χ), hA χ] with y hy hz
        simp only [C] at *
        rw [hy, Pi.smul_apply, hz, smul_eq_mul])
    have hv : Integrable (fun y ↦ star (b y) * u y) ν := by
      apply (L2.integrable_inner (𝕜 := ℂ) (hb.toLp b) u).congr
      filter_upwards [hb.coeFn_toLp] with y hy
      simp [RCLike.inner_apply, hy, mul_comm]
    filter_upwards [hrep] with x hx
    rw [(hT u).2]
    refine hx.2.trans ?_
    calc
      _ = a x * (∫ χ, f χ * (χ x : ℂ) * (∫ y, star (χ y : ℂ) * (star (b y) * u y) ∂ν) ∂η) := by
        rw [← integral_const_mul]
        congr with χ
        simp only [C, hL]
        ring
      _ = _ := by
        rw [fourier_kernel_exchange η ν hf hφ hv, ← integral_const_mul]
        congr with y
        ring
  · have hdiag (χ) : L χ (A χ) = ∫ y, star (b y) * a y ∂ν := by
      rw [hL]
      apply integral_congr_ae
      filter_upwards [hA χ] with y hy
      rw [hy, show star (χ y : ℂ) = ((χ y)⁻¹ : Circle) from (Circle.coe_inv_eq_conj _).symm]
      have hunit : ((χ y)⁻¹ : Circle) * χ y = 1 := inv_mul_cancel _
      have hz := congrArg (fun z : Circle ↦ (z : ℂ)) hunit
      simp only [Circle.coe_mul, Circle.coe_one] at hz
      linear_combination (star (b y) * a y) * hz
    rw [htr]
    simp only [hdiag, integral_mul_const, hφ 1, map_one, Circle.coe_one, mul_one]

/-- An inverse Fourier integral masked on both sides by L² functions gives a
nuclear kernel. Its diagonal trace separates into a Fourier mass and a pairing. -/
private theorem masked_fourier_kernel (η : Measure (PontryaginDual G)) (ν : Measure G)
    [SFinite η] [SigmaFinite ν] [BorelSpace (PontryaginDual G)]
    [SecondCountableTopology (PontryaginDual G)] {f : PontryaginDual G → ℂ}
    (hf : Integrable f η) {φ : G → ℂ} (hφ : ∀ z, φ z = ∫ χ, f χ * (χ z : ℂ) ∂η)
    {a b : G → ℂ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    ∃ (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hn : IsNuclearOperator T),
      (∀ u, ∀ᵐ x ∂ν, T u x = ∫ y, a x * φ (x * y⁻¹) * star (b y) * u y ∂ν) ∧
      hilbertTrace ⟨T, hn⟩ = φ 1 * ∫ y, star (b y) * a y ∂ν := by
  obtain ⟨T,hn,_,hrep,htr⟩ := masked_fourier_kernel_traceNorm_le η ν hf hφ ha hb
  exact ⟨T,hn,hrep,htr⟩

include μ in
/-- Two square-integrable masks of a smooth compactly supported group
convolution kernel give a nuclear integral operator on any sigma-finite
measure. Its kernel and diagonal use that same measure. -/
theorem masked_bruhat_convolution_nuclear (hm : IsModulation m) (hms : Surjective m)
    {φ : G → ℂ} (hc : HasCompactSupport φ) (hs : IsBruhatSmooth φ)
    (ν : Measure G) [SigmaFinite ν] {l r : G → ℂ} (hl : MemLp l 2 ν) (hr : MemLp r 2 ν) :
    ∃ (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (hn : IsNuclearOperator T),
      (∀ u, ∀ᵐ x ∂ν, T u x = ∫ y, l x * φ (x * y⁻¹) * star (r y) * u y ∂ν) ∧
      hilbertTrace ⟨T, hn⟩ = φ 1 * ∫ y, star (r y) * l y ∂ν := by
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual G) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap G Circle).secondCountableTopology
  obtain ⟨η,hη,-⟩ := lcaPlancherelMeasure_existsUnique μ
  let : η.IsHaarMeasure := hη.1
  obtain ⟨f,hf,hφ⟩ := smooth_kernel_fourier_integral μ m hm hms hc hs η hη
  exact masked_fourier_kernel η ν hf hφ hl hr

/-- An exhaustion of the dual group by measurable frequency windows gives vanishing
trace-norm error for a Fourier kernel with two square-integrable masks. It suffices that
almost every frequency is eventually retained. The windows may vary without nesting. -/
theorem masked_fourier_kernel_tail_traceNorm_tendsto
    (η : Measure (PontryaginDual G)) (ν : Measure G)
    [SFinite η] [SigmaFinite ν] [BorelSpace (PontryaginDual G)] [SecondCountableTopology (PontryaginDual G)]
    {f : PontryaginDual G → ℂ} (hf : Integrable f η)
    (windows : ℕ → Set (PontryaginDual G)) (hW : ∀ n, MeasurableSet (windows n))
    (hcover : ∀ᵐ χ ∂η, ∀ᶠ n in atTop, χ ∈ windows n)
    {a b : G → ℂ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    let θ (n : ℕ) (z : G) := ∫ χ, (windows n)ᶜ.indicator f χ * (χ z : ℂ) ∂η
    ∃ E : ℕ → nuclearEndomorphisms (Lp ℂ 2 ν),
      (∀ n u, ∀ᵐ x ∂ν, (E n).val u x = ∫ y, a x * θ n (x * y⁻¹) * star (b y) * u y ∂ν) ∧
      (∀ n, traceNorm (E n) ≤ ‖hb.toLp b‖ * ‖ha.toLp a‖ * ∫ χ, ‖(windows n)ᶜ.indicator f χ‖ ∂η) ∧
      Tendsto (fun n ↦ traceNorm (E n)) atTop (𝓝 0) := by
  intro θ
  let d (n : ℕ) := (windows n)ᶜ.indicator f
  have hd (n : ℕ) : Integrable (d n) η := hf.indicator (hW n).compl
  choose T hn hcost hrep _ using fun n ↦
    masked_fourier_kernel_traceNorm_le η ν (hd n) (φ := θ n) (fun _ ↦ rfl) ha hb
  let E (n : ℕ) : nuclearEndomorphisms (Lp ℂ 2 ν) := ⟨T n, hn n⟩
  refine ⟨E, hrep, hcost, ?_⟩
  have hsmall : Tendsto (fun n ↦ ∫ χ, ‖d n χ‖ ∂η) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun χ ↦ ‖f χ‖)
      (f := fun _ ↦ (0 : ℝ)) (fun n ↦ (hd n).norm.aestronglyMeasurable) hf.norm
      (fun n ↦ Filter.Eventually.of_forall fun χ ↦ ?_) ?_
    · simpa only [integral_zero] using h
    · by_cases hχ : χ ∈ windows n <;> simp [d, hχ]
    · filter_upwards [hcover] with χ hχ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ] with n hn
      simp [d, hn]
  have hnonneg (n : ℕ) : 0 ≤ traceNorm (E n) := by
    let : Norm (nuclearEndomorphisms (Lp ℂ 2 ν)) := ⟨traceNorm⟩
    exact (traceNorm_normedSpaceCore (H := Lp ℂ 2 ν)).norm_nonneg (E n)
  exact squeeze_zero hnonneg hcost (by
    simpa only [mul_zero] using hsmall.const_mul (‖hb.toLp b‖ * ‖ha.toLp a‖))

end FourierKernels

variable (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
variable (φ : G → ℂ) (hφ : AEMeasurable φ μ) (hc : HasCompactSupport φ)
  (hb : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C)
variable {Λ ε : ℝ} {ρ : G → ℝ}

local notation "A" => hardySobolevConvolution μ m a b s hab hs φ hφ hc hb
local notation "truncation" => modulatedCutoffOperator m (weightedMeasure a b s)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
/-- A modulated cutoff has compact support when the modulation is proper. -/
private theorem IsModulatedCutoff.isCompact_tsupport' (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
    {Λ ε : ℝ} {ρ : G → ℝ} (hρ : IsModulatedCutoff m Λ ε ρ) : IsCompact (tsupport ρ) := by
  have hΛ : 0 < Λ⁻¹ := inv_pos.mpr hρ.radius_pos
  let e := Nonneg.unitsHomeomorphPos ℝ
  have hS : IsCompact ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Icc Λ⁻¹ Λ) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr fun t (ht : t ∈ Icc Λ⁻¹ Λ) ↦ mem_Ioi.mpr (hΛ.trans_le ht.1)]
    exact isCompact_Icc
  have hT := hm.1.isCompact_preimage (e.isCompact_preimage.mpr hS)
  refine hT.of_isClosed_subset (isClosed_tsupport ρ) (hρ.support_subset.trans ?_)
  intro x hx
  exact hx

/-- The compact-stage trace calculation below uses the kernel relative to the weighted
measure, which includes the reciprocal input density. -/
theorem truncatedHardySobolevConvolution_hilbertSchmidt_prev
    (_hm : IsModulation m) (_hms : Surjective m)
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    let ν := weightedMeasure a b s
    let k : G × G → ℂ := fun p ↦
      (ρ p.1 : ℂ) * φ (p.1 * p.2⁻¹) / (weightDensity a b s p.2 : ℂ)
    (truncation hρ).comp A ∈ hilbertSchmidtOperators (W a b s) (W a b s) ∧
      MemLp k 2 (ν.prod ν) ∧
      ∀ u : W a b s, ∀ᵐ x ∂ν,
        Integrable (fun y ↦ k (x, y) * u y) ν ∧
          (truncation hρ).comp A u x = ∫ y, k (x, y) * u y ∂ν := by
  intro ν k
  -- The weight is a continuous positive density.
  let w : G → ℝ := fun x ↦ weightDensity a b s x
  have hwpos (x : G) : 0 < w x := intervalSobolevDensity_pos' a b s _
  have hwcont : Continuous w :=
    (continuous_intervalSobolevDensity a b s).comp (continuous_logModule' m)
  let wN : G → ℝ≥0 := fun x ↦ (w x).toNNReal
  have hwN : Measurable wN := hwcont.measurable.real_toNNReal
  have hνdef : ν = μ.withDensity fun x ↦ (wN x : ℝ≥0∞) := rfl
  have hwN_smul (x : G) (z : ℂ) : wN x • z = (w x : ℂ) * z := by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hwpos x).le, Complex.real_smul]
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hwcont
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous μ _
  -- The kernel is supported in a compact set.
  have hρc : IsCompact (tsupport ρ) := IsModulatedCutoff.isCompact_tsupport' m _hm hρ
  let K₃ : Set G := (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ tsupport ρ)
  have hK₃ : IsCompact K₃ := (hc.prod hρc).image (by fun_prop)
  have hsupp (p : G × G) (hp : k p ≠ 0) : p ∈ tsupport ρ ×ˢ K₃ := by
    have h1 : ρ p.1 ≠ 0 := fun h ↦ hp (by simp [k, h])
    have h2 : φ (p.1 * p.2⁻¹) ≠ 0 := fun h ↦ hp (by simp [k, h])
    refine ⟨subset_tsupport _ h1, ⟨(p.1 * p.2⁻¹, p.1), ⟨subset_tsupport _ h2, subset_tsupport _ h1⟩, ?_⟩⟩
    simp
  obtain ⟨B, hB⟩ := hK₃.exists_bound_of_continuousOn
    (f := fun y ↦ (w y)⁻¹) (hwcont.inv₀ fun y ↦ (hwpos y).ne').continuousOn
  have ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hbound (p : G × G) : ‖k p‖ ≤ C * max B 0 := by
    by_cases hp : k p = 0
    · rw [hp, norm_zero]; exact mul_nonneg hC0 (le_max_right _ _)
    obtain ⟨-, hy⟩ := hsupp p hp
    have hρ1 : ‖(ρ p.1 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hρ.abs_le_one _
    have hw1 : ‖((w p.2 : ℂ))⁻¹‖ ≤ max B 0 := by
      rw [norm_inv, Complex.norm_real]; exact (norm_inv (w p.2) ▸ hB _ hy).trans (le_max_left _ _)
    change ‖(ρ p.1 : ℂ) * φ (p.1 * p.2⁻¹) / (w p.2 : ℂ)‖ ≤ _
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    calc ‖(ρ p.1 : ℂ)‖ * ‖φ (p.1 * p.2⁻¹)‖ * ‖((w p.2 : ℂ))⁻¹‖ ≤ 1 * C * max B 0 := by
          gcongr
          exact hC _
      _ = C * max B 0 := by ring
  -- Measurability of the kernel.
  have hkmeas : AEStronglyMeasurable k (ν.prod ν) := by
    have hdiv : AEMeasurable (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (μ.prod μ) := by
      simp_rw [← div_eq_mul_inv]
      exact hφ.comp_quasiMeasurePreserving (quasiMeasurePreserving_div μ μ)
    have hk : AEMeasurable k (μ.prod μ) :=
      ((Complex.measurable_ofReal.comp (hρ.measurable.comp measurable_fst)).aemeasurable.mul
        hdiv).div (Complex.measurable_ofReal.comp (hwcont.measurable.comp measurable_snd)).aemeasurable
    exact (hk.mono_ac (hνμ.prod hνμ)).aestronglyMeasurable
  have hkL2 : MemLp k 2 (ν.prod ν) :=
    (memLp_top_of_bound hkmeas _ (.of_forall hbound)).mono_exponent_of_measure_support_ne_top
      (fun p hp ↦ by_contra fun h ↦ hp (hsupp p h)) ((hρc.prod hK₃).measure_lt_top).ne le_top
  -- The action of the truncated convolution.
  have happly : ∀ u : W a b s, ∀ᵐ x ∂ν, Integrable (fun y ↦ k (x, y) * u y) ν ∧
      (truncation hρ).comp A u x = ∫ y, k (x, y) * u y ∂ν := by
    intro u
    filter_upwards [modulatedCutoffOperator_apply m ν hρ (A u),
      hνμ.ae_le (hardySobolevConvolution_apply μ m a b s hab hs φ hφ hc hb u)]
      with x hx ⟨hint, hconv⟩
    let F : G → ℂ := fun g ↦ φ g * u (g⁻¹ * x)
    have hFx (y : G) : F (x / y) = φ (x * y⁻¹) * u y := by
      simp [F, div_eq_mul_inv]
    have hsmul (y : G) : wN y • (k (x, y) * u y) = (ρ x : ℂ) * (φ (x * y⁻¹) * u y) := by
      rw [hwN_smul]
      change (w y : ℂ) * ((ρ x : ℂ) * φ (x * y⁻¹) / (w y : ℂ) * u y) = _
      have : (w y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hwpos y).ne'
      field_simp
    have hint' : Integrable (fun y ↦ φ (x * y⁻¹) * u y) μ := by
      have := ((Measure.measurePreserving_div_left μ x).integrable_comp_emb
        (MeasurableEquiv.divLeft x).measurableEmbedding).mpr hint
      exact this.congr (.of_forall fun y ↦ hFx y)
    refine ⟨?_, ?_⟩
    · rw [hνdef, integrable_withDensity_iff_integrable_smul hwN]
      exact (hint'.const_mul (ρ x : ℂ)).congr (.of_forall fun y ↦ (hsmul y).symm)
    · rw [ContinuousLinearMap.comp_apply, hx, hconv, hνdef,
        integral_withDensity_eq_integral_smul hwN]
      simp_rw [hsmul]
      rw [integral_const_mul, lcaConvolution, ← integral_div_left_eq_self F μ x]
      simp_rw [hFx]
  refine ⟨?_, hkL2, happly⟩
  -- Identify the operator with the integral operator of the kernel.
  let op := integralKernelOperator ν (hkL2.toLp k)
  have hop : (truncation hρ).comp A = op.val := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    have hk' := Measure.ae_ae_of_ae_prod hkL2.coeFn_toLp
    filter_upwards [happly u, integralKernelOperator_apply ν (hkL2.toLp k) u, hk']
      with x hx hopx hkx
    rw [hx.2, hopx.2]
    exact integral_congr_ae (hkx.mono fun y hy ↦ by simp only [hy])
  rw [hop]
  exact op.property

/-- The compact Hilbert-space trace formula with a possibly discontinuous cutoff is used in
Ch11_TraceSpectral/Sec4a and in the compact asymptotic in Sec3. -/
theorem truncatedHardySobolevConvolution_trace_prev
    (_hm : IsModulation m) (_hms : Surjective m)
    (hφsmooth : IsBruhatSmooth φ) (hρ : IsModulatedCutoff m Λ ε ρ) :
    let T := (truncation hρ).comp A
    ∃ hT : IsNuclearOperator T,
      Integrable (fun x ↦ (ρ x : ℂ) * φ 1) μ ∧
      hilbertTrace ⟨T, hT⟩ = ∫ x, (ρ x : ℂ) * φ 1 ∂μ := by
  classical
  intro T
  let w (x : G) := weightDensity a b s x
  let ν := weightedMeasure a b s
  have hw (x) : 0 < w x := intervalSobolevDensity_pos' a b s _
  have hwc : Continuous w := (continuous_intervalSobolevDensity a b s).comp (continuous_logModule' m)
  let : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hwc
  have hρc := IsModulatedCutoff.isCompact_tsupport' m _hm hρ
  let S := tsupport ρ ∪ (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ tsupport ρ)
  have hS : IsCompact S := hρc.union ((hc.prod hρc).image (by fun_prop))
  let l (x : G) := (ρ x : ℂ)
  let r := S.indicator (fun x ↦ ((w x : ℂ))⁻¹)
  have hlm : Measurable l := Complex.measurable_ofReal.comp hρ.measurable
  have hlB (x) : ‖l x‖ ≤ 1 := by simpa [l, Real.norm_eq_abs] using hρ.abs_le_one x
  have hls : support l ⊆ tsupport ρ :=
    fun x hx ↦ subset_tsupport _ (fun h ↦ hx (by simp [l, h]))
  have hlp (σ : Measure G) [IsLocallyFiniteMeasure σ] (p : ℝ≥0∞) : MemLp l p σ :=
    (memLp_top_of_bound hlm.aestronglyMeasurable 1 (.of_forall hlB)).mono_exponent_of_measure_support_ne_top
      (fun x hx ↦ by_contra fun h ↦ hx (hls h)) hρc.measure_lt_top.ne le_top
  have hr : MemLp r 2 ν := by
    rw [memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet]
    have hrc : Continuous (fun x ↦ ((w x : ℂ))⁻¹) :=
      (Complex.continuous_ofReal.comp hwc).inv₀ fun x ↦ Complex.ofReal_ne_zero.mpr (hw x).ne'
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hrc.continuousOn
    let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
    exact (memLp_top_of_bound hrc.aestronglyMeasurable C
      ((ae_restrict_mem hS.measurableSet).mono hC)).mono_exponent le_top
  let : MeasurableSpace (PontryaginDual G) := borel _
  let : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual G) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap G Circle).secondCountableTopology
  obtain ⟨η, hη, -⟩ := lcaPlancherelMeasure_existsUnique μ
  let : η.IsHaarMeasure := hη.1
  obtain ⟨f, hf, hi⟩ := smooth_kernel_fourier_integral μ m _hm _hms hc hφsmooth η hη
  obtain ⟨U, hn, hU, htr⟩ := masked_fourier_kernel η ν hf hi (hlp ν 2) hr
  have hin (y) (hy : y ∈ S) : star (r y) = ((w y : ℂ))⁻¹ := by
    simp [r, indicator_of_mem hy]
  have heq : T = U := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [(truncatedHardySobolevConvolution_hilbertSchmidt_prev μ m a b s hab hs φ hφ hc hb
      _hm _hms hρ).2.2 u, hU u] with x hx hu
    rw [hu]
    refine hx.2.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
    by_cases h : l x * φ (x * y⁻¹) = 0
    · change l x * φ (x * y⁻¹) / (w y : ℂ) * u y = _
      simp [h]
    · have hl : l x ≠ 0 := left_ne_zero_of_mul h
      have hp : φ (x * y⁻¹) ≠ 0 := right_ne_zero_of_mul h
      have hy : y ∈ S := Or.inr ⟨(x * y⁻¹, x), ⟨subset_tsupport _ hp, hls hl⟩, by simp⟩
      change l x * φ (x * y⁻¹) / (w y : ℂ) * u y = l x * φ _ * star (r y) * u y
      rw [hin y hy]
      rfl
  have hd : (∫ y, star (r y) * l y ∂ν) = ∫ y, l y ∂μ := by
    let d (y : G) := (w y).toNNReal
    change (∫ y, star (r y) * l y ∂(μ.withDensity fun y ↦ (d y : ℝ≥0∞))) = _
    rw [integral_withDensity_eq_integral_smul hwc.measurable.real_toNNReal]
    apply integral_congr_ae
    refine .of_forall fun y ↦ ?_
    by_cases hy : l y = 0
    · simp [hy]
    · change (w y).toNNReal • (star (r y) * l y) = l y
      rw [hin y (Or.inl (hls hy)), NNReal.smul_def, Real.coe_toNNReal _ (hw y).le, Complex.real_smul]
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hw y).ne')]
  subst U
  exact ⟨hn, (memLp_one_iff_integrable.mp (hlp μ 1)).mul_const _, htr.trans (by
    rw [hd, integral_mul_const, mul_comm])⟩

/-- Under the Haar splitting, the mass of a positive module band is its
logarithmic length times the mass of the compact kernel. -/
private theorem moduleBand_mass (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace m.toMonoidHom.ker] [BorelSpace m.toMonoidHom.ker]
    (μ₁ : Measure m.toMonoidHom.ker) [μ₁.IsHaarMeasure]
    (hμ : μ = (μ₁.prod positiveRealHaar).map
      (fun z : m.toMonoidHom.ker × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2))
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    μ {g | ((m g).val : ℝ) ∈ Icc l r} =
      μ₁ univ * ENNReal.ofReal (Real.log r - Real.log l) := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let e (x : ℝ) := Units.mk0 (Real.exp x).toNNReal (by positivity)
  have he : Measurable e :=
    measurable_comap_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp).measurable
  have hs : MeasurableSet {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Icc l r} :=
    measurableSet_Icc.preimage (NNReal.continuous_coe.comp Units.continuous_val).measurable
  have hpre : e ⁻¹' {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Icc l r} = Icc (Real.log l) (Real.log r) := by
    ext x
    change (l ≤ ((Real.exp x).toNNReal : ℝ) ∧ ((Real.exp x).toNNReal : ℝ) ≤ r) ↔ _
    rw [Real.coe_toNNReal _ (Real.exp_pos x).le, ← Real.log_le_iff_le_exp hl,
      ← Real.le_log_iff_exp_le (hl.trans_le hlr)]
    rfl
  have hband : MeasurableSet {g : G | ((m g).val : ℝ) ∈ Icc l r} :=
    isClosed_Icc.measurableSet.preimage (NNReal.continuous_coe.comp
      (Units.continuous_val.comp m.continuous)).measurable
  rw [hμ, Measure.map_apply (Continuous.measurable (by fun_prop)) hband]
  have hset : (fun z : m.toMonoidHom.ker × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2) ⁻¹'
      {g | ((m g).val : ℝ) ∈ Icc l r} = univ ×ˢ {t : ℝ≥0ˣ | (t.val : ℝ) ∈ Icc l r} := by
    ext ⟨k, t⟩
    have hk : m (k : G) = 1 := k.property
    simp [hk, hτ t]
  rw [hset, Measure.prod_prod]
  change _ * (volume.map e) _ = _
  rw [Measure.map_apply he hs, hpre, Real.volume_Icc]

/-- The compact Hilbert-space trace asymptotic also holds for cutoffs with jumps. -/
theorem truncatedHardySobolevConvolution_trace_tendsto_prev
    (_hm : IsModulation m)
    (_hφsmooth : IsBruhatSmooth φ)
    (τ : ℝ≥0ˣ →ₜ* G) (_hτ : RightInverse τ m)
    [MeasurableSpace m.toMonoidHom.ker] [BorelSpace m.toMonoidHom.ker]
    (μ₁ : Measure m.toMonoidHom.ker) [μ₁.IsHaarMeasure]
    (_hμ : μ = (μ₁.prod positiveRealHaar).map
      (fun z : m.toMonoidHom.ker × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2))
    (ε : ℝ → ℝ) (ρ : ℝ → G → ℝ)
    (_hε : Tendsto (fun Λ ↦ ε Λ * Λ) atTop (𝓝 0))
    (_hρlim : ∀ x, Tendsto (fun Λ ↦ ρ Λ x) atTop (𝓝 1))
    (_hcutoff : ∀ᶠ Λ in atTop, IsModulatedCutoff m Λ (ε Λ) (ρ Λ)) :
    ∃ traces : ℝ → ℂ,
      (∀ᶠ Λ in atTop, ∃ (hρ : IsModulatedCutoff m Λ (ε Λ) (ρ Λ)),
        let T := (truncation hρ).comp A
        ∃ hT : IsNuclearOperator T, traces Λ = hilbertTrace ⟨T, hT⟩) ∧
      Tendsto (fun Λ ↦ traces Λ - (2 * Real.log Λ * μ₁.real univ : ℝ) * φ 1)
        atTop (𝓝 0) := by
  classical
  let mass (R : ℝ) := ∫ x, ρ R x ∂μ
  refine ⟨fun R ↦ (mass R : ℂ) * φ 1, ?_, ?_⟩
  · filter_upwards [_hcutoff] with R h
    obtain ⟨hT, -, ht⟩ := truncatedHardySobolevConvolution_trace_prev μ m a b s hab hs φ hφ hc hb
      _hm _hτ.surjective _hφsmooth h
    refine ⟨h, hT, ?_⟩
    rw [ht, integral_mul_const, integral_complex_ofReal]
  · let k := μ₁.real univ
    let band (l r : ℝ) := {x : G | ((m x).val : ℝ) ∈ Icc l r}
    have hmBand (l r : ℝ) : MeasurableSet (band l r) := isClosed_Icc.measurableSet.preimage
      (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)).measurable
    have : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp _hm.isCompact_ker
    have hbound (R : ℝ) (h : IsModulatedCutoff m R (ε R) (ρ R)) :
        k * (Real.log (R - ε R) - Real.log (R⁻¹ + ε R)) ≤ mass R ∧
        mass R ≤ k * (2 * Real.log R) := by
      have hm' {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) := moduleBand_mass μ m τ _hτ μ₁ _hμ hl hlr
      have hR := h.radius_pos
      have hout : R⁻¹ ≤ R := by linarith [h.width_pos, h.plateau_nonempty]
      have hi : Integrable ((band R⁻¹ R).indicator (1 : G → ℝ)) μ := by
        rw [integrable_indicator_iff (hmBand _ _)]
        refine integrableOn_const ?_ (by simp)
        exact (hm' (inv_pos.mpr hR) hout ▸ ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      have upper (x : G) : ρ R x ≤ (band R⁻¹ R).indicator (1 : G → ℝ) x := by
        by_cases hx : x ∈ band R⁻¹ R
        · simpa [indicator_of_mem hx] using (le_abs_self _).trans (h.abs_le_one x)
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (h.support_subset hs))]
      have hρi : Integrable (ρ R) μ := hi.mono' h.measurable.aestronglyMeasurable
        (.of_forall fun x ↦ (Real.norm_of_nonneg (h.nonneg x)).le.trans (upper x))
      have hmass {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
          (∫ x, (band l r).indicator (1 : G → ℝ) x ∂μ) = k * (Real.log r - Real.log l) := by
        rw [integral_indicator (hmBand l r)]
        simp only [Pi.one_apply, setIntegral_one_eq_measureReal, Measure.real, band,
          hm' hl hlr, ENNReal.toReal_mul, ENNReal.toReal_ofReal
            (sub_nonneg.mpr (Real.log_le_log hl hlr))]
        rfl
      constructor
      · rw [← hmass (add_pos (inv_pos.mpr hR) h.width_pos) h.plateau_nonempty.le]
        apply integral_mono_of_nonneg (ae_of_all _ (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)) hρi
        refine ae_of_all _ fun x ↦ ?_
        by_cases hx : x ∈ band (R⁻¹ + ε R) (R - ε R)
        · simp only [indicator_of_mem hx, h.eq_one hx, Pi.one_apply, le_refl]
        · simpa only [indicator_of_notMem hx] using h.nonneg x
      · have hle := integral_mono hρi hi upper
        rw [hmass (inv_pos.mpr hR) hout, Real.log_inv, sub_neg_eq_add, ← two_mul] at hle
        exact hle
    have hdiv : Tendsto (fun R ↦ ε R / R) atTop (𝓝 0) := by
      have ht := (_hε.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simp only [zero_mul] at ht
      apply ht.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp
    have hlog : Tendsto (fun R ↦ k * (Real.log (1 - ε R / R) - Real.log (1 + ε R * R)))
        atTop (𝓝 0) := by
      have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).add _hε
      simp only [sub_zero, add_zero] at h₁ h₂
      simpa using ((h₁.log one_ne_zero).sub (h₂.log one_ne_zero)).const_mul k
    have ht : Tendsto (fun R ↦ mass R - 2 * Real.log R * k) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog tendsto_const_nhds
      · filter_upwards [_hcutoff] with R h
        have hR := h.radius_pos.ne'
        have h₁ : R - ε R = R * (1 - ε R / R) := by field_simp
        have h₂ : R⁻¹ + ε R = R⁻¹ * (1 + ε R * R) := by field_simp
        have hn₁ : 1 - ε R / R ≠ 0 := fun hn ↦ by
          rw [hn, mul_zero] at h₁
          exact ((add_pos (inv_pos.mpr h.radius_pos) h.width_pos).trans h.plateau_nonempty).ne' h₁
        have hn₂ : 1 + ε R * R ≠ 0 := (add_pos zero_lt_one (mul_pos h.width_pos h.radius_pos)).ne'
        have hl := (hbound R h).1
        rw [h₁, h₂, Real.log_mul hR hn₁, Real.log_mul (inv_ne_zero hR) hn₂, Real.log_inv] at hl
        linarith only [hl]
      · filter_upwards [_hcutoff] with R h
        linarith only [(hbound R h).2]
    have ht' := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const (φ 1)
    simpa only [comp_apply, Complex.ofReal_sub, Complex.ofReal_zero, zero_mul,
      sub_mul] using ht'

section ClosedIntervalTrace

variable (hm : IsModulation m) (hms : Surjective m) (I : Set ℝ)
  (hI : IsClosed I) (hconn : OrdConnected I) (hne : I.Nonempty)
set_option quotPrecheck false in
local notation "Stages" => SobolevSubinterval I
set_option quotPrecheck false in
local notation "E" => ↥(modulatedIntervalSobolevFamily m hm I s)
set_option quotPrecheck false in
local notation "logMod" => (fun x ↦ Real.log ((m x).val : ℝ))
set_option quotPrecheck false in
local notation "moduleValue" => (fun x ↦ ((m x).val : ℝ))

local instance instClosedIntervalUniformAddGroupSec3 : IsUniformAddGroup E :=
  (modulatedIntervalSobolevFamily m hm I s).toAddSubgroup.isUniformAddGroup

/-- Two stage coordinates of an element of the closed-interval completion agree almost
everywhere with respect to canonical modulated Haar measure. -/
private theorem closedInterval_ae_eq (u : E) (D L : Stages) :
    (u.val D : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] u.val L := by
  let ν := canonicalModulatedHaar m hm
  let ρ' (x : G) := intervalSobolevDensity D.left D.right s (logMod x)
  let θ (x : G) := intervalSobolevDensity L.left L.right s (logMod x)
  have hρc : Continuous ρ' :=
    (continuous_intervalSobolevDensity D.left D.right s).comp (continuous_logModule' m)
  have hθc : Continuous θ :=
    (continuous_intervalSobolevDensity L.left L.right s).comp (continuous_logModule' m)
  have hρp (x : G) : 0 < ρ' x := intervalSobolevDensity_pos' _ _ _ _
  have hθp (x : G) : 0 < θ x := intervalSobolevDensity_pos' _ _ _ _
  let η : Measure G := ν.withDensity fun x ↦ ENNReal.ofReal (min (ρ' x) (θ x))
  have hηac : ν ≪ η := withDensity_absolutelyContinuous'
    (hρc.min hθc).measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lt_min (hρp x) (hθp x))).ne')
  have hηD : η ≤ (1 : ℝ≥0∞) • intervalSobolevMeasure ν logMod D.left D.right s := by
    rw [one_smul]
    exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hηL : η ≤ (1 : ℝ≥0∞) • intervalSobolevMeasure ν logMod L.left L.right s := by
    rw [one_smul]
    exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
  obtain ⟨A', hA'⟩ := exists_complexLpRestriction (c := 1) (by simp) hηD
  obtain ⟨B', hB'⟩ := exists_complexLpRestriction (c := 1) (by simp) hηL
  let V (K : Stages) := ModulatedIntervalSobolev m hm K.left K.right s
  let T : (∀ K, V K) →L[ℂ] Lp ℂ 2 η :=
    A'.comp (ContinuousLinearMap.proj D) - B'.comp (ContinuousLinearMap.proj L)
  have hT (v : ∀ K, V K) : v ∈ T.ker ↔ (v D : G → ℂ) =ᵐ[ν] v L := by
    change A' (v D) - B' (v L) = 0 ↔ _
    rw [sub_eq_zero]
    refine ⟨fun h ↦ (hηac.ae_eq (hA' (v D))).symm.trans (h ▸ hηac.ae_eq (hB' (v L))), fun h ↦ Lp.ext ?_⟩
    exact (hA' (v D)).trans (((withDensity_absolutelyContinuous ν _).ae_eq h).trans (hB' (v L)).symm)
  have hsub : modulatedIntervalSobolevFamily m hm I s ≤ T.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ T.isClosed_ker
    apply Submodule.span_le.mpr
    rintro v ⟨f, -, hf⟩
    exact (hT v).mpr ((hf D).trans (hf L).symm)
  exact (hT u.val).mp (hsub u.property)

/-- Monotonicity of stage L² norms for almost-everywhere equal representatives on nested
compact intervals. -/
private theorem stage_norm_le_of_ae_eq {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb' : b₂ ≤ b₁)
    (hab₂ : a₂ ≤ b₂)
    {u₁ : ModulatedIntervalSobolev m hm a₁ b₁ s}
    {u₂ : ModulatedIntervalSobolev m hm a₂ b₂ s}
    (heq : (u₂ : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] u₁) :
    ‖u₂‖ ≤ ‖u₁‖ := by
  let ν := canonicalModulatedHaar m hm
  let μ₁ := intervalSobolevMeasure ν logMod a₁ b₁ s
  let μ₂ := intervalSobolevMeasure ν logMod a₂ b₂ s
  have hle : μ₂ ≤ μ₁ := withDensity_mono (ae_of_all _ fun x ↦
    ENNReal.ofReal_le_ofReal (intervalSobolevDensity_mono_left_right ha hb' s (logMod x) hab₂))
  have heq₂ : (u₂ : G → ℂ) =ᵐ[μ₂] u₁ := (withDensity_absolutelyContinuous ν _).ae_eq heq
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae heq₂]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u₁) (eLpNorm_mono_measure _ hle)

include hconn hne in
/-- Every finite collection of compact subintervals of a nonempty order-connected set `I`
is dominated by a single compact subinterval of `I`. -/
private theorem closedInterval_dominant_stage (F : Finset Stages) :
    ∃ K₀ : Stages, ∀ K ∈ F, K₀.left ≤ K.left ∧ K.right ≤ K₀.right := by
  by_cases hF : F.Nonempty
  · let l := F.inf' hF (·.left)
    let r := F.sup' hF (·.right)
    obtain ⟨K₁, hK₁, hl⟩ := Finset.exists_mem_eq_inf' hF (·.left)
    obtain ⟨K₂, hK₂, hr⟩ := Finset.exists_mem_eq_sup' hF (·.right)
    have hlr : l ≤ r := by
      have h1 : l ≤ K₁.left := Finset.inf'_le (·.left) hK₁
      have h2 : K₁.right ≤ r := Finset.le_sup' (·.right) hK₁
      exact h1.trans (K₁.ordered.trans h2)
    have hlI : l ∈ I := by
      change F.inf' hF (·.left) ∈ I
      rw [hl]; exact K₁.subset (left_mem_Icc.mpr K₁.ordered)
    have hrI : r ∈ I := by
      change F.sup' hF (·.right) ∈ I
      rw [hr]; exact K₂.subset (right_mem_Icc.mpr K₂.ordered)
    refine ⟨⟨l, r, hlr, hconn.out hlI hrI⟩, fun K hK ↦
      ⟨Finset.inf'_le (·.left) hK, Finset.le_sup' (·.right) hK⟩⟩
  · obtain ⟨b₀, hb₀⟩ := hne
    refine ⟨⟨b₀, b₀, le_rfl, fun x hx ↦ (le_antisymm hx.2 hx.1 : x = b₀).symm ▸ hb₀⟩, fun K hK ↦ ?_⟩
    exact absurd ⟨K, hK⟩ hF

include hs hconn hne in
/-- A stage-compatible tuple of compact-stage L² vectors belongs to the closed-interval
completion. -/
private theorem closedInterval_mem_of_compatible
    (v : ∀ K : Stages, ModulatedIntervalSobolev m hm K.left K.right s)
    (hv : ∀ D L, (v D : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] v L) :
    v ∈ modulatedIntervalSobolevFamily m hm I s := by
  classical
  let ν := canonicalModulatedHaar m hm
  let V (K : Stages) := ModulatedIntervalSobolev m hm K.left K.right s
  change v ∈ closure (Submodule.span ℂ {u : ∀ K, V K |
    ∃ f ∈ range (fun g : ModulatedExponentialDecay m univ ↦ g.val),
      ∀ K, (u K : G → ℂ) =ᵐ[ν] f} : Set (∀ K, V K))
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨F, t, ht, htU⟩ := hU
  choose r hr_pos hr_sub using fun K : Stages ↦ Metric.mem_nhds_iff.mp (ht K)
  let δ : ℝ := if hF : F.Nonempty then F.inf' hF r else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hF
    · obtain ⟨K, _, hK⟩ := Finset.exists_mem_eq_inf' hF r
      rw [hK]; exact hr_pos K
    · exact zero_lt_one
  have hδ_le (K : Stages) (hK : K ∈ F) : δ ≤ r K := by
    dsimp only [δ]
    split_ifs with hF
    · exact Finset.inf'_le r hK
    · exact absurd ⟨K, hK⟩ hF
  obtain ⟨K₀, hK₀⟩ := closedInterval_dominant_stage I hconn hne F
  choose j _ hdense hj using fun K : Stages ↦ modulatedIntervalSobolev_dense_prev m hm
    K.left K.right s K.ordered hs univ isOpen_univ ordConnected_univ (subset_univ _)
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (hdense K₀ (v K₀)) δ hδ_pos
  let w : ∀ K, V K := fun K ↦ j K f
  have hw_mem : w ∈ Submodule.span ℂ {u : ∀ K, V K |
      ∃ g ∈ range (fun g : ModulatedExponentialDecay m univ ↦ g.val),
        ∀ K, (u K : G → ℂ) =ᵐ[ν] g} :=
    Submodule.subset_span ⟨f.val, mem_range_self f, fun K ↦ hj K f⟩
  refine ⟨w, htU fun K hK ↦ hr_sub K ?_, hw_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff_ae : ((w K - v K : V K) : G → ℂ) =ᵐ[ν] ((j K₀ f - v K₀ : V K₀) : G → ℂ) := by
    have h1 := (intervalSobolev_base_ac ν m K.left K.right s).ae_eq (Lp.coeFn_sub (w K) (v K))
    have h2 := (intervalSobolev_base_ac ν m K₀.left K₀.right s).ae_eq (Lp.coeFn_sub (j K₀ f) (v K₀))
    filter_upwards [h1, h2, hj K f, hj K₀ f, hv K K₀] with x hx1 hx2 h3 h4 h5
    rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5]
  have hle := stage_norm_le_of_ae_eq m s hm (hK₀ K hK).1 (hK₀ K hK).2 K.ordered hdiff_ae
  have hlt : ‖j K₀ f - v K₀‖ < δ := by rwa [dist_comm, dist_eq_norm] at hf
  exact hle.trans_lt (hlt.trans_le (hδ_le K hK))

/-- Convolution against a fixed Haar measure preserves a.e. equality at every point. -/
private theorem lcaConvolution_congr_ae_right {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[μ] f₂) (x : G) :
    (Integrable (fun y ↦ φ y * f₁ (y⁻¹ * x)) μ ↔ Integrable (fun y ↦ φ y * f₂ (y⁻¹ * x)) μ) ∧
      lcaConvolution μ φ f₁ x = lcaConvolution μ φ f₂ x := by
  have hae : (fun y ↦ φ y * f₁ (y⁻¹ * x)) =ᵐ[μ] (fun y ↦ φ y * f₂ (y⁻¹ * x)) := by
    have hdiv := (Measure.measurePreserving_div_left μ x).quasiMeasurePreserving.ae_eq_comp h
    filter_upwards [hdiv] with y hy
    have hxy : y⁻¹ * x = x / y := by rw [div_eq_mul_inv, mul_comm]
    rw [hxy]
    exact congrArg (φ y * ·) hy
  exact ⟨integrable_congr hae, integral_congr_ae hae⟩

include hms hI hconn hne hφ hc hb in
/-- Paper: §10.3.3.1, p. 580. A bounded measurable compactly supported symbol acts
on the full completion, inducing the Haar convolution on every compact subinterval. -/
theorem exists_hardySobolevConvolution_closedInterval :
    ∃ B : E →L[ℂ] E, (∀ u (K : Stages), ∀ᵐ x ∂μ,
      Integrable (fun y ↦ φ y * u.val K (y⁻¹ * x)) μ ∧
      (B u).val K x = lcaConvolution μ φ (u.val K) x) ∧
      ∀ u (K : Stages) (v : W K.left K.right s), (u.val K : G → ℂ) =ᵐ[μ] v →
        ((B u).val K : G → ℂ) =ᵐ[μ]
          (hardySobolevConvolution μ m K.left K.right s K.ordered hs φ hφ hc hb v : G → ℂ) := by
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let V (K : Stages) := ModulatedIntervalSobolev m hm K.left K.right s
  let c0 : ℝ≥0 := Measure.haarScalarFactor μ ν
  have hμν_eq : μ = (c0 : ℝ≥0∞) • ν :=
    Measure.isMulLeftInvariant_eq_smul μ ν
  have hc_pos : 0 < c0 :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hμν_eq.le
  have hνμ : ν ≪ μ := by
    have hle : ν ≤ ((c0 : ℝ≥0∞))⁻¹ • μ := by
      rw [hμν_eq, smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_pos.ne')
        ENNReal.coe_ne_top, one_smul]
    exact Measure.absolutelyContinuous_of_le_smul hle
  have hscale (K : Stages) :
      ∃ j : V K ≃L[ℂ] W K.left K.right s, ∀ w, (j w : G → ℂ) =ᵐ[μ] w := by
    let d (x : G) := ENNReal.ofReal (intervalSobolevDensity K.left K.right s (logMod x))
    have hd : μ.withDensity d = (c0 : ℝ≥0∞) • ν.withDensity d :=
      (congrArg (fun ξ : Measure G ↦ ξ.withDensity d) hμν_eq).trans (withDensity_smul_measure _ _)
    obtain ⟨j, hj, -⟩ := exists_complexL2_scale (ENNReal.coe_ne_zero.mpr hc_pos.ne')
      ENNReal.coe_ne_top hd
    exact ⟨j, fun w ↦ (intervalSobolev_base_ac μ m K.left K.right s).ae_eq (hj w)⟩
  choose j hj using hscale
  let convK (K : Stages) : V K →L[ℂ] V K :=
    (j K).symm.toContinuousLinearMap.comp
      ((hardySobolevConvolution μ m K.left K.right s K.ordered hs φ hφ hc hb).comp
        (j K).toContinuousLinearMap)
  have hconvK_ae (K : Stages) (w : V K) : ∀ᵐ x ∂μ,
      Integrable (fun y ↦ φ y * w (y⁻¹ * x)) μ ∧
      convK K w x = lcaConvolution μ φ w x := by
    have happly := hardySobolevConvolution_apply μ m K.left K.right s K.ordered hs φ hφ hc hb (j K w)
    have h1 := hj K (convK K w)
    have h2 : j K (convK K w) =
        hardySobolevConvolution μ m K.left K.right s K.ordered hs φ hφ hc hb (j K w) :=
      (j K).apply_symm_apply _
    rw [h2] at h1
    filter_upwards [happly, h1] with x ⟨hint, heq⟩ hrep
    have hc_eq := lcaConvolution_congr_ae_right μ φ (hj K w) x
    exact ⟨hc_eq.1.mp hint, hrep.symm.trans (heq.trans hc_eq.2)⟩
  let Tpi : (∀ K, V K) →L[ℂ] (∀ K, V K) :=
    ContinuousLinearMap.pi fun K ↦ (convK K).comp (ContinuousLinearMap.proj K)
  have hTpi_mem (u : E) : Tpi u.val ∈ modulatedIntervalSobolevFamily m hm I s := by
    apply closedInterval_mem_of_compatible m s hs hm I hconn hne
    intro D L
    refine hνμ.ae_eq ?_
    have hDL : (u.val D : G → ℂ) =ᵐ[μ] u.val L :=
      hμν.ae_eq (closedInterval_ae_eq m s hm I u D L)
    filter_upwards [hconvK_ae D (u.val D), hconvK_ae L (u.val L)] with x hD hL
    change convK D (u.val D) x = convK L (u.val L) x
    rw [hD.2, hL.2]
    exact (lcaConvolution_congr_ae_right μ φ hDL x).2
  let B : E →L[ℂ] E := (Tpi.comp (modulatedIntervalSobolevFamily m hm I s).subtypeL).codRestrict _ hTpi_mem
  refine ⟨B, fun u K ↦ hconvK_ae K (u.val K), fun u K v huv ↦ ?_⟩
  have hjv : j K (u.val K) = v := by
    apply Lp.ext
    exact (withDensity_absolutelyContinuous μ _).ae_eq ((hj K (u.val K)).trans huv)
  have h1 := hj K ((B u).val K)
  have h2 : j K ((B u).val K) =
      hardySobolevConvolution μ m K.left K.right s K.ordered hs φ hφ hc hb v := by
    rw [← hjv]
    exact (j K).apply_symm_apply _
  rw [h2] at h1
  exact h1.symm

include hs hms hI hconn hne in
/-- Paper: Definitions 10.3.3.1 and 10.3.3.3, pp. 581–582. Cutoffs act by pointwise
multiplication on all compact stages of the same continuous endomorphism.
Deviation: The common construction takes any measurable symbol with absolute value at most one. -/
theorem exists_hardySobolevMultiplier_closedInterval (r : G → ℝ)
    (hr : Measurable r) (hr₁ : ∀ x, |r x| ≤ 1) :
    ∃ M : E →L[ℂ] E, ∀ u (K : Stages), ((M u).val K : G → ℂ) =ᵐ[μ]
      fun x ↦ (r x : ℂ) * u.val K x := by
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul
    (Measure.isMulLeftInvariant_eq_smul μ ν).le
  let V (K : Stages) := ModulatedIntervalSobolev m hm K.left K.right s
  let MK (K : Stages) : V K →L[ℂ] V K :=
    lpCutoffMultiplier (intervalSobolevMeasure ν logMod K.left K.right s) r hr hr₁
  let Mpi : (∀ K, V K) →L[ℂ] (∀ K, V K) :=
    ContinuousLinearMap.pi fun K ↦ (MK K).comp (ContinuousLinearMap.proj K)
  have hMK_ae (K : Stages) (w : V K) : (MK K w : G → ℂ) =ᵐ[ν] fun x ↦ (r x : ℂ) * w x :=
    (intervalSobolev_base_ac ν m K.left K.right s).ae_eq (lpCutoffMultiplier_apply _ r hr hr₁ w)
  have hMpi_mem (u : E) : Mpi u.val ∈ modulatedIntervalSobolevFamily m hm I s := by
    apply closedInterval_mem_of_compatible m s hs hm I hconn hne
    intro D L
    filter_upwards [hMK_ae D (u.val D), hMK_ae L (u.val L), closedInterval_ae_eq m s hm I u D L]
      with x hD hL hDL
    change MK D (u.val D) x = MK L (u.val L) x
    rw [hD, hL, hDL]
  let M : E →L[ℂ] E := (Mpi.comp (modulatedIntervalSobolevFamily m hm I s).subtypeL).codRestrict _ hMpi_mem
  exact ⟨M, fun u K ↦ hμν.ae_eq (hMK_ae K (u.val K))⟩

include hs hms hI hconn hne in
/-- Paper: Remark 10.3.3.2, p. 582. Inversion is a linear homeomorphism to the reflected
interval. It intertwines the multipliers of the same symmetric cutoff there and on I. -/
theorem hardySobolevCutoff_closedInterval_inversion (hρ : IsModulatedCutoff m Λ ε ρ) :
    let reflected := Neg.neg '' I
    let E' := ↥(modulatedIntervalSobolevFamily m hm reflected s)
    ∃ (J : E ≃L[ℂ] E') (M : E →L[ℂ] E) (M' : E' →L[ℂ] E'),
      (∀ u (K : Stages) L, ((J u).val L : G → ℂ) =ᵐ[μ] fun x ↦ u.val K x⁻¹) ∧
      (∀ u (K : Stages), ((M u).val K : G → ℂ) =ᵐ[μ] fun x ↦ (ρ x : ℂ) * u.val K x) ∧
      (∀ v L, ((M' v).val L : G → ℂ) =ᵐ[μ] fun x ↦ (ρ x : ℂ) * v.val L x) ∧
      ∀ u, J (M u) = M' (J u) := by
  intro reflected E'
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul
    (Measure.isMulLeftInvariant_eq_smul μ ν).le
  have hI'_closed : IsClosed reflected := (Homeomorph.neg ℝ).isClosed_image.mpr hI
  have hI'_conn : OrdConnected reflected := by
    refine ⟨?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z ⟨hxz, hzy⟩
    refine ⟨-z, hconn.out hy hx ⟨by linarith, by linarith⟩, neg_neg z⟩
  have hI'_ne : reflected.Nonempty := hne.image Neg.neg
  have hmeas_d (a' b' : ℝ) : Measurable fun x : G ↦
      ENNReal.ofReal (intervalSobolevDensity a' b' s (logMod x)) :=
    ((continuous_intervalSobolevDensity a' b' s).comp (continuous_logModule' m)).measurable.ennreal_ofReal
  have hpres (a' b' : ℝ) : MeasurePreserving Inv.inv
      (intervalSobolevMeasure ν logMod (-b') (-a') s)
      (intervalSobolevMeasure ν logMod a' b' s) := by
    have hreflect : (fun x : G ↦ ENNReal.ofReal (intervalSobolevDensity (-b') (-a') s (logMod x))) =
        fun x ↦ ENNReal.ofReal (intervalSobolevDensity a' b' s (logMod x⁻¹)) := by
      funext x
      dsimp only
      rw [map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv, intervalSobolevDensity_neg]
    have h := measurePreserving_inv_withDensity ν (hmeas_d a' b')
    change MeasurePreserving Inv.inv
      (ν.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity (-b') (-a') s (logMod x)))
      (ν.withDensity fun x ↦ ENNReal.ofReal (intervalSobolevDensity a' b' s (logMod x)))
    rw [hreflect]
    exact h
  have hstageInv (a' b' : ℝ) :
      ∃ e : ModulatedIntervalSobolev m hm a' b' s ≃ₗᵢ[ℂ]
          ModulatedIntervalSobolev m hm (-b') (-a') s,
        ∀ w, (e w : G → ℂ) =ᵐ[ν] fun x ↦ w x⁻¹ := by
    have h₁ := hpres a' b'
    have h₂ := hpres (-b') (-a')
    rw [neg_neg, neg_neg] at h₂
    obtain ⟨e, he⟩ := exists_lpInversion h₁ h₂
    exact ⟨e, fun w ↦ (intervalSobolev_base_ac ν m (-b') (-a') s).ae_eq (he w)⟩
  let negStage (L : SobolevSubinterval reflected) : Stages :=
    ⟨-L.right, -L.left, neg_le_neg L.ordered, by
      intro x hx
      have hmx : -x ∈ Icc L.left L.right := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      obtain ⟨y, hy, hxy⟩ := L.subset hmx
      have : x = y := by linarith
      exact this ▸ hy⟩
  let negStage' (K : Stages) : SobolevSubinterval reflected :=
    ⟨-K.right, -K.left, neg_le_neg K.ordered, fun x hx ↦
      ⟨-x, K.subset ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg x⟩⟩
  let V (K : Stages) := ModulatedIntervalSobolev m hm K.left K.right s
  let V' (L : SobolevSubinterval reflected) := ModulatedIntervalSobolev m hm L.left L.right s
  choose invL hinvL using fun L : SobolevSubinterval reflected ↦ hstageInv L.left L.right
  choose invK hinvK using fun K : Stages ↦ hstageInv K.left K.right
  have hinvL_symm (L : SobolevSubinterval reflected) (w : V (negStage L)) :
      ((invL L).symm w : G → ℂ) =ᵐ[ν] fun x ↦ w x⁻¹ := by
    have h1 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (hinvL L ((invL L).symm w))
    rw [(invL L).apply_symm_apply] at h1
    filter_upwards [h1] with x hx
    simpa only [comp_apply, inv_inv] using hx.symm
  let Fpi : (∀ K, V K) →L[ℂ] (∀ L, V' L) :=
    ContinuousLinearMap.pi fun L ↦ (invL L).symm.toLinearIsometry.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (negStage L))
  have hFpi_mem (u : E) : Fpi u.val ∈ modulatedIntervalSobolevFamily m hm reflected s := by
    apply closedInterval_mem_of_compatible m s hs hm reflected hI'_conn hI'_ne
    intro L₁ L₂
    have h12 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (closedInterval_ae_eq m s hm I u (negStage L₁) (negStage L₂))
    filter_upwards [hinvL_symm L₁ (u.val (negStage L₁)), hinvL_symm L₂ (u.val (negStage L₂)), h12]
      with x h1 h2 h3
    change ((invL L₁).symm (u.val (negStage L₁)) : G → ℂ) x =
      ((invL L₂).symm (u.val (negStage L₂)) : G → ℂ) x
    rw [h1, h2]
    exact h3
  let F : E →L[ℂ] E' := (Fpi.comp (modulatedIntervalSobolevFamily m hm I s).subtypeL).codRestrict _ hFpi_mem
  have hinvK_symm (K : Stages) (w : V' (negStage' K)) :
      ((invK K).symm w : G → ℂ) =ᵐ[ν] fun x ↦ w x⁻¹ := by
    have h1 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (hinvK K ((invK K).symm w))
    rw [(invK K).apply_symm_apply] at h1
    filter_upwards [h1] with x hx
    simpa only [comp_apply, inv_inv] using hx.symm
  let Gpi : (∀ L, V' L) →L[ℂ] (∀ K, V K) :=
    ContinuousLinearMap.pi fun K ↦ (invK K).symm.toLinearIsometry.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (negStage' K))
  have hGpi_mem (v : E') : Gpi v.val ∈ modulatedIntervalSobolevFamily m hm I s := by
    apply closedInterval_mem_of_compatible m s hs hm I hconn hne
    intro K₁ K₂
    have h12 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (closedInterval_ae_eq m s hm reflected v (negStage' K₁) (negStage' K₂))
    filter_upwards [hinvK_symm K₁ (v.val (negStage' K₁)), hinvK_symm K₂ (v.val (negStage' K₂)), h12]
      with x h1 h2 h3
    change ((invK K₁).symm (v.val (negStage' K₁)) : G → ℂ) x =
      ((invK K₂).symm (v.val (negStage' K₂)) : G → ℂ) x
    rw [h1, h2]
    exact h3
  let Gmap : E' →L[ℂ] E := (Gpi.comp (modulatedIntervalSobolevFamily m hm reflected s).subtypeL).codRestrict _ hGpi_mem
  have hF_ae (u : E) (K : Stages) (L : SobolevSubinterval reflected) :
      ((F u).val L : G → ℂ) =ᵐ[ν] fun x ↦ u.val K x⁻¹ := by
    have h1 := hinvL_symm L (u.val (negStage L))
    have h2 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (closedInterval_ae_eq m s hm I u (negStage L) K)
    exact h1.trans h2
  have hG_ae (v : E') (L : SobolevSubinterval reflected) (K : Stages) :
      ((Gmap v).val K : G → ℂ) =ᵐ[ν] fun x ↦ v.val L x⁻¹ := by
    have h1 := hinvK_symm K (v.val (negStage' K))
    have h2 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (closedInterval_ae_eq m s hm reflected v (negStage' K) L)
    exact h1.trans h2
  have hGF (u : E) : Gmap (F u) = u := by
    apply Subtype.ext
    funext K
    apply Lp.ext
    refine (withDensity_absolutelyContinuous ν _).ae_eq ?_
    have h1 := hG_ae (F u) (negStage' K) K
    have h2 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (hF_ae u K (negStage' K))
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]
    simpa only [comp_apply, inv_inv] using hx2
  have hFG (v : E') : F (Gmap v) = v := by
    apply Subtype.ext
    funext L
    apply Lp.ext
    refine (withDensity_absolutelyContinuous ν _).ae_eq ?_
    have h1 := hF_ae (Gmap v) (negStage L) L
    have h2 := (Measure.measurePreserving_inv ν).quasiMeasurePreserving.ae_eq_comp
      (hG_ae v L (negStage L))
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]
    simpa only [comp_apply, inv_inv] using hx2
  let J : E ≃L[ℂ] E' :=
    { toLinearEquiv := { F.toLinearMap with invFun := Gmap, left_inv := hGF, right_inv := hFG }
      continuous_toFun := F.continuous
      continuous_invFun := Gmap.continuous }
  obtain ⟨M, hM⟩ := exists_hardySobolevMultiplier_closedInterval μ m s hs hm hms I hI hconn hne
    ρ hρ.measurable hρ.abs_le_one
  obtain ⟨M', hM'⟩ := exists_hardySobolevMultiplier_closedInterval μ m s hs hm hms reflected
    hI'_closed hI'_conn hI'_ne ρ hρ.measurable hρ.abs_le_one
  have hνμ : ν ≪ μ := by
    let c0 : ℝ≥0 := Measure.haarScalarFactor μ ν
    have hμν_eq : μ = (c0 : ℝ≥0∞) • ν := Measure.isMulLeftInvariant_eq_smul μ ν
    have hc_pos : 0 < c0 := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
    have hle : ν ≤ ((c0 : ℝ≥0∞))⁻¹ • μ := by
      rw [hμν_eq, smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_pos.ne')
        ENNReal.coe_ne_top, one_smul]
    exact Measure.absolutelyContinuous_of_le_smul hle
  refine ⟨J, M, M', fun u K L ↦ hμν.ae_eq (hF_ae u K L), hM, hM', fun u ↦ ?_⟩
  apply Subtype.ext
  funext L
  apply Lp.ext
  refine (withDensity_absolutelyContinuous ν _).ae_eq (hνμ.ae_eq ?_)
  have h1 := hμν.ae_eq (hF_ae (M u) (negStage L) L)
  have h2 := (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp (hM u (negStage L))
  have h3 := hM' (J u) L
  have h4 := hμν.ae_eq (hF_ae u (negStage L) L)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change ((F (M u)).val L : G → ℂ) x = ((M' (J u)).val L : G → ℂ) x
  rw [hx1, hx3, show ((J u).val L : G → ℂ) x = ((F u).val L : G → ℂ) x from rfl, hx4, hρ.inv_eq x]
  exact hx2

/-- Paper: Theorem 10.3.3.5(1), p. 583. Truncated convolution on the full completion
induces a Hilbert–Schmidt operator on each compact stage. Its kernel relative to the
chosen Haar measure is ρ(x)φ(xy⁻¹)√(w(x)/w(y)). When the convolution Haar measure is c times
canonical Haar, the unitary from the canonical stage to the chosen Haar L² multiplies by
√(w/c). -/
theorem truncatedHardySobolevConvolution_hilbertSchmidt
    (hI : IsClosed I) (hconn : OrdConnected I) (K : SobolevSubinterval I)
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    let hne : I.Nonempty := ⟨K.left, K.subset (left_mem_Icc.mpr K.ordered)⟩
    let V := ModulatedIntervalSobolev m hm K.left K.right s
    let ν := canonicalModulatedHaar m hm
    letI : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
    let c : ℝ := Measure.haarScalarFactor μ ν
    let w := weightDensity K.left K.right s
    let B := (exists_hardySobolevConvolution_closedInterval μ m s hs φ hφ hc hb hm hms I hI hconn hne).choose
    let M := (exists_hardySobolevMultiplier_closedInterval μ m s hs hm hms I hI hconn hne
      ρ hρ.measurable hρ.abs_le_one).choose
    let k : G × G → ℂ := fun p ↦ (Real.sqrt (w p.1 / w p.2) : ℂ) *
      (ρ p.1 : ℂ) * φ (p.1 * p.2⁻¹)
    ∃ T : V →L[ℂ] V, (∀ u : E, T (u.val K) = (M (B u)).val K) ∧
      T ∈ hilbertSchmidtOperators V V ∧ MemLp k 2 (μ.prod μ) ∧
      ∃ U : V ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
        (∀ u, (U u : G → ℂ) =ᵐ[μ] fun x ↦ (Real.sqrt (w x / c) : ℂ) * u x) ∧
        ∀ v : Lp ℂ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y ↦ k (x, y) * v y) μ ∧
          U (T (U.symm v)) x = ∫ y, k (x, y) * v y ∂μ := by
  intro hne V ν c w B M k
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let c0 : ℝ≥0 := Measure.haarScalarFactor μ ν
  have hμν_eq : μ = (c0 : ℝ≥0∞) • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  have hc_nn : 0 < c0 := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hc_pos : 0 < c := NNReal.coe_pos.mpr hc_nn
  have hw_pos (x : G) : 0 < w x := intervalSobolevDensity_pos' K.left K.right s (logMod x)
  have hw_cont : Continuous w :=
    (continuous_intervalSobolevDensity K.left K.right s).comp (continuous_logModule' m)
  let wMeas : Measure G := intervalSobolevMeasure ν logMod K.left K.right s
  have hν_eq : ν = ((c0 : ℝ≥0∞))⁻¹ • μ := by
    rw [hμν_eq, smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_nn.ne')
      ENNReal.coe_ne_top, one_smul]
  have hwMeas_eq : wMeas = μ.withDensity (fun x ↦ ENNReal.ofReal (w x / c)) := by
    change ν.withDensity (fun x ↦ ENNReal.ofReal (w x)) = _
    rw [hν_eq, withDensity_smul_measure]
    ext S hS
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul _ (hw_cont.measurable.ennreal_ofReal)]
    refine setLIntegral_congr_fun hS fun x _ ↦ ?_
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
      ENNReal.ofReal_inv_of_pos hc_pos]
    congr 1
    rw [ENNReal.ofReal_coe_nnreal]
  have hμ_wMeas : μ ≪ wMeas := by
    rw [hwMeas_eq]
    exact withDensity_absolutelyContinuous'
      ((hw_cont.div_const c).measurable.ennreal_ofReal).aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (div_pos (hw_pos x) hc_pos)).ne')
  have hwMeas_μ : wMeas ≪ μ := by
    rw [hwMeas_eq]; exact withDensity_absolutelyContinuous μ _
  let sq (x : G) : ℝ := Real.sqrt (w x / c)
  have hsq_pos (x : G) : 0 < sq x := Real.sqrt_pos.mpr (div_pos (hw_pos x) hc_pos)
  have hsq_cont : Continuous sq := Real.continuous_sqrt.comp (hw_cont.div_const c)
  let dN (x : G) : ℝ≥0 := (w x / c).toNNReal
  have hdN_meas : Measurable dN := (hw_cont.div_const c).measurable.real_toNNReal
  have hwMeas_dN : wMeas = μ.withDensity (fun x ↦ (dN x : ℝ≥0∞)) := hwMeas_eq
  have hU_mem (u : V) : MemLp (fun x ↦ (sq x : ℂ) * u x) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (sq x : ℂ) * u x) μ :=
      (Complex.continuous_ofReal.comp hsq_cont).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).mono_ac hμ_wMeas)
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hu_int : Integrable (fun x ↦ ‖u x‖ ^ 2) wMeas :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    rw [hwMeas_dN, integrable_withDensity_iff_integrable_smul hdN_meas] at hu_int
    refine hu_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_pos (hw_pos x) hc_pos).le, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsq_pos x).le, mul_pow,
      Real.sq_sqrt (div_pos (hw_pos x) hc_pos).le]
  have hU_norm (u : V) : ‖(hU_mem u).toLp (fun x ↦ (sq x : ℂ) * u x)‖ = ‖u‖ := by
    have hsq_eq : ‖(hU_mem u).toLp (fun x ↦ (sq x : ℂ) * u x)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← L2.integral_sq_norm (𝕜 := ℂ), ← L2.integral_sq_norm (𝕜 := ℂ)]
      change (∫ x, ‖((hU_mem u).toLp (fun x ↦ (sq x : ℂ) * u x) : G → ℂ) x‖ ^ 2 ∂μ) =
        ∫ x, ‖(u : G → ℂ) x‖ ^ 2 ∂wMeas
      rw [hwMeas_dN, integral_withDensity_eq_integral_smul hdN_meas]
      refine integral_congr_ae ?_
      filter_upwards [(hU_mem u).coeFn_toLp] with x hx
      rw [hx, NNReal.smul_def, Real.coe_toNNReal _ (div_pos (hw_pos x) hc_pos).le, smul_eq_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsq_pos x).le, mul_pow,
        Real.sq_sqrt (div_pos (hw_pos x) hc_pos).le]
    nlinarith [norm_nonneg ((hU_mem u).toLp (fun x ↦ (sq x : ℂ) * u x)), norm_nonneg u]
  have hUinv_mem (v : Lp ℂ 2 μ) : MemLp (fun x ↦ (sq x : ℂ)⁻¹ * v x) 2 wMeas := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (sq x : ℂ)⁻¹ * v x) wMeas :=
      ((Complex.continuous_ofReal.comp hsq_cont).inv₀ fun x ↦
        Complex.ofReal_ne_zero.mpr (hsq_pos x).ne').aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable v).mono_ac hwMeas_μ)
    rw [memLp_two_iff_integrable_sq_norm hmeas, hwMeas_dN,
      integrable_withDensity_iff_integrable_smul hdN_meas]
    have hv_int : Integrable (fun x ↦ ‖v x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    refine hv_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_pos (hw_pos x) hc_pos).le, smul_eq_mul,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hsq_pos x).le, mul_pow,
      inv_pow, Real.sq_sqrt (div_pos (hw_pos x) hc_pos).le, ← mul_assoc,
      mul_inv_cancel₀ (div_pos (hw_pos x) hc_pos).ne', one_mul]
  let U_lin : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun u ↦ (hU_mem u).toLp (fun x ↦ (sq x : ℂ) * u x)
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [(hU_mem (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((hU_mem u₁).toLp (fun x ↦ (sq x : ℂ) * u₁ x))
            ((hU_mem u₂).toLp (fun x ↦ (sq x : ℂ) * u₂ x)),
          (hU_mem u₁).coeFn_toLp, (hU_mem u₂).coeFn_toLp,
          hμ_wMeas.ae_le (Lp.coeFn_add u₁ u₂)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun z u ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(hU_mem (z • u)).coeFn_toLp,
          Lp.coeFn_smul z ((hU_mem u).toLp (fun x ↦ (sq x : ℂ) * u x)),
          (hU_mem u).coeFn_toLp, hμ_wMeas.ae_le (Lp.coeFn_smul z u)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  let Uinv_fun (v : Lp ℂ 2 μ) : V := (hUinv_mem v).toLp (fun x ↦ (sq x : ℂ)⁻¹ * v x)
  have hU_left (u : V) : Uinv_fun (U_lin u) = u := by
    apply Lp.ext
    filter_upwards [(hUinv_mem (U_lin u)).coeFn_toLp,
      hwMeas_μ.ae_le (hU_mem u).coeFn_toLp] with x h1 h2
    dsimp only [Uinv_fun, U_lin, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hsq_pos x).ne'), one_mul]
  have hU_right (v : Lp ℂ 2 μ) : U_lin (Uinv_fun v) = v := by
    apply Lp.ext
    filter_upwards [(hU_mem (Uinv_fun v)).coeFn_toLp,
      hμ_wMeas.ae_le (hUinv_mem v).coeFn_toLp] with x h1 h2
    dsimp only [U_lin, Uinv_fun, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hsq_pos x).ne'), one_mul]
  let U : V ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearEquiv := { U_lin with invFun := Uinv_fun, left_inv := hU_left, right_inv := hU_right }
      norm_map' := hU_norm }
  have hU_ae (u : V) : (U u : G → ℂ) =ᵐ[μ] fun x ↦ (Real.sqrt (w x / c) : ℂ) * u x :=
    (hU_mem u).coeFn_toLp
  have hρc : IsCompact (tsupport ρ) := IsModulatedCutoff.isCompact_tsupport' m hm hρ
  let K₃ : Set G := (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport φ ×ˢ tsupport ρ)
  have hK₃ : IsCompact K₃ := (hc.prod hρc).image (by fun_prop)
  have hsupp (p : G × G) (hp : k p ≠ 0) : p ∈ tsupport ρ ×ˢ K₃ := by
    have h1 : ρ p.1 ≠ 0 := fun h ↦ hp (by simp [k, h])
    have h2 : φ (p.1 * p.2⁻¹) ≠ 0 := fun h ↦ hp (by simp [k, h])
    refine ⟨subset_tsupport _ h1, ⟨(p.1 * p.2⁻¹, p.1), ⟨subset_tsupport _ h2, subset_tsupport _ h1⟩, ?_⟩⟩
    simp
  have hratio_cont : Continuous (fun p : G × G ↦ Real.sqrt (w p.1 / w p.2)) :=
    Real.continuous_sqrt.comp ((hw_cont.comp continuous_fst).div (hw_cont.comp continuous_snd)
      fun p ↦ (hw_pos p.2).ne')
  obtain ⟨B₀, hB₀⟩ := (hρc.prod hK₃).exists_bound_of_continuousOn hratio_cont.continuousOn
  have ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hbound (p : G × G) : ‖k p‖ ≤ max B₀ 0 * C := by
    by_cases hp : k p = 0
    · rw [hp, norm_zero]; exact mul_nonneg (le_max_right _ _) hC0
    have hmem := hsupp p hp
    have hrat : ‖(Real.sqrt (w p.1 / w p.2) : ℂ)‖ ≤ max B₀ 0 := by
      rw [Complex.norm_real]
      exact (hB₀ p hmem).trans (le_max_left _ _)
    have hρ1 : ‖(ρ p.1 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hρ.abs_le_one _
    change ‖(Real.sqrt (w p.1 / w p.2) : ℂ) * (ρ p.1 : ℂ) * φ (p.1 * p.2⁻¹)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc ‖(Real.sqrt (w p.1 / w p.2) : ℂ)‖ * ‖(ρ p.1 : ℂ)‖ * ‖φ (p.1 * p.2⁻¹)‖
        ≤ max B₀ 0 * 1 * C := by gcongr; exact hC _
      _ = max B₀ 0 * C := by ring
  have hkmeas : AEStronglyMeasurable k (μ.prod μ) := by
    have hdiv : AEMeasurable (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (μ.prod μ) := by
      simp_rw [← div_eq_mul_inv]
      exact hφ.comp_quasiMeasurePreserving (quasiMeasurePreserving_div μ μ)
    exact (((Complex.continuous_ofReal.comp hratio_cont).measurable.aemeasurable.mul
      (Complex.measurable_ofReal.comp (hρ.measurable.comp measurable_fst)).aemeasurable).mul
      hdiv).aestronglyMeasurable
  have hkL2 : MemLp k 2 (μ.prod μ) :=
    (memLp_top_of_bound hkmeas _ (.of_forall hbound)).mono_exponent_of_measure_support_ne_top
      (fun p hp ↦ by_contra fun h ↦ hp (hsupp p h)) ((hρc.prod hK₃).measure_lt_top).ne le_top
  let S := integralKernelOperator μ (hkL2.toLp k)
  let T : V →L[ℂ] V :=
    U.symm.toLinearIsometry.toContinuousLinearMap.comp
      (S.val.comp U.toLinearIsometry.toContinuousLinearMap)
  have hT_HS : T ∈ hilbertSchmidtOperators V V := by
    classical
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ V
    let bU : HilbertBasis ι ℂ (Lp ℂ 2 μ) := HilbertBasis.ofRepr (U.symm.trans b.repr)
    have hbU (i : ι) : bU i = U (b i) := by
      apply bU.repr.injective
      rw [bU.repr_self]
      change lp.single 2 i 1 = b.repr (U.symm (U (b i)))
      rw [U.symm_apply_apply, b.repr_self]
    rw [mem_hilbertSchmidtOperators_iff_summable_basis b]
    have hSsum := (mem_hilbertSchmidtOperators_iff_summable_basis bU S.val).mp S.property
    refine hSsum.congr fun i ↦ ?_
    rw [hbU i]
    change ‖S.val (U (b i))‖ ^ 2 = ‖U.symm (S.val (U (b i)))‖ ^ 2
    rw [U.symm.norm_map]
  have hUTU (v : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, Integrable (fun y ↦ k (x, y) * v y) μ ∧
      U (T (U.symm v)) x = ∫ y, k (x, y) * v y ∂μ := by
    have hUT : U (T (U.symm v)) = S.val v := by
      simp only [T, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
    rw [hUT]
    have hk' := Measure.ae_ae_of_ae_prod hkL2.coeFn_toLp
    filter_upwards [integralKernelOperator_apply μ (hkL2.toLp k) v, hk'] with x ⟨hint, heq⟩ hkx
    have hcongr : (fun y ↦ (hkL2.toLp k : G × G → ℂ) (x, y) * v y) =ᵐ[μ] fun y ↦ k (x, y) * v y :=
      hkx.mono fun y hy ↦ by simp only [hy]
    exact ⟨hint.congr hcongr, heq.trans (integral_congr_ae hcongr)⟩
  have hT_eq (u : E) : T (u.val K) = (M (B u)).val K := by
    apply U.injective
    apply Lp.ext
    have hMB := (exists_hardySobolevMultiplier_closedInterval μ m s hs hm hms I hI hconn hne
      ρ hρ.measurable hρ.abs_le_one).choose_spec (B u) K
    have hB := (exists_hardySobolevConvolution_closedInterval μ m s hs φ hφ hc hb hm hms I hI hconn hne).choose_spec.1 u K
    have hU1 := hUTU (U (u.val K))
    rw [U.symm_apply_apply] at hU1
    filter_upwards [hU1, hU_ae ((M (B u)).val K), hMB, hB] with x ⟨_, hTx⟩ hUx hMBx ⟨_, hBx⟩
    rw [hTx, hUx, hMBx, hBx]
    have hint_eq : (fun y ↦ k (x, y) * U (u.val K) y) =ᵐ[μ]
        fun y ↦ ((Real.sqrt (w x / c) : ℂ) * (ρ x : ℂ)) * (φ (x * y⁻¹) * u.val K y) := by
      filter_upwards [hU_ae (u.val K)] with y hy
      rw [hy]
      dsimp only [k]
      have hsqrt : Real.sqrt (w x / w y) * Real.sqrt (w y / c) = Real.sqrt (w x / c) := by
        rw [← Real.sqrt_mul (div_pos (hw_pos x) (hw_pos y)).le]
        congr 1
        field_simp [(hw_pos y).ne', hc_pos.ne']
      calc (Real.sqrt (w x / w y) : ℂ) * (ρ x : ℂ) * φ (x * y⁻¹) *
            ((Real.sqrt (w y / c) : ℂ) * u.val K y)
          = ((Real.sqrt (w x / w y) * Real.sqrt (w y / c) : ℝ) : ℂ) * (ρ x : ℂ) *
            (φ (x * y⁻¹) * u.val K y) := by push_cast; ring
        _ = ((Real.sqrt (w x / c) : ℂ) * (ρ x : ℂ)) * (φ (x * y⁻¹) * u.val K y) := by
            rw [hsqrt]
    rw [integral_congr_ae hint_eq, integral_const_mul, mul_assoc]
    congr 2
    let F : G → ℂ := fun g ↦ φ g * u.val K (g⁻¹ * x)
    have hFx (y : G) : F (x / y) = φ (x * y⁻¹) * u.val K y := by
      simp [F, div_eq_mul_inv]
    rw [lcaConvolution, ← integral_div_left_eq_self F μ x]
    simp_rw [hFx]
  exact ⟨T, hT_eq, hT_HS, hkL2, U, hU_ae, hUTU⟩

open scoped Pointwise in
include hm hms hφ hc hb hab hs in
/-- Paper: Theorem 10.3.3.5(1), p. 583. If the symbol is continuous at one, the
transported kernel is continuous at almost every diagonal point. Its square averages
there converge to the integrable function ρ(x)φ(1).
Deviation: Stated for every sequence of sets, measurable up to null sets and of positive
finite mass, that shrinks to the identity. This covers the cells of §C.3.7 around the point,
translated to the identity, and the D′-sequences that the theorem names. -/
theorem truncatedHardySobolevConvolution_diagonal (hcont : ContinuousAt φ 1)
    (hρ : IsModulatedCutoff m Λ ε ρ) :
    let w := weightDensity a b s
    let k : G × G → ℂ := fun p ↦ (Real.sqrt (w p.1 / w p.2) : ℂ) *
      (ρ p.1 : ℂ) * φ (p.1 * p.2⁻¹)
    Integrable (fun x ↦ (ρ x : ℂ) * φ 1) μ ∧
      ∀ᵐ x ∂μ, ContinuousAt k (x, x) ∧ ∀ U : ℕ → Set G,
        (∀ n, NullMeasurableSet (U n) μ ∧ 0 < μ (U n) ∧ μ (U n) < ⊤) →
        (∀ O ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, U n ⊆ O) →
        Tendsto (fun n ↦ dSequenceAverage (μ.prod μ) (U n ×ˢ U n) k (x, x))
          atTop (𝓝 ((ρ x : ℂ) * φ 1)) := by
  intro w k
  have hρc : IsCompact (tsupport ρ) := IsModulatedCutoff.isCompact_tsupport' m hm hρ
  have hw_pos (x : G) : 0 < w x := intervalSobolevDensity_pos' a b s (logMod x)
  have hw_cont : Continuous w :=
    (continuous_intervalSobolevDensity a b s).comp (continuous_logModule' m)
  have hdiag_int : Integrable (fun x ↦ (ρ x : ℂ) * φ 1) μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (ρ x : ℂ) * φ 1) μ :=
      ((Complex.measurable_ofReal.comp hρ.measurable).mul_const (φ 1)).aestronglyMeasurable
    have hbd (x : G) : ‖(ρ x : ℂ) * φ 1‖ ≤ ‖φ 1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hρ.abs_le_one x)
    have hsupp : Function.support (fun x ↦ (ρ x : ℂ) * φ 1) ⊆ tsupport ρ := by
      intro x hx
      refine subset_tsupport ρ fun h0 ↦ hx ?_
      simp [h0]
    exact memLp_one_iff_integrable.mp
      ((memLp_top_of_bound hmeas _ (.of_forall hbd)).mono_exponent_of_measure_support_ne_top
        (fun x hx ↦ by_contra fun h ↦ hx (hsupp h)) hρc.measure_lt_top.ne le_top)
  have hk_meas : AEStronglyMeasurable k (μ.prod μ) := by
    have hratio_cont : Continuous (fun p : G × G ↦ Real.sqrt (w p.1 / w p.2)) :=
      Real.continuous_sqrt.comp ((hw_cont.comp continuous_fst).div (hw_cont.comp continuous_snd)
        fun p ↦ (hw_pos p.2).ne')
    have hdiv : AEMeasurable (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (μ.prod μ) := by
      simp_rw [← div_eq_mul_inv]
      exact hφ.comp_quasiMeasurePreserving (quasiMeasurePreserving_div μ μ)
    exact (((Complex.continuous_ofReal.comp hratio_cont).measurable.aemeasurable.mul
      (Complex.measurable_ofReal.comp (hρ.measurable.comp measurable_fst)).aemeasurable).mul
      hdiv).aestronglyMeasurable
  obtain ⟨q, jumps, hρq, _, hq_smooth, _⟩ := hρ.profile
  have hnull : μ (moduleValue ⁻¹' (jumps : Set ℝ)) = 0 := by
    have hunion : moduleValue ⁻¹' (jumps : Set ℝ) = ⋃ c ∈ jumps, moduleValue ⁻¹' {c} := by
      ext x; simp
    rw [hunion]
    exact measure_biUnion_null_iff jumps.countable_toSet |>.mpr fun c _ ↦
      measure_moduleValue_singleton_eq_zero μ m hm hms c
  have hae_off : ∀ᵐ x ∂μ, moduleValue x ∉ (jumps : Set ℝ) := by
    rw [ae_iff]
    convert hnull using 2
    ext x
    simp
  refine ⟨hdiag_int, ?_⟩
  filter_upwards [hae_off] with x hx
  have hρ_cont : ContinuousAt ρ x := by
    have hmem : moduleValue x ∈ Ioi (0 : ℝ) \ (jumps : Set ℝ) :=
      ⟨NNReal.coe_pos.mpr (Units.zero_lt (m x)), hx⟩
    have hopen : IsOpen (Ioi (0 : ℝ) \ (jumps : Set ℝ)) :=
      isOpen_Ioi.sdiff jumps.finite_toSet.isClosed
    have hq_cont : ContinuousAt q (moduleValue x) :=
      hq_smooth.continuousOn.continuousAt (hopen.mem_nhds hmem)
    have hmv : Continuous moduleValue :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous)
    have hcomp : ContinuousAt (q ∘ moduleValue) x := hq_cont.comp (f := moduleValue) hmv.continuousAt
    exact hcomp.congr (.of_forall fun y ↦ (hρq y).symm)
  have hk_cont : ContinuousAt k (x, x) := by
    have h1 : ContinuousAt (fun p : G × G ↦ (Real.sqrt (w p.1 / w p.2) : ℂ)) (x, x) :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((hw_cont.comp continuous_fst).div (hw_cont.comp continuous_snd)
          fun p ↦ (hw_pos p.2).ne'))).continuousAt
    have h2 : ContinuousAt (fun p : G × G ↦ (ρ p.1 : ℂ)) (x, x) :=
      ((Complex.continuous_ofReal.continuousAt (x := ρ x)).comp (f := ρ) hρ_cont).comp
        (f := Prod.fst) (continuous_fst.continuousAt (x := (x, x)))
    have h3 : ContinuousAt (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) (x, x) := by
      have hmul : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) := continuous_fst.mul continuous_snd.inv
      have hca : ContinuousAt φ (x * x⁻¹) := by simpa only [mul_inv_cancel] using hcont
      exact hca.comp (f := fun p : G × G ↦ p.1 * p.2⁻¹) (hmul.continuousAt (x := (x, x)))
    exact (h1.mul h2).mul h3
  have hk_diag : k (x, x) = (ρ x : ℂ) * φ 1 := by
    dsimp only [k]
    rw [div_self (hw_pos x).ne', Real.sqrt_one, Complex.ofReal_one, one_mul, mul_inv_cancel]
  refine ⟨hk_cont, fun U hU hU_shrink ↦ ?_⟩
  rw [← hk_diag, Metric.tendsto_atTop]
  intro δ hδ
  have hshift_cont : ContinuousAt (k ∘ fun p : G × G ↦ (x * p.1, x * p.2)) (1, 1) := by
    let pair : G × G → G × G := fun p ↦ (x * p.1, x * p.2)
    have hpair : Continuous pair :=
      (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
    have hk11 : ContinuousAt k (pair (1, 1)) := by
      change ContinuousAt k (x * 1, x * 1)
      simpa only [mul_one] using hk_cont
    exact hk11.comp (g := k) (f := pair) (hpair.continuousAt (x := (1, 1)))
  have hnhds : {p : G × G | ‖k (x * p.1, x * p.2) - k (x, x)‖ < δ / 2} ∈ 𝓝 ((1 : G), (1 : G)) := by
    have hball' : Metric.ball (k (x * 1, x * 1)) (δ / 2) ∈ 𝓝 (k (x * 1, x * 1)) :=
      Metric.ball_mem_nhds _ (half_pos hδ)
    have hpre := hshift_cont.preimage_mem_nhds hball'
    refine Filter.mem_of_superset hpre fun p hp ↦ ?_
    rw [mem_preimage, comp_apply, Metric.mem_ball, dist_eq_norm, mul_one] at hp
    exact hp
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨O₁, hO₁, O₂, hO₂, hO_sub⟩ := hnhds
  let O := O₁ ∩ O₂
  have hO : O ∈ 𝓝 (1 : G) := Filter.inter_mem hO₁ hO₂
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hU_shrink O hO)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hUn : U n ⊆ O := hN n hn
  let S : Set (G × G) := (x, x) • (U n ×ˢ U n)
  have hS_eq : S = (x • U n) ×ˢ (x • U n) := by
    ext ⟨p1, p2⟩
    simp only [S, Set.mem_smul_set, Set.mem_prod, smul_eq_mul, Prod.exists, Prod.mk_mul_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      exact ⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩
  have hS_meas : (μ.prod μ) S = μ (U n) * μ (U n) := by
    rw [hS_eq, Measure.prod_prod, measure_smul]
  have hS_pos : 0 < (μ.prod μ) S := by
    rw [hS_meas]; exact ENNReal.mul_pos (hU n).2.1.ne' (hU n).2.1.ne'
  have hS_lt_top : (μ.prod μ) S < ⊤ := by
    rw [hS_meas]; exact ENNReal.mul_lt_top (hU n).2.2 (hU n).2.2
  have hS_nm : NullMeasurableSet S (μ.prod μ) := by
    have hsmul_nm : NullMeasurableSet (x • U n) μ := by
      have hpre : x • U n = (fun y ↦ x⁻¹ * y) ⁻¹' U n := by
        ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]
      rw [hpre]
      exact (hU n).1.preimage (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving
    rw [hS_eq]
    exact hsmul_nm.prod hsmul_nm
  have hS_bound : ∀ p ∈ S, ‖k p - k (x, x)‖ < δ / 2 := by
    rintro p ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hO_sub ⟨(hUn hu).1, (hUn hv).2⟩
  have hk_int : IntegrableOn k S (μ.prod μ) := by
    have : IsFiniteMeasure ((μ.prod μ).restrict S) := ⟨by simpa using hS_lt_top⟩
    have hbd : ∀ᵐ p ∂((μ.prod μ).restrict S), ‖k p‖ ≤ ‖k (x, x)‖ + δ / 2 := by
      refine (ae_restrict_of_ae_restrict_of_subset Subset.rfl ?_)
      filter_upwards [ae_restrict_mem₀ hS_nm] with p hp
      have h1 := hS_bound p hp
      have h2 := norm_sub_norm_le (k p) (k (x, x))
      linarith
    exact Integrable.of_bound hk_meas.restrict (‖k (x, x)‖ + δ / 2) hbd
  have hconst_int : IntegrableOn (fun _ : G × G ↦ k (x, x)) S (μ.prod μ) :=
    integrableOn_const hS_lt_top.ne
  rw [dist_eq_norm]
  change ‖(⨍ p in S, k p ∂(μ.prod μ)) - k (x, x)‖ < δ
  have hsub : (⨍ p in S, k p ∂(μ.prod μ)) - k (x, x) =
      ⨍ p in S, (k p - k (x, x)) ∂(μ.prod μ) := by
    conv_lhs => rw [← setAverage_const (μ := μ.prod μ) (s := S) hS_pos.ne' hS_lt_top.ne (k (x, x))]
    rw [setAverage_eq, setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub hk_int hconst_int]
  rw [hsub, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  have hreal_pos : 0 < (μ.prod μ).real S := ENNReal.toReal_pos hS_pos.ne' hS_lt_top.ne
  have hint_le : ‖∫ p in S, (k p - k (x, x)) ∂(μ.prod μ)‖ ≤ (δ / 2) * (μ.prod μ).real S := by
    calc ‖∫ p in S, (k p - k (x, x)) ∂(μ.prod μ)‖
        ≤ ∫ p in S, ‖k p - k (x, x)‖ ∂(μ.prod μ) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S, (δ / 2) ∂(μ.prod μ) := by
          refine integral_mono_ae (hk_int.sub hconst_int).norm (integrableOn_const hS_lt_top.ne) ?_
          filter_upwards [ae_restrict_mem₀ hS_nm] with p hp
          exact (hS_bound p hp).le
      _ = (δ / 2) * (μ.prod μ).real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc ((μ.prod μ).real S)⁻¹ * ‖∫ p in S, (k p - k (x, x)) ∂(μ.prod μ)‖
      ≤ ((μ.prod μ).real S)⁻¹ * ((δ / 2) * (μ.prod μ).real S) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hreal_pos.le)
    _ = δ / 2 := by field_simp [hreal_pos.ne']
    _ < δ := half_lt_self hδ

include hm hms hφ hc hb hab hs in
/-- Paper: Theorem 10.3.3.5(1), p. 583. For a given D′-sequence the square averages
have a regular point almost everywhere along the diagonal. Their smoothening in
Terminology A.5.4.1 equals the stated diagonal value. -/
theorem truncatedHardySobolevConvolution_diagonal_smoothening (hcont : ContinuousAt φ 1)
    (hρ : IsModulatedCutoff m Λ ε ρ) (U : ℕ → Set G)
    (hU : IsDPrimeSequence μ U) :
    let w := weightDensity a b s
    let k : G × G → ℂ := fun p ↦ (Real.sqrt (w p.1 / w p.2) : ℂ) *
      (ρ p.1 : ℂ) * φ (p.1 * p.2⁻¹)
    let V := fun n ↦ U n ×ˢ U n
    ∀ᵐ x ∂μ, ∃ hx : (x, x) ∈ dSequenceRegularSet (μ.prod μ) V k,
      dSequenceSmoothening (μ.prod μ) V k ⟨(x, x), hx⟩ = (ρ x : ℂ) * φ 1 := by
  intro w k V
  have h := truncatedHardySobolevConvolution_diagonal (m := m) (μ := μ) (a := a) (b := b)
    (s := s) (hab := hab) (hs := hs) (hm := hm) (hms := hms) (hφ := hφ) (hc := hc)
    (φ := φ) (hb := hb) hcont hρ
  filter_upwards [h.2] with x hx
  have hlim := hx.2 U (fun n ↦ (hU.1.1 n).2) (by
    intro O hO
    obtain ⟨n, hn⟩ := hU.2 O hO
    exact (eventually_ge_atTop n).mono fun j hj ↦ (hU.1.2.1 hj).trans hn)
  exact ⟨⟨_, hlim⟩, hlim.limUnder_eq⟩

open scoped TensorProduct in
/-- A Hausdorff locally convex uniform space whose zero neighborhoods are controlled by
continuous linear maps into Hilbert spaces has the approximation property. -/
private theorem hasApproximationProperty_of_hilbert_domination {F : Type*}
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [PolynormableSpace ℂ F] [T2Space F]
    (hdom : ∀ V ∈ 𝓝 (0 : F),
      ∃ (H : Type _) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (a : F →L[ℂ] H) (δ : ℝ), 0 < δ ∧ ∀ x : F, ‖a x‖ < δ → x ∈ V) :
    HasApproximationProperty F := by
  classical
  apply (id_mem_closure_finiteRank_iff_dense F).mp
  let S := {s : Set F | IsPrecompactInCompletion s}
  have hpre (s : Set F) : s ∈ S ↔ TotallyBounded s := isPrecompactInCompletion_iff_totallyBounded s
  have hS : S.Nonempty := ⟨∅, (hpre ∅).mpr totallyBounded_empty⟩
  have hdir : DirectedOn (· ⊆ ·) S := directedOn_of_sup_mem fun s t hs ht ↦
    (hpre _).mpr (((hpre s).mp hs).union ((hpre t).mp ht))
  have hb' := UniformConvergenceCLM.hasBasis_nhds_zero (RingHom.id ℂ) F S hS hdir
  apply (mem_closure_iff_nhds_basis (hb'.nhds_of_zero (ContinuousLinearMap.id ℂ F))).mpr
  rintro ⟨B, V⟩ ⟨hB, hV⟩
  have hB_tb : TotallyBounded B := (hpre B).mp hB
  obtain ⟨H, _, _, _, a, δ, hδ_pos, ha_dom⟩ := hdom V hV
  obtain ⟨s₀, hs₀, hs₀f, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded (hB_tb.image a.uniformContinuous) δ hδ_pos
  let W₀ := Submodule.span ℂ s₀
  have : FiniteDimensional ℂ W₀ := FiniteDimensional.span_of_finite ℂ hs₀f
  let b₀ := stdOrthonormalBasis ℂ W₀
  have hW₀ : W₀ ≤ a.toLinearMap.range := Submodule.span_le.mpr fun y hy ↦ by
    obtain ⟨x, _, rfl⟩ := hs₀ hy
    exact ⟨x, rfl⟩
  choose lift hlift using fun i ↦ (show ∃ x, a x = (b₀ i : H) from hW₀ (b₀ i).property)
  let φ' i : StrongDual ℂ F := (innerSL ℂ (b₀ i : H)).comp a
  let z : StrongDual ℂ F ⊗[ℂ] F := ∑ i, φ' i ⊗ₜ[ℂ] lift i
  have hproj (x : F) : a (tensorToFiniteRank z x) = W₀.starProjection (a x) := by
    rw [b₀.starProjection_eq_sum_rankOne]
    simp only [z, map_sum, FunLike.coe_sum, Finset.sum_apply, tensorToFiniteRank_tmul,
      map_smul, hlift, φ', ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.rankOne_apply]
  refine ⟨tensorToFiniteRank z, ⟨z, rfl⟩, fun x hx ↦ ha_dom _ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem a hx))
  have hdist : dist (a x) (W₀.starProjection (a x)) < δ := by
    rw [W₀.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hy : y ∈ W₀)).trans_lt hxy
  change ‖a (tensorToFiniteRank z x - x)‖ < δ
  rw [map_sub, hproj, ← dist_eq_norm, dist_comm]
  exact hdist

include hs hms hI hconn hne in
/-- Paper: Theorem 10.3.3.5(2), p. 583. The closed-interval completion has the
approximation property used to define its nuclear trace. -/
theorem hardySobolevDiagonalClosure_approximationProperty : HasApproximationProperty E := by
  classical
  refine hasApproximationProperty_of_hilbert_domination (F := E) fun V hV ↦ ?_
  rw [nhds_induced, Filter.mem_comap] at hV
  obtain ⟨U, hU, hUV⟩ := hV
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨F, t, ht, htU⟩ := hU
  choose r hr_pos hr_sub using fun K : Stages ↦ Metric.mem_nhds_iff.mp (ht K)
  let δ : ℝ := if hF : F.Nonempty then F.inf' hF r else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hF
    · obtain ⟨K, _, hK⟩ := Finset.exists_mem_eq_inf' hF r
      rw [hK]; exact hr_pos K
    · exact zero_lt_one
  have hδ_le (K : Stages) (hK : K ∈ F) : δ ≤ r K := by
    dsimp only [δ]
    split_ifs with hF
    · exact Finset.inf'_le r hK
    · exact absurd ⟨K, hK⟩ hF
  obtain ⟨K₀, hK₀⟩ := closedInterval_dominant_stage I hconn hne F
  let H := ModulatedIntervalSobolev m hm K₀.left K₀.right s
  let a₀ : E →L[ℂ] H := (ContinuousLinearMap.proj K₀).comp
    (modulatedIntervalSobolevFamily m hm I s).subtypeL
  refine ⟨H, inferInstance, inferInstance, inferInstance, a₀, δ, hδ_pos, fun x hx ↦ ?_⟩
  apply hUV
  apply htU
  intro K hK
  apply hr_sub K
  rw [Metric.mem_ball]
  change dist (x.val K) 0 < r K
  rw [dist_zero_right]
  have hle := stage_norm_le_of_ae_eq m s hm (hK₀ K hK).1 (hK₀ K hK).2 K.ordered
    (closedInterval_ae_eq m s hm I x K K₀)
  exact hle.trans_lt (hx.trans_le (hδ_le K hK))

include hs hconn hne in
/-- Restriction to a compact subset `D` and extension by zero outside `D` form a continuous
retraction pair between the closed-interval completion and `L²(μ|_D)`. -/
private theorem exists_closedInterval_compact_retract (D : Set G) (hD_comp : IsCompact D) :
    let μD := μ.restrict D
    ∃ (R : E →L[ℂ] Lp ℂ 2 μD) (J : Lp ℂ 2 μD →L[ℂ] E),
      (∀ u (K : Stages), (R u : G → ℂ) =ᵐ[μD] u.val K) ∧
      (∀ v (K : Stages), ((J v).val K : G → ℂ) =ᵐ[canonicalModulatedHaar m hm] D.indicator v) ∧
      R.comp J = ContinuousLinearMap.id ℂ (Lp ℂ 2 μD) := by
  intro μD
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let c0 : ℝ≥0 := Measure.haarScalarFactor μ ν
  have hμν_eq : μ = (c0 : ℝ≥0∞) • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  have hc_nn : 0 < c0 := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hμν_eq.le
  have hD_meas : MeasurableSet D := hD_comp.measurableSet
  have ⟨b₀, hb₀⟩ := hne
  let K₀ : Stages := ⟨b₀, b₀, le_rfl, fun x hx ↦ (le_antisymm hx.2 hx.1 : x = b₀).symm ▸ hb₀⟩
  let V (K : Stages) := ModulatedIntervalSobolev m hm K.left K.right s
  have hw₀_cont : Continuous (fun x ↦ intervalSobolevDensity K₀.left K₀.right s (logMod x)) :=
    (continuous_intervalSobolevDensity K₀.left K₀.right s).comp (continuous_logModule' m)
  have hw₀_pos (x : G) : 0 < intervalSobolevDensity K₀.left K₀.right s (logMod x) :=
    intervalSobolevDensity_pos' _ _ _ _
  obtain ⟨C₁, hC₁⟩ := hD_comp.exists_bound_of_continuousOn
    ((hw₀_cont.inv₀ fun x ↦ (hw₀_pos x).ne').continuousOn)
  have hC₁_pos : 0 ≤ max C₁ 0 := le_max_right _ _
  have hμD_le : μD ≤ ((c0 : ℝ≥0∞) * ENNReal.ofReal (max C₁ 0)) •
      intervalSobolevMeasure ν logMod K₀.left K₀.right s := by
    rw [Measure.le_iff]
    intro S hS
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hS, hμν_eq,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change (c0 : ℝ≥0∞) * ν (S ∩ D) ≤
      (c0 : ℝ≥0∞) * ENNReal.ofReal (max C₁ 0) *
        (ν.withDensity (fun x ↦ ENNReal.ofReal (intervalSobolevDensity K₀.left K₀.right s (logMod x)))) S
    rw [mul_assoc, withDensity_apply _ hS]
    gcongr
    rw [← lintegral_const_mul _ hw₀_cont.measurable.ennreal_ofReal, ← setLIntegral_one]
    calc ∫⁻ _ in S ∩ D, 1 ∂ν
        ≤ ∫⁻ x in S ∩ D, ENNReal.ofReal (max C₁ 0) *
            ENNReal.ofReal (intervalSobolevDensity K₀.left K₀.right s (logMod x)) ∂ν := by
          refine setLIntegral_mono_ae
            (measurable_const.mul hw₀_cont.measurable.ennreal_ofReal).aemeasurable
            (ae_of_all _ fun x hx ↦ ?_)
          rw [← ENNReal.ofReal_mul hC₁_pos, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hinv : (intervalSobolevDensity K₀.left K₀.right s (logMod x))⁻¹ ≤ max C₁ 0 := by
            have h := hC₁ x hx.2
            change ‖(intervalSobolevDensity K₀.left K₀.right s (logMod x))⁻¹‖ ≤ C₁ at h
            rw [Real.norm_of_nonneg (inv_nonneg.mpr (hw₀_pos x).le)] at h
            exact h.trans (le_max_left _ _)
          exact (inv_le_iff_one_le_mul₀ (hw₀_pos x)).mp hinv
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (max C₁ 0) *
            ENNReal.ofReal (intervalSobolevDensity K₀.left K₀.right s (logMod x)) ∂ν :=
          lintegral_mono_set inter_subset_left
  obtain ⟨R₀, hR₀⟩ := exists_complexLpRestriction
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hμD_le
  let R : E →L[ℂ] Lp ℂ 2 μD := R₀.comp ((ContinuousLinearMap.proj K₀).comp
    (modulatedIntervalSobolevFamily m hm I s).subtypeL)
  have hR_ae (u : E) (K : Stages) : (R u : G → ℂ) =ᵐ[μD] u.val K :=
    (hR₀ (u.val K₀)).trans ((Measure.restrict_le_self.absolutelyContinuous.trans hμν).ae_eq
      (closedInterval_ae_eq m s hm I u K₀ K))
  have hJK (K : Stages) : ∃ JK : Lp ℂ 2 μD →L[ℂ] V K, ∀ v, (JK v : G → ℂ) =ᵐ[ν] D.indicator v := by
    let wK (x : G) := intervalSobolevDensity K.left K.right s (logMod x)
    have hwK_cont : Continuous wK :=
      (continuous_intervalSobolevDensity K.left K.right s).comp (continuous_logModule' m)
    have hwK_pos (x : G) : 0 < wK x := intervalSobolevDensity_pos' _ _ _ _
    obtain ⟨MK, hMK⟩ := hD_comp.exists_bound_of_continuousOn hwK_cont.continuousOn
    let M₀ : ℝ := max MK 0
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
    let cR : ℝ := c0
    have hcR_pos : 0 < cR := NNReal.coe_pos.mpr hc_nn
    let wMeasK := intervalSobolevMeasure ν logMod K.left K.right s
    have hle_D : wMeasK.restrict D ≤ ENNReal.ofReal (M₀ / cR) • μD := by
      rw [Measure.le_iff]
      intro S hS
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hS,
        Measure.restrict_apply hS]
      change (ν.withDensity (fun x ↦ ENNReal.ofReal (wK x))) (S ∩ D) ≤
        ENNReal.ofReal (M₀ / cR) * μ (S ∩ D)
      rw [withDensity_apply _ (hS.inter hD_meas), hμν_eq, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ← setLIntegral_one (μ := ν), ← mul_assoc,
        ← lintegral_const_mul _ measurable_const]
      refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun x hx ↦ ?_)
      rw [mul_one, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (div_nonneg hM₀_nn hcR_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_cancel₀ _ hcR_pos.ne']
      have h := hMK x hx.2
      rw [Real.norm_of_nonneg (hwK_pos x).le] at h
      exact h.trans (le_max_left _ _)
    have hmem (v : Lp ℂ 2 μD) : MemLp (D.indicator v) 2 wMeasK := by
      rw [memLp_indicator_iff_restrict hD_meas.nullMeasurableSet, memLp_iff]
      calc eLpNorm v 2 (wMeasK.restrict D)
          ≤ eLpNorm v 2 (ENNReal.ofReal (M₀ / cR) • μD) := eLpNorm_mono_measure _ hle_D
        _ < ⊤ := by
            by_cases h0 : ENNReal.ofReal (M₀ / cR) = 0
            · rw [h0, zero_smul, eLpNorm_measure_zero]; exact ENNReal.zero_lt_top
            · rw [eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul]
              exact ENNReal.mul_lt_top
                (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
                (Lp.eLpNorm_lt_top v)
    have hnorm (v : Lp ℂ 2 μD) : ‖(hmem v).toLp (D.indicator v)‖ ≤ Real.sqrt (M₀ / cR) * ‖v‖ := by
      rw [Lp.norm_toLp, Lp.norm_def,
        eLpNorm_indicator_eq_eLpNorm_restrict hD_meas.nullMeasurableSet]
      have h1 : eLpNorm v 2 (wMeasK.restrict D) ≤
          (ENNReal.ofReal (M₀ / cR)) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm v 2 μD := by
        calc eLpNorm v 2 (wMeasK.restrict D)
            ≤ eLpNorm v 2 (ENNReal.ofReal (M₀ / cR) • μD) := eLpNorm_mono_measure _ hle_D
          _ ≤ (ENNReal.ofReal (M₀ / cR)) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm v 2 μD := by
              by_cases h0 : ENNReal.ofReal (M₀ / cR) = 0
              · rw [h0, zero_smul, eLpNorm_measure_zero]; exact zero_le
              · rw [eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul]
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        (Lp.eLpNorm_ne_top v)) h1
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (div_nonneg hM₀_nn hcR_pos.le)] at h2
      rwa [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at h2
    let JK_lin : Lp ℂ 2 μD →ₗ[ℂ] V K :=
      { toFun := fun v ↦ (hmem v).toLp (D.indicator v)
        map_add' := fun v₁ v₂ ↦ by
          apply Lp.ext
          have h12 : ∀ᵐ x ∂wMeasK, x ∈ D → (v₁ + v₂ : Lp ℂ 2 μD) x = v₁ x + v₂ x :=
            (ae_restrict_iff' hD_meas).mp (Measure.absolutelyContinuous_of_le_smul hle_D
              |>.ae_eq (Lp.coeFn_add v₁ v₂))
          filter_upwards [(hmem (v₁ + v₂)).coeFn_toLp,
            Lp.coeFn_add ((hmem v₁).toLp (D.indicator v₁)) ((hmem v₂).toLp (D.indicator v₂)),
            (hmem v₁).coeFn_toLp, (hmem v₂).coeFn_toLp, h12] with x h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          by_cases hx : x ∈ D
          · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
            exact h5 hx
          · simp [indicator_of_notMem hx]
        map_smul' := fun z v ↦ by
          apply Lp.ext
          simp only [RingHom.id_apply]
          have hz : ∀ᵐ x ∂wMeasK, x ∈ D → (z • v : Lp ℂ 2 μD) x = z * v x :=
            (ae_restrict_iff' hD_meas).mp (Measure.absolutelyContinuous_of_le_smul hle_D
              |>.ae_eq (Lp.coeFn_smul z v))
          filter_upwards [(hmem (z • v)).coeFn_toLp,
            Lp.coeFn_smul z ((hmem v).toLp (D.indicator v)),
            (hmem v).coeFn_toLp, hz] with x h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
          by_cases hx : x ∈ D
          · rw [indicator_of_mem hx, indicator_of_mem hx]
            exact h4 hx
          · simp [indicator_of_notMem hx] }
    let JK : Lp ℂ 2 μD →L[ℂ] V K := JK_lin.mkContinuous (Real.sqrt (M₀ / cR)) hnorm
    exact ⟨JK, fun v ↦ (intervalSobolev_base_ac ν m K.left K.right s).ae_eq (hmem v).coeFn_toLp⟩
  choose JK hJK using hJK
  let Jpi : Lp ℂ 2 μD →L[ℂ] (∀ K, V K) := ContinuousLinearMap.pi JK
  have hJpi_mem (v : Lp ℂ 2 μD) : Jpi v ∈ modulatedIntervalSobolevFamily m hm I s := by
    apply closedInterval_mem_of_compatible m s hs hm I hconn hne
    intro D₁ D₂
    exact (hJK D₁ v).trans (hJK D₂ v).symm
  let J : Lp ℂ 2 μD →L[ℂ] E := Jpi.codRestrict _ hJpi_mem
  have hRJ : R.comp J = ContinuousLinearMap.id ℂ (Lp ℂ 2 μD) := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hR_ae (J v) K₀,
      (Measure.restrict_le_self.absolutelyContinuous.trans hμν).ae_eq (hJK K₀ v),
      ae_restrict_mem hD_meas] with x hx1 hx2 hxD
    change (R (J v) : G → ℂ) x = v x
    rw [hx1]
    change ((JK K₀ v : V K₀) : G → ℂ) x = v x
    rw [hx2, indicator_of_mem hxD]
  exact ⟨R, J, hR_ae, fun v K ↦ hJK K v, hRJ⟩

/-- If `T = J ∘ S ∘ R` where `S` is nuclear on a Hilbert space `H` and `R ∘ J = id_H`,
then `T` is nuclear and its nuclear trace equals the Hilbert trace of `S`. -/
private theorem nuclearTrace_of_retract {F H : Type*}
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [PolynormableSpace ℂ F] [T2Space F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hF : HasApproximationProperty F)
    (T : F →L[ℂ] F) (R : F →L[ℂ] H) (J : H →L[ℂ] F) (S : H →L[ℂ] H)
    (hS : IsNuclearOperator S)
    (hRJ : R.comp J = ContinuousLinearMap.id ℂ H)
    (hJT : J.comp (S.comp R) = T) :
    ∃ hn : IsNuclearOperator T, nuclearTrace hF T hn = hilbertTrace ⟨S, hS⟩ := by
  have hJ_inj : Injective J :=
    Function.LeftInverse.injective (g := R) fun v ↦ congrArg (fun L : H →L[ℂ] H ↦ L v) hRJ
  let A₀ : F →L[ℂ] H := S.comp R
  have hA₀ : IsNuclearOperator A₀ := by
    obtain ⟨r⟩ := (isNuclearOperator_iff_nonempty_presentation S).mp hS
    refine (isNuclearOperator_iff_nonempty_presentation A₀).mpr ⟨{
      coeff := r.coeff
      functional := fun n ↦ (r.functional n).comp R
      disc := r.disc
      isBanachDisc := r.isBanachDisc
      vector := r.vector
      vector_mem := r.vector_mem
      summable_coeff := r.summable_coeff
      equicontinuous := fun U hU ↦ by
        have h := (R.continuous.tendsto' 0 0 (map_zero R)).eventually (r.equicontinuous U hU)
        simpa only [ContinuousLinearMap.comp_apply, map_zero] using h
      hasSum := fun x ↦ r.hasSum (R x) }⟩
  have hA₀J : A₀.comp J = S := by
    rw [ContinuousLinearMap.comp_assoc, hRJ, ContinuousLinearMap.comp_id]
  have htr_F : ∀ {P₁ P₂ : F →L[ℂ] F} (_ : P₁ = P₂) (h₁ : IsNuclearOperator P₁)
      (h₂ : IsNuclearOperator P₂), nuclearTrace hF P₁ h₁ = nuclearTrace hF P₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  have htr_H : ∀ {P₁ P₂ : H →L[ℂ] H} (_ : P₁ = P₂) (h₁ : IsNuclearOperator P₁)
      (h₂ : IsNuclearOperator P₂), nuclearTrace hilbert_approximationProperty P₁ h₁ =
        nuclearTrace hilbert_approximationProperty P₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  have hfact := isNuclearOperator_factor_comps J hJ_inj A₀ hA₀
  have htr_fact := nuclearTrace_factor_comps hilbert_approximationProperty hF J hJ_inj A₀ hA₀
  have hnT : IsNuclearOperator T := hJT ▸ hfact.2
  refine ⟨hnT, ?_⟩
  have htr1 : nuclearTrace hF T hnT = nuclearTrace hF (J.comp A₀) hfact.2 :=
    htr_F hJT.symm hnT hfact.2
  have htr2 : nuclearTrace hilbert_approximationProperty (A₀.comp J) hfact.1 =
      nuclearTrace hilbert_approximationProperty S hS :=
    htr_H hA₀J hfact.1 hS
  rw [htr1, ← htr_fact, htr2, ← hilbertTrace_eq_nuclearTrace ⟨S, hS⟩]

/-- Paper: Theorem 10.3.3.5(2), p. 583. For a smooth test and smooth cutoff the truncated
operator is nuclear on the closed-interval completion. Its nuclear trace is the test value
at one times the Haar integral of the cutoff. -/
theorem truncatedHardySobolevConvolution_trace (ψ : BruhatCompactSupport G)
    (hρ : IsSmoothModulatedCutoff m Λ ε ρ) :
    let hAP := hardySobolevDiagonalClosure_approximationProperty m s hs hm hms I hI hconn hne
    let B := (exists_hardySobolevTestAction_closedInterval μ m hm I s hs hms hI hconn hne).choose ψ
    let M := (exists_hardySobolevMultiplier_closedInterval μ m s hs hm hms I hI hconn hne
      ρ hρ.1.measurable hρ.1.abs_le_one).choose
    let T := M.comp B
    (∀ u (K : Stages), (T u).val K =ᵐ[μ]
      fun x ↦ (ρ x : ℂ) * lcaConvolution μ ψ.val (u.val K) x) ∧
      ∃ hn : IsNuclearOperator T,
        nuclearTrace hAP T hn = ψ.val 1 * (∫ x, ρ x ∂μ : ℝ) := by
  classical
  intro hAP B M T
  let ν := canonicalModulatedHaar m hm
  have : ν.IsHaarMeasure := (existsUnique_canonicalModulatedHaar m hm).exists.choose_spec.1
  let c0 : ℝ≥0 := Measure.haarScalarFactor μ ν
  have hμν_eq : μ = (c0 : ℝ≥0∞) • ν := Measure.isMulLeftInvariant_eq_smul μ ν
  have hc_nn : 0 < c0 := Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hμν_eq.le
  have hνμ : ν ≪ μ := by
    have hle : ν ≤ ((c0 : ℝ≥0∞))⁻¹ • μ := by
      rw [hμν_eq, smul_smul, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_nn.ne')
        ENNReal.coe_ne_top, one_smul]
    exact Measure.absolutelyContinuous_of_le_smul hle
  have hT_ae (u : E) (K : Stages) : ((T u).val K : G → ℂ) =ᵐ[μ]
      fun x ↦ (ρ x : ℂ) * lcaConvolution μ ψ.val (u.val K) x := by
    let d (x : G) := ENNReal.ofReal (intervalSobolevDensity K.left K.right s (logMod x))
    have hd : μ.withDensity d = (c0 : ℝ≥0∞) • ν.withDensity d :=
      (congrArg (fun ξ : Measure G ↦ ξ.withDensity d) hμν_eq).trans (withDensity_smul_measure _ _)
    obtain ⟨j, hj, -⟩ := exists_complexL2_scale (ENNReal.coe_ne_zero.mpr hc_nn.ne')
      ENNReal.coe_ne_top hd
    have hj_rep (w : ModulatedIntervalSobolev m hm K.left K.right s) : (j w : G → ℂ) =ᵐ[μ] w :=
      (intervalSobolev_base_ac μ m K.left K.right s).ae_eq (hj w)
    let τ := hardySobolevTranslation_closedInterval m hm I s hs hms hI hconn hne
    let τK := hardySobolevTranslation μ m K.left K.right s K.ordered hs
    let PK : E →L[ℂ] W K.left K.right s :=
      j.toContinuousLinearMap.comp ((ContinuousLinearMap.proj K).comp
        (modulatedIntervalSobolevFamily m hm I s).subtypeL)
    have hcomm (g : G) : PK (τ g u) = τK g (PK u) := by
      have hτ := hardySobolevTranslation_closedInterval_apply m hm I s hs hms hI hconn hne g u K
      have hτK := hardySobolevTranslation_apply μ m K.left K.right s K.ordered hs g (PK u)
      have hJ := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
        (hj_rep (u.val K))
      refine Lp.ext ((withDensity_absolutelyContinuous μ d).ae_eq ?_)
      exact (hj_rep ((τ g u).val K)).trans ((hμν.ae_eq hτ).trans (hJ.symm.trans hτK.symm))
    have hA := (exists_hardySobolevTestAction_closedInterval μ m hm I s hs hms hI hconn hne).choose_spec ψ u
    have hleft := map_pettis_positive hA PK
    have heq : PK ∘ (fun g ↦ ψ.val g • τ g u) = fun g ↦ ψ.val g • τK g (PK u) := by
      funext g
      exact (PK.map_smul (ψ.val g) (τ g u)).trans (congrArg (ψ.val g • ·) (hcomm g))
    rw [heq] at hleft
    have hB_eq : PK (B u) = hardySobolevTestAction μ m K.left K.right s K.ordered hs ψ (PK u) :=
      hleft.unique (bruhatRegularizedAction_apply μ τK
        (exists_hardySobolevTranslation μ m K.left K.right s K.ordered hs).choose_spec.2 ψ (PK u))
    have hB_ae : ((B u).val K : G → ℂ) =ᵐ[μ] lcaConvolution μ ψ.val (u.val K) := by
      have h1 := hj_rep ((B u).val K)
      change (PK (B u) : G → ℂ) =ᵐ[μ] (B u).val K at h1
      rw [hB_eq] at h1
      have h2 := hardySobolevTestAction_apply μ m K.left K.right s K.ordered hs ψ (PK u)
      have h3 : lcaConvolution μ ψ.val (PK u) = lcaConvolution μ ψ.val (u.val K) := by
        funext x
        exact (lcaConvolution_congr_ae_right μ ψ.val (hj_rep (u.val K)) x).2
      rw [h3] at h2
      exact h1.symm.trans h2
    have hM_ae := (exists_hardySobolevMultiplier_closedInterval μ m s hs hm hms I hI hconn hne
      ρ hρ.1.measurable hρ.1.abs_le_one).choose_spec (B u) K
    filter_upwards [hM_ae, hB_ae] with x hxM hxB
    change ((M (B u)).val K : G → ℂ) x = _
    rw [hxM, hxB]
  have hρc : IsCompact (tsupport ρ) := IsModulatedCutoff.isCompact_tsupport' m hm hρ.1
  have hψc : IsCompact (tsupport ψ.val) := ψ.property.2
  let D : Set G := tsupport ρ ∪ (fun p : G × G ↦ p.1⁻¹ * p.2) '' (tsupport ψ.val ×ˢ tsupport ρ)
  have hD_comp : IsCompact D := hρc.union ((hψc.prod hρc).image (by fun_prop))
  have hD_meas : MeasurableSet D := hD_comp.measurableSet
  let μD : Measure G := μ.restrict D
  have : IsFiniteMeasure μD := ⟨by simpa [μD] using hD_comp.measure_lt_top⟩
  obtain ⟨R, J, hR_ae, hJK, hRJ⟩ :=
    exists_closedInterval_compact_retract μ m s hs hm I hconn hne D hD_comp
  have hl_mem : MemLp (fun x : G ↦ (ρ x : ℂ)) 2 μD :=
    (memLp_top_of_bound (Complex.measurable_ofReal.comp hρ.1.measurable).aestronglyMeasurable 1
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hρ.1.abs_le_one x)).mono_exponent le_top
  have hr_mem : MemLp (fun _ : G ↦ (1 : ℂ)) 2 μD := memLp_const (1 : ℂ)
  obtain ⟨SD, hnD, hSD_apply, hSD_trace⟩ :=
    masked_bruhat_convolution_nuclear μ m hm hms ψ.property.2
      ((mem_bruhatSmoothSubmodule_iff _).mp ψ.property.1) μD hl_mem hr_mem
  have hJA₀ : J.comp (SD.comp R) = T := by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    funext K
    apply Lp.ext
    refine (withDensity_absolutelyContinuous ν _).ae_eq (hνμ.ae_eq ?_)
    have h1 : (((J (SD (R u))).val K : G → ℂ)) =ᵐ[μ] D.indicator (SD (R u)) :=
      hμν.ae_eq (hJK (SD (R u)) K)
    have h2 : ∀ᵐ x ∂μ, x ∈ D → SD (R u) x =
        ∫ y, (ρ x : ℂ) * ψ.val (x * y⁻¹) * star (1 : ℂ) * (R u) y ∂μD :=
      (ae_restrict_iff' hD_meas).mp (hSD_apply (R u))
    filter_upwards [h1, h2, hT_ae u K] with x hx1 hx2 hxT
    change ((J (SD (R u))).val K : G → ℂ) x = ((T u).val K : G → ℂ) x
    rw [hx1, hxT]
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD, hx2 hxD]
      have hcongr : (fun y ↦ (ρ x : ℂ) * ψ.val (x * y⁻¹) * star (1 : ℂ) * (R u) y) =ᵐ[μD]
          fun y ↦ (ρ x : ℂ) * (ψ.val (x * y⁻¹) * u.val K y) := by
        filter_upwards [hR_ae u K] with y hy
        rw [hy, star_one, mul_one, mul_assoc]
      rw [integral_congr_ae hcongr, ← integral_indicator hD_meas]
      have hind_eq (y : G) :
          D.indicator (fun y ↦ (ρ x : ℂ) * (ψ.val (x * y⁻¹) * u.val K y)) y =
            (ρ x : ℂ) * (ψ.val (x * y⁻¹) * u.val K y) := by
        by_cases hyD : y ∈ D
        · exact indicator_of_mem hyD _
        · rw [indicator_of_notMem hyD]
          by_cases hρ0 : ρ x = 0
          · simp [hρ0]
          · by_cases hψ0 : ψ.val (x * y⁻¹) = 0
            · simp [hψ0]
            · exfalso
              apply hyD
              exact Or.inr ⟨(x * y⁻¹, x), ⟨subset_tsupport _ hψ0, subset_tsupport _ hρ0⟩, by simp⟩
      simp_rw [hind_eq]
      rw [integral_const_mul]
      congr 1
      let F : G → ℂ := fun g ↦ ψ.val g * u.val K (g⁻¹ * x)
      have hFx (y : G) : F (x / y) = ψ.val (x * y⁻¹) * u.val K y := by
        simp [F, div_eq_mul_inv]
      rw [lcaConvolution, ← integral_div_left_eq_self F μ x]
      simp_rw [hFx]
    · rw [indicator_of_notMem hxD]
      have hρ0 : ρ x = 0 := by
        by_contra hne0
        exact hxD (Or.inl (subset_tsupport ρ hne0))
      simp [hρ0]
  obtain ⟨hnT, htrT⟩ := nuclearTrace_of_retract hAP T R J SD hnD hRJ hJA₀
  refine ⟨hT_ae, hnT, ?_⟩
  rw [htrT, hSD_trace]
  congr 1
  simp only [star_one, one_mul]
  rw [← integral_indicator hD_meas]
  have hind : D.indicator (fun y ↦ (ρ y : ℂ)) = fun y ↦ (ρ y : ℂ) := by
    funext y
    by_cases hy : y ∈ D
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      by_contra hne0
      exact hy (Or.inl (subset_tsupport ρ fun h0 ↦ hne0 (by simp [h0])))
  rw [hind, integral_complex_ofReal]

/-- Paper: Theorem 10.3.3.5(3), p. 583. On every nonempty closed interval the nuclear
trace of the smoothly truncated operator has leading term 2 log(Λ) μ₁(G¹) φ(1), with
remainder tending to zero. The Haar splitting fixes the mass of the compact kernel. -/
theorem truncatedHardySobolevConvolution_trace_tendsto (ψ : BruhatCompactSupport G)
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : RightInverse τ m)
    [MeasurableSpace m.toMonoidHom.ker] [BorelSpace m.toMonoidHom.ker]
    (μ₁ : Measure m.toMonoidHom.ker) [μ₁.IsHaarMeasure]
    (hμ : μ = (μ₁.prod positiveRealHaar).map
      (fun z : m.toMonoidHom.ker × ℝ≥0ˣ ↦ (z.1 : G) * τ z.2))
    (ε : ℝ → ℝ) (ρ : ℝ → G → ℝ)
    (hε : Tendsto (fun Λ ↦ ε Λ * Λ) atTop (𝓝 0))
    (hlim : ∀ x, Tendsto (fun Λ ↦ ρ Λ x) atTop (𝓝 1))
    (hcut : ∀ᶠ Λ in atTop, IsSmoothModulatedCutoff m Λ (ε Λ) (ρ Λ)) :
    let hAP := hardySobolevDiagonalClosure_approximationProperty m s hs hm hms I hI hconn hne
    ∃ t : ℝ → ℂ, (∀ᶠ Λ in atTop, ∃ T : E →L[ℂ] E,
      (∀ u (K : Stages), (T u).val K =ᵐ[μ]
        fun x ↦ (ρ Λ x : ℂ) * lcaConvolution μ ψ.val (u.val K) x) ∧
      ∃ hn : IsNuclearOperator T, t Λ = nuclearTrace hAP T hn) ∧
      Tendsto (fun Λ ↦ t Λ - (2 * Real.log Λ * μ₁.real univ : ℝ) * ψ.val 1) atTop (𝓝 0) := by
  intro hAP
  let t (Λ : ℝ) : ℂ := ψ.val 1 * (∫ x, ρ Λ x ∂μ : ℝ)
  have hψ_smooth : IsBruhatSmooth ψ.val := (mem_bruhatSmoothSubmodule_iff _).mp ψ.property.1
  have hψ_cont : Continuous ψ.val := continuous_of_bruhatSmooth hψ_smooth
  have hψ_meas : AEMeasurable ψ.val μ := hψ_cont.measurable.aemeasurable
  have hψ_bdd : ∃ C : ℝ, ∀ x, ‖ψ.val x‖ ≤ C := by
    obtain ⟨C, hC⟩ := ψ.property.2.exists_bound_of_continuousOn hψ_cont.continuousOn
    refine ⟨max C 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport ψ.val
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  obtain ⟨traces, htraces_ev, htraces_lim⟩ :=
    truncatedHardySobolevConvolution_trace_tendsto_prev μ m 0 0 0 le_rfl le_rfl
      ψ.val hψ_meas ψ.property.2 hψ_bdd hm hψ_smooth τ hτ μ₁ hμ ε ρ hε hlim
      (hcut.mono fun _ h ↦ h.1)
  have hev_eq : t =ᶠ[atTop] traces := by
    filter_upwards [htraces_ev] with Λ ⟨hρ, hT, htΛ⟩
    obtain ⟨hT', -, htr'⟩ := truncatedHardySobolevConvolution_trace_prev μ m 0 0 0 le_rfl le_rfl
      ψ.val hψ_meas ψ.property.2 hψ_bdd hm hms hψ_smooth hρ
    rw [htΛ, show (⟨_, hT⟩ : nuclearEndomorphisms _) = ⟨_, hT'⟩ from rfl, htr',
      integral_mul_const, integral_complex_ofReal, mul_comm]
  refine ⟨t, ?_, ?_⟩
  · filter_upwards [hcut] with Λ hρ
    obtain ⟨hconv, hn, htr⟩ := truncatedHardySobolevConvolution_trace μ m s hs hm hms I hI hconn hne
      ψ hρ
    exact ⟨_, hconv, hn, htr.symm⟩
  · refine htraces_lim.congr' ?_
    filter_upwards [hev_eq] with Λ hΛ
    rw [hΛ]

end ClosedIntervalTrace

end Trace

section MellinFrequencyChart

variable [SecondCountableTopology G]

/-- On the positive reals, the Mellin frequency normalized by exp(−it log x)
has a surjective real Schwartz Fourier chart for every choice of Haar measure. -/
private theorem positiveRealSchwartz_mellinFrequencyEquiv (η : Measure ℝ≥0ˣ) [η.IsHaarMeasure] :
    ∃ e : 𝓢(ℝ, ℂ) ≃L[ℂ] SchwartzBruhat ℝ≥0ˣ,
      ∃ r : Multiplicative ℝ ≃ₜ* PontryaginDual ℝ≥0ˣ,
        (∀ (t : ℝ) (x : ℝ≥0ˣ), r (Multiplicative.ofAdd t) x = Circle.exp (-t * Real.log (x.val : ℝ))) ∧
        ∀ (p : 𝓢(ℝ, ℂ)) (t : ℝ), lcaFourier η (e p) (r (Multiplicative.ofAdd t)) = p t := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : LocallyCompactSpace ℝ≥0ˣ := positiveRealLogEquiv.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  obtain ⟨R,hR⟩ := exists_realPontryaginDualEquiv
  let d : PontryaginDual ℝ≥0ˣ ≃ₜ* PontryaginDual (Multiplicative ℝ) :=
    { toFun := PontryaginDual.map (positiveRealLogEquiv.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
      invFun := PontryaginDual.map (positiveRealLogEquiv : ℝ≥0ˣ →ₜ* Multiplicative ℝ)
      map_mul' := (PontryaginDual.map _).map_mul
      left_inv := fun χ ↦ PontryaginDual.ext fun u ↦ congrArg χ (positiveRealLogEquiv.symm_apply_apply u)
      right_inv := fun χ ↦ PontryaginDual.ext fun u ↦ congrArg χ (positiveRealLogEquiv.apply_symm_apply u)
      continuous_toFun := (PontryaginDual.map _).continuous
      continuous_invFun := (PontryaginDual.map _).continuous }
  let c := 2 * Real.pi
  have hc : c ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let scale : Multiplicative ℝ ≃ₜ* Multiplicative ℝ :=
    ContinuousMulEquiv.mk' (show ℝ ≃ₜ ℝ from Homeomorph.mulLeft₀ (-c⁻¹) (neg_ne_zero.mpr (inv_ne_zero hc)))
      fun x y ↦ mul_add _ x.toAdd y.toAdd
  let r := scale.trans (R.trans d.symm)
  obtain ⟨U,hU⟩ := schwartzBruhat_realCoordinate_equiv r.symm
  obtain ⟨G,hG⟩ := schwartzBruhat_fourier_equiv η
  let e := U.trans G.symm
  refine ⟨e, r, ?_, fun p t ↦ ?_⟩
  · intro t x
    change R (Multiplicative.ofAdd (-c⁻¹ * t)) (positiveRealLogEquiv x) = _
    rw [show positiveRealLogEquiv x = Multiplicative.ofAdd (Real.log (x.val : ℝ)) from
      congrArg Multiplicative.ofAdd (positiveRealLogEquiv_apply x), hR]
    congr 1
    change c * (-c⁻¹ * t * _) = _
    field_simp
  · exact ((hG (e p)).2 _).symm.trans
      ((congrArg (fun v : SchwartzBruhat (PontryaginDual ℝ≥0ˣ) ↦ v (r (Multiplicative.ofAdd t)))
        (G.apply_symm_apply (U p))).trans ((hU p _).trans (congrArg (fun z : Multiplicative ℝ ↦ p z.toAdd)
          (r.symm_apply_apply _))))

/-- The inverse base character times arbitrary Schwartz profiles of the norm
gives every Schwartz–Bruhat vector of the corresponding translation isotype. -/
private theorem exists_modulatedSchwartz_isotypeLift (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
    (hms : Surjective m) (χ : PontryaginDual G) :
    ∃ L : SchwartzBruhat ℝ≥0ˣ →L[ℂ] SchwartzBruhat G,
      (∀ p x, L p x = ((χ⁻¹ x : Circle) : ℂ) * p (m x)) ∧
      ∀ v : SchwartzBruhat G, (∀ (k : m.toMonoidHom.ker) (x : G), v (k.val⁻¹ * x) = (χ k.val : ℂ) * v x) → ∃ p, L p = v := by
  obtain ⟨τ,hτ⟩ := exists_fullModulationSection m hm hms
  obtain ⟨L,hL⟩ := exists_character_profile_lift m hm τ hτ χ⁻¹
  refine ⟨L,hL, fun v hv ↦ ?_⟩
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp (IsModulation.isCompact_ker (m := m) hm)
  let : BorelSpace m.toMonoidHom.ker := inferInstance
  let : LocallyCompactSpace m.toMonoidHom.ker := inferInstance
  let κ : Measure m.toMonoidHom.ker := Measure.haar
  let : κ.IsHaarMeasure := inferInstanceAs (Measure.haar (G := m.toMonoidHom.ker)).IsHaarMeasure
  obtain ⟨M,hM⟩ := exists_schwartzBruhat_characterEquiv χ
  let u := M v
  have hu (k : m.toMonoidHom.ker) (x : G) : u (k.val⁻¹*x) = u x := by
    simp only [u, hM, hv, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  obtain ⟨R, -, hR⟩ := exists_schwartzBruhat_isotype_profile m hm κ τ hτ (1 : PontryaginDual m.toMonoidHom.ker)
  have hPu : schwartzBruhatIsotypicProjector m hm.1 κ (1 : PontryaginDual m.toMonoidHom.ker) u = u := by
    apply schwartzBruhatIsotypicProjector_apply_isotype
    apply (mem_actionIsotype _ _ _).mpr
    intro k
    apply Subtype.ext
    funext x
    change schwartzBruhatTranslationAction (G := G) k.val u x = (1 : ℂ) * u x
    rw [schwartzBruhatTranslationAction_apply, one_mul, hu]
  refine ⟨R u, Subtype.ext (funext fun x ↦ ?_)⟩
  let k : m.toMonoidHom.ker := ⟨x / τ (m x), by change m (x / τ (m x)) = 1; rw [map_div, hτ, div_self']⟩
  have hk : k.val⁻¹ * x = τ (m x) := by change (x / τ (m x))⁻¹ * x = _; rw [inv_div, div_mul_cancel]
  have hprof : R u (m x) = u x := by rw [hR, hPu, ← hk, hu]
  change L (R u) x = v x
  rw [hL, hprof, hM]
  change (((χ x)⁻¹ : Circle) : ℂ) * ((χ x : ℂ) * v x) = v x
  rw [Circle.coe_inv, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

/-- Real Schwartz profiles on a single component of the dual have a continuous
linear inverse Fourier transform. The chart uses the Mellin ordinate, vanishes off
that component and exhausts the Schwartz tests in its compact-character isotype. -/
theorem exists_schwartzBruhat_mellinFrequencyChart (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
    (hms : Surjective m) (μ : Measure G) [μ.IsHaarMeasure] (χ : PontryaginDual G) :
    ∃ (P : 𝓢(ℝ, ℂ) →L[ℂ] SchwartzBruhat G) (γ : ℝ → PontryaginDual G),
      (∀ t x, γ t x = (χ x)⁻¹ * Circle.exp (-t * Real.log ((m x).val : ℝ))) ∧
      (∀ p t, lcaFourier μ (P p) (γ t) = p t) ∧
      (∀ p ψ, ψ ∉ range γ → lcaFourier μ (P p) ψ = 0) ∧
      (∀ p (k : m.toMonoidHom.ker) (x : G), P p (k.val⁻¹ * x) = (χ k.val : ℂ) * P p x) ∧
      ∀ v : SchwartzBruhat G, (∀ (k : m.toMonoidHom.ker) (x : G), v (k.val⁻¹ * x) = (χ k.val : ℂ) * v x) → ∃ p, P p = v := by
  let η := (μ).map m
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ ℝ≥0
  let : η.IsHaarMeasure := Measure.isHaarMeasure_map μ (m).toMonoidHom (m).continuous hms
    (isProperMap_iff_tendsto_cocompact.mp hm.1).2
  obtain ⟨e,r,hr,he⟩ := positiveRealSchwartz_mellinFrequencyEquiv η
  obtain ⟨L,hL,honto⟩ := exists_modulatedSchwartz_isotypeLift m hm hms χ
  let P := L.comp e.toContinuousLinearMap
  let γ (t : ℝ) := χ⁻¹ * PontryaginDual.map m (r (Multiplicative.ofAdd t))
  have hP (p : 𝓢(ℝ, ℂ)) (x : G) : P p x = ((χ⁻¹ x : Circle) : ℂ) * e p (m x) := hL _ _
  refine ⟨P, γ, fun t x ↦ ?_, fun p t ↦ ?_, fun p ψ hψ ↦ ?_, fun p k x ↦ ?_, fun v hv ↦ ?_⟩
  · change (χ x)⁻¹ * r (Multiplicative.ofAdd t) (m x) = _
    rw [hr]
  · let ξ := r (Multiplicative.ofAdd t)
    have heq (x : G) : P p x * star (γ t x : ℂ) = (e p (m x)) * star (ξ (m x) : ℂ) := by
      rw [hP]
      change ↑((χ x)⁻¹) * e p (m x) * star (((χ x)⁻¹ * ξ (m x) : Circle) : ℂ) = _
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj, ← Complex.star_def, star_mul, star_star]
      rw [show star (χ x : ℂ) = (χ x : ℂ)⁻¹ from (Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _)]
      field_simp [Circle.coe_ne_zero]
    calc
      lcaFourier μ (P p) (γ t) = ∫ x, e p (m x) * star (ξ (m x) : ℂ) ∂μ :=
        integral_congr_ae (.of_forall heq)
      _ = lcaFourier η (e p) ξ :=
        (integral_map (m).continuous.measurable.aemeasurable
          ((continuous_schwartzBruhat (e p)).mul (continuous_subtype_val.comp ξ.continuous).star).aestronglyMeasurable).symm
      _ = p t := he p t
  · by_contra hne
    obtain ⟨τ,hτ⟩ := exists_fullModulationSection m hm hms
    have hne' : ψ ∈ support (lcaFourier μ (fun x ↦ (χ⁻¹ x : ℂ) * e p (m x))) := by
      change lcaFourier μ _ ψ ≠ 0
      rwa [← (show ⇑(P p) = _ from funext (hP p))]
    obtain ⟨ξ, -, hψ'⟩ := support_fourier_character_profile μ m τ hτ χ⁻¹ (e p) (continuous_schwartzBruhat _) hne'
    obtain ⟨z,rfl⟩ := r.surjective ξ
    exact hψ ⟨z.toAdd,hψ'⟩
  · have hm : m (k.val⁻¹ * x) = m x := by
      rw [map_mul, map_inv, show m k.val = 1 from k.property, inv_one, one_mul]
    rw [hP, hP, hm]
    change (((χ (k.val⁻¹ * x))⁻¹ : Circle) : ℂ) * _ = _
    rw [map_mul, map_inv, mul_inv_rev, inv_inv, Circle.coe_mul]
    change _ = (χ k.val : ℂ) * ((((χ x)⁻¹ : Circle) : ℂ) * e p (m x))
    ring
  · obtain ⟨q,hq⟩ := honto v hv
    exact ⟨e.symm q, (congrArg L (e.apply_symm_apply q)).trans hq⟩

end MellinFrequencyChart

end RiemannMasullo
