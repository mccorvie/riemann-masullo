module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeFiniteTrace
import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeVolterra

/-! # Nuclearity of the compact smoothed low-band synthesis -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped SchwartzMap

namespace RiemannMasullo.OnePrimePW

local notation "m" => (volume : Measure ℝ)
local notation "μ₂" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- A compact window of a synthesis with a continuous source derivative is
nuclear, even before pairing it with the other synthesis. -/
theorem isNuclear_windowSynthesis (X a b : ℝ) (r d : ℝ × ℝ → ℂ)
    (hr : Continuous r) (hd : Continuous d)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ r (x, s)) (d (x, t)) t) :
    IsNuclearOperator (windowSynthesis X a b r hr).val := by
  let mask (u : ℝ × ℝ → ℂ) (x t : ℝ) := (Ioc 0 X).indicator (fun x ↦ u (x, t)) x
  have hmask (u : ℝ × ℝ → ℂ) :
      onePrimeRestrictedKernel a b (mask u) = windowKernel X a b u := by
    funext z
    by_cases hx : z.1 ∈ Ioc 0 X <;> by_cases ht : z.2 ∈ Ioc a b <;>
      simp [mask, onePrimeRestrictedKernel, windowKernel, hx, ht]
  have hK : MemLp (onePrimeRestrictedKernel a b (mask r)) 2 μ₂ := by
    rw [hmask]
    exact windowKernel_memLp X a b hr
  have hD : MemLp (onePrimeRestrictedKernel a b (mask d)) 2 μ₂ := by
    rw [hmask]
    exact windowKernel_memLp X a b hd
  have h₀ : MemLp (fun x ↦ mask r x a) 2 m := by
    let : IsFiniteMeasure (Measure.restrict m (Ioc 0 X)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have ha : Continuous (fun x ↦ r (x, a)) :=
      hr.comp (continuous_id.prodMk (continuous_const (y := a)))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
      ha.continuousOn
    exact (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
      (MemLp.of_bound ha.aestronglyMeasurable M
        ((ae_restrict_mem (μ := m) measurableSet_Ioc).mono fun x hx ↦ hM x (Ioc_subset_Icc_self hx)))
  have hdiff : ∀ᵐ x ∂m, ∀ t ∈ Icc a b, HasDerivAt (mask r x) (mask d x t) t := by
    refine .of_forall fun x t _ ↦ ?_
    by_cases hx : x ∈ Ioc 0 X
    · simpa only [mask, indicator_of_mem hx] using hderiv x t
    · simpa only [mask, indicator_of_notMem hx] using hasDerivAt_const t (0 : ℂ)
  have hcont : ∀ᵐ x ∂m, ContinuousOn (mask d x) (Icc a b) := by
    refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ Ioc 0 X
    · simpa only [mask, indicator_of_mem hx, Function.comp_def, id_eq] using
        (hd.comp ((continuous_const (y := x)).prodMk continuous_id)).continuousOn (s := Icc a b)
    · simpa only [mask, indicator_of_notMem hx] using
        (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ))).continuousOn (s := Icc a b)
  have hk : hK.toLp _ = windowKernelLp X a b r hr :=
    MemLp.toLp_congr hK (windowKernel_memLp X a b hr) (.of_forall (congrFun (hmask r)))
  change IsNuclearOperator (integralKernelOperator m (windowKernelLp X a b r hr)).val
  rw [← hk]
  exact onePrimeVolterra_isNuclear a b (mask r) (mask d) hK hD h₀ hdiff hcont

/-- The smoothed low-band synthesis in the one-prime model is nuclear on the
compact spatial window. -/
theorem isNuclear_onePrimeLowSmoothedSynthesis (p X : ℝ) (g : 𝓢(ℝ, ℂ)) :
    IsNuclearOperator (windowSynthesis X 0 p⁻¹ (fun z ↦ (2 : ℝ) • g (z.1 * z.2))
      ((g.continuous.comp (continuous_fst.mul continuous_snd)).const_smul (2 : ℝ))).val := by
  let d (z : ℝ × ℝ) := (2 : ℝ) • (z.1 • deriv g (z.1 * z.2))
  have hd : Continuous d :=
    (continuous_fst.smul (((g.smooth 2).continuous_deriv (by norm_num)).comp
      (continuous_fst.mul continuous_snd))).const_smul (2 : ℝ)
  apply isNuclear_windowSynthesis _ _ _ _ d _ hd
  intro x t
  have h := ((g.smooth 1).differentiable_one (x * t)).hasDerivAt.scomp t
    ((hasDerivAt_id t).const_mul x)
  simpa only [d, Pi.smul_def, Function.comp_def, mul_one] using h.const_smul (2 : ℝ)

end RiemannMasullo.OnePrimePW
