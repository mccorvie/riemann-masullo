module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeLowerCutoff
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeDilationRow
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeShellPair
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Scalar rows in the one-prime floor model -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped FourierTransform Interval SchwartzMap

namespace RiemannMasullo.Isolated

/-- The cosine transform of the dilation-variable test, expressed as the even
part of its Fourier transform on the real line. -/
def onePrimeLowerCutoffProfile (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (1 / 2 : ℝ) • ((𝓕 ψ) + (𝓕⁻ ψ))

/-- Symmetrizing the forward and inverse Fourier transforms gives an even profile. -/
theorem onePrimeLowerCutoffProfile_even (ψ : 𝓢(ℝ, ℂ)) :
    Function.Even (onePrimeLowerCutoffProfile ψ : ℝ → ℂ) := by
  intro x
  simp only [onePrimeLowerCutoffProfile, smul_apply, add_apply, SchwartzMap.fourier_coe,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg, add_comm]

/-- The pairing of the two centered boundary-cell rows in the normalization
with bandwidth one, including the squared normalization of the shell embedding. -/
def onePrimeLowerCutoffShellKernel (p : ℝ) (g : 𝓢(ℝ, ℂ)) (u v : ℝ) : ℂ :=
  (4 * (1 - p⁻¹)) • ∫ t in p⁻¹..1,
    onePrimeCenteredCosine p⁻¹ u t • onePrimeDilationRow p g v t

/-- The paired shell kernel is jointly continuous in its two radial arguments. -/
theorem continuous_onePrimeLowerCutoffShellKernel (p : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Continuous (Function.uncurry (onePrimeLowerCutoffShellKernel p g)) := by
  have hcos : Continuous (fun u : ℝ ↦ ∫ y in p⁻¹..1, Real.cos (2 * Real.pi * u * y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ × ℝ ↦ Real.cos (2 * Real.pi * z.1 * z.2))
    fun_prop
  have hmean : Continuous (fun v : ℝ ↦ ∫ y in p⁻¹..1, g (v * y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ × ℝ ↦ g (z.1 * z.2))
    exact g.continuous.comp (continuous_fst.mul continuous_snd)
  have hc : Continuous (fun z : ℝ × ℝ ↦ onePrimeCenteredCosine p⁻¹ z.1 z.2) := by
    unfold onePrimeCenteredCosine
    exact (show Continuous (fun z : ℝ × ℝ ↦ Real.cos (2 * Real.pi * z.1 * z.2)) from
      by fun_prop).sub (continuous_const.mul (hcos.comp continuous_fst))
  have hd : Continuous (fun z : ℝ × ℝ ↦ onePrimeDilationRow p g z.1 z.2) := by
    unfold onePrimeDilationRow
    exact (g.continuous.comp (continuous_fst.mul continuous_snd)).sub
      ((show Continuous (fun _ : ℝ × ℝ ↦ ((1 - p⁻¹)⁻¹ : ℝ)) from continuous_const).smul
        (hmean.comp continuous_fst))
  have hk : Continuous (fun z : (ℝ × ℝ) × ℝ ↦
      onePrimeCenteredCosine p⁻¹ z.1.1 z.2 • onePrimeDilationRow p g z.1.2 z.2) :=
    (hc.comp (continuous_fst.fst.prodMk continuous_snd)).smul
      (hd.comp (continuous_fst.snd.prodMk continuous_snd))
  have hIntegral := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume)
    (f := fun z : ℝ × ℝ ↦ fun t ↦ onePrimeCenteredCosine p⁻¹ z.1 t •
      onePrimeDilationRow p g z.2 t)
    hk p⁻¹ 1
  unfold Function.uncurry onePrimeLowerCutoffShellKernel
  exact (show Continuous (fun _ : ℝ × ℝ ↦ (4 * (1 - p⁻¹) : ℝ)) from continuous_const).smul
    hIntegral

/-- The concrete boundary-cell pairing obeys the product of shell envelopes. -/
theorem onePrimeLowerCutoffShellKernel_bound {p : ℝ} (hp : 1 < p)
    (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, 0 < u → 0 < v →
      ‖onePrimeLowerCutoffShellKernel p g u v‖ ≤
        C * OnePrimePW.shellEnvelope u * OnePrimePW.shellEnvelope v := by
  obtain ⟨M, hM, hrow⟩ := onePrimeDilationRow_bounds hp g hg
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpinv : p⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hp).le
  let w := 4 * (1 - p⁻¹)
  let c := (2 * Real.pi) ^ 2 + 3 / (2 * Real.pi)
  have hw : 0 ≤ w := mul_nonneg (by norm_num) (sub_nonneg.mpr hpinv)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨w * c * M, mul_nonneg (mul_nonneg hw hc) hM, fun u v hu hv ↦ ?_⟩
  obtain ⟨hsmooth, hmean, hbound⟩ := hrow v hv
  have hMv : 0 ≤ M * OnePrimePW.shellEnvelope v :=
    mul_nonneg hM (le_min (sq_nonneg _) (inv_nonneg.mpr hv.le))
  have hpair := onePrimeShellPair_norm_le p⁻¹ u (M * OnePrimePW.shellEnvelope v)
    (inv_nonneg.mpr hp₀.le) hpinv hu hMv _ hsmooth hmean hbound
  change ‖w • (∫ t in p⁻¹..1, onePrimeCenteredCosine p⁻¹ u t •
    onePrimeDilationRow p g v t)‖ ≤
      w * c * M * OnePrimePW.shellEnvelope u * OnePrimePW.shellEnvelope v
  rw [norm_smul, Real.norm_of_nonneg hw]
  calc
    _ ≤ w * (c * (M * OnePrimePW.shellEnvelope v) * OnePrimePW.shellEnvelope u) :=
      mul_le_mul_of_nonneg_left hpair hw
    _ = _ := by ring

/-- The two explicit scalar densities integrated up to the rescaled lower radius. -/
def onePrimeLowerCutoffScalar (p : ℝ) (g : 𝓢(ℝ, ℂ)) (X : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..X, onePrimeLowDensity p g x +
    OnePrimePW.exteriorDensity p (onePrimeLowerCutoffShellKernel p g) x

end RiemannMasullo.Isolated
