module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeLowerCutoff
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeDilationRow
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeShellPair
public import RiemannMasullo.Ch11_ShellStructure.Sec2b
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The trace-density bridge for the one-prime lower cutoff -/

@[expose] public noncomputable section

open IsDedekindDomain MeasureTheory NumberField Set
open scoped FourierTransform Interval NNReal NumberField.AdeleRing SchwartzMap

namespace RiemannMasullo.Isolated

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

set_option quotPrecheck false
set_option maxSynthPendingDepth 8

/-- The rational stage containing exactly the finite place belonging to `p`. -/
def onePrimeLowerCutoffStage (p : ℕ) (hp : p.Prime) : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  {(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩}

local notation "Sₚ(" p ", " hp ")" => onePrimeLowerCutoffStage p hp
local notation "Jₚ(" p ", " hp ")" => SIdeleQuotient ℚ (Sₚ(p, hp))
local notation "mₚ(" p ", " hp ")" => continuousSIdeleQuotientNorm ℚ (Sₚ(p, hp))
local notation "μₚ(" p ", " hp ")" => sLocalQuotientTamagawaMeasure ℚ (Sₚ(p, hp))
local notation "Nₚ(" p ", " hp ")" => (fun x : Jₚ(p, hp) ↦ ((mₚ(p, hp) x).val : ℝ))
local notation "logNₚ(" p ", " hp ")" => (fun x : Jₚ(p, hp) ↦ Real.log (Nₚ(p, hp) x))
local notation "νₚ(" p ", " hp ")" => intervalSobolevMeasure (μₚ(p, hp)) (logNₚ(p, hp)) 0 0 0
local notation "Hₚ(" p ", " hp ")" => Lp ℂ 2 (νₚ(p, hp))

/-- Paper: Theorem 12.4.1.1, p. 514, footnote 2 and Step II, p. 517.
The operator removed by a sharp lower cutoff is the compression to the
trivial-character local invariant Paley–Wiener level of the test action
followed by multiplication by the indicator of norm at most `h`.
Deviation: This uses the rational one-prime stage at half density and order zero. -/
def onePrimeLowerCutoffCompression (p : ℕ) (hp : p.Prime) (B h : ℝ)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) : Hₚ(p, hp) →L[ℂ] Hₚ(p, hp) := by
  let V : Submodule ℂ (Hₚ(p, hp)) :=
    sLocalInvariantPWSobolev (F := ℚ) (S := Sₚ(p, hp)) (s := 0) le_rfl
      (a := 1 / 2) (by norm_num) 1 B
  have hV : IsClosed (V : Set (Hₚ(p, hp))) := Submodule.isClosed_topologicalClosure _
  letI : CompleteSpace V := hV.completeSpace_coe
  let mask : Jₚ(p, hp) → ℝ := {x | Nₚ(p, hp) x ≤ h}.indicator (fun _ ↦ 1)
  have hN : Continuous (Nₚ(p, hp)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (mₚ(p, hp)).continuous)
  have hmask : Measurable mask :=
    measurable_const.indicator (measurableSet_le hN.measurable measurable_const)
  have hbound (x : Jₚ(p, hp)) : |mask x| ≤ 1 := by
    by_cases hx : Nₚ(p, hp) x ≤ h <;> simp [mask, hx]
  let M := lpCutoffMultiplier (νₚ(p, hp)) mask hmask hbound
  let A : Hₚ(p, hp) →L[ℂ] Hₚ(p, hp) :=
    hardySobolevTestAction (μₚ(p, hp)) (mₚ(p, hp)) 0 0 0 le_rfl le_rfl φ
  exact V.starProjection.comp (M.comp (A.comp V.starProjection))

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

/-- The complex scalar represented by the Hilbert trace of the removed
one-prime compression. -/
def onePrimeLowerCutoffTraceIs (p : ℕ) (hp : p.Prime) (B h : ℝ)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (trace : ℂ) : Prop :=
  ∃ T : nuclearEndomorphisms (Hₚ(p, hp)),
    T.val = onePrimeLowerCutoffCompression p hp B h φ ∧ hilbertTrace T = trace

/-- The two explicit scalar densities integrated up to the rescaled lower radius. -/
def onePrimeLowerCutoffScalar (p : ℝ) (g : 𝓢(ℝ, ℂ)) (X : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..X, onePrimeLowDensity p g x +
    OnePrimePW.exteriorDensity p (onePrimeLowerCutoffShellKernel p g) x

/-- Relate the radial quotient test to the additive test in the reciprocal norm
variable, including the norm-one volume in the quotient Haar measure. -/
def onePrimeLowerCutoffTestMatches (p : ℕ) (hp : p.Prime)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (ψ : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ x : Jₚ(p, hp), ψ (Nₚ(p, hp) x)⁻¹ =
    ((sLocalNormOneQuotientMeasure ℚ (Sₚ(p, hp))).real univ : ℂ) *
      (Real.sqrt (Nₚ(p, hp) x) : ℂ) * φ.val x

/-- Paper: Theorem 12.4.1.1, pp. 515–517. The exact remaining trace identity
before the lower-cutoff asymptotic in the rational one-prime model.
Reconstruction: This proposition states that the removed compression has a
nuclear trace equal to the sum of the ordinary low-band density and the
one-sided exterior density. The test in the variable `d = 1 / N` incorporates
the norm-one volume, the half-density factor and the logarithmic Jacobian.
The two shell indices arise from the one-prime arithmetic frequency chart.
Deviation: The formula is for the lower spatial interval alone, at half
density, order zero, and the trivial norm-one character. The bandwidth times
the lower radius is at most one. -/
def onePrimeLowerCutoffTraceBridge (p : ℕ) (hp : p.Prime)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (ψ : 𝓢(ℝ, ℂ)) : Prop :=
  tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1 →
  onePrimeLowerCutoffTestMatches p hp φ ψ →
  ∀ (B h : ℝ), 0 < B → 0 < h → B * h ≤ 1 →
    onePrimeLowerCutoffTraceIs p hp B h φ
      (onePrimeLowerCutoffScalar p (onePrimeLowerCutoffProfile ψ) (B * h))

private theorem onePrimeLowerCutoffScalar_asymptotic {p : ℝ} (hp : 1 < p)
    (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) :
    ∃ A : ℝ → ℂ,
      (∀ X, A X = (4 * p⁻¹) • g 0 +
        ∫ u in (0 : ℝ)..1, OnePrimePW.completedDensity p (onePrimeLowerCutoffShellKernel p g)
          (X * u)) ∧
      (∀ X, A (p * X) = A X) ∧ (∃ U : ℝ, ∀ X > 0, ‖A X‖ ≤ U) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ Ioc 0 1,
        ‖onePrimeLowerCutoffScalar p g X - (X : ℂ) * A X‖ ≤ C * X ^ 3 := by
  obtain ⟨M, hM, hK⟩ := onePrimeLowerCutoffShellKernel_bound hp g hg
  obtain ⟨hLow, C₀, hC₀, hsmall⟩ := onePrimeLowDensity_bounds hp g hg
  exact OnePrimePW.integratedDensity_lowerCutoff hp
    (continuous_onePrimeLowerCutoffShellKernel p g).measurable
    hM hK _ hLow.measurable _ hC₀ (fun x hx ↦ hsmall x hx.1.le)

/-- Paper: Theorem 12.4.1.1, p. 514 n. 2 and Step III, p. 517. Conditional on
the exact one-prime trace-density bridge, the removed sharp lower-cutoff
trace is X times a bounded log-periodic coefficient plus an error bounded
by a constant times X cubed, where X is the bandwidth times the lower radius.
Reconstruction: The actual compression is used in the conclusion, while
the unresolved trace identification is supplied by the bridge. -/
theorem onePrimeLowerCutoff_asymptotic_of_traceBridge
    (p : ℕ) (hp : p.Prime) (φ : BruhatCompactSupport (Jₚ(p, hp)))
    (ψ : 𝓢(ℝ, ℂ)) (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1)
    (hnorm : onePrimeLowerCutoffTestMatches p hp φ ψ)
    (hBridge : onePrimeLowerCutoffTraceBridge p hp φ ψ) :
    let g := onePrimeLowerCutoffProfile ψ
    let K := onePrimeLowerCutoffShellKernel p g
    ∃ A : ℝ → ℂ,
      (∀ X, A X = (4 * (p : ℝ)⁻¹) • g 0 +
        ∫ u in (0 : ℝ)..1, OnePrimePW.completedDensity p K (X * u)) ∧
      (∀ X, A ((p : ℝ) * X) = A X) ∧ (∃ U : ℝ, ∀ X > 0, ‖A X‖ ≤ U) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (B h : ℝ), 0 < B → 0 < h → B * h ≤ 1 →
        ∃ trace : ℂ, onePrimeLowerCutoffTraceIs p hp B h φ trace ∧
          ‖trace - ((B * h : ℝ) : ℂ) * A (B * h)‖ ≤ C * (B * h) ^ 3 := by
  intro g K
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hg : Function.Even (g : ℝ → ℂ) := onePrimeLowerCutoffProfile_even ψ
  obtain ⟨A, hA, hperiod, hbounded, C, hC, herr⟩ :=
    onePrimeLowerCutoffScalar_asymptotic hp' g hg
  refine ⟨A, hA, hperiod, hbounded, C, hC, ?_⟩
  intro B h hB hh hX
  exact ⟨onePrimeLowerCutoffScalar p g (B * h), hBridge hψ hnorm B h hB hh hX,
    herr (B * h) ⟨mul_pos hB hh, hX⟩⟩

end RiemannMasullo.Isolated
