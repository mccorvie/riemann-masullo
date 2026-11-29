module

public import RiemannMasullo.Ch11_ShellStructure.Sec2b
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeTraceLimit
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The trace-density bridge for the one-prime lower cutoff -/

@[expose] public noncomputable section

open IsDedekindDomain MeasureTheory NumberField Set
open scoped FourierTransform Interval NNReal NumberField.AdeleRing SchwartzMap

namespace RiemannMasullo.Isolated

open OnePrimePW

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

/-- The complex scalar represented by the Hilbert trace of the removed
one-prime compression. -/
def onePrimeLowerCutoffTraceIs (p : ℕ) (hp : p.Prime) (B h : ℝ)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (trace : ℂ) : Prop :=
  ∃ T : nuclearEndomorphisms (Hₚ(p, hp)),
    T.val = onePrimeLowerCutoffCompression p hp B h φ ∧ hilbertTrace T = trace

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

local notation "ℋ" => Lp ℂ 2 (volume : Measure ℝ)

private theorem isNuclearOperator_comp_bounded {E F G K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]
    (T : E →L[ℂ] F) (hT : IsNuclearOperator T) (P : G →L[ℂ] E) (J : F →L[ℂ] K) :
    IsNuclearOperator (J.comp (T.comp P)) := by
  obtain ⟨c, φ, y, hc, hφ, hy, hs⟩ := (isNuclearOperator_iff_isBanachNuclear T).mp hT
  let precomp := (ContinuousLinearMap.compL ℂ G E ℂ).flip P
  refine (isNuclearOperator_iff_isBanachNuclear _).mpr ⟨c, precomp ∘ φ, J ∘ y, hc, ?_, ?_, ?_⟩
  · simpa only [map_zero] using (precomp.continuous.tendsto 0).comp hφ
  · simpa only [map_zero] using (J.continuous.tendsto 0).comp hy
  · intro x
    simpa only [precomp, Function.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, map_smul] using
      J.hasSum (hs (P x))

private theorem exists_nuclear_isometric_extension {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : nuclearEndomorphisms E) (J : E →ₗᵢ[ℂ] F) : ∃ S : nuclearEndomorphisms F,
      S.val = J.toContinuousLinearMap.comp (T.val.comp J.toContinuousLinearMap.adjoint) ∧
      hilbertTrace S = hilbertTrace T := by
  let j := J.toContinuousLinearMap
  let A := T.val.comp j.adjoint
  have hA : IsNuclearOperator A := by
    simpa only [ContinuousLinearMap.id_comp] using
      isNuclearOperator_comp_bounded T.val T.property j.adjoint (ContinuousLinearMap.id ℂ E)
  have hnj := isNuclearOperator_factor_comps j J.injective A hA
  let S : nuclearEndomorphisms F := ⟨j.comp A, hnj.2⟩
  refine ⟨S, rfl, ?_⟩
  have hAj : A.comp j = T.val := by
    change (T.val.comp j.adjoint).comp j = T.val
    rw [ContinuousLinearMap.comp_assoc, J.adjoint_comp_self]
    exact ContinuousLinearMap.comp_id _
  let K : nuclearEndomorphisms E := ⟨A.comp j, hnj.1⟩
  have hk : K = T := Subtype.ext hAj
  rw [← hk, hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
  exact (nuclearTrace_factor_comps hilbert_approximationProperty hilbert_approximationProperty
    j J.injective A hA).symm

/-- Paper: Theorem 12.4.1.1, pp. 515–517. The remaining additive chart comparison
for the rational one-prime compression at order zero and half density.
Reconstruction: The common closed frequency subspace carries the real synthesis
product and embeds isometrically into the quotient. The two ambient operators are
the extensions by zero of its compression. The expected frequency subspace is
the low band and the mean-zero boundary cell, with disjoint source windows. -/
def onePrimeLowerCutoffCoordinateComparison (p : ℕ) (hp : p.Prime)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (ψ : 𝓢(ℝ, ℂ)) : Prop :=
  tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1 →
  onePrimeLowerCutoffTestMatches p hp φ ψ →
  ∀ (B h : ℝ), 0 < B → 0 < h → B * h ≤ 1 →
    ∀ (hp' : (1 : ℝ) < (p : ℝ)) (A₀ : ℋ →L[ℂ] ℋ),
      let g := onePrimeLowerCutoffProfile ψ
      let X := B * h
      (∀ f : ℋ, ∀ᵐ x ∂(volume : Measure ℝ),
        A₀ f x = ∫ t in (p : ℝ)⁻¹..1, onePrimeDilationRow p g x t * f t) →
      let T := ((lowRawSynthesis p X).val +
        ∑' j, (normalizedShellDilation p hp' X j).comp (centeredCosineBase (p : ℝ)⁻¹)).adjoint *
        ((lowSmoothedSynthesis p X g).val + ∑' j, (normalizedShellDilation p hp' X j).comp A₀)
      ∃ (W : Submodule ℂ ℋ) (hW : IsClosed (W : Set ℋ)) (J : W →ₗᵢ[ℂ] Hₚ(p, hp)),
        letI : CompleteSpace W := hW.completeSpace_coe
        let i := W.subtypeL
        let j := J.toContinuousLinearMap
        let C := i.adjoint.comp (T.comp i)
        T = i.comp (C.comp i.adjoint) ∧
          onePrimeLowerCutoffCompression p hp B h φ = j.comp (C.comp j.adjoint)

/-- The coordinate comparison suffices for the lower-cutoff bridge. The finite
shell trace identity and the trace-norm limit are supplied by the real model. -/
theorem onePrimeLowerCutoffTraceBridge_of_coordinateComparison (p : ℕ) (hp : p.Prime)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (ψ : 𝓢(ℝ, ℂ))
    (hChart : onePrimeLowerCutoffCoordinateComparison p hp φ ψ) :
    onePrimeLowerCutoffTraceBridge p hp φ ψ := by
  intro hψ htest B h hB hh hX
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let g := onePrimeLowerCutoffProfile ψ
  obtain ⟨A₀, T, hA₀, hT, _, htrace⟩ := exists_finiteFullOnePrime_traceNorm_limit hp'
    (mul_nonneg hB.le hh.le) g (onePrimeLowerCutoffProfile_even ψ)
  obtain ⟨W, hW, J, hreal, hquot⟩ := hChart hψ htest B h hB hh hX hp' A₀.val hA₀
  let : CompleteSpace W := hW.completeSpace_coe
  let i := W.subtypeL
  let C := i.adjoint.comp (T.val.comp i)
  have hC : IsNuclearOperator C := isNuclearOperator_comp_bounded T.val T.property i i.adjoint
  let K : nuclearEndomorphisms W := ⟨C, hC⟩
  let I : W →ₗᵢ[ℂ] ℋ := ⟨W.subtype, fun _ ↦ rfl⟩
  obtain ⟨T', hT', htr'⟩ := exists_nuclear_isometric_extension K I
  obtain ⟨Q, hQ, htrQ⟩ := exists_nuclear_isometric_extension K J
  rw [← hT] at hreal hquot
  have hTT' : T = T' := Subtype.ext (hreal.trans hT'.symm)
  exact ⟨Q, hQ.trans hquot.symm, htrQ.trans (htr'.symm.trans (hTT' ▸ htrace))⟩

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
