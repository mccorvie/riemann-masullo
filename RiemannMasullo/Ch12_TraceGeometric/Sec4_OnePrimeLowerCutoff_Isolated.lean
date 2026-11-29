module

public import RiemannMasullo.Ch11_ShellStructure.Sec2b
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeFrequencySupport
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeSmoothedRows
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_OnePrimeRadialTest
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The trace-density bridge for the one-prime lower cutoff -/

@[expose] public noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped ComplexConjugate FourierTransform InnerProductSpace Interval NNReal NumberField.AdeleRing SchwartzMap Topology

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

private theorem commonFrequencyCompression_of_form {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : Submodule ℂ E) [CompleteSpace W] (J : W →ₗᵢ[ℂ] F)
    (T : E →L[ℂ] E) (Q : F →L[ℂ] F)
    (hQ : Q = (J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint).comp
      (Q.comp (J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint)))
    (hform : ∀ u v : W, ⟪J u, Q (J v)⟫_ℂ = ⟪(u : E), T (v : E)⟫_ℂ) :
    let i := W.subtypeL
    let j := J.toContinuousLinearMap
    Q = j.comp ((i.adjoint.comp (T.comp i)).comp j.adjoint) := by
  intro i j
  have h : j.adjoint.comp (Q.comp j) = i.adjoint.comp (T.comp i) := by
    ext v : 1
    apply ext_inner_left ℂ
    intro u
    change ⟪u, j.adjoint (Q (J v))⟫_ℂ = ⟪u, i.adjoint (T (v : E))⟫_ℂ
    rw [j.adjoint_inner_right, i.adjoint_inner_right]
    exact hform u v
  rw [← h]
  simpa only [ContinuousLinearMap.comp_assoc] using hQ

/-- Paper: Theorem 12.4.1.1, pp. 515–517. Comparison of matrix coefficients
on the low-band plus mean-zero boundary source is enough for the arithmetic
operator comparison. The real synthesis is already supported on this source. -/
theorem onePrimeLowerCutoffCoordinateComparison_of_frequencyForm (p : ℕ) (hp : p.Prime)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (ψ : 𝓢(ℝ, ℂ))
    (hChart : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1 →
      onePrimeLowerCutoffTestMatches p hp φ ψ →
      ∀ B h : ℝ, 0 < B → 0 < h → B * h ≤ 1 →
      ∀ (hp' : (1 : ℝ) < (p : ℝ)) (A₀ : ℋ →L[ℂ] ℋ),
        let g := onePrimeLowerCutoffProfile ψ
        let X := B * h
        (∀ f : ℋ, ∀ᵐ x ∂(volume : Measure ℝ),
          A₀ f x = ∫ t in (p : ℝ)⁻¹..1, onePrimeDilationRow p g x t * f t) →
        let T := ((lowRawSynthesis p X).val +
          ∑' j, (normalizedShellDilation p hp' X j).comp (centeredCosineBase (p : ℝ)⁻¹)).adjoint *
          ((lowSmoothedSynthesis p X g).val + ∑' j, (normalizedShellDilation p hp' X j).comp A₀)
        let W := activeFrequencySpace (p : ℝ)⁻¹
        let Q := onePrimeLowerCutoffCompression p hp B h φ
        letI : CompleteSpace W := (isClosed_activeFrequencySpace _).completeSpace_coe
        ∃ J : W →ₗᵢ[ℂ] Hₚ(p, hp),
          let P := J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint
          Q = P.comp (Q.comp P) ∧ ∀ u v : W, ⟪J u, Q (J v)⟫_ℂ = ⟪(u : ℋ), T (v : ℋ)⟫_ℂ) :
    onePrimeLowerCutoffCoordinateComparison p hp φ ψ := by
  intro hψ htest B h hB hh hX hp' A₀ g X hA₀ T
  let W := activeFrequencySpace (p : ℝ)⁻¹
  have hW : IsClosed (W : Set ℋ) := isClosed_activeFrequencySpace _
  let : CompleteSpace W := hW.completeSpace_coe
  obtain ⟨J, hQ, hform⟩ := hChart hψ htest B h hB hh hX hp' A₀ hA₀
  refine ⟨W, hW, J, ?_, ?_⟩
  · exact onePrimeRealProduct_eq_frequencyCompression hp' X g A₀ hA₀
  · exact commonFrequencyCompression_of_form W J T _ hQ hform

/-- The actual closed radial Paley–Wiener level at the specified bandwidth. -/
def onePrimeLowerCutoffInvariantLevel (p : ℕ) (hp : p.Prime) (B : ℝ) : Submodule ℂ (Hₚ(p, hp)) :=
  sLocalInvariantPWSobolev (F := ℚ) (S := Sₚ(p, hp)) (s := 0) le_rfl
    (a := 1 / 2) (by norm_num) 1 B

local notation "cₚ(" p ", " hp ")" => ((sLocalNormOneQuotientMeasure ℚ (Sₚ(p, hp))).real univ)

/-- The raw frequency isometry and its radial finite-shell approximants at
one bandwidth. -/
structure OnePrimeLowerCutoffRawChartAt (p : ℕ) (hp : p.Prime) (B : ℝ) where
  isometry : activeFrequencySpace (p : ℝ)⁻¹ →ₗᵢ[ℂ] Hₚ(p, hp)
  truncation : ℕ → activeFrequencySpace (p : ℝ)⁻¹ → Hₚ(p, hp)
  projection :
    let V := onePrimeLowerCutoffInvariantLevel p hp B
    letI : CompleteSpace (activeFrequencySpace (p : ℝ)⁻¹) := (isClosed_activeFrequencySpace _).completeSpace_coe
    letI : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    isometry.toContinuousLinearMap.comp isometry.toContinuousLinearMap.adjoint = V.starProjection
  tendsto_truncation : ∀ u, Tendsto (fun n ↦ truncation n u) atTop (𝓝 (isometry u))
  truncation_apply_ae : ∀ n u, (truncation n u : Jₚ(p, hp) → ℂ) =ᵐ[μₚ(p, hp)] fun x ↦
    (Real.sqrt (Nₚ(p, hp) x) : ℂ) * ((Real.sqrt (B / cₚ(p, hp)) : ℝ) : ℂ) *
      finiteRealSynthesis p n (u : ℋ) (B * Nₚ(p, hp) x)

/-- Paper: Theorem 12.4.1.1, pp. 515–517. The remaining one-prime theta
frequency chart can be stated using only the raw synthesis. The isometry maps
onto the actual invariant level. Its representatives are limits of the
explicit radial finite-shell syntheses, with bandwidth and half-density
normalization. The assertion is independent of the test and cutoff radius. -/
def onePrimeLowerCutoffRawChart (p : ℕ) (hp : p.Prime) : Prop :=
  ∀ B : ℝ, 0 < B → Nonempty (OnePrimeLowerCutoffRawChartAt p hp B)

private theorem cutoff_scaled_setIntegral {B h c : ℝ} (hB : 0 < B) (hh : 0 < h) (hc : 0 < c)
    (q r : ℝ → ℂ) :
    (c : ℂ) * (∫ t in Ioc (0 : ℝ) h,
      conj ((Real.sqrt (B / c) : ℂ) * q (B * t)) * ((Real.sqrt (B / c) : ℂ) * r (B * t))) =
      ∫ x in Ioc (0 : ℝ) (B * h), conj (q x) * r x := by
  let F (x : ℝ) := conj (q x) * r x
  have hk : ((Real.sqrt (B / c) : ℝ) : ℂ) ^ 2 = ((B / c : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hB.le hc.le)]
  have hpoint (t : ℝ) :
      conj ((Real.sqrt (B / c) : ℂ) * q (B * t)) * ((Real.sqrt (B / c) : ℂ) * r (B * t)) =
        ((B / c : ℝ) : ℂ) * F (B * t) := by
    rw [map_mul, Complex.conj_ofReal, ← hk]
    unfold F
    ring
  simp_rw [hpoint, integral_const_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hc.ne',
    ← intervalIntegral.integral_of_le hh.le, ← intervalIntegral.integral_of_le (mul_nonneg hB.le hh.le),
    ← Complex.real_smul]
  simpa only [mul_zero] using intervalIntegral.smul_integral_comp_mul_left (f := F) (a := 0) (b := h) B

private theorem onePrimeCutoffTest_inner_finite (p : ℕ) (hp : p.Prime)
    (hp' : (1 : ℝ) < (p : ℝ)) (B h : ℝ) (hB : 0 < B) (hh : 0 < h)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (ψ : 𝓢(ℝ, ℂ))
    (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Ioo (0 : ℝ) 1) (htest : onePrimeLowerCutoffTestMatches p hp φ ψ)
    (hm : Measurable ({x : Jₚ(p, hp) | Nₚ(p, hp) x ≤ h}.indicator (fun _ ↦ (1 : ℝ))))
    (hb : ∀ x : Jₚ(p, hp), |{y : Jₚ(p, hp) | Nₚ(p, hp) y ≤ h}.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1)
    (n : ℕ) (f k : ℋ) (u v : Hₚ(p, hp))
    (hu : (u : Jₚ(p, hp) → ℂ) =ᵐ[μₚ(p, hp)] fun x ↦
      (Real.sqrt (Nₚ(p, hp) x) : ℂ) * ((Real.sqrt (B / cₚ(p, hp)) : ℝ) : ℂ) *
        finiteRealSynthesis p n f (B * Nₚ(p, hp) x))
    (hv : (v : Jₚ(p, hp) → ℂ) =ᵐ[μₚ(p, hp)] fun x ↦
      (Real.sqrt (Nₚ(p, hp) x) : ℂ) * ((Real.sqrt (B / cₚ(p, hp)) : ℝ) : ℂ) *
        finiteRealSynthesis p n k (B * Nₚ(p, hp) x)) :
    ⟪u, lpCutoffMultiplier (νₚ(p, hp)) _ hm hb
      (hardySobolevTestAction (μₚ(p, hp)) (mₚ(p, hp)) 0 0 0 le_rfl le_rfl φ v)⟫_ℂ =
      ⟪f, (finiteFullOnePrimeProduct (p : ℝ) (B * h) (onePrimeLowerCutoffProfile ψ) n).val k⟫_ℂ := by
  let d : ℂ := ↑(Real.sqrt (B / cₚ(p, hp)))
  let q (w : ℋ) (t : ℝ) := d * finiteRealSynthesis p n w (B * t)
  have hq (w : ℋ) : Measurable (q w) := measurable_const.mul
    ((measurable_finiteRealSynthesis p n w).comp (measurable_const.mul measurable_id))
  have hqu : (u : Jₚ(p, hp) → ℂ) =ᵐ[μₚ(p, hp)] fun x ↦ (Real.sqrt (Nₚ(p, hp) x) : ℂ) * q f (Nₚ(p, hp) x) := by
    simpa only [q, d, mul_assoc] using hu
  have hqv : (v : Jₚ(p, hp) → ℂ) =ᵐ[μₚ(p, hp)] fun x ↦ (Real.sqrt (Nₚ(p, hp) x) : ℂ) * q k (Nₚ(p, hp) x) := by
    simpa only [q, d, mul_assoc] using hv
  rw [sLocal_halfDensity_cutoffTest_inner_eq (F := ℚ) (S := Sₚ(p, hp)) φ ψ (q f) (q k)
    ψ.continuous.measurable (hq f) (hq k) u v hqu hqv htest h hm hb, inner_finiteFullOnePrimeProduct hp']
  have hrun (t : ℝ) : (∫ δ in Ioi (0 : ℝ), ψ δ * q k (t * δ)) =
      d * finiteSmoothedSynthesis p (onePrimeLowerCutoffProfile ψ) n k (B * t) := by
    rw [integral_reciprocalTest_eq_window ψ hψ, ← integral_finiteRealSynthesis_eq_smoothed hp' ψ hψ,
      ← integral_const_mul]
    apply integral_congr_ae (.of_forall fun δ ↦ ?_)
    simp only [q, ← mul_assoc B t δ, mul_left_comm (ψ δ) d]
  simp_rw [hrun]
  exact cutoff_scaled_setIntegral hB hh (sLocal_normOneMass_pos (F := ℚ) (S := Sₚ(p, hp))) _ _

/-- Compressed matrix coefficients can be compared on strongly convergent
radial approximants when the real finite operators converge in operator norm. -/
private theorem inner_eq_of_finite_approximants {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L : F →L[ℂ] F) (T : E →L[ℂ] E) (Tn : ℕ → E →L[ℂ] E)
    {u v : F} {un vn : ℕ → F} (hu : Tendsto un atTop (𝓝 u)) (hv : Tendsto vn atTop (𝓝 v))
    (ht : Tendsto Tn atTop (𝓝 T)) (f k : E)
    (h : ∀ n, ⟪un n, L (vn n)⟫_ℂ = ⟪f, Tn n k⟫_ℂ) : ⟪u, L v⟫_ℂ = ⟪f, T k⟫_ℂ := by
  have hreal : Tendsto (fun n ↦ ⟪f, Tn n k⟫_ℂ) atTop (𝓝 ⟪f, T k⟫_ℂ) :=
    tendsto_const_nhds.inner (((ContinuousLinearMap.apply ℂ E k).continuous.tendsto T).comp ht)
  have hquot : Tendsto (fun n ↦ ⟪un n, L (vn n)⟫_ℂ) atTop (𝓝 ⟪u, L v⟫_ℂ) :=
    hu.inner ((L.continuous.tendsto v).comp hv)
  exact tendsto_nhds_unique hquot (hreal.congr fun n ↦ (h n).symm)

private theorem isometricCompression_invariance {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : E →ₗᵢ[ℂ] F) (L : F →L[ℂ] F) :
    let j := J.toContinuousLinearMap
    let P := j.comp j.adjoint
    let Q := P.comp (L.comp P)
    Q = P.comp (Q.comp P) ∧ ∀ u v : E, ⟪J u, Q (J v)⟫_ℂ = ⟪J u, L (J v)⟫_ℂ := by
  intro j P Q
  have hPj (u : E) : P (J u) = J u := by
    change j (j.adjoint (j u)) = j u
    have h : j.adjoint (j u) = u := congrArg (fun K : E →L[ℂ] E ↦ K u) J.adjoint_comp_self
    exact congrArg j h
  have hPP (w : F) : P (P w) = P w := hPj (j.adjoint w)
  have hPadj : P.adjoint = P := by simp [P, ContinuousLinearMap.adjoint_comp]
  constructor
  · ext w : 1
    change P (L (P w)) = P (P (L (P (P w))))
    rw [hPP, hPP]
  · intro u v
    change ⟪J u, P (L (P (J v)))⟫_ℂ = _
    rw [hPj v, ← P.adjoint_inner_left, hPadj, hPj u]

private theorem tendsto_finiteFullOnePrimeProduct_val {p X : ℝ} (hp : 1 < p) (hX : 0 ≤ X)
    (g : 𝓢(ℝ, ℂ)) (hg : Function.Even g) (A : ℋ →L[ℂ] ℋ)
    (hA : ∀ f : ℋ, ∀ᵐ x ∂(volume : Measure ℝ), A f x = ∫ t in p⁻¹..1, onePrimeDilationRow p g x t * f t) :
    let T := ((lowRawSynthesis p X).val +
      ∑' j, (normalizedShellDilation p hp X j).comp (centeredCosineBase p⁻¹)).adjoint *
      ((lowSmoothedSynthesis p X g).val + ∑' j, (normalizedShellDilation p hp X j).comp A)
    Tendsto (fun n ↦ (finiteFullOnePrimeProduct p X g n).val) atTop (𝓝 T) := by
  intro T
  obtain ⟨A₁, T₁, hA₁, hT₁, hlim, _⟩ := exists_finiteFullOnePrime_traceNorm_limit hp hX g hg
  have hAeq : A₁.val = A := by
    ext f : 1
    apply Lp.ext
    filter_upwards [hA₁ f, hA f] with x hx hy
    exact hx.trans hy.symm
  have hT : T₁.val = T := by simpa only [T, hAeq] using hT₁
  rw [← hT]
  exact tendsto_nuclear_val_of_traceNorm_sub _ _ hlim

/-- Paper: Theorem 12.4.1.1, pp. 515–517. A raw one-prime theta chart
implies the complete operator comparison. The normalized quotient action is
computed on finite syntheses, then transported to the closed invariant level. -/
theorem onePrimeLowerCutoffCoordinateComparison_of_rawChart (p : ℕ) (hp : p.Prime)
    (φ : BruhatCompactSupport (Jₚ(p, hp))) (ψ : 𝓢(ℝ, ℂ))
    (hRaw : onePrimeLowerCutoffRawChart p hp) : onePrimeLowerCutoffCoordinateComparison p hp φ ψ := by
  refine onePrimeLowerCutoffCoordinateComparison_of_frequencyForm p hp φ ψ ?_
  intro hψ htest B h hB hh _ hp' A₀ g X hA₀ T W Q
  let chart : OnePrimeLowerCutoffRawChartAt p hp B := Classical.choice (hRaw B hB)
  let J := chart.isometry
  let U := chart.truncation
  have hJ := chart.projection
  have hU := chart.tendsto_truncation
  have hUae := chart.truncation_apply_ae
  let : CompleteSpace W := (isClosed_activeFrequencySpace _).completeSpace_coe
  let j := J.toContinuousLinearMap
  let P := j.comp j.adjoint
  let ρ : Jₚ(p, hp) → ℝ := {x | Nₚ(p, hp) x ≤ h}.indicator (fun _ ↦ 1)
  have hN : Continuous (Nₚ(p, hp)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (mₚ(p, hp)).continuous)
  have hm : Measurable ρ := measurable_const.indicator (measurableSet_le hN.measurable measurable_const)
  have hb (x : Jₚ(p, hp)) : |ρ x| ≤ 1 := by
    by_cases hx : Nₚ(p, hp) x ≤ h <;> simp [ρ, hx]
  let L := (lpCutoffMultiplier (νₚ(p, hp)) ρ hm hb).comp
    (hardySobolevTestAction (μₚ(p, hp)) (mₚ(p, hp)) 0 0 0 le_rfl le_rfl φ)
  have hQ : Q = P.comp (L.comp P) := by
    change onePrimeLowerCutoffCompression p hp B h φ = _
    change _ = (J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint).comp
      (L.comp (J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint))
    rw [hJ]
    rfl
  have hproj := isometricCompression_invariance J L
  refine ⟨J, ?_, ?_⟩
  · change Q = P.comp (Q.comp P)
    rw [hQ]
    exact hproj.1
  · intro u v
    have hQform : ⟪J u, Q (J v)⟫_ℂ = ⟪J u, L (J v)⟫_ℂ := by
      rw [hQ]
      exact hproj.2 u v
    rw [hQform]
    have ht : Tendsto (fun n ↦ (finiteFullOnePrimeProduct (p : ℝ) X g n).val) atTop (𝓝 T) :=
      tendsto_finiteFullOnePrimeProduct_val hp' (mul_nonneg hB.le hh.le) g
        (onePrimeLowerCutoffProfile_even ψ) A₀ hA₀
    exact inner_eq_of_finite_approximants L T _ (hU u) (hU v) ht (u : ℋ) (v : ℋ) (fun n ↦
      onePrimeCutoffTest_inner_finite p hp hp' B h hB hh φ ψ hψ htest hm hb n
        (u : ℋ) (v : ℋ) (U n u) (U n v) (hUae n u) (hUae n v))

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
