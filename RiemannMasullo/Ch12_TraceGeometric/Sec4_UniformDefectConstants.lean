module

public import RiemannMasullo.Ch03_IdelicZeta.Sec3_RhoGrowthUniform
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPhaseDecay
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_DefectRowColumnBounds
import RiemannMasullo.ForMathlib.Analysis.Distribution.FourierMultiplierDecay
import RiemannMasullo.ForMathlib.Analysis.Fourier.RpowSymbolMoments
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Constants of the projection defect, uniform in the angular type

Row B4 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354). The explicit defect bound B1
(`norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor`) needs, for the kernels
`Hᵢ = M(χ) uᵢ` of the flat factorization (`exists_sLocalFullReflected_flatFactorization_angular`),
a decay constant `Dᵢ` with `‖Hᵢ t‖ ≤ Dᵢ (1 + |t|) ^ (-K₀)`. Here `M(χ)` is the Fourier multiplier
by the Tate phase of the character `χ` extending the type, and the kernels `uᵢ` do not depend on
the type.

* `exists_norm_fourierMultiplier_criticalPhase_le_uniform`. For every order `K` there are `C` and
  a Schwartz seminorm `q` (of the Fourier transform) such that
  `‖M(χ) u t‖ ≤ C (1 + R) ^ (d/2) q(u) (1 + |t|) ^ (-K)` for all characters `χ` whose finite parts
  are unramified twists of a fixed finite family and whose archimedean parameters are at most `R`,
  `d` the number of infinite places. It combines the uniform bound B3 on the derivatives of the
  Tate phase (`exists_norm_iteratedDeriv_criticalPhase_le_uniform`) with the decay of Fourier
  multipliers with explicit constants (`norm_fourierMultiplierCLM_apply_le`).
* `exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le_uniform`. The row constant `Cr` of
  B1 for the rows `R J* Lf (U* φ_u)`, `φ_u(y) = b(y) conj(ψ(u - y))`:
  `‖R J* Lf (U* φ_u)‖² ≤ C (1 + R)^{1/2} M² (1 + u²)^{-(s+2)/2}` whenever `ψ` vanishes outside
  `[-L, L]` and `‖ψ‖, ‖ψ'‖ ≤ M`, uniformly over the same characters, the centres `u` and the
  cutoffs `b` with `|b| ≤ 1` and `∫ |b'| ≤ 1`. It reruns the row bounds of
  `Sec4_DefectRowColumnBounds` with the constants tracked, using the phase bound with exponent
  `1/4` (`exists_norm_iteratedDeriv_criticalPhase_le_uniform_rpow`) and the moment bound
  `eLpNorm_pow_mul_le_of_rpowSymbol`. The form for any bound `A (1 + |ξ|)^{1/4}` on the phase
  derivatives is `sq_norm_complement_inclusion_adjoint_reflectedRow_le_of_phase`.
-/

@[expose] public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing FourierTransform SchwartzMap Topology

namespace RiemannMasullo

section UniformKernelDecay

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "m∞(" w ")" => ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
  (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ)
local notation "m𝔭(" v ")" => (Units.map nnNormHom.toMonoidHom :
  (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
local notation "h𝔭(" v ")" => continuous_finiteLocalModule v
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ ((circleToComplex).comp χ)
local notation "chart𝔭[" v "," χ "]" =>
  quasiCharacterNormTwist m𝔭(v) h𝔭(v) ((circleToComplex).comp χ)
local notation "realModel(" hw ")" => InfinitePlace.Completion.ringEquivRealOfIsReal hw
local notation "complexModel(" hw ")" => InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
local notation "realShape[" hw "," c "," z "," a "]" => (∀ x : ℝˣ,
  c (Units.map (realModel(hw)).symm.toMonoidHom x) =
    (‖(x : ℝ)‖ : ℂ) ^ (z : ℂ) * (if 0 < (x : ℝ) then 1 else (-1 : ℂ)) ^ (a : Fin 2).val)
local notation "complexShape[" hw "," c "," z "," r "]" => (∀ x : ℂˣ,
  c (Units.map (complexModel(hw)).symm.toMonoidHom x) =
    ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z : ℂ) * ((x : ℂ) / (‖(x : ℂ)‖ : ℂ)) ^ (r : ℤ))
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * I))
local notation "M(" χ ")" => SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))

/-- `1 + R + |ξ| ≤ (1 + R) (1 + |ξ|)`, raised to a nonnegative power. -/
private theorem one_add_add_rpow_le {R ξ e : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e) :
    (1 + R + |ξ|) ^ e ≤ (1 + R) ^ e * (1 + |ξ|) ^ e := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ he
  nlinarith [abs_nonneg ξ]

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519.
Decay of the phase multiplier of a fixed kernel, uniformly in the character (row B4 of #7354).
Let `Φfin v` be a finite set of unitary characters of the units of the completion at each
`v ∈ S`, and `K : ℕ`. There are `C ≥ 0` and `k : ℕ` such that for every unitary character `χ` of
`Jₛ` and every `R ≥ 0` satisfying the hypotheses of
`exists_norm_iteratedDeriv_criticalPhase_le_uniform` (finite parts unramified twists of members of
`Φfin`, archimedean parameters at most `R`), every Schwartz function `u` and every `t`,
`‖M(χ) u t‖ ≤ C (1 + R) ^ (d/2) q(u) (1 + |t|) ^ (-K)`, where `M(χ)` is the Fourier multiplier
by the Tate phase on the critical line, `d` is the number of infinite places and `q(u)` is the
supremum of the Schwartz seminorms of order at most `(k, K)` of `𝓕 u`.
Reconstruction: the paper does not bound the kernels of the projection defect; this is the decay
constant `D` of the explicit defect bound for the kernels `M(χ) uᵢ` of the radial split, with its
dependence on the character. -/
theorem exists_norm_fourierMultiplier_criticalPhase_le_uniform
    (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) (K : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ (u : 𝓢(ℝ, ℂ)) (t : ℝ),
        ‖M(χ) u t‖ ≤ C * (1 + R) ^ ((Fintype.card (InfinitePlace F) : ℝ) / 2) *
          (Finset.Iic (k, K)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) (𝓕 u) *
            (1 + |t|) ^ (-(K : ℝ)) := by
  set e : ℝ := (Fintype.card (InfinitePlace F) : ℝ) / 2 with he
  have he0 : 0 ≤ e := by positivity
  choose Cj hCj0 hCj using fun j : ℕ ↦ exists_norm_iteratedDeriv_criticalPhase_le_uniform Φfin j
  set A₀ : ℝ := ∑ j ∈ Finset.range (K + 1), Cj j with hA₀
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun j _ ↦ hCj0 j
  obtain ⟨C, k, hC, hdec⟩ := norm_fourierMultiplierCLM_apply_le K e
  refine ⟨C * A₀, k, mul_nonneg hC hA₀0, fun χ R hR hfin hreal hcplx u t ↦ ?_⟩
  have hb : ∀ j ≤ K, ∀ ξ, ‖iteratedDeriv j (phase(χ)) ξ‖ ≤ (A₀ * (1 + R) ^ e) * (1 + |ξ|) ^ e := by
    intro j hj ξ
    have hCjA : Cj j ≤ A₀ := Finset.single_le_sum (f := Cj) (fun i _ ↦ hCj0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    calc ‖iteratedDeriv j (phase(χ)) ξ‖ ≤ Cj j * (1 + R + |ξ|) ^ e :=
          hCj j χ R hR hfin hreal hcplx ξ
      _ ≤ A₀ * ((1 + R) ^ e * (1 + |ξ|) ^ e) :=
          mul_le_mul hCjA (one_add_add_rpow_le hR he0) (by positivity) hA₀0
      _ = (A₀ * (1 + R) ^ e) * (1 + |ξ|) ^ e := by ring
  refine (hdec (phase(χ)) (hasTemperateGrowth_criticalPhase χ) _ hb u t).trans_eq ?_
  ring

/-! ### Row constants uniform in the character -/

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "dη" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "FlatW(" s ")" => Lp ℂ 2 (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)

/-- A copy of the private `reflected_ae_eq_of_schwartz_pairing` of `Sec4_ReflectedPhaseDecay`. -/
private theorem ae_eq_of_schwartz_pairing_row {f : ℝ → ℂ} (hf : Continuous f) {u : FlatL2}
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ t, φ t * f t) = ∫ t, φ t * u t) : f =ᵐ[volume] (u : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable
    ((Lp.memLp u).locallyIntegrable one_le_two)
  intro g hg hc
  let gC : ℝ → ℂ := ofRealCLM ∘ g
  have hcC : HasCompactSupport gC := hc.comp_left rfl
  exact h (hcC.toSchwartzMap (ofRealCLM.contDiff.comp hg))

/-- A copy of the first half of the private `reflected_fourier_L2_ae` of
`Sec4_ReflectedPhaseDecay`: the Fourier integral of an integrable square-integrable function
represents its `L²` Fourier transform. -/
private theorem fourier_ae_eq_fourier_toLp_row {g : ℝ → ℂ} (h₁ : Integrable g)
    (h₂ : MemLp g 2) : 𝓕 g =ᵐ[volume] (𝓕 (h₂.toLp g) : FlatL2) := by
  apply ae_eq_of_schwartz_pairing_row
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h₁)
  intro φ
  have hd := congrArg (fun D : 𝓢'(ℝ, ℂ) ↦ D φ) (Lp.fourier_toTemperedDistribution_eq (h₂.toLp g))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at hd
  rw [← hd]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner h₁ φ.integrable
  rw [flip_innerₗ] at h
  simp only [smul_eq_mul] at h
  calc _ = ∫ t, (𝓕 g) t * φ t := by simp_rw [mul_comm (φ _)]; rfl
    _ = ∫ t, g t * 𝓕 (φ : ℝ → ℂ) t := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with t ht
      rw [ht, mul_comm, SchwartzMap.fourier_coe]

/-- A copy of the private `integrable_sq_norm_and_integral_le_of_eLpNorm_le` of
`Sec4_DefectRowColumnBounds`. -/
private theorem integrable_sq_norm_and_integral_le_row {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hle : eLpNorm f 2 volume ≤ C) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) ∧ ∫ x, ‖f x‖ ^ 2 ≤ C.toReal ^ 2 := by
  have hmem : MemLp f 2 volume := hle.trans_lt hC.lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hf).mp hmem, ?_⟩
  have h1 : ‖hmem.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), hx]
  rw [← h1, Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hC (le_of_eq_of_le rfl hle)) 2

/-- A copy of the private `ae_of_ae_zero_order` of `Sec4_DefectRowColumnBounds`. -/
private theorem ae_of_ae_zero_order_row {s : ℝ} {P : Jₛ → Prop} (h : ∀ᵐ q ∂ν(0), P q) :
    ∀ᵐ q ∂ν(s), P q := by
  have e : ν(0) = μJ := by simp [intervalSobolevMeasure, intervalSobolevDensity_zero_zero]
  rw [e] at h
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- A copy of the private `quasiMeasurePreserving_logNorm_defect` of
`Sec4_DefectRowColumnBounds`. -/
private theorem quasiMeasurePreserving_logNorm_row (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (s : ℝ) :
    QuasiMeasurePreserving ℓ ν(s) (volume : Measure ℝ) := by
  have : OpensMeasurableSpace Jₛ := ⟨le_of_eq rfl⟩
  have hm : Measurable (ℓ : Jₛ → ℝ) := Real.measurable_log.comp (NNReal.continuous_coe.comp
    (Units.continuous_val.comp (continuousSIdeleQuotientNorm F S).continuous)).measurable
  have hμ : QuasiMeasurePreserving ℓ μJ (volume : Measure ℝ) := by
    refine ⟨hm.aemeasurable, ?_⟩
    rw [sLocalLogNorm_map_tamagawa τ hτ]
    exact Measure.smul_absolutelyContinuous
  exact hμ.mono_left (withDensity_absolutelyContinuous _ _)

/-- A function vanishing outside `[-L, L]` and bounded by `M` has `∫ ‖f‖ ≤ 2 L M`. -/
private theorem integral_norm_le_of_vanish_row {f : ℝ → ℂ} (hf : Integrable f) {L M : ℝ}
    (hL : 0 ≤ L) (hM : ∀ y, ‖f y‖ ≤ M) (h0 : ∀ y, L < |y| → f y = 0) :
    ∫ y, ‖f y‖ ≤ 2 * L * M := by
  have hle (y : ℝ) : ‖f y‖ ≤ (Icc (-L) L).indicator (fun _ ↦ M) y := by
    by_cases hy : y ∈ Icc (-L) L
    · rw [indicator_of_mem hy]
      exact hM y
    · rw [indicator_of_notMem hy, h0 y (lt_of_not_ge fun h ↦ hy (abs_le.mp h)), norm_zero]
  refine (integral_mono hf.norm (continuous_const.integrableOn_Icc.integrable_indicator
    measurableSet_Icc) hle).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul]
  ring

/-- The fixed factors `kᵢ(y) = yⁱ conj ψ(-y)` of the recentred rows. If `ψ` is continuously
differentiable, vanishes outside `[-L, L]` and `‖ψ‖, ‖ψ'‖ ≤ M`, then `kᵢ` is continuously
differentiable with compact support, `‖kᵢ‖ ≤ (1 + L)ⁱ M`, and
`∫ ‖kᵢ‖ + ((1 + L)ⁱ M + ∫ ‖kᵢ'‖) ≤ (4 L + 2) (i + 1) (1 + L)ⁱ M`. -/
private theorem rowKernel_bounds_row {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) {L M : ℝ} (hL : 0 ≤ L)
    (hψL : ∀ x, L < |x| → ψ x = 0) (hM : ∀ x, ‖ψ x‖ ≤ M) (hM' : ∀ x, ‖deriv ψ x‖ ≤ M)
    (i : ℕ) :
    ContDiff ℝ 1 (fun y : ℝ ↦ y ^ i • star (ψ (-y))) ∧
      HasCompactSupport (fun y : ℝ ↦ y ^ i • star (ψ (-y))) ∧
      (∀ y, ‖(fun y : ℝ ↦ y ^ i • star (ψ (-y))) y‖ ≤ (1 + L) ^ i * M) ∧
      (∫ y, ‖y ^ i • star (ψ (-y))‖) + ((1 + L) ^ i * M +
        ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • star (ψ (-y))) y‖) ≤
        (4 * L + 2) * (i + 1) * (1 + L) ^ i * M := by
  set k : ℝ → ℂ := fun y ↦ y ^ i • star (ψ (-y)) with hk
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hk0 (y : ℝ) (hy : L < |y|) : k y = 0 := by
    simp [hk, hψL (-y) (by rwa [abs_neg])]
  have hkd : ContDiff ℝ 1 k :=
    (contDiff_id.pow i).smul (Complex.conjCLE.contDiff.comp (hψ.comp contDiff_neg))
  have hkc : HasCompactSupport k := HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L))
    fun y hy ↦ hk0 y (lt_of_not_ge fun h ↦ hy (abs_le.mp h))
  have hpow (y : ℝ) (hy : |y| ≤ L) (n : ℕ) (hn : n ≤ i) : |y| ^ n ≤ (1 + L) ^ i :=
    (pow_le_pow_left₀ (abs_nonneg y) (by linarith) n).trans
      (pow_le_pow_right₀ (by linarith) hn)
  have hsup (y : ℝ) : ‖k y‖ ≤ (1 + L) ^ i * M := by
    by_cases hy : L < |y|
    · rw [hk0 y hy, norm_zero]
      positivity
    · rw [hk, norm_smul, norm_pow, Real.norm_eq_abs, norm_star]
      exact mul_le_mul (hpow y (not_lt.mp hy) i le_rfl) (hM _) (norm_nonneg _) (by positivity)
  have hdsup (y : ℝ) : ‖deriv k y‖ ≤ (i + 1) * ((1 + L) ^ i * M) := by
    by_cases hy : L < |y|
    · have hev : k =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        exact hk0 z hz
      rw [hev.deriv_eq, deriv_const, norm_zero]
      positivity
    · have hy' : |y| ≤ L := not_lt.mp hy
      have hg : HasDerivAt (fun y : ℝ ↦ star (ψ (-y))) (star ((-1 : ℝ) • deriv ψ (-y))) y :=
        (((hψ.differentiable one_ne_zero) (-y)).hasDerivAt.scomp y (hasDerivAt_neg y)).star
      have hd : HasDerivAt k (y ^ i • star ((-1 : ℝ) • deriv ψ (-y)) +
          ((i : ℝ) * y ^ (i - 1)) • star (ψ (-y))) y := (hasDerivAt_pow i y).smul hg
      rw [hd.deriv]
      have e1 : ‖y ^ i • star ((-1 : ℝ) • deriv ψ (-y))‖ = |y| ^ i * ‖deriv ψ (-y)‖ := by
        rw [norm_smul, norm_star, norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
          abs_neg, abs_one, one_mul]
      have e2 : ‖((i : ℝ) * y ^ (i - 1)) • star (ψ (-y))‖ = i * |y| ^ (i - 1) * ‖ψ (-y)‖ := by
        rw [norm_smul, norm_star, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
      refine (norm_add_le _ _).trans ?_
      rw [e1, e2]
      have h1 := mul_le_mul (hpow y hy' i le_rfl) (hM' (-y)) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hpow y hy' (i - 1) (Nat.sub_le i 1))
        (Nat.cast_nonneg i)) (hM (-y)) (norm_nonneg _) (by positivity)
      nlinarith
  have hkint : Integrable k := hkd.continuous.integrable_of_hasCompactSupport hkc
  have hdkint : Integrable (deriv k) :=
    (hkd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hkc.deriv
  have hdk0 (y : ℝ) (hy : L < |y|) : deriv k y = 0 := by
    have hev : k =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
      exact hk0 z hz
    rw [hev.deriv_eq, deriv_const]
  have hI₁ := integral_norm_le_of_vanish_row hkint hL hsup hk0
  have hI₂ := integral_norm_le_of_vanish_row hdkint hL hdsup hdk0
  refine ⟨hkd, hkc, hsup, ?_⟩
  set c : ℝ := (1 + L) ^ i * M with hc
  have hc0 : 0 ≤ c := by positivity
  refine (add_le_add hI₁ (add_le_add le_rfl hI₂)).trans (sub_nonneg.mp ?_)
  have e : (4 * L + 2) * (i + 1) * (1 + L) ^ i * M - (2 * L * c + (c + 2 * L * ((i + 1) * c))) =
      c * (2 * L * i + 2 * i + 1) := by rw [hc]; ring
  rw [e]
  positivity

/-- A copy of the private `exists_rowProduct_bound` of `Sec4_ReflectedRowBounds`, with the bound
explicit in a bound `K` of `k`. -/
private theorem rowProduct_bound_row {k : ℝ → ℂ} (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) {K : ℝ} (hK : ∀ y, ‖k y‖ ≤ K) (u : ℝ) (b : ℝ → ℂ)
    (hb : Differentiable ℝ b) (hb1 : ∀ y, ‖b y‖ ≤ 1) (hbi : Integrable (deriv b))
    (hbV : (∫ y, ‖deriv b y‖) ≤ 1) :
    Integrable (fun y ↦ b (y + u) * k y) ∧ Differentiable ℝ (fun y ↦ b (y + u) * k y) ∧
      Integrable (deriv fun y ↦ b (y + u) * k y) ∧
      (∫ y, ‖b (y + u) * k y‖) + (∫ y, ‖deriv (fun y ↦ b (y + u) * k y) y‖) ≤
        (∫ y, ‖k y‖) + (K + ∫ y, ‖deriv k y‖) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hkint : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hdkc : Continuous (deriv k) := hk.continuous_deriv le_rfl
  have hdkint : Integrable (deriv k) := hdkc.integrable_of_hasCompactSupport hkc.deriv
  have hkd : Differentiable ℝ k := hk.differentiable one_ne_zero
  have hbu : Continuous fun y ↦ b (y + u) := hb.continuous.comp (continuous_id.add continuous_const)
  have hderiv (y : ℝ) : HasDerivAt (fun y ↦ b (y + u) * k y)
      (deriv b (y + u) * k y + b (y + u) * deriv k y) y :=
    ((hb (y + u)).hasDerivAt.comp_add_const y u).mul (hkd y).hasDerivAt
  have hderiv_eq : (deriv fun y ↦ b (y + u) * k y) =
      fun y ↦ deriv b (y + u) * k y + b (y + u) * deriv k y :=
    funext fun y ↦ (hderiv y).deriv
  have hgint : Integrable (fun y ↦ b (y + u) * k y) :=
    hkint.norm.mono' (hbu.mul hk.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _))
  have hbiu : Integrable (fun y ↦ deriv b (y + u)) := hbi.comp_add_right u
  have h₁ : Integrable (fun y ↦ deriv b (y + u) * k y) :=
    (hbiu.norm.const_mul K).mono' (hbiu.aestronglyMeasurable.mul hk.continuous.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_mul, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _))
  have h₂ : Integrable (fun y ↦ b (y + u) * deriv k y) :=
    hdkint.norm.mono' (hbu.mul hdkc).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _))
  have hdgint : Integrable (deriv fun y ↦ b (y + u) * k y) := by
    rw [hderiv_eq]
    exact h₁.add h₂
  refine ⟨hgint, fun y ↦ (hderiv y).differentiableAt, hdgint, ?_⟩
  have hI₁ : (∫ y, ‖b (y + u) * k y‖) ≤ ∫ y, ‖k y‖ :=
    integral_mono hgint.norm hkint.norm fun y ↦ by
      simp only
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _)
  have hI₂ : (∫ y, ‖deriv (fun y ↦ b (y + u) * k y) y‖) ≤
      ∫ y, (K * ‖deriv b (y + u)‖ + ‖deriv k y‖) := by
    refine integral_mono hdgint.norm ((hbiu.norm.const_mul K).add hdkint.norm) fun y ↦ ?_
    simp only
    rw [hderiv_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 _)
  have hI₃ : (∫ y, (K * ‖deriv b (y + u)‖ + ‖deriv k y‖)) =
      K * (∫ y, ‖deriv b y‖) + ∫ y, ‖deriv k y‖ := by
    rw [integral_add (hbiu.norm.const_mul K) hdkint.norm, integral_const_mul,
      integral_add_right_eq_self (μ := volume) (fun y ↦ ‖deriv b y‖) u]
  have hI₄ : K * (∫ y, ‖deriv b y‖) ≤ K := mul_le_of_le_one_right hK0 hbV
  linarith

/-- Centred moments of `U* φ` with the constant linear in a bound `A (1 + |ξ|)^{1/4}` on the
derivatives of the phase: `reflected_symm_exists_eLpNorm_centred_pow_mul_le` with the constant
tracked, from `eLpNorm_pow_mul_le_of_rpowSymbol`. -/
private theorem eLpNorm_centred_pow_mul_reflected_symm_le_row (j : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (χ : PontryaginDual Jₛ) (A : ℝ),
      (∀ k ≤ j, ∀ ξ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤ A * (1 + |ξ|) ^ (1 / 4 : ℝ)) →
      ∀ (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2), (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) →
      ∀ (u : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume),
      (∀ i ≤ j, Integrable (fun y : ℝ ↦ y ^ i • φ (y + u))) →
      (∀ i ≤ j, Differentiable ℝ (fun y : ℝ ↦ y ^ i • φ (y + u))) →
      (∀ i ≤ j, Integrable (deriv (fun y : ℝ ↦ y ^ i • φ (y + u)))) →
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp φ) : FlatL2) : ℝ → ℂ) t) 2 volume ≤
        B * ENNReal.ofReal A * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
          ((∫ y, ‖y ^ i • φ (y + u)‖) + ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • φ (y + u)) y‖) := by
  obtain ⟨B, hB, hmom⟩ := eLpNorm_pow_mul_le_of_rpowSymbol j
  refine ⟨B, hB, fun χ A hA U hU u φ hφ hi hd hd' ↦ ?_⟩
  have hmp := measurePreserving_add_right (volume : Measure ℝ) u
  have hmp' := measurePreserving_add_right (volume : Measure ℝ) (-u)
  have hψ : MemLp (fun y ↦ φ (y + u)) 2 volume := hφ.comp_measurePreserving hmp
  have hfour : ((𝓕 (U.symm (hψ.toLp fun y ↦ φ (y + u))) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ phase(χ) ξ * 𝓕 (fun y ↦ φ (y + u)) ξ := by
    have h1 := hU (U.symm (hψ.toLp fun y ↦ φ (y + u)))
    rw [U.apply_symm_apply] at h1
    have h2 := fourier_ae_eq_fourier_toLp_row (by simpa using hi 0 (Nat.zero_le _)) hψ
    filter_upwards [h1, h2] with ξ h1 h2
    rw [h2, h1, ← mul_assoc, criticalPhase_mul_star, one_mul]
  have key := hmom _ (contDiff_criticalPhase χ) A hA _ _ hi hd hd' hfour
  refine le_trans (le_of_eq ?_) key
  have hrel : hφ.toLp φ =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + -u) hmp' (hψ.toLp fun y ↦ φ (y + u)) := by
    apply Lp.ext
    refine hφ.coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm
    have h := hmp'.quasiMeasurePreserving.ae_eq_comp hψ.coeFn_toLp
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, neg_add_cancel_right]
  rw [hrel, reflected_symm_comp_add_right χ U hU]
  set G := U.symm (hψ.toLp fun y ↦ φ (y + u))
  have hG : AEStronglyMeasurable (fun s : ℝ ↦ ((2 * Real.pi * s : ℝ) : ℂ) ^ j *
      ((G : FlatL2) : ℝ → ℂ) s) volume :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow j
      ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable G)
  rw [← eLpNorm_comp_measurePreserving hG hmp']
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving G hmp'] with t ht
  simp only [Function.comp_apply] at ht ⊢
  rw [ht, sub_eq_add_neg]

/-- Centred moments of the rows `U* φ_u`, `φ_u(y) = b(y) conj(ψ(u - y))`, with the constant
`B A M` explicit in the phase bound `A` and in a bound `M` of `ψ` and `ψ'`, `ψ` vanishing
outside `[-L, L]`: `reflected_symm_row_exists_eLpNorm_centred_pow_mul_le` with constants tracked. -/
private theorem eLpNorm_centred_pow_mul_reflected_symm_row_le_row (j : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (χ : PontryaginDual Jₛ) (A : ℝ),
      (∀ k ≤ j, ∀ ξ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤ A * (1 + |ξ|) ^ (1 / 4 : ℝ)) →
      ∀ (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2), (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) →
      ∀ (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ → (∀ x, L < |x| → ψ x = 0) →
      ∀ M : ℝ, (∀ x, ‖ψ x‖ ≤ M) → (∀ x, ‖deriv ψ x‖ ≤ M) →
      ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume,
      eLpNorm (fun t : ℝ ↦ ((2 * Real.pi * (t - u) : ℝ) : ℂ) ^ j *
          ((U.symm (hφ.toLp _) : FlatL2) : ℝ → ℂ) t) 2 volume ≤ ENNReal.ofReal (B * A * M) := by
  obtain ⟨B, hB, hmom⟩ := eLpNorm_centred_pow_mul_reflected_symm_le_row (F := F) (S := S) j
  set c : ℝ := ∑ i ∈ Finset.range (j + 1), (4 * L + 2) * (i + 1) * (1 + L) ^ i with hc
  refine ⟨B.toReal * c, by positivity, fun χ A hA U hU ψ hψ hψL M hM hM' u b hb hb1 hbi hbV hφ ↦ ?_⟩
  have hA0 : 0 ≤ A := by
    have h := hA 0 (Nat.zero_le j) 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hkb (i : ℕ) := rowKernel_bounds_row hψ hL hψL hM hM' i
  have hformpt (i : ℕ) (y : ℝ) : y ^ i • (b (y + u) * star (ψ (u - (y + u)))) =
      b (y + u) * (y ^ i • star (ψ (-y))) := by
    rw [show u - (y + u) = -y by ring, mul_smul_comm]
  have hrow (i : ℕ) := rowProduct_bound_row (hkb i).1 (hkb i).2.1 (hkb i).2.2.1 u b hb hb1 hbi hbV
  refine (hmom χ A hA U hU u _ hφ (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_)).trans ?_
  · simp only [hformpt i]
    exact (hrow i).1
  · simp only [hformpt i]
    exact (hrow i).2.1
  · simp only [hformpt i]
    exact (hrow i).2.2.1
  · calc B * ENNReal.ofReal A * ∑ i ∈ Finset.range (j + 1), ENNReal.ofReal
          ((∫ y, ‖y ^ i • (b (y + u) * star (ψ (u - (y + u))))‖) +
            ∫ y, ‖deriv (fun y : ℝ ↦ y ^ i • (b (y + u) * star (ψ (u - (y + u))))) y‖)
        ≤ B * ENNReal.ofReal A * ∑ i ∈ Finset.range (j + 1),
            ENNReal.ofReal ((4 * L + 2) * (i + 1) * (1 + L) ^ i * M) := by
          gcongr with i hi
          simp only [hformpt i]
          exact (hrow i).2.2.2.trans (hkb i).2.2.2
      _ = ENNReal.ofReal (B.toReal * c * A * M) := by
          have hBr : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, ← Finset.sum_mul]
          conv_lhs => rw [hBr]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hc]
          ring

/-- The Peetre-weighted energy of the rows `U* φ_u` about their centre `u`:
`reflected_symm_row_exists_integral_peetre_mul_sq_norm_le` with the constant `C (A M)²`. -/
private theorem integral_peetre_mul_sq_norm_reflected_symm_row_le_row (s : ℝ) {L : ℝ}
    (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : PontryaginDual Jₛ) (A : ℝ),
      (∀ k ≤ ⌈(s + 2) / 2⌉₊, ∀ ξ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤
        A * (1 + |ξ|) ^ (1 / 4 : ℝ)) →
      ∀ (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2), (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) →
      ∀ (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ → (∀ x, L < |x| → ψ x = 0) →
      ∀ M : ℝ, (∀ x, ‖ψ x‖ ≤ M) → (∀ x, ‖deriv ψ x‖ ≤ M) →
      ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume,
      Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) *
          ‖((U.symm (hφ.toLp _) : FlatL2) : ℝ → ℂ) t‖ ^ 2) ∧
        ∫ t, (1 + (t - u) ^ 2) ^ ((s + 2) / 2) *
          ‖((U.symm (hφ.toLp _) : FlatL2) : ℝ → ℂ) t‖ ^ 2 ≤ C * (A * M) ^ 2 := by
  set K : ℕ := ⌈(s + 2) / 2⌉₊
  obtain ⟨B₀, hB₀, h₀⟩ := eLpNorm_centred_pow_mul_reflected_symm_row_le_row (F := F) (S := S) 0 hL
  obtain ⟨B₁, hB₁, h₁⟩ := eLpNorm_centred_pow_mul_reflected_symm_row_le_row (F := F) (S := S) K hL
  refine ⟨2 ^ (K - 1) * (B₀ ^ 2 + B₁ ^ 2), by positivity,
    fun χ A hA U hU ψ hψ hψL M hM hM' u b hb hb1 hbi hbV hφ ↦ ?_⟩
  have hA0 : 0 ≤ A := by
    have h := hA 0 (Nat.zero_le _) 0
    simp only [abs_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set g : ℝ → ℂ := ((U.symm (hφ.toLp _) : FlatL2) : ℝ → ℂ) with hg_def
  have hg : AEStronglyMeasurable g volume := Lp.aestronglyMeasurable _
  let x (t : ℝ) : ℝ := 2 * Real.pi * (t - u)
  have hm (j : ℕ) : AEStronglyMeasurable (fun t : ℝ ↦ ((x t : ℝ) : ℂ) ^ j * g t) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg
  obtain ⟨hi₀, hI₀⟩ := integrable_sq_norm_and_integral_le_row (hm 0) ENNReal.ofReal_ne_top
    (h₀ χ A (fun k hk ↦ hA k (hk.trans (Nat.zero_le _))) U hU ψ hψ hψL M hM hM' u b hb hb1 hbi
      hbV hφ)
  obtain ⟨hi₁, hI₁⟩ := integrable_sq_norm_and_integral_le_row (hm K) ENNReal.ofReal_ne_top
    (h₁ χ A hA U hU ψ hψ hψL M hM hM' u b hb hb1 hbi hbV hφ)
  rw [ENNReal.toReal_ofReal (by positivity)] at hI₀ hI₁
  have hpt (t : ℝ) : (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2 ≤
      2 ^ (K - 1) * (‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2 + ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2) := by
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hx2 : (t - u) ^ 2 ≤ x t ^ 2 := by
      have : x t ^ 2 = (2 * Real.pi) ^ 2 * (t - u) ^ 2 := by simp only [x]; ring
      rw [this]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hpi)
    have h1 : (1 + (t - u) ^ 2) ^ ((s + 2) / 2) ≤ (1 + x t ^ 2) ^ K := by
      calc (1 + (t - u) ^ 2) ^ ((s + 2) / 2) ≤ (1 + (t - u) ^ 2) ^ (K : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (t - u)]) (Nat.le_ceil _)
        _ = (1 + (t - u) ^ 2) ^ K := Real.rpow_natCast _ _
        _ ≤ (1 + x t ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
    have h2 : (1 + x t ^ 2) ^ K ≤ 2 ^ (K - 1) * (1 ^ K + (x t ^ 2) ^ K) :=
      add_pow_le zero_le_one (sq_nonneg _) K
    have h3 : ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2 = (x t ^ 2) ^ K * ‖g t‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
        ← pow_mul, mul_comm K 2, pow_mul, sq_abs, ← pow_mul]
    rw [h3, pow_zero, one_mul]
    calc (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2
        ≤ (2 ^ (K - 1) * (1 ^ K + (x t ^ 2) ^ K)) * ‖g t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = _ := by rw [one_pow]; ring
  have hdom : Integrable fun t ↦
      2 ^ (K - 1) * (‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2 + ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2) :=
    (hi₀.add hi₁).const_mul _
  have hint : Integrable (fun t ↦ (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖g t‖ ^ 2) :=
    hdom.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).mul (hg.norm.pow 2))
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hpt t)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add hi₀ hi₁]
  calc 2 ^ (K - 1) * ((∫ t, ‖((x t : ℝ) : ℂ) ^ 0 * g t‖ ^ 2) +
        ∫ t, ‖((x t : ℝ) : ℂ) ^ K * g t‖ ^ 2)
      ≤ 2 ^ (K - 1) * ((B₀ * A * M) ^ 2 + (B₁ * A * M) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hI₀ hI₁) (by positivity)
    _ = _ := by ring

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519.
The row bound of the projection defect with explicit constants (row B4 of #7354), for any bound
on the phase. Let `s ≥ 0` and `L ≥ 0`. There is `C ≥ 0` such that the following holds for every
character `χ` and `A` with `‖∂^k phase(χ)(ξ)‖ ≤ A (1 + |ξ|)^{1/4}` for `k ≤ ⌈(s + 2)/2⌉`, the
reflected coordinate `U`, the lifts `Lf`, `Ls`, the inclusion `Jinc` and a closed subspace `K` as
in `exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le`, every continuously
differentiable `ψ` vanishing outside `[-L, L]` with `‖ψ‖, ‖ψ'‖ ≤ M`, every centre `u` and cutoff `b`
with `|b| ≤ 1` and `∫ |b'| ≤ 1`, and `G = U* φ_u` with `Ls G ∈ K`:
`‖(1 - P_K) J* Lf (U* φ_u)‖² ≤ C (A M)² (1 + u²)^{-(s+2)/2}`.
Reconstruction: `exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le` with the constant
tracked; the paper gives no bound of the projection defect. -/
theorem sq_norm_complement_inclusion_adjoint_reflectedRow_le_of_phase {s : ℝ} (hs : 0 ≤ s)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ≥0ˣ →ₜ* Iₛ), RightInverse τ (sIdeleNorm F S) →
      ∀ (χ : PontryaginDual Jₛ) (A : ℝ),
      (∀ k ≤ ⌈(s + 2) / 2⌉₊, ∀ ξ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤
        A * (1 + |ξ|) ^ (1 / 4 : ℝ)) →
      ∀ (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2), (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) →
      ∀ (Lf : FlatL2 →ₗᵢ[ℂ] W(0)),
        (∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ dη⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) →
      ∀ (Jinc : W(s) →L[ℂ] W(0)), (∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) →
      ∀ (Ls : FlatW(s) →ₗᵢ[ℂ] W(s)),
        (∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ dη⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) →
      ∀ (Kb : Submodule ℂ W(s)) [Kb.HasOrthogonalProjection] (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ →
      (∀ x, L < |x| → ψ x = 0) → ∀ M : ℝ, (∀ x, ‖ψ x‖ ≤ M) → (∀ x, ‖deriv ψ x‖ ≤ M) →
      ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ (hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) → Ls G ∈ Kb →
        ‖((1 : W(s) →L[ℂ] W(s)) - Kb.starProjection)
            (Jinc.adjoint (Lf (U.symm (hφ.toLp _))))‖ ^ 2 ≤
          C * (A * M) ^ 2 * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  obtain ⟨C₁, hC₁, hpeetre⟩ := exists_integral_weight_mul_sq_norm_mul_sq_inv_sub_le hs
  obtain ⟨C₂, hC₂, hmom⟩ :=
    integral_peetre_mul_sq_norm_reflected_symm_row_le_row (F := F) (S := S) s hL
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun τ hτ χ A hA U hU Lf hLf Jinc hJ Ls hLs Kb _ ψ hψ hψL
    M hM hM' u b hb hb1 hbi hbV hφ G hG hGK ↦ ?_⟩
  obtain ⟨hmi, hmle⟩ := hmom χ A hA U hU ψ hψ hψL M hM hM' u b hb hb1 hbi hbV hφ
  set g : FlatL2 := U.symm (hφ.toLp _) with hg_def
  set c : ℝ := (intervalSobolevDensity 0 0 s u)⁻¹ with hc_def
  have hwpos (t : ℝ) : 0 < intervalSobolevDensity 0 0 s t := by
    rw [intervalSobolevDensity_zero_zero]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hwc : Continuous fun t : ℝ ↦ (intervalSobolevDensity 0 0 s t)⁻¹ := by
    simp only [intervalSobolevDensity_zero_zero]
    exact Continuous.inv₀ (by fun_prop) fun t ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
  let v : ℝ → ℂ := fun t ↦ (g : ℝ → ℂ) t * ((((intervalSobolevDensity 0 0 s t)⁻¹ - c : ℝ)) : ℂ)
  have hvm : AEStronglyMeasurable v volume :=
    (Lp.aestronglyMeasurable g).mul
      (Complex.continuous_ofReal.comp (hwc.sub continuous_const)).aestronglyMeasurable
  have hGℓ : (fun q ↦ (G : ℝ → ℂ) (ℓ q)) =ᵐ[ν(s)] fun q ↦ (g : ℝ → ℂ) (ℓ q) :=
    (quasiMeasurePreserving_logNorm_row τ hτ s).ae_eq_comp hG
  have hrep : ((Jinc.adjoint (Lf g) - (c : ℂ) • Ls G : W(s)) : Jₛ → ℂ) =ᵐ[ν(s)]
      fun q ↦ dη⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q) := by
    filter_upwards [Lp.coeFn_sub (Jinc.adjoint (Lf g)) ((c : ℂ) • Ls G),
      Lp.coeFn_smul (c : ℂ) (Ls G),
      inclusion_adjoint_ae_eq_div_intervalSobolevDensity hs Jinc hJ (Lf g),
      ae_of_ae_zero_order_row (hLf g), hLs G, hGℓ] with q h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h3, h4, h2, Pi.smul_apply, h5, h6, smul_eq_mul]
    have hw0 : (intervalSobolevDensity 0 0 s (ℓ q) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hwpos _).ne'
    simp only [v, Complex.ofReal_sub, Complex.ofReal_inv]
    field_simp
  obtain ⟨-, hnorm⟩ := integrable_and_sq_norm_eq_integral_of_ae_eq_logLift τ hτ χ _ hvm hrep
  have hcongr : (fun t ↦ (1 + t ^ 2) ^ (s / 2) * ‖v t‖ ^ 2) = fun t ↦
      (1 + t ^ 2) ^ (s / 2) * ‖(g : ℝ → ℂ) t‖ ^ 2 *
        ((intervalSobolevDensity 0 0 s t)⁻¹ - (intervalSobolevDensity 0 0 s u)⁻¹) ^ 2 := by
    funext t
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hc_def]
    ring
  obtain ⟨-, hle⟩ := hpeetre u g (Lp.aestronglyMeasurable _) hmi
  have hsub : ‖Jinc.adjoint (Lf g) - (c : ℂ) • Ls G‖ ^ 2 ≤
      C₁ * C₂ * (A * M) ^ 2 * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
    rw [hnorm, hcongr]
    refine hle.trans ?_
    calc C₁ * (1 + u ^ 2) ^ (-(s + 2) / 2) *
          ∫ t, (1 + (t - u) ^ 2) ^ ((s + 2) / 2) * ‖(g : ℝ → ℂ) t‖ ^ 2
        ≤ C₁ * (1 + u ^ 2) ^ (-(s + 2) / 2) * (C₂ * (A * M) ^ 2) :=
          mul_le_mul_of_nonneg_left hmle (by positivity)
      _ = C₁ * C₂ * (A * M) ^ 2 * (1 + u ^ 2) ^ (-(s + 2) / 2) := by ring
  have hmem : (c : ℂ) • Ls G ∈ Kb := Kb.smul_mem _ hGK
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_one_sub_starProjection_apply_le Kb _ _ hmem) 2).trans hsub

/-- Paper: Theorem 12.4.1.1, Step III, pp. 517–519.
The row constant `Cr` of the explicit defect bound, uniformly in the character (row B4 of #7354).
Let `s ≥ 0`, `Φfin v` a finite set of unitary characters of the units of the completion at each
`v ∈ S`, and `L ≥ 0`. There is `C ≥ 0` such that for every character `χ` and `R ≥ 0` satisfying the
hypotheses of `exists_norm_iteratedDeriv_criticalPhase_le_uniform`, and all data as in
`sq_norm_complement_inclusion_adjoint_reflectedRow_le_of_phase`,
`‖(1 - P_K) J* Lf (U* φ_u)‖² ≤ C (1 + R)^{1/2} M² (1 + u²)^{-(s+2)/2}`, where `ψ` vanishes outside
`[-L, L]` and `‖ψ‖, ‖ψ'‖ ≤ M`. This is the row hypothesis of
`norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor` with
`Cr = C (1 + R)^{1/2} M²`.
Reconstruction: as for `sq_norm_complement_inclusion_adjoint_reflectedRow_le_of_phase`, with the
phase bound `exists_norm_iteratedDeriv_criticalPhase_le_uniform_rpow` at the exponent `1/4`. -/
theorem exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le_uniform {s : ℝ}
    (hs : 0 ≤ s) (Φfin : ∀ v : S, Finset (PontryaginDual (v.val.adicCompletion F)ˣ)) {L : ℝ}
    (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ≥0ˣ →ₜ* Iₛ), RightInverse τ (sIdeleNorm F S) →
      ∀ (χ : PontryaginDual Jₛ) (R : ℝ), 0 ≤ R →
      (∀ v : S, ∃ η₀ ∈ Φfin v, ∃ τ : ℝ,
        sLocalFiniteRestriction v (chartₛ(χ) 0) = chart𝔭[v.val, η₀] ((τ : ℂ) * I)) →
      (∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℂ) (a : Fin 2),
        realShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, a] → ‖t‖ ≤ R) →
      (∀ (w : InfinitePlace F) (hw : w.IsComplex) (t : ℂ) (r : ℤ),
        complexShape[hw, sLocalInfiniteRestriction w (chartₛ(χ) 0), t, r] →
          ‖t‖ + |(r : ℝ)| ≤ R) →
      ∀ (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2), (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) →
      ∀ (Lf : FlatL2 →ₗᵢ[ℂ] W(0)),
        (∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ dη⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) →
      ∀ (Jinc : W(s) →L[ℂ] W(0)), (∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) →
      ∀ (Ls : FlatW(s) →ₗᵢ[ℂ] W(s)),
        (∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ dη⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) →
      ∀ (Kb : Submodule ℂ W(s)) [Kb.HasOrthogonalProjection] (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ →
      (∀ x, L < |x| → ψ x = 0) → ∀ M : ℝ, (∀ x, ‖ψ x‖ ≤ M) → (∀ x, ‖deriv ψ x‖ ≤ M) →
      ∀ (u : ℝ) (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ (hφ : MemLp (fun y ↦ b y * star (ψ (u - y))) 2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) → Ls G ∈ Kb →
        ‖((1 : W(s) →L[ℂ] W(s)) - Kb.starProjection)
            (Jinc.adjoint (Lf (U.symm (hφ.toLp _))))‖ ^ 2 ≤
          C * (1 + R) ^ (1 / 2 : ℝ) * M ^ 2 * (1 + u ^ 2) ^ (-(s + 2) / 2) := by
  choose Ck hCk0 hCk using fun k : ℕ ↦
    exists_norm_iteratedDeriv_criticalPhase_le_uniform_rpow Φfin k (by norm_num : (0 : ℝ) < 1 / 4)
  set A₀ : ℝ := ∑ k ∈ Finset.range (⌈(s + 2) / 2⌉₊ + 1), Ck k with hA₀
  have hA₀0 : 0 ≤ A₀ := Finset.sum_nonneg fun k _ ↦ hCk0 k
  obtain ⟨C, hC, hrow⟩ :=
    sq_norm_complement_inclusion_adjoint_reflectedRow_le_of_phase (F := F) (S := S) hs hL
  refine ⟨C * A₀ ^ 2, by positivity, fun τ hτ χ R hR hfin hreal hcplx U hU Lf hLf Jinc hJ Ls hLs
    Kb _ ψ hψ hψL M hM hM' u b hb hb1 hbi hbV hφ G hG hGK ↦ ?_⟩
  have hA : ∀ k ≤ ⌈(s + 2) / 2⌉₊, ∀ ξ, ‖iteratedDeriv k (phase(χ)) ξ‖ ≤
      (A₀ * (1 + R) ^ (1 / 4 : ℝ)) * (1 + |ξ|) ^ (1 / 4 : ℝ) := by
    intro k hk ξ
    have hCkA : Ck k ≤ A₀ := Finset.single_le_sum (f := Ck) (fun i _ ↦ hCk0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    calc ‖iteratedDeriv k (phase(χ)) ξ‖ ≤ Ck k * (1 + R + |ξ|) ^ (1 / 4 : ℝ) :=
          hCk k χ R hR hfin hreal hcplx ξ
      _ ≤ A₀ * ((1 + R) ^ (1 / 4 : ℝ) * (1 + |ξ|) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hCkA (one_add_add_rpow_le hR (by norm_num)) (by positivity) hA₀0
      _ = _ := by ring
  refine (hrow τ hτ χ _ hA U hU Lf hLf Jinc hJ Ls hLs Kb ψ hψ hψL M hM hM' u b hb hb1 hbi hbV hφ
    G hG hGK).trans_eq ?_
  have hR4 : ((1 + R) ^ (1 / 4 : ℝ)) ^ 2 = (1 + R) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [mul_pow, mul_pow, hR4]
  ring

end UniformKernelDecay

end RiemannMasullo
