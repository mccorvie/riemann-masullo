module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_PolarProjectionDefectLimit
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_RadialFlatFactorization
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_AngularFrequencyAbsorption
import RiemannMasullo.Ch12_TraceGeometric.Sec4_DefectBoundExplicit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_DefectRowColumnBounds
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedAdjoint
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedBandMembership
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedRowBounds
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPhaseDecay
import RiemannMasullo.ForMathlib.Analysis.Calculus.MonotoneDerivIntegral
import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Convolution

/-!
# Bounds for the projection defects of the angular types

Row B′ of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354): the bound of the weighted projection defect of one type at one cutoff pair, in
terms of the constants that rows B4 and B5 control uniformly in the type.

* `norm_hilbertTrace_weightedProjectionDefect_le_of_factorization`. Lemma L12
  (`tendsto_hilbertTrace_weightedProjectionDefect_of_profiles`) at one cutoff pair `p`, with its
  constants: for a type `ω`, a test with a flat factorization through kernels `M(χ₀) uᵢ` and
  log tests `vᵢ` (B2), decay constants `Dᵢ` of the kernels and a row constant `Cr`, the weighted
  projection defect of every actual order-zero operator at `p` is at most
  `Σᵢ κ Dᵢ √Cr ((M + √(log p.2)) / log p.2 + (log p.1)^{-1/2})`, with `κ` depending only on `s`
  and `M` a common support radius of the `uᵢ` and `vᵢ`. It is the proof of L12 with the explicit
  bound B1 (`norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor`) in place of its
  limit form.
* `exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_le`. Row B′ itself: for a
  compact test `Φ` there are a summable `Bd ≥ 0` on the types and a radius `M` such that the
  weighted projection defect of the piece `Q(ω, Φ)` at every admissible cutoff pair `p` is at
  most `Bd ω ((M + √(log p.2)) / log p.2 + (log p.1)^{-1/2})`. For the types trivial on the
  insertions of the open subgroups `U_v` of B5 the constants come from B4 and the absorption
  `exists_summable_logTest_angularPiece_le`; for the other types the pieces of the radial split
  vanish, and so does the bound.
* `exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_eventually_le`. The same
  along every cofinal filter `l ≤ atTop ×ˢ atTop` with `p.2 ≤ p.1` eventually: eventually along
  `l`, uniformly in the type, the defect is at most `Bd ω g(p)` with `g → 0`.
-/

@[expose] public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators Convolution ContDiff ENNReal FourierTransform InnerProductSpace NNReal
  NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

section AngularDefect

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "modulus" => continuousSIdeleQuotientNorm F S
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

/-- A modulated spatial cutoff `ρ` of radius `L ≥ 2` and width `ε ≤ (1 + |L|)⁻¹` on the radial line
`t ↦ τ(eᵗ)`: measurable, bounded by `1`, zero for `t > log L`, equal to `1` for
`|t| ≤ log L - 1`, and `ρ = ρf ∘ log|·|`. -/
private theorem modulatedCutoff_flatMask (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) {L ε : ℝ} (hL : 2 ≤ L) (hε : ε ≤ (1 + |L|)⁻¹)
    {ρ : Jₛ → ℝ} (hρ : IsModulatedCutoff modulus L ε ρ) :
    Measurable (fun t ↦ ρ (QuotientGroup.mk (τ (expLog t)))) ∧
      (∀ t, |ρ (QuotientGroup.mk (τ (expLog t)))| ≤ 1) ∧
      (∀ t, Real.log L < t → ρ (QuotientGroup.mk (τ (expLog t))) = 0) ∧
      (∀ q : Jₛ, ρ q = ρ (QuotientGroup.mk (τ (expLog (ℓ q))))) ∧
      ∀ t, |t| ≤ Real.log L - 1 → ρ (QuotientGroup.mk (τ (expLog t))) = 1 := by
  have hL0 : 0 < L := by linarith
  let σ' : ℝ → Jₛ := fun t ↦ QuotientGroup.mk (τ (expLog t))
  have hσ'c : Continuous σ' := QuotientGroup.continuous_mk.comp
    (τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd))
  refine ⟨hρ.measurable.comp hσ'c.measurable, fun t ↦ hρ.abs_le_one _, ?_, ?_, ?_⟩
  · intro t ht
    by_contra hne
    have hmem : σ' t ∈ tsupport ρ := subset_closure (mem_support.mpr hne)
    have hle : (((modulus) (σ' t)).val : ℝ) ≤ L := (hρ.support_subset hmem).2
    rw [continuousSIdeleQuotientNorm_mk_expLog_of_rightInverse τ hτ] at hle
    have hlt := Real.exp_lt_exp.mpr ht
    rw [Real.exp_log hL0] at hlt
    linarith
  · obtain ⟨ρ', -, -, -, hρ'⟩ := hρ.exists_eq_comp_logNorm τ hτ
    intro q
    have h1 : ρ q = ρ' (ℓ q) := congrFun hρ' q
    have h2 : ρ (σ' (ℓ q)) = ρ' (ℓ (QuotientGroup.mk (τ (expLog (ℓ q))) : Jₛ)) := congrFun hρ' _
    change ρ q = ρ (σ' (ℓ q))
    rw [h1, h2, logSIdeleQuotientNorm_mk_expLog_of_rightInverse τ hτ]
  · intro t ht
    have hone := hρ.eq_one (x := σ' t) ?_
    · simpa using hone
    · change (((modulus) (σ' t)).val : ℝ) ∈ Icc (L⁻¹ + ε) (L - ε)
      rw [continuousSIdeleQuotientNorm_mk_expLog_of_rightInverse τ hτ]
      have hεle : ε ≤ L⁻¹ :=
        hε.trans (inv_anti₀ hL0 (by rw [abs_of_pos hL0]; linarith))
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

/-- The row bound for one row kernel `ψ` and the frequency cutoff `b = b₀(e^{-·})`: a bound `Z ≤ C`
on the rows `U* φ_x`, `φ_x(y) = b(y) conj(ψ(x - y))`, assumed for every cutoff `b` with `|b| ≤ 1`
and `∫ |b'| ≤ 1` and every lift `Ls G ∈ K` of `U* φ_x`, holds for `b₀`. -/
private theorem sq_norm_reflectedRow_le_of_cutoff {s : ℝ} (χ₀ : PontryaginDual Jₛ)
    (Ur : FlatL2 ≃ₗᵢ[ℂ] FlatL2) (hUr : ∀ w, ((𝓕 (Ur w) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ₀) ξ) * ((𝓕 w : FlatL2) : ℝ → ℂ) ξ)
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s)) (Kb : Submodule ℂ W(s)) {B : ℝ}
    (hBand : ∀ r : 𝓢(ℝ, ℂ), HasCompactSupport (r : ℝ → ℂ) →
      tsupport (r : ℝ → ℂ) ⊆ Ici (-Real.log B) →
      ∀ G : FlatW(s), (G : ℝ → ℂ) =ᵐ[volume] M(χ₀) r → Ls G ∈ Kb)
    (b₀ : ℝ → ℝ) (hbSmooth : ContDiff ℝ (∞ : ℕ∞ω) b₀) (hbAnti : Antitone b₀)
    (hb01 : ∀ r, 0 ≤ b₀ r ∧ b₀ r ≤ 1) (hbHigh : ∀ r, B ≤ r → b₀ r = 0)
    (ψ : 𝓢(ℝ, ℂ)) (hψc : HasCompactSupport (ψ : ℝ → ℂ)) (Z : FlatL2 → ℝ) (x : ℝ) {C : ℝ}
    (hRow : ∀ b : ℝ → ℂ, Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
      Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
      ∀ (hφ : MemLp (fun y ↦ b y * star (ψ (x - y))) 2 volume) (G : FlatW(s)),
        (G : ℝ → ℂ) =ᵐ[volume] (Ur.symm (hφ.toLp _) : ℝ → ℂ) → Ls G ∈ Kb → Z (hφ.toLp _) ≤ C)
    (hφ : MemLp (fun y ↦ (b₀ (Real.exp (-y)) : ℂ) * star (ψ (x - y))) 2 volume) :
    Z (hφ.toLp _) ≤ C := by
  have := hasTemperateGrowth_intervalSobolevMeasure s
  let bb : ℝ → ℂ := fun y ↦ (b₀ (Real.exp (-y)) : ℂ)
  have hbbS : ContDiff ℝ (∞ : ℕ∞ω) bb :=
    (Complex.ofRealCLM.contDiff.comp hbSmooth).comp (Real.contDiff_exp.comp contDiff_neg)
  have hbbA : ∀ y, y < -Real.log B → bb y = 0 := by
    intro y hy
    by_cases hB : 0 < B
    · have h1 : Real.exp (Real.log B) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_log hB] at h1
      change ((b₀ (Real.exp (-y)) : ℝ) : ℂ) = 0
      rw [hbHigh _ h1.le, Complex.ofReal_zero]
    · change ((b₀ (Real.exp (-y)) : ℝ) : ℂ) = 0
      rw [hbHigh _ ((not_lt.mp hB).trans (Real.exp_pos _).le), Complex.ofReal_zero]
  have hcs : HasCompactSupport (fun y ↦ bb y * star (ψ (x - y))) := by
    have h₁ : HasCompactSupport (fun y ↦ ψ (x - y)) := by
      have hshift : (fun y : ℝ ↦ ψ (x - y)) =
          ψ ∘ ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft x)) := by
        funext y
        simp [sub_eq_add_neg]
      rw [hshift]
      exact hψc.comp_homeomorph _
    exact (h₁.comp_left (star_zero _)).mul_left
  have hsm : ContDiff ℝ (∞ : ℕ∞ω) (fun y ↦ bb y * star (ψ (x - y))) :=
    hbbS.mul (Complex.conjCLE.contDiff.comp
      ((ψ.smooth ⊤).comp (contDiff_const.sub contDiff_id)))
  let φS : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hsm
  let G : FlatW(s) := (M(χ₀) φS).toLp 2 νR(s)
  have hG9 : (G : ℝ → ℂ) =ᵐ[volume] M(χ₀) φS :=
    ae_volume_of_ae_intervalSobolevMeasure (SchwartzMap.coeFn_toLp _ 2 νR(s))
  have hφS : hφ.toLp _ = φS.toLp 2 :=
    Lp.ext (hφ.coeFn_toLp.trans (SchwartzMap.coeFn_toLp φS 2 volume).symm)
  have hG : (G : ℝ → ℂ) =ᵐ[volume] (Ur.symm (hφ.toLp _) : ℝ → ℂ) := by
    rw [hφS, reflected_symm_toLp_schwartz χ₀ Ur hUr φS]
    exact hG9.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
  have hφSs : tsupport φS ⊆ Ici (-Real.log B) := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_Ici
    by_contra hyn
    have hlt : y < -Real.log B := not_le.mp hyn
    apply hy
    change bb y * _ = 0
    rw [hbbA y hlt, zero_mul]
  have hGK : Ls G ∈ Kb := hBand φS hcs hφSs G hG9
  obtain ⟨hbbI, hbbV⟩ := integrable_and_integral_norm_deriv_ofReal_le_one_of_monotone
    (f := fun y ↦ b₀ (Real.exp (-y)))
    (fun y₁ y₂ h ↦ hbAnti (Real.exp_le_exp.mpr (neg_le_neg h)))
    (fun y ↦ (hb01 _).1) (fun y ↦ (hb01 _).2)
  have hbb1 : ∀ y, ‖bb y‖ ≤ 1 := fun y ↦ by
    change ‖((b₀ (Real.exp (-y)) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb01 _).1]
    exact (hb01 _).2
  exact hRow bb (hbbS.differentiable (by simp)) hbb1 hbbI hbbV hφ G hG hGK

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. Lemma L12 at one cutoff pair, with its
constants (row B′ of #7354). There is `κ ≥ 0`, depending only on `s`, with the following
property. Let `ω` be a type, `Φ` a compact test, and `χ₀`, `Lf`, `uᵢ`, `vᵢ` the data of a flat
factorization of the actual operators of `Φ`
(`exists_sLocalFullReflected_flatFactorization_angular`), with `uᵢ`, `vᵢ` vanishing outside
`[-M, M]`. Let `Dᵢ` be decay constants of the kernels
`M(χ₀) uᵢ` at the order of `norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor`, and
`Cr` a row constant for the rows `R J* Lf (U* φ_u)`, `φ_u(y) = b(y) conj(vᵢ(u - y))` (as in
`exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le_uniform`). Then for every cutoff pair
`p` with `20 ≤ log p.1`, `0 < p.2 ≤ p.1`, `M + 1 ≤ √(log p.2)` and `2 √(log p.2) < log p.2`, and
every actual order-zero operator `A₀` at `p` (as in
`tendsto_hilbertTrace_weightedProjectionDefect_of_profiles`), the weighted projection defect
satisfies
`‖tr ((J P - J) L A₀)‖ ≤ Σᵢ κ Dᵢ √(max Cr 0) ((M + √(log p.2)) / log p.2 + (log p.1)^{-1/2})`.
Reconstruction: the proof of `tendsto_hilbertTrace_weightedProjectionDefect_of_profiles` with the
explicit bound `norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor`; the paper gives
no bound of the projection defect. -/
theorem norm_hilbertTrace_weightedProjectionDefect_le_of_factorization {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (om : PontryaginDual J₁) (Φ : BruhatCompactSupport Jₛ) {n : ℕ}
      (u v : Fin n → 𝓢(ℝ, ℂ)) (χ₀ : PontryaginDual Jₛ) (Lf : FlatL2 →ₗᵢ[ℂ] W(0)),
      χ₀.comp include₁ = om → (∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1) →
      (∀ w, (Lf w : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ₀ q : ℂ)⁻¹ * w (ℓ q)) →
      (∀ i, HasCompactSupport (u i : ℝ → ℂ)) → (∀ i, HasCompactSupport (v i : ℝ → ℂ)) →
      (∀ CH Cψ : Fin n → FlatL2 →L[ℂ] FlatL2,
        (∀ i w, (CH i w : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, M(χ₀) (u i) (x - y) * w y) →
        (∀ i w, (Cψ i w : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, v i (x - y) * w y) →
        ∀ B : ℝ, 0 < B → ∀ χ : PontryaginDual Jₛ, χ.comp include₁ = om →
        (∀ t, χ (QuotientGroup.mk (τ t)) = 1) →
        ∀ T : W(0) →L[ℂ] FlatL2, sLocalFullReflectedGenAE τ om χ T → ‖T‖ ≤ 1 →
        ∀ b : ℝ → ℂ, (∀ r, B < r → b r = 0) →
        ∀ M : FlatL2 →L[ℂ] FlatL2,
          (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b (Real.exp (-x)) * r x) →
        ∀ (ρ : ℝ → ℝ) (Tmax : ℝ), Measurable ρ → (∀ x, |ρ x| ≤ 1) →
          (∀ x, Tmax < x → ρ x = 0) →
        ∀ R : W(0) →L[ℂ] W(0), (∀ w, (R w : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρ (ℓ q) : ℂ) * w q) →
        ∀ Mρ : FlatL2 →L[ℂ] FlatL2,
          (∀ r, (Mρ r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * r x) →
          (R.comp (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl Φ)).comp
              (T.adjoint.comp (M.comp T)) =
            ∑ i, (Lf.toContinuousLinearMap.comp (Mρ.comp (CH i))).comp
              ((Cψ i).comp (M.comp T))) →
      ∀ Ms : ℝ, 0 ≤ Ms → (∀ i x, Ms < |x| → u i x = 0) → (∀ i x, Ms < |x| → v i x = 0) →
      ∀ D : Fin n → ℝ, (∀ i t, ‖M(χ₀) (u i) t‖ ≤
        D i * (1 + |t|) ^ (-((⌈s⌉₊ + 4 * ⌈s / 2⌉₊ + 8 : ℕ) : ℝ))) →
      ∀ Cr : ℝ, (∀ (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2), (∀ w, ((𝓕 (U w) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
          fun ξ ↦ star (phase(χ₀) ξ) * ((𝓕 w : FlatL2) : ℝ → ℂ) ξ) →
        ∀ (Lr : FlatL2 →ₗᵢ[ℂ] W(0)),
          (∀ w, (Lr w : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ₀ q : ℂ)⁻¹ * w (ℓ q)) →
        ∀ (Jinc : W(s) →L[ℂ] W(0)), (∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) →
        ∀ (Ls : FlatW(s) →ₗᵢ[ℂ] W(s)),
          (∀ w, (Ls w : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ₀ q : ℂ)⁻¹ * w (ℓ q)) →
        ∀ (Kb : Submodule ℂ W(s)) [Kb.HasOrthogonalProjection] (i : Fin n) (x : ℝ)
          (b : ℝ → ℂ), Differentiable ℝ b → (∀ y, ‖b y‖ ≤ 1) →
          Integrable (deriv b) → (∫ y, ‖deriv b y‖) ≤ 1 →
        ∀ (hφ : MemLp (fun y ↦ b y * star (v i (x - y))) 2 volume) (G : FlatW(s)),
          (G : ℝ → ℂ) =ᵐ[volume] (U.symm (hφ.toLp _) : ℝ → ℂ) → Ls G ∈ Kb →
          ‖((1 : W(s) →L[ℂ] W(s)) - Kb.starProjection)
              (Jinc.adjoint (Lr (U.symm (hφ.toLp _))))‖ ^ 2 ≤
            Cr * (1 + x ^ 2) ^ (-(s + 2) / 2)) →
      ∀ p : ℝ × ℝ, 20 ≤ Real.log p.1 → 0 < p.2 → p.2 ≤ p.1 → Ms + 1 ≤ √(Real.log p.2) →
        2 * √(Real.log p.2) < Real.log p.2 →
      ∀ ε : ℝ, 0 < ε → ε ≤ (1 + |p.1|)⁻¹ →
      ∀ (ρ : Jₛ → ℝ) (b₀ : ℝ → ℝ), ContDiff ℝ (∞ : ℕ∞ω) b₀ → Antitone b₀ →
        (∀ r, 0 ≤ b₀ r ∧ b₀ r ≤ 1) → (∀ r, p.2 ≤ r → b₀ r = 0) →
      ∀ (Jinc : W(s) →L[ℂ] W(0)), (∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) →
      ∀ (Llift : W(0) →L[ℂ] W(s)), (∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)]
        {q : Jₛ | (((modulus) q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (f : Jₛ → ℂ)) →
      ∀ A0 : nuclearEndomorphisms W(0),
      (∃ (hρ : IsModulatedCutoff modulus p.1 ε ρ) (χ : PontryaginDual Jₛ)
        (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = om ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ om χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (b₀ (Real.exp (-x)) : ℂ) * r x) ∧
        p.1⁻¹ + ε < p.1 - ε ∧
        sLocalReflectedPolarLineData (F := F) (S := S) om p.2 T ∧
        A0.val = ((lpCutoffMultiplier ν(0) ρ hρ.measurable hρ.abs_le_one).comp
          (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl Φ)).comp
            (T.adjoint.comp (M.comp T))) →
      ‖(let K : Submodule ℂ W(s) := full(s, hs, om, p.2)
        letI : CompleteSpace K :=
          (show IsClosed (K : Set W(s)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
        let E := (Jinc.comp K.starProjection - Jinc).comp Llift
        hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩)‖ ≤
        ∑ i, κ * D i * √(max Cr 0) *
          ((Ms + √(Real.log p.2)) / Real.log p.2 + (√(Real.log p.1))⁻¹) := by
  have hB1 := norm_hilbertTrace_projectionDefect_le_of_columnRowBounds_floor
    (E := W(s)) (F := W(0)) hs
  obtain ⟨κ, hκ0, hκ⟩ := hB1
  refine ⟨κ, hκ0, ?_⟩
  intro om Φ n u v χ₀ Lf hχ₀ hsec₀ hLf huc hvc hFac Ms hMs huz hvz D hD Cr hRow
    p hN0 hB hRad hTM hTa ε hε0 hε ρ b₀ hbSmooth hbAnti hb01 hbHigh Jinc hJ Llift hL A0 hAct
  classical
  -- The adjoint of the reflected coordinates (L10) and band membership (L9).
  have h10 := exists_sLocalFullReflectedCoordinates_adjoint_eq_lift τ hτ om
  obtain ⟨Qr, Lr, Ur, -, hr1, hr2⟩ := h10
  obtain ⟨hLr, hUr, -⟩ := hr1 χ₀ hχ₀ hsec₀
  have h9 := exists_sLocalFullReflectedCoordinates_weightedLift_mem hs τ hτ om
  obtain ⟨χ₉, Q₉, Lf₉, U₉, Ls, h9⟩ := h9
  obtain ⟨hχ₉, hsec₉, -, -, -, -, hLs, hBand⟩ := h9
  have hχeq : χ₉ = χ₀ :=
    pontryaginDual_sIdeleQuotient_eq_of_section τ hτ (hχ₉.trans hχ₀.symm) hsec₉ hsec₀
  rw [hχeq] at hLs hBand
  obtain ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, -, hLine, hOp⟩ := hAct
  -- The scales.
  have hlog2 : 0 < Real.log p.2 := by
    linarith only [hTa, mul_nonneg zero_le_two (Real.sqrt_nonneg (Real.log p.2))]
  have hp1pos : 0 < p.1 := hB.trans_le hRad
  have hL2 : (2 : ℝ) ≤ p.1 := by
    have h := Real.add_one_le_exp (Real.log p.1)
    rw [Real.exp_log hp1pos] at h
    linarith only [h, hN0]
  have hL0 : 0 < p.1 := hp1pos
  have haN : -Real.log p.1 ≤ -Real.log p.2 := neg_le_neg (Real.log_le_log hB hRad)
  -- The kernels.
  let H (i : Fin n) : 𝓢(ℝ, ℂ) := M(χ₀) (u i)
  choose CH hCH _hCHn using fun i ↦ exists_l2ConvolutionCLM_schwartz (H i)
  choose Cψ hCψ _hCψn using fun i ↦ exists_l2ConvolutionCLM_schwartz (v i)
  have hψsc (j : Fin n) : HasCompactSupport (fun x ↦ star (v j (-x))) :=
    ((hvc j).comp_homeomorph (Homeomorph.neg ℝ)).comp_left (star_zero _)
  let ψs (j : Fin n) : 𝓢(ℝ, ℂ) := (hψsc j).toSchwartzMap
    (Complex.conjCLE.contDiff.comp (((v j).smooth ⊤).comp contDiff_neg))
  -- The flat mask.
  obtain ⟨hρfm, hρfb, hρfT, hρρf, hρf1⟩ := modulatedCutoff_flatMask τ hτ hL2 hε hρ
  let ρf (t : ℝ) : ℝ := ρ (QuotientGroup.mk (τ (expLog t)))
  let mask (t : ℝ) : ℂ :=
    (Icc (-Real.log p.1) (Real.log p.1)).indicator (fun t ↦ (ρf t : ℂ)) t
  have hmask : ∀ t, ‖mask t‖ ≤ 1 := fun t ↦ by
    by_cases ht : t ∈ Icc (-Real.log p.1) (Real.log p.1)
    · simp only [mask, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
      exact hρfb t
    · simp only [mask, indicator_of_notMem ht, norm_zero, zero_le_one]
  have hmask1 : ∀ t, |t| ≤ Real.log p.1 - 1 → mask t = 1 := by
    intro t ht
    have htI : t ∈ Icc (-Real.log p.1) (Real.log p.1) :=
      ⟨by linarith only [neg_abs_le t, ht], by linarith only [le_abs_self t, ht]⟩
    simp only [mask, indicator_of_mem htI]
    change ((ρ (QuotientGroup.mk (τ (expLog t))) : ℝ) : ℂ) = 1
    rw [hρf1 t ht, Complex.ofReal_one]
  have hmask0 : ∀ t, Real.log p.1 < |t| → mask t = 0 := fun t ht ↦ indicator_of_notMem
    (fun (h : t ∈ Icc (-Real.log p.1) (Real.log p.1)) ↦
      (not_le.mpr ht) (abs_le.mpr ⟨h.1, h.2⟩)) _
  have hHdecay (j : Fin n) (K : ℕ) : ∃ C, ∀ t, ‖H j t‖ ≤ C * (1 + |t|) ^ (-(K : ℝ)) :=
    schwartz_norm_le_one_add_abs_rpow_neg (H j) K
  let Kb : Submodule ℂ W(s) := full(s, hs, om, p.2)
  have hKc : CompleteSpace Kb :=
    (show IsClosed (Kb : Set W(s)) from
      Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have := hasTemperateGrowth_intervalSobolevMeasure s
  let b (r : ℝ) : ℂ := b₀ r
  have hbB : ∀ r, p.2 < r → b r = 0 := fun r hr ↦ by
    change ((b₀ r : ℝ) : ℂ) = 0
    rw [hbHigh r hr.le, Complex.ofReal_zero]
  obtain ⟨Mρ, hMρ⟩ := exists_l2Multiplier (volume : Measure ℝ) (fun t ↦ (ρf t : ℂ))
    (Complex.measurable_ofReal.comp hρfm).aestronglyMeasurable 1 (fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hρfb t)
  let R0 : W(0) →L[ℂ] W(0) := lpCutoffMultiplier ν(0) ρ hρ.measurable hρ.abs_le_one
  have hR0 : ∀ w, (R0 w : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρf (ℓ q) : ℂ) * w q := fun w ↦ by
    filter_upwards [lpCutoffMultiplier_apply ν(0) ρ hρ.measurable hρ.abs_le_one w]
      with q hq
    rw [hq, hρρf]
  have hFacL := hFac CH Cψ hCH hCψ p.2 hB χ hχ hsec T hGen hLine.1 b hbB M hM ρf
    (Real.log p.1) hρfm hρfb hρfT R0 hR0 Mρ hMρ
  -- The operators, columns and rows.
  let X (j : Fin n) : FlatL2 →L[ℂ] W(0) := Lf.toContinuousLinearMap.comp (Mρ.comp (CH j))
  let Y (j : Fin n) : W(0) →L[ℂ] FlatL2 := (Cψ j).comp (M.comp T)
  let R' : W(s) →L[ℂ] W(s) := 1 - Kb.starProjection
  let Zc : FlatL2 →L[ℂ] W(s) := R'.comp (Llift.comp (Lf.toContinuousLinearMap.comp Mρ))
  let Zr : W(s) →L[ℂ] FlatL2 := M.comp (T.comp (Jinc.comp R'))
  let τH (j : Fin n) (x : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ x (H j)).toLp 2
  let ψb (j : Fin n) (x : ℝ) : FlatL2 := (SchwartzMap.compSubConstCLM ℂ x (ψs j)).toLp 2
  have hv (j : Fin n) (x : ℝ) :
      (Mρ (τH j x) : ℝ → ℂ) =ᵐ[volume] fun t ↦ (ρf t : ℂ) * H j (t - x) := by
    filter_upwards [hMρ (τH j x), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ x (H j)) 2 (volume : Measure ℝ)] with t h1 h2
    rw [h1, h2, SchwartzMap.compSubConstCLM_apply]
  -- The row vectors are `R J* T* φ_u = R J* Lf (U* φ_u)`.
  let bb : ℝ → ℂ := fun y ↦ b (Real.exp (-y))
  have hbbS : ContDiff ℝ (∞ : ℕ∞ω) bb :=
    (Complex.ofRealCLM.contDiff.comp hbSmooth).comp (Real.contDiff_exp.comp contDiff_neg)
  have hbbA : ∀ y, y < -Real.log p.2 → bb y = 0 := by
    intro y hy
    refine hbB _ ?_
    have h1 : Real.exp (Real.log p.2) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hB] at h1
  have hφ (j : Fin n) (x : ℝ) := memLp_row hbbS.continuous (v j).continuous (hvc j) x 2
  have hMadj : M.adjoint = M :=
    adjoint_eq_self_of_ae_mul (g := fun x ↦ b (Real.exp (-x)))
      (fun x ↦ Complex.conj_ofReal _) M hM
  let := hKc
  have hR'adj : R'.adjoint = R' :=
    ((IsSelfAdjoint.one (R := W(s) →L[ℂ] W(s))).sub
      (isSelfAdjoint_starProjection Kb)).adjoint_eq
  have hMψ (j : Fin n) (x : ℝ) : M (ψb j x) = (hφ j x).toLp _ := by
    apply Lp.ext
    filter_upwards [hM (ψb j x), SchwartzMap.coeFn_toLp
      (SchwartzMap.compSubConstCLM ℂ x (ψs j)) 2 (volume : Measure ℝ),
      (hφ j x).coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.compSubConstCLM_apply]
    change bb y * star (v j (-(y - x))) = bb y * star (v j (x - y))
    rw [neg_sub]
  have hvan (j : Fin n) (x : ℝ) : ∀ᵐ y : ℝ ∂volume, y < -Real.log p.2 →
      ((hφ j x).toLp _ : ℝ → ℂ) y = 0 := by
    filter_upwards [(hφ j x).coeFn_toLp] with y hy hlt
    rw [hy, hbbA y hlt, zero_mul]
  have hTadj := ((hr2 p.2 hB).2 χ hχ hsec T hGen hLine.1).2
  have hrowEq (j : Fin n) (x : ℝ) : Zr.adjoint (ψb j x) =
      R' (Jinc.adjoint (Lr (Ur.symm ((hφ j x).toLp _)))) := by
    simp only [Zr, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hMadj,
      hR'adj, hMψ, (hTadj _ (hvan j x)).2.1]
  have key := hκ (fun j ↦ (H j : ℝ → ℂ)) hHdecay D hD (N := Real.log p.1)
    (a := -Real.log p.2) (T := √(Real.log p.2)) (M := Ms) hMs hN0 haN hTM
    (by rw [neg_neg]; exact hTa) mask hmask hmask0 hmask1 Cr 0 le_rfl Jinc Llift
    Kb.starProjection A0 X Y (fun j x ↦ Zc (τH j x)) (fun j x ↦ Zr.adjoint (ψb j x))
    (compactIntervalSobolev_inclusion_injective Jinc hJ) Kb.isIdempotentElem_starProjection.eq
    (hOp.trans hFacL) (fun j f ↦ adjoint_comp_l2Convolution_ae Zc (H j) (CH j) (hCH j) f)
    (fun j f ↦ l2Convolution_comp_apply_ae Zr (v j) (ψs j) (fun x ↦ rfl) (Cψ j) (hCψ j) f)
    (fun j ↦ ⟨Zc.continuous.comp (continuous_toLp_compSubConstCLM (H j)),
      Zr.adjoint.continuous.comp (continuous_toLp_compSubConstCLM (ψs j))⟩)
    (fun j x ↦ sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_indicator τ hτ
      χ₀ Lf hLf hL0 Llift hL Kb (Mρ (τH j x)) (hv j x)) ?_ ?_ ?_
  · refine le_of_eq_of_le ?_ (key.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    · rfl
    · rw [neg_neg, zero_mul, zero_mul, Real.sqrt_zero, mul_zero, add_zero]
  · -- Columns above the window: the leakage.
    intro j x hx₁ _
    let rc : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ x (u j)
    let Gc : FlatW(s) := (M(χ₀) rc).toLp 2 νR(s)
    have hGc9 : (Gc : ℝ → ℂ) =ᵐ[volume] M(χ₀) rc :=
      ae_volume_of_ae_intervalSobolevMeasure (SchwartzMap.coeFn_toLp _ 2 νR(s))
    have hGc : (Gc : ℝ → ℂ) =ᵐ[volume] fun t ↦ H j (t - x) :=
      hGc9.trans (fourierMultiplier_criticalPhase_compSub_ae χ₀ Ur hUr (u j) x)
    have hrcc : HasCompactSupport rc := by
      have hcomp : (rc : ℝ → ℂ) = u j ∘ Homeomorph.subRight x := rfl
      rw [hcomp]
      exact (huc j).comp_homeomorph _
    have hrcs : tsupport rc ⊆ Ici (-Real.log p.2) := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_Ici
      have hy' : u j (y - x) ≠ 0 := hy
      have habs : |y - x| ≤ Ms := by
        by_contra hlt
        exact hy' (huz j _ (not_le.mp hlt))
      rw [mem_Ici]
      linarith only [neg_abs_le (y - x), habs, hx₁, hTM]
    have hGcK : Ls Gc ∈ Kb := (hBand p.2 hB).2 rc hrcc hrcs Gc hGc9
    have hcol := sq_norm_complement_annularLift_orderZeroLift_maskedTranslate_le_of_mem_indicator
      τ hτ χ₀ Lf hLf hL0 Llift hL Ls hLs Kb (Mρ (τH j x)) (hv j x) Gc hGc hGcK
    refine hcol.trans ?_
    rw [zero_mul, zero_mul, add_zero]
    have hI : 0 ≤ ∫ t, (1 + t ^ 2) ^ (s / 2) * ‖1 - mask t‖ ^ 2 * ‖H j (t - x)‖ ^ 2 :=
      integral_nonneg fun t ↦ by positivity
    linarith only [hI]
  · -- Rows: the bound normalized at the centre.
    intro j x
    rw [hrowEq j x]
    exact sq_norm_reflectedRow_le_of_cutoff χ₀ Ur hUr Ls Kb (hBand p.2 hB).2 b₀ hbSmooth hbAnti
      hb01 hbHigh (v j) (hvc j) (fun g ↦ ‖R' (Jinc.adjoint (Lr (Ur.symm g)))‖ ^ 2) x
      (hRow Ur hUr Lr hLr Jinc hJ Ls hLs Kb j x) (hφ j x)
  · -- Rows vanish to the left of the frequency cutoff.
    intro j x hx
    rw [hrowEq j x, toLp_reflectedRow_eq_zero_of_lt hbbA
      (fun y hy ↦ hvz j y (by rw [abs_of_neg (by linarith only [hy, hMs])]; linarith only [hy]))
      hx (hφ j x),
      map_zero, map_zero, map_zero, map_zero]

end AngularDefect

/-! ### The summable bound over the types -/

section AngularDefectSum

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "modulus" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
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
local notation "classOf" => (QuotientGroup.mk : Iₛ → Jₛ)
local notation "dd" => Fintype.card (InfinitePlace F)
local notation "eProd" => ContinuousMulEquiv.prodUnits
  (InfiniteAdeleRing F) ((v : S) → HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "eFin" => ContinuousMulEquiv.piUnits
  (M := fun v : S ↦ HeightOneSpectrum.adicCompletion F (Subtype.val v))
local notation "finAt(" v ")" => fun x ↦
  classOf ((eProd).symm (1, (eFin).symm (@Pi.mulSingle _ _ _ (Classical.decEq _) v x)))
local notation "Q(" o "," Ψ ")" =>
  bruhatCompactAngularProjection (continuousSIdeleQuotientNorm F S)
    (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
    (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) o Ψ

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local instance instDefectNormOneLocallyCompact :
    LocallyCompactSpace (continuousSIdeleQuotientNorm F S).toMonoidHom.ker :=
  (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S)).isCompact_ker.isClosed
    |>.locallyCompactSpace

/-- A common support radius for the kernels `uᵢ` of the radial split and for every family of
functions supported in the logarithmic norms of the supports of the tests `Ψᵢ`. -/
private theorem exists_supportRadius_radialSplit {n : ℕ} (u : Fin n → 𝓢(ℝ, ℂ))
    (huc : ∀ i, HasCompactSupport (u i : ℝ → ℂ)) (Ψ : Fin n → BruhatCompactSupport Jₛ) :
    ∃ Ms : ℝ, 0 ≤ Ms ∧ (∀ i x, Ms < |x| → u i x = 0) ∧
      ∀ v : Fin n → 𝓢(ℝ, ℂ), (∀ i, tsupport (v i : ℝ → ℂ) ⊆ ℓ '' tsupport (Ψ i).val) →
        ∀ i x, Ms < |x| → v i x = 0 := by
  have hℓ : Continuous ℓ := (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuousSIdeleQuotientNorm F S).continuous)).log
      fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  choose Ru hRu0 hRu using fun i ↦ exists_eq_zero_of_lt_abs_of_hasCompactSupport (huc i)
  choose Rv hRv using fun i ↦ ((Ψ i).property.2.isCompact.image hℓ).isBounded.exists_norm_le
  have hle (i : Fin n) : Ru i + |Rv i| ≤ ∑ j, (Ru j + |Rv j|) :=
    Finset.single_le_sum (f := fun j ↦ Ru j + |Rv j|)
      (fun j _ ↦ add_nonneg (hRu0 j) (abs_nonneg _)) (Finset.mem_univ i)
  refine ⟨∑ j, (Ru j + |Rv j|), Finset.sum_nonneg fun j _ ↦ add_nonneg (hRu0 j) (abs_nonneg _),
    fun i x hx ↦ hRu i x ?_, fun v hv i x hx ↦ ?_⟩
  · linarith [hle i, abs_nonneg (Rv i)]
  · by_contra hne
    have h1 := hRv i x (hv i (subset_tsupport _ hne))
    rw [Real.norm_eq_abs] at h1
    linarith [hle i, hRu0 i, le_abs_self (Rv i)]

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. Row B′ of #7354: a summable bound of the
projection defects of the angular types. For a compact test `Φ` on `Jₛ` there are `Bd ≥ 0`,
summable over the angular types, and `M ≥ 0` with the following property. For every type `ω`,
every cutoff pair `p` with `20 ≤ log p.1`, `0 < p.2 ≤ p.1`, `M + 1 ≤ √(log p.2)` and
`2 √(log p.2) < log p.2`, and every actual order-zero operator `A₀` at `p` of the angular piece
`Q(ω, Φ)` (as in `tendsto_hilbertTrace_weightedProjectionDefect_of_profiles`), the weighted
projection defect satisfies
`‖tr ((J P - J) L A₀)‖ ≤ Bd ω ((M + √(log p.2)) / log p.2 + (log p.1)^{-1/2})`.
Reconstruction: p. 515 treats one angular type at a time, and the paper does not sum the
projection defects over the types. The bound combines the radial split B2, the finite family of
finite parts B5 (`exists_finiteFamily_sLocalFiniteRestriction`), the uniform constants B4 and the
absorption of the archimedean parameters (`exists_summable_logTest_angularPiece_le`) in
`norm_hilbertTrace_weightedProjectionDefect_le_of_factorization`; the types that are not trivial
on the open subgroups of B5 have vanishing pieces. -/
theorem exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_le {s : ℝ}
    (hs : 0 ≤ s) (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport Jₛ) :
    ∃ (Bd : PontryaginDual J₁ → ℝ) (Ms : ℝ), Summable Bd ∧ (∀ om, 0 ≤ Bd om) ∧ 0 ≤ Ms ∧
      ∀ (om : PontryaginDual J₁) (p : ℝ × ℝ), 20 ≤ Real.log p.1 → 0 < p.2 → p.2 ≤ p.1 →
        Ms + 1 ≤ √(Real.log p.2) → 2 * √(Real.log p.2) < Real.log p.2 →
      ∀ ε : ℝ, 0 < ε → ε ≤ (1 + |p.1|)⁻¹ →
      ∀ (ρ : Jₛ → ℝ) (b₀ : ℝ → ℝ), ContDiff ℝ (∞ : ℕ∞ω) b₀ → Antitone b₀ →
        (∀ r, 0 ≤ b₀ r ∧ b₀ r ≤ 1) → (∀ r, p.2 ≤ r → b₀ r = 0) →
      ∀ (Jinc : W(s) →L[ℂ] W(0)), (∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) →
      ∀ (Llift : W(0) →L[ℂ] W(s)), (∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)]
        {q : Jₛ | (((modulus) q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (f : Jₛ → ℂ)) →
      ∀ A0 : nuclearEndomorphisms W(0),
      (∃ (hρ : IsModulatedCutoff modulus p.1 ε ρ) (χ : PontryaginDual Jₛ)
        (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = om ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ om χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (b₀ (Real.exp (-x)) : ℂ) * r x) ∧
        p.1⁻¹ + ε < p.1 - ε ∧
        sLocalReflectedPolarLineData (F := F) (S := S) om p.2 T ∧
        A0.val = ((lpCutoffMultiplier ν(0) ρ hρ.measurable hρ.abs_le_one).comp
          (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl (Q(om, Φ)))).comp
            (T.adjoint.comp (M.comp T))) →
      ‖(let K : Submodule ℂ W(s) := full(s, hs, om, p.2)
        letI : CompleteSpace K :=
          (show IsClosed (K : Set W(s)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
        let E := (Jinc.comp K.starProjection - Jinc).comp Llift
        hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩)‖ ≤
        Bd om * ((Ms + √(Real.log p.2)) / Real.log p.2 + (√(Real.log p.1))⁻¹) := by
  classical
  -- The radial split (B2) and a common support radius.
  have h2 := exists_sLocalFullReflected_flatFactorization_angular τ hτ Φ
  obtain ⟨n, u, Ψ, huc, h2⟩ := h2
  have hsr := exists_supportRadius_radialSplit u huc Ψ
  obtain ⟨Ms, hMs, huz, hvz⟩ := hsr
  -- The finite parts (B5): a neighbourhood on which all `Ψᵢ` are invariant.
  choose V hV hVinv using fun i ↦ BruhatCompactSupport.exists_nhds_forall_subgroup_invariant (Ψ i)
  have hfam := exists_finiteFamily_sLocalFiniteRestriction (⋂ i, V i) (Filter.iInter_mem.mpr hV)
  obtain ⟨U, Φfin, -, hUmem, hfin⟩ := hfam
  -- The uniform constants (B4), the absorption (B5) and the bound of one type.
  have hdec := exists_norm_fourierMultiplier_criticalPhase_le_uniform Φfin
    (⌈s⌉₊ + 4 * ⌈s / 2⌉₊ + 8)
  obtain ⟨CD, k, hCD0, hdec⟩ := hdec
  have hrowU := exists_sq_norm_complement_inclusion_adjoint_reflectedRow_le_uniform hs Φfin hMs
  obtain ⟨Crow, hCrow0, hrowU⟩ := hrowU
  have habs := exists_summable_logTest_angularPiece_le τ hτ Ψ (dd + 1)
  obtain ⟨Sb, hSbs, hSb0, habs⟩ := habs
  have hper := norm_hilbertTrace_weightedProjectionDefect_le_of_factorization hs τ hτ
  obtain ⟨κ, hκ0, hper⟩ := hper
  let qf (i : Fin n) : ℝ :=
    (Finset.Iic (k, ⌈s⌉₊ + 4 * ⌈s / 2⌉₊ + 8)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2)
      (𝓕 (u i))
  have hqf (i : Fin n) : 0 ≤ qf i := apply_nonneg _ _
  have hc0 : 0 ≤ κ * CD * √Crow * ∑ i, qf i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hqf i)
  have hex : ∃ Bd : PontryaginDual J₁ → ℝ, ∀ om, Bd om = κ * CD * √Crow * (∑ i, qf i) * Sb om :=
    ⟨fun om ↦ κ * CD * √Crow * (∑ i, qf i) * Sb om, fun _ ↦ rfl⟩
  obtain ⟨Bd, hBd⟩ := hex
  have hBd0 (om : PontryaginDual J₁) : 0 ≤ Bd om := by
    rw [hBd]
    exact mul_nonneg hc0 (hSb0 om)
  refine ⟨Bd, Ms, ?_, hBd0, hMs, ?_⟩
  · rw [show Bd = fun om ↦ κ * CD * √Crow * (∑ i, qf i) * Sb om from funext hBd]
    exact hSbs.mul_left _
  intro om p hN0 hB hRad hTM hTa ε hε0 hε ρ b₀ hbS hbA hb01 hbH Jinc hJ Llift hL A0 hAct
  have h2om := h2 om
  obtain ⟨χ₀, Lf, U₀, v, hχ₀, hsec₀, hLf, -, hv, hvc, hvsupp, hFac⟩ := h2om
  have hlog2 : 0 < Real.log p.2 := by
    linarith only [hTa, mul_nonneg zero_le_two (Real.sqrt_nonneg (Real.log p.2))]
  have hgex : ∃ g : ℝ, g = (Ms + √(Real.log p.2)) / Real.log p.2 + (√(Real.log p.1))⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := hgex
  rw [← hg]
  have hg0 : 0 ≤ g := hg ▸
    add_nonneg (div_nonneg (add_nonneg hMs (Real.sqrt_nonneg _)) hlog2.le)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have key := hper om (Q(om, Φ)) u v χ₀ Lf hχ₀ hsec₀ hLf huc hvc hFac Ms hMs huz
    (hvz v hvsupp)
  by_cases htriv : ∀ w : S, ∀ x ∈ U w, χ₀ (finAt(w) x) = 1
  · -- The types trivial on the `U_v`: the constants of B4 and the absorption.
    have hR := habs om χ₀ hχ₀ hsec₀
    obtain ⟨R, hR0, hreal, hcplx, hlt⟩ := hR
    have hfin' := hfin χ₀ htriv
    have h1R : 1 ≤ 1 + R := by linarith
    have hRpos : 0 < 1 + R := by linarith
    have hMex : ∃ Mω : ℝ, Mω = Sb om / (1 + R) ^ (dd + 1) := ⟨_, rfl⟩
    obtain ⟨Mω, hMω⟩ := hMex
    have hMω0 : 0 ≤ Mω := hMω ▸ div_nonneg (hSb0 om) (by positivity)
    have hvb (i : Fin n) (x : ℝ) : ‖v i x‖ ≤ Mω ∧ ‖deriv (v i) x‖ ≤ Mω := by
      have h12 := hlt i (v i) (hv i) x
      obtain ⟨h1, h2⟩ := h12
      rw [hMω, le_div_iff₀' (by positivity), le_div_iff₀' (by positivity)]
      exact ⟨h1, h2⟩
    let D (i : Fin n) : ℝ := CD * (1 + R) ^ dd * qf i
    have hD (i : Fin n) (t : ℝ) : ‖M(χ₀) (u i) t‖ ≤
        D i * (1 + |t|) ^ (-((⌈s⌉₊ + 4 * ⌈s / 2⌉₊ + 8 : ℕ) : ℝ)) := by
      refine (hdec χ₀ R hR0 hfin' hreal hcplx (u i) t).trans ?_
      have hpow : (1 + R) ^ ((dd : ℝ) / 2) ≤ (1 + R) ^ dd := by
        rw [← Real.rpow_natCast]
        have hd0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg dd
        exact Real.rpow_le_rpow_of_exponent_le h1R (by linarith only [hd0])
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hCD0) (hqf i)) (by positivity)
    have hdiv : (1 + R) ^ dd * ((1 + R) * Mω) = Sb om := by
      rw [hMω, pow_succ]
      field_simp [hRpos.ne']
    refine (key D hD (Crow * ((1 + R) * Mω) ^ 2) ?_ p hN0 hB hRad hTM hTa ε hε0 hε ρ b₀ hbS hbA
      hb01 hbH Jinc hJ Llift hL A0 hAct).trans (le_of_eq ?_)
    · intro U' hU' Lr hLr Jinc' hJ' Ls hLs Kb _ i x b hb hb1 hbi hbV hφ G hG hGK
      refine (hrowU τ hτ χ₀ R hR0 hfin' hreal hcplx U' hU' Lr hLr Jinc' hJ' Ls hLs Kb (v i)
        ((v i).smooth 1) (hvz v hvsupp i) Mω (fun x ↦ (hvb i x).1)
        (fun x ↦ (hvb i x).2) x b hb hb1 hbi hbV hφ G hG hGK).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hhalf : (1 + R) ^ (1 / 2 : ℝ) ≤ (1 + R) ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1R (by norm_num)
      calc Crow * (1 + R) ^ (1 / 2 : ℝ) * Mω ^ 2 ≤ Crow * (1 + R) ^ 2 * Mω ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hCrow0) (by positivity)
        _ = Crow * ((1 + R) * Mω) ^ 2 := by ring
    · have hsq : √(max (Crow * ((1 + R) * Mω) ^ 2) 0) = √Crow * ((1 + R) * Mω) := by
        rw [max_eq_left (by positivity), Real.sqrt_mul hCrow0, Real.sqrt_sq (by positivity)]
      rw [hsq, hBd, ← hg]
      calc ∑ i, κ * D i * (√Crow * ((1 + R) * Mω)) * g
          = ∑ i, κ * CD * √Crow * ((1 + R) ^ dd * ((1 + R) * Mω)) * g * qf i :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [D]; ring
        _ = κ * CD * √Crow * (∑ i, qf i) * Sb om * g := by
            rw [hdiv, ← Finset.mul_sum]
            ring
  · -- The other types: the pieces of the radial split vanish.
    push Not at htriv
    obtain ⟨w, x₀, hx₀, hne⟩ := htriv
    have hins := sLocalFiniteInsertion_properties (S := S) w
    let f : (w.val.adicCompletion F)ˣ →* Jₛ :=
      { toFun := finAt(w), map_one' := hins.1, map_mul' := hins.2.1 }
    have hk : finAt(w) x₀ ∈ J₁ := (hUmem w x₀ hx₀).2
    have hne' : om ⟨_, hk⟩ ≠ 1 := by
      rw [← hχ₀]
      exact hne
    have hsub (i : Fin n) : ((U w).map f : Set Jₛ) ⊆ V i := by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_iInter.mp (hUmem w y hy).1 i
    have hvzero (i : Fin n) (x : ℝ) : v i x = 0 := by
      rw [hv i x]
      have hQ (h : J₁) : (Q(om, Ψ i)).val (h.val * QuotientGroup.mk (τ (expLog x))) = 0 :=
        bruhatCompactAngularProjection_apply_eq_zero_of_ne_one (continuousSIdeleQuotientNorm F S)
          (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
          (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) om (Ψ i)
          ⟨_, hk⟩ (hVinv i ((U w).map f) (hsub i) (f x₀) ⟨x₀, hx₀, rfl⟩) hne' _
      simp only [hQ, zero_mul, integral_zero]
    choose D hD using fun i ↦
      schwartz_norm_le_one_add_abs_rpow_neg (M(χ₀) (u i)) (⌈s⌉₊ + 4 * ⌈s / 2⌉₊ + 8)
    refine (key D hD 0 ?_ p hN0 hB hRad hTM hTa ε hε0 hε ρ b₀ hbS hbA hb01 hbH Jinc hJ Llift hL
      A0 hAct).trans ?_
    · intro U' hU' Lr hLr Jinc' hJ' Ls hLs Kb _ i x b hb hb1 hbi hbV hφ G hG hGK
      have hφ0 : hφ.toLp _ = 0 := by
        refine Lp.ext (hφ.coeFn_toLp.trans ?_)
        filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with y hy
        rw [hy, hvzero, star_zero, mul_zero, Pi.zero_apply]
      rw [hφ0]
      simp
    · simp only [max_self, Real.sqrt_zero, mul_zero, zero_mul, Finset.sum_const_zero]
      exact mul_nonneg (hBd0 om) hg0

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. Row B′ of #7354 along cofinal filters.
For a compact test `Φ` on `Jₛ` there is `Bd ≥ 0`, summable over the angular types, such that for
every filter `l ≤ atTop ×ˢ atTop` with `p.2 ≤ p.1` eventually there is `g` with `g → 0` along `l`
and the following property: eventually along `l`, for every type `ω` and every actual order-zero
operator `A₀` at `p` of the angular piece `Q(ω, Φ)` (as in
`tendsto_hilbertTrace_weightedProjectionDefect_of_profiles`), the weighted projection defect
satisfies `‖tr ((J P - J) L A₀)‖ ≤ Bd ω g(p)`.
Reconstruction: as for `exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_le`,
with `g(p) = (M + √(log p.2)) / log p.2 + (log p.1)^{-1/2}`. -/
theorem exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_eventually_le {s : ℝ}
    (hs : 0 ≤ s) (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport Jₛ) :
    ∃ Bd : PontryaginDual J₁ → ℝ, Summable Bd ∧ (∀ om, 0 ≤ Bd om) ∧
      ∀ l : Filter (ℝ × ℝ), l ≤ atTop ×ˢ atTop → (∀ᶠ p in l, p.2 ≤ p.1) →
      ∃ g : ℝ × ℝ → ℝ, Tendsto g l (𝓝 0) ∧ ∀ᶠ p in l, ∀ om : PontryaginDual J₁,
      ∀ ε : ℝ, 0 < ε → ε ≤ (1 + |p.1|)⁻¹ →
      ∀ (ρ : Jₛ → ℝ) (b₀ : ℝ → ℝ), ContDiff ℝ (∞ : ℕ∞ω) b₀ → Antitone b₀ →
        (∀ r, 0 ≤ b₀ r ∧ b₀ r ≤ 1) → (∀ r, p.2 ≤ r → b₀ r = 0) →
      ∀ (Jinc : W(s) →L[ℂ] W(0)), (∀ f, (Jinc f : Jₛ → ℂ) =ᵐ[ν(0)] (f : Jₛ → ℂ)) →
      ∀ (Llift : W(0) →L[ℂ] W(s)), (∀ f, (Llift f : Jₛ → ℂ) =ᵐ[ν(s)]
        {q : Jₛ | (((modulus) q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (f : Jₛ → ℂ)) →
      ∀ A0 : nuclearEndomorphisms W(0),
      (∃ (hρ : IsModulatedCutoff modulus p.1 ε ρ) (χ : PontryaginDual Jₛ)
        (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = om ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ om χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (b₀ (Real.exp (-x)) : ℂ) * r x) ∧
        p.1⁻¹ + ε < p.1 - ε ∧
        sLocalReflectedPolarLineData (F := F) (S := S) om p.2 T ∧
        A0.val = ((lpCutoffMultiplier ν(0) ρ hρ.measurable hρ.abs_le_one).comp
          (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl (Q(om, Φ)))).comp
            (T.adjoint.comp (M.comp T))) →
      ‖(let K : Submodule ℂ W(s) := full(s, hs, om, p.2)
        letI : CompleteSpace K :=
          (show IsClosed (K : Set W(s)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
        let E := (Jinc.comp K.starProjection - Jinc).comp Llift
        hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩)‖ ≤ Bd om * g p := by
  have hmain := exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_le hs τ hτ Φ
  obtain ⟨Bd, Ms, hBs, hB0, hMs, hmain⟩ := hmain
  refine ⟨Bd, hBs, hB0, fun l hl hRad ↦ ⟨fun p ↦
    (Ms + √(Real.log p.2)) / Real.log p.2 + (√(Real.log p.1))⁻¹, ?_, ?_⟩⟩
  · have h1 : Tendsto (fun p : ℝ × ℝ ↦ Real.log p.1) l atTop :=
      Real.tendsto_log_atTop.comp (tendsto_fst.mono_left hl)
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ Real.log p.2) l atTop :=
      Real.tendsto_log_atTop.comp (tendsto_snd.mono_left hl)
    have ha := ((tendsto_const_nhds (x := Ms)).div_atTop h2).add
      (tendsto_sqrt_div_self_atTop.comp h2)
    have hb := (Real.tendsto_sqrt_atTop.comp h1).inv_tendsto_atTop
    have h := ha.add hb
    rw [add_zero, add_zero] at h
    exact h.congr fun p ↦ by simp only [Function.comp_apply, Pi.inv_apply, add_div]
  · have h2 : Tendsto (fun p : ℝ × ℝ ↦ Real.log p.2) l atTop :=
      Real.tendsto_log_atTop.comp (tendsto_snd.mono_left hl)
    filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_fst.mono_left hl)).eventually_ge_atTop
      20, (tendsto_snd.mono_left hl).eventually_gt_atTop (0 : ℝ), hRad,
      (Real.tendsto_sqrt_atTop.comp h2).eventually_ge_atTop (Ms + 1),
      (tendsto_sqrt_div_self_atTop.comp h2).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h2.eventually_gt_atTop 0] with p hp1 hp2 hp3 hp4 hp5 hp6
    intro om
    have hTa : 2 * √(Real.log p.2) < Real.log p.2 := by
      have h := hp5
      rw [Function.comp_apply, div_lt_iff₀ hp6] at h
      linarith
    exact hmain om p hp1 hp2 hp3 hp4 hTa

end AngularDefectSum

end RiemannMasullo
