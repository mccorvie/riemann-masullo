module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualFixedBandTraceClass
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPhaseSplit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedAdjoint
import RiemannMasullo.Ch12_TraceGeometric.Sec4_RadialTestProfile
import RiemannMasullo.ForMathlib.Analysis.Fourier.L2Convolution

/-!
# The flat factorization of the actual order-zero compressed operator

Input L11 to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354).

The actual order-zero operators of the cofinal theorem
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_orderZero`) are
`R CΦ T* M T`: a reflected coordinate map `T`, the frequency cutoff `M` (multiplication by
`b (e^{-x})`, with `b = 0` above the band radius `B`), the adjoint `T*`, the quotient test action
`CΦ` and the spatial cutoff `R` (multiplication by a function `ρ` of the logarithmic norm).

* `IsModulatedCutoff.exists_eq_comp_logNorm`. A modulated cutoff on `Jₛ` for the norm is
  `ρ ∘ ℓ` for a measurable `ρ : ℝ → ℝ` bounded by one and vanishing above `log Λ` (this is
  proved inside the cofinal theorem for its specific cutoff, and is not public there).
* `exists_sLocalFullReflected_flatFactorization_orderZero` (L11). There are a character `χ₀`, the
  order-zero lift `Lf`, the unitary `U` of the Tate phase, the norm-one log test `k` of `Φ`,
  its Dixmier–Malliavin factors `k = u₁ ⋆ v₁ + u₂ ⋆ k`, the kernels `H = (U* u₁, U* u₂)` and
  `ψ = (v₁, k)` and their `L²` convolution operators `C_H`, `C_ψ`, such that every actual
  operator factors as `R CΦ T* M T = Σᵢ (Lf Mρ C_{Hᵢ}) (C_{ψᵢ} M T)`, where `Mρ` is
  multiplication by `ρ` on `L²(ℝ)`.

The proof: `M T v` vanishes below `-log B`, so `w = T* M T v` lies in the full band and
`T w = M T v` (`sLocalFullReflected_adjoint_eq_lift`); on the full band
`R CΦ = Lf K` with `K w = ρ · (q ⋆ T w)` (`exists_sLocalFullPW_upperCutoff_factor_orderZero`);
the kernel `q` is the phase multiplier of `k`, which splits as `H₁ ⋆ v₁ + H₂ ⋆ k`
(`exists_criticalPhase_dixmierMalliavin_split`); and the `L²` convolution operators compose
(`l2ConvolutionCLM_eq_comp_add_comp`).
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped Convolution FourierTransform NNReal NumberField.AdeleRing SchwartzMap

namespace RiemannMasullo

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "N" => sIdeleQuotientNorm F S
local notation "modulus" => continuousSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => Lp ℂ 2 ν(s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "cmul" => ContinuousLinearMap.mul ℂ ℂ
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
local notation "M(" χ ")" => SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))
local notation "fullBand(" ω "," B ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0) le_rfl halfPos ω B

/-- The logarithm of the norm of `τ (exp x)` is `x`. -/
private theorem logNorm_mk_expLog (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (x : ℝ) : ℓ (QuotientGroup.mk (τ (expLog x)) : Jₛ) = x := by
  have hn := (sIdeleQuotientNorm_mk F S (τ (expLog x))).trans (hτ (expLog x))
  change Real.log ((sIdeleQuotientNorm F S (QuotientGroup.mk (τ (expLog x)))).val : ℝ) = x
  rw [hn]
  have h := congrArg Multiplicative.toAdd
    (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd x))
  exact (positiveRealLogEquiv_apply _).symm.trans h

private theorem norm_pos_real (g : Jₛ) : 0 < ((N g).val : ℝ) :=
  NNReal.coe_pos.mpr (Units.zero_lt (N g))

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The spatial cutoff of the actual operators.
A modulated cutoff `ρJ` on `Jₛ` for the norm is a function of the logarithmic norm:
`ρJ = ρ ∘ ℓ` with `ρ x = ρJ (τ (e^x))` measurable, bounded by one and zero above `log Λ`. -/
theorem IsModulatedCutoff.exists_eq_comp_logNorm
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) {Λ ε : ℝ} {ρJ : Jₛ → ℝ}
    (hρ : IsModulatedCutoff modulus Λ ε ρJ) :
    ∃ ρ : ℝ → ℝ, Measurable ρ ∧ (∀ x, |ρ x| ≤ 1) ∧ (∀ x, Real.log Λ < x → ρ x = 0) ∧
      ρJ = ρ ∘ ℓ := by
  let σ : ℝ → Jₛ := fun x ↦ QuotientGroup.mk (τ (expLog x))
  have hσc : Continuous σ := QuotientGroup.continuous_mk.comp
    (τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd))
  obtain ⟨qp, -, hqp, -⟩ := hρ.profile
  refine ⟨fun x ↦ ρJ (σ x), hρ.measurable.comp hσc.measurable, fun x ↦ hρ.abs_le_one _,
    fun x hx ↦ ?_, ?_⟩
  · by_contra hne
    have hmem : σ x ∈ tsupport ρJ := subset_closure (mem_support.mpr hne)
    have hle : ((modulus (σ x)).val : ℝ) ≤ Λ := (hρ.support_subset hmem).2
    have hlog : ℓ (σ x) = x := logNorm_mk_expLog τ hτ x
    have hle' : ℓ (σ x) ≤ Real.log Λ := Real.log_le_log (norm_pos_real _) hle
    linarith
  · funext g
    change ρJ g = ρJ (σ (ℓ g))
    rw [hqp g, hqp (σ (ℓ g))]
    congr 1
    have h1 : ℓ (σ (ℓ g)) = ℓ g := logNorm_mk_expLog τ hτ (ℓ g)
    exact (Real.log_injOn_pos (norm_pos_real _) (norm_pos_real _) h1).symm

set_option maxHeartbeats 400000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. The actual order-zero operators.
Lemma L11 of the cofinal projection comparison (#7354): the flat factorization.
There are a character `χ₀` (restricting to `ω` on `J₁`, trivial on `τ`), the order-zero lift
`Lf v = d⁻¹ χ₀⁻¹ v ∘ ℓ`, the unitary `U` multiplying Fourier transforms by the conjugate Tate
phase, the norm-one log test `k` of `Φ` (compactly supported), compactly supported Schwartz
`u₁, v₁, u₂` with `k = u₁ ⋆ v₁ + u₂ ⋆ k`, kernels `H = (M u₁, M u₂)` (`M` the Tate phase
multiplier, so `Hᵢ = U* uᵢ`) and `ψ = (v₁, k)`, and their `L²(ℝ)` convolution operators
`C_H, C_ψ`, such that the following holds. Let `B > 0`, let `T` be a contraction with the
reflected generator property for a character `χ` restricting to `ω` and trivial on `τ`, let
`M` multiply by `b (e^{-x})` with `b = 0` above `B`, let `R` multiply by `ρ ∘ ℓ` for a
measurable `ρ` bounded by one and zero above some `Tmax`, and let `Mρ` multiply by `ρ` on
`L²(ℝ)`. Then `R CΦ T* M T = Σᵢ (Lf Mρ C_{Hᵢ}) (C_{ψᵢ} M T)`, `CΦ` the quotient test action
of `Φ`.
Deviation: the hypotheses are the components of the order-zero data `Actual` of
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_orderZero`; the cutoff
`ρ` is obtained from `IsModulatedCutoff.exists_eq_comp_logNorm`. -/
theorem exists_sLocalFullReflected_flatFactorization_orderZero
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (ω : PontryaginDual J₁)
    (Φ : BruhatCompactSupport Jₛ) :
    ∃ (χ₀ : PontryaginDual Jₛ) (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
      (k u₁ v₁ u₂ : 𝓢(ℝ, ℂ)) (H ψ : Fin 2 → 𝓢(ℝ, ℂ)) (CH Cψ : Fin 2 → FlatL2 →L[ℂ] FlatL2),
      χ₀.comp include₁ = ω ∧ (∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1) ∧
      (∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ₀ q : ℂ)⁻¹ * v (ℓ q)) ∧
      (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ₀) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) ∧
      (∀ x : ℝ, k x =
        ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) ∧
      HasCompactSupport k ∧ HasCompactSupport u₁ ∧ HasCompactSupport v₁ ∧
      HasCompactSupport u₂ ∧
      (k : ℝ → ℂ) = (u₁ : ℝ → ℂ) ⋆[cmul] (v₁ : ℝ → ℂ) + (u₂ : ℝ → ℂ) ⋆[cmul] (k : ℝ → ℂ) ∧
      H 0 = M(χ₀) u₁ ∧ H 1 = M(χ₀) u₂ ∧ ψ 0 = v₁ ∧ ψ 1 = k ∧
      (∀ i v, (CH i v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, H i (x - y) * v y) ∧
      (∀ i v, (Cψ i v : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, ψ i (x - y) * v y) ∧
      ∀ B : ℝ, 0 < B → ∀ χ : PontryaginDual Jₛ, χ.comp include₁ = ω →
        (∀ t, χ (QuotientGroup.mk (τ t)) = 1) →
        ∀ T : W(0) →L[ℂ] FlatL2, sLocalFullReflectedGenAE τ ω χ T → ‖T‖ ≤ 1 →
        ∀ b : ℝ → ℂ, (∀ r, B < r → b r = 0) →
        ∀ M : FlatL2 →L[ℂ] FlatL2,
          (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b (Real.exp (-x)) * r x) →
        ∀ (ρ : ℝ → ℝ) (Tmax : ℝ), Measurable ρ → (∀ x, |ρ x| ≤ 1) →
          (∀ x, Tmax < x → ρ x = 0) →
        ∀ R : W(0) →L[ℂ] W(0), (∀ v, (R v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρ (ℓ q) : ℂ) * v q) →
        ∀ Mρ : FlatL2 →L[ℂ] FlatL2, (∀ r, (Mρ r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * r x) →
          (R.comp (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl Φ)).comp
              (T.adjoint.comp (M.comp T)) =
            ∑ i : Fin 2, (Lf.toContinuousLinearMap.comp (Mρ.comp (CH i))).comp
              ((Cψ i).comp (M.comp T)) := by
  have h := exists_sLocalFullReflectedCoordinates_uniform_orderZero (F := F) (S := S) τ hτ ω
  obtain ⟨χ₀, Q, Lf, U, h⟩ := h
  obtain ⟨hχ₀, hsec₀, -, -, hLf, h⟩ := h
  obtain ⟨hU, hT₀, hBands⟩ := h
  let quotient : Iₛ →ₜ* Jₛ :=
    ⟨QuotientGroup.mk' (sProjectedDiagonal F S), QuotientGroup.continuous_mk⟩
  let σ := quotient.comp τ
  have hσ : RightInverse σ N := fun t ↦ (sIdeleQuotientNorm_mk F S (τ t)).trans (hτ t)
  have hkex := SLocalRadialAction.exists_normOneCharacterLogTest F S σ hσ Φ ω
  obtain ⟨k, hkex⟩ := hkex
  obtain ⟨hkc, hk⟩ := hkex
  have hdm := exists_criticalPhase_dixmierMalliavin_split χ₀ k hkc
  obtain ⟨u₁, v₁, u₂, H₁, H₂, hdm⟩ := hdm
  obtain ⟨hu₁, hv₁, hu₂, hH₁, hH₂, hsplit, hMk⟩ := hdm
  let H : Fin 2 → 𝓢(ℝ, ℂ) := ![H₁, H₂]
  let ψ : Fin 2 → 𝓢(ℝ, ℂ) := ![v₁, k]
  choose CH hCH using fun i ↦ exists_l2ConvolutionCLM_schwartz (H i)
  choose Cψ hCψ using fun i ↦ exists_l2ConvolutionCLM_schwartz (ψ i)
  have hCqex := exists_l2ConvolutionCLM_schwartz (M(χ₀) k)
  obtain ⟨Cq, hCq, -⟩ := hCqex
  have hCqSplit : Cq = (CH 0).comp (Cψ 0) + (CH 1).comp (Cψ 1) :=
    l2ConvolutionCLM_eq_comp_add_comp hMk hCq (hCH 0).1 (hCψ 0).1 (hCH 1).1 (hCψ 1).1
  refine ⟨χ₀, Lf, U, k, u₁, v₁, u₂, H, ψ, CH, Cψ, hχ₀, hsec₀, hLf, hU, hk, hkc, hu₁, hv₁, hu₂,
    hsplit, hH₁, hH₂, rfl, rfl, fun i ↦ (hCH i).1, fun i ↦ (hCψ i).1, ?_⟩
  intro B hB χ hχ hsec T hT hTn b hb M hM ρ Tmax hρm hρ1 hρT R hR Mρ hMρ
  have hχeq : χ = χ₀ :=
    pontryaginDual_sIdeleQuotient_eq_of_section τ hτ (hχ.trans hχ₀.symm) hsec hsec₀
  have hT' : sLocalFullReflectedGenAE τ ω χ₀ T := hχeq ▸ hT
  have hBB := hBands B hB
  obtain ⟨hRec, hSupp₀, hRange, -⟩ := hBB
  have hTU : ∀ u ∈ fullBand(ω,B), T u = U (Q u) :=
    sLocalFullReflectedGenAE_apply_eq_of_mem τ hτ ω hχ₀ hsec₀ hχ₀ hsec₀ hT' hT₀ B
  have hSupp : ∀ u ∈ fullBand(ω,B), ∀ᵐ y : ℝ ∂volume, y < -Real.log B → T u y = 0 := by
    intro u hu
    rw [hTU u hu]
    exact hSupp₀ u hu
  have hfac := exists_sLocalFullPW_upperCutoff_factor_orderZero τ hτ ω χ₀ hχ₀ hsec₀ B T Lf hT'
    hSupp hLf Φ Tmax ρ hρm hρ1 hρT
  obtain ⟨k', q', K, hfac⟩ := hfac
  obtain ⟨hk', hq', -, hEq, hKrow⟩ := hfac
  have hkk : k' = k := SchwartzMap.ext fun x ↦ (hk' x).trans (hk x).symm
  have hqq : q' = M(χ₀) k := by
    rw [← hkk]
    exact eq_fourierMultiplier_criticalPhase_of_fourier χ₀ hq'
  have hR' : R = lpCutoffMultiplier ν(0) (ρ ∘ ℓ) (hρm.comp (Real.measurable_log.comp
      (NNReal.continuous_coe.comp (Units.continuous_val.comp
        (continuousSIdeleQuotientNorm F S).continuous)).measurable)) (fun g ↦ hρ1 (ℓ g)) := by
    ext1 v
    exact Lp.ext ((hR v).trans (lpCutoffMultiplier_apply _ _ _ _ v).symm)
  ext1 v
  let r : FlatL2 := M (T v)
  have hr : ∀ᵐ x : ℝ ∂volume, x < -Real.log B → r x = 0 := by
    filter_upwards [hM (T v)] with x hx hlt
    rw [hx, hb _ ?_, zero_mul]
    have hlt' : Real.log B < -x := by linarith
    calc B = Real.exp (Real.log B) := (Real.exp_log hB).symm
      _ < Real.exp (-x) := Real.exp_lt_exp.mpr hlt'
  have hadj := sLocalFullReflected_adjoint_eq_lift τ hτ ω χ₀ Q Lf U hχ₀ hsec₀ hT₀ hRec hRange
    χ₀ hχ₀ hsec₀ T hT' hTn r hr
  obtain ⟨hmem, -, hTT⟩ := hadj
  have hK : K ⟨T.adjoint r, hmem⟩ = Mρ (Cq r) := by
    apply Lp.ext
    filter_upwards [hKrow ⟨T.adjoint r, hmem⟩, hMρ (Cq r), hCq r] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, hqq, hTT]
  have hLHS := congrArg (fun G ↦ G ⟨T.adjoint r, hmem⟩) hEq
  have h1 : ((R.comp (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl Φ)).comp
      (T.adjoint.comp (M.comp T))) v = Lf (Mρ (Cq r)) := by
    rw [hR', ← hK]
    exact hLHS
  have h2 : (∑ i : Fin 2, (Lf.toContinuousLinearMap.comp (Mρ.comp (CH i))).comp
      ((Cψ i).comp (M.comp T))) v = Lf (Mρ (Cq r)) := by
    rw [hCqSplit, Fin.sum_univ_two, add_apply, add_apply, map_add, map_add]
    rfl
  exact h1.trans h2.symm

end RiemannMasullo
