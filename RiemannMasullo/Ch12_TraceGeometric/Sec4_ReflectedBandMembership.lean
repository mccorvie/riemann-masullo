module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualFixedBandTraceClass
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedPhaseDecay
import RiemannMasullo.ForMathlib.Analysis.Distribution.TemperateGrowthWithDensity
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReflectedCompactProfiles
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.TranslationContinuity

/-!
# Weighted lifts of reflected compact profiles lie in the full band

Input L9 to the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354).

`exists_sLocalFullReflectedCoordinates_uniform_orderZero` gives the order-zero reflected
coordinates: a character `χ` extending `ω`, the angular coefficient `Q : W(0) → L²(ℝ)`, the
order-zero lift `L`, and the unitary `U` that multiplies Fourier transforms by the conjugate Tate
phase, with `T = U Q` computing the reflected profile of every generator and `L (Q u) = u` on
the order-zero full band. `exists_sLocalWeightedLogCharacterLift` at order `s` gives the weighted
lift `Ls v = d⁻¹ χ⁻¹ v ∘ ℓ`, where `ℓ` is the logarithmic norm and `d` the square root of the
norm-one mass.

* `weightedLift_eq_sLocalFullPWThetaSobolevMap`. If a vector `G` of the flat weighted space agrees
  almost everywhere with the angular coefficient of the order-zero theta class of a test `f` of
  the band, its weighted lift is the order-`s` theta class of `f`. The representative of the
  theta class does not depend on the order, and `L (Q Θ₀ f) = Θ₀ f` identifies it.
* `weightedLift_reflected_mem_sLocalFullPWSobolev_of_tsupport_Ioi`. For a compactly supported
  Schwartz profile `r` supported in the open half-line `(-log B, ∞)`, the lift of `U* r`, which is
  the Fourier multiplier of the Tate phase applied to `r`, is the theta class of the generator
  that `exists_sLocalPW_reflectedSmoothGenerator` attaches to `r`.
* `weightedLift_reflected_mem_sLocalFullPWSobolev` (L9). The same for `r` supported in the closed
  half-line `[-log B, ∞)`: the translates `r (· - δ)` with `δ > 0` are supported in the open
  half-line, their images tend to `U* r` in the weighted `L²` space as `δ → 0` because translation
  is continuous on Schwartz space (`SchwartzMap.tendsto_compSubConstCLM_nhds_zero`) and the
  weighted measure has temperate growth (`hasTemperateGrowth_intervalSobolevMeasure`), and the band
  is closed.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal FourierTransform NNReal NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

section TemperateWeight

/-- The weighted measure `(1 + x²) ^ (s / 2) dx` of the flat Sobolev space has temperate growth,
so every Schwartz function lies in it. -/
theorem hasTemperateGrowth_intervalSobolevMeasure (s : ℝ) :
    (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s).HasTemperateGrowth := by
  have hmeas : Measurable (intervalSobolevDensity 0 0 s) := by
    unfold intervalSobolevDensity
    fun_prop
  have hbound (x : ℝ) : intervalSobolevDensity 0 0 s x ≤ 1 * (1 + ‖x‖) ^ ⌈s⌉₊ := by
    have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have h2 : 1 + x ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg x, sq_abs x]
    simp only [intervalSobolevDensity, mul_zero, zero_mul, Real.exp_zero, max_self, one_mul]
    calc (1 + x ^ 2) ^ (s / 2) ≤ (1 + x ^ 2) ^ ((⌈s⌉₊ : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by gcongr; exact Nat.le_ceil s)
      _ ≤ ((1 + ‖x‖) ^ 2) ^ ((⌈s⌉₊ : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
      _ = (1 + ‖x‖) ^ ⌈s⌉₊ := by
          rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast]
          congr 1
          push_cast
          ring
  exact hasTemperateGrowth_withDensity_ofReal (μ := (volume : Measure ℝ)) hmeas hbound

end TemperateWeight

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

set_option quotPrecheck false

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "Bₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "νR(" s ")" => intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s
local notation "FlatW(" s ")" => Lp ℂ 2 (intervalSobolevMeasure (volume : Measure ℝ) id 0 0 s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "tests(" Λ ")" =>
  sLocalPWTests (F := F) (S := S) (T := S) le_rfl (sLocalPWProductRegion S Λ)
local notation "Θ(" t ", " w ")" =>
  Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := t) (a := 1 / 2) halfPos w
local notation "full(" t ", " ht ", " w ", " Λ ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := t) ht (a := 1 / 2) halfPos w Λ
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))

/-- The density of the Sobolev measures is positive. -/
private theorem intervalSobolevDensity_zero_pos (s x : ℝ) : 0 < intervalSobolevDensity 0 0 s x :=
  mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- An almost-everywhere statement for the quotient Sobolev measure of any order holds almost
everywhere for the quotient Tamagawa measure. -/
private theorem ae_of_ae_quotientSobolev {s : ℝ} {P : Jₛ → Prop} (h : ∀ᵐ q ∂ν(s), P q) :
    ∀ᵐ q ∂μJ, P q := by
  have : OpensMeasurableSpace Jₛ := ⟨le_of_eq rfl⟩
  have hm : Measurable (fun q : Jₛ ↦ intervalSobolevDensity 0 0 s (ℓ q)) := by
    have hℓ : Measurable ℓ := Real.measurable_log.comp
      (NNReal.continuous_coe.comp (Units.continuous_val.comp
        (continuousSIdeleQuotientNorm F S).continuous)).measurable
    have hd : Measurable (intervalSobolevDensity 0 0 s) := by
      unfold intervalSobolevDensity
      fun_prop
    exact hd.comp hℓ
  exact Isolated.levelPolarTransport_ae_of_withDensity hm.aemeasurable
    (fun q ↦ intervalSobolevDensity_zero_pos s (ℓ q)) h

/-- An almost-everywhere statement for the flat Sobolev measure holds for Lebesgue measure. -/
private theorem ae_volume_of_ae_flatSobolev {s : ℝ} {P : ℝ → Prop} (h : ∀ᵐ x ∂νR(s), P x) :
    ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  have hd : Measurable (intervalSobolevDensity 0 0 s) := by
    unfold intervalSobolevDensity
    fun_prop
  exact Isolated.levelPolarTransport_ae_of_withDensity hd.aemeasurable
    (intervalSobolevDensity_zero_pos s) h

/-- The logarithmic norm is quasi-measure-preserving from the quotient Tamagawa measure to
Lebesgue measure. -/
private theorem quasiMeasurePreserving_logNorm
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) :
    QuasiMeasurePreserving ℓ μJ (volume : Measure ℝ) := by
  have : OpensMeasurableSpace Jₛ := ⟨le_of_eq rfl⟩
  refine ⟨(Real.measurable_log.comp (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuousSIdeleQuotientNorm F S).continuous)).measurable).aemeasurable, ?_⟩
  rw [sLocalLogNorm_map_tamagawa τ hτ]
  exact Measure.smul_absolutelyContinuous

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Let `Q` be an angular coefficient and `Lf` an order-zero lift with `Lf (Q u) = u` on the
order-zero full band of radius `B`, and let `Ls` be the weighted lift of order `s`, both lifts
being `v ↦ d⁻¹ χ⁻¹ v ∘ ℓ` almost everywhere. If `f` is a test of the product region of radius `B`
and `G` agrees almost everywhere with `Q Θ₀ f`, then `Ls G` is the order-`s` theta class `Θₛ f`.
The theta classes of all orders have the same representative, the weighted homogeneous theta
function of `f`. -/
theorem weightedLift_eq_sLocalFullPWThetaSobolevMap {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) (χ : PontryaginDual Jₛ) (Q : W(0) →L[ℂ] FlatL2)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    {B : ℝ} (hRec : ∀ u ∈ full(0, le_rfl, ω, B), Lf (Q u) = u)
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (f : Bₛ) (hf : f ∈ tests(B)) (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] (Q (Θ(0, ω) f) : ℝ → ℂ)) :
    Ls G = Θ(s, ω) f := by
  have hmem : Θ(0, ω) f ∈ full(0, le_rfl, ω, B) :=
    Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)
  have hLift := hLf (Q (Θ(0, ω) f))
  rw [hRec _ hmem] at hLift
  have h1 := ae_of_ae_quotientSobolev hLift
  have h2 := Isolated.sLocalFullPWThetaSobolevMap_apply (F := F) (S := S) (s := 0) halfPos ω f
  have h3 := Isolated.sLocalFullPWThetaSobolevMap_apply (F := F) (S := S) (s := s) halfPos ω f
  have h4 : (fun q ↦ (G : ℝ → ℂ) (ℓ q)) =ᵐ[μJ] fun q ↦ (Q (Θ(0, ω) f) : ℝ → ℂ) (ℓ q) :=
    (quasiMeasurePreserving_logNorm τ hτ).ae_eq_comp hG
  apply Lp.ext
  refine (hLs G).trans ?_
  have hac : ν(s) ≪ μJ := withDensity_absolutelyContinuous _ _
  refine hac.ae_le ?_
  filter_upwards [h1, h2, h3, h4] with q h1 h2 h3 h4
  rw [h3, ← h2, h1, h4]

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
With the order-zero reflected coordinates `χ, Q, Lf, U` of
`exists_sLocalFullReflectedCoordinates_uniform_orderZero` and the weighted lift `Ls` of order `s`
of `exists_sLocalWeightedLogCharacterLift`, let `r` be a compactly supported Schwartz function
supported in the open half-line `(-log B, ∞)`. Then the weighted lift of `U* r`, the Fourier
multiplier of the Tate phase applied to `r`, is the order-`s` theta class of a test of the product
region of radius `B`, so it lies in the full band of order `s`. -/
theorem weightedLift_reflected_mem_sLocalFullPWSobolev_of_tsupport_Ioi {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) (χ : PontryaginDual Jₛ) (Q : W(0) →L[ℂ] FlatL2)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (hT : sLocalFullReflectedGenAE τ ω χ (U.toLinearIsometry.toContinuousLinearMap.comp Q))
    {B : ℝ} (hB : 0 < B) (hRec : ∀ u ∈ full(0, le_rfl, ω, B), Lf (Q u) = u)
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (r : 𝓢(ℝ, ℂ)) (hrc : HasCompactSupport r) (hrs : tsupport r ⊆ Ioi (-Real.log B))
    (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) r) :
    Ls G ∈ full(s, hs, ω, B) := by
  obtain ⟨f, hf, hprofile⟩ :=
    exists_sLocalPW_reflectedSmoothGenerator τ hτ χ r (r.smooth ⊤) hrc hB hrs
  have hTf : U (Q (Θ(0, ω) f)) = r.toLp 2 := by
    apply Lp.ext
    refine (hT f).trans ?_
    refine EventuallyEq.trans (ae_of_all _ fun x ↦ hprofile x) ?_
    exact (r.coeFn_toLp 2 volume).symm
  have hQf : Q (Θ(0, ω) f) =
      (SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) r).toLp 2 := by
    rw [← reflected_symm_toLp_schwartz χ U hU r, ← hTf, U.symm_apply_apply]
  have hGQ : (G : ℝ → ℂ) =ᵐ[volume] (Q (Θ(0, ω) f) : ℝ → ℂ) := by
    rw [hQf]
    exact hG.trans (SchwartzMap.coeFn_toLp _ 2 volume).symm
  rw [weightedLift_eq_sLocalFullPWThetaSobolevMap τ hτ ω χ Q Lf hLf hRec Ls hLs f hf G hGQ]
  exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
Lemma L9 of the cofinal projection comparison (#7354). With the order-zero reflected coordinates
`χ, Q, Lf, U` of `exists_sLocalFullReflectedCoordinates_uniform_orderZero` and the weighted lift
`Ls` of order `s` of `exists_sLocalWeightedLogCharacterLift`, let `r` be a compactly supported
Schwartz function supported in the closed half-line `[-log B, ∞)`. Then the weighted lift of
`U* r`, the Fourier multiplier of the Tate phase applied to `r`, lies in the full band of order
`s` and radius `B`. -/
theorem weightedLift_reflected_mem_sLocalFullPWSobolev {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) (χ : PontryaginDual Jₛ) (Q : W(0) →L[ℂ] FlatL2)
    (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
    (hLf : ∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (hU : ∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ)
    (hT : sLocalFullReflectedGenAE τ ω χ (U.toLinearIsometry.toContinuousLinearMap.comp Q))
    {B : ℝ} (hB : 0 < B) (hRec : ∀ u ∈ full(0, le_rfl, ω, B), Lf (Q u) = u)
    (Ls : FlatW(s) →ₗᵢ[ℂ] W(s))
    (hLs : ∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q))
    (r : 𝓢(ℝ, ℂ)) (hrc : HasCompactSupport r) (hrs : tsupport r ⊆ Ici (-Real.log B))
    (G : FlatW(s))
    (hG : (G : ℝ → ℂ) =ᵐ[volume] SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) r) :
    Ls G ∈ full(s, hs, ω, B) := by
  have := hasTemperateGrowth_intervalSobolevMeasure s
  let M := SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))
  let rδ (δ : ℝ) : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ δ r
  let Gδ (δ : ℝ) : FlatW(s) := (M (rδ δ)).toLp 2 νR(s)
  have hMem (δ : ℝ) (hδ : 0 < δ) : Ls (Gδ δ) ∈ full(s, hs, ω, B) := by
    have hcomp : (rδ δ : ℝ → ℂ) = r ∘ Homeomorph.subRight δ := rfl
    have hrcδ : HasCompactSupport (rδ δ) := by
      rw [hcomp]
      exact hrc.comp_homeomorph _
    have hrsδ : tsupport (rδ δ) ⊆ Ioi (-Real.log B) := by
      rw [hcomp, tsupport_comp_eq_preimage]
      intro x hx
      have hx' : x - δ ∈ Ici (-Real.log B) := hrs hx
      simp only [mem_Ici] at hx'
      simp only [mem_Ioi]
      linarith
    refine weightedLift_reflected_mem_sLocalFullPWSobolev_of_tsupport_Ioi hs τ hτ ω χ Q Lf U hLf hU
      hT hB hRec Ls hLs (rδ δ) hrcδ hrsδ (Gδ δ) ?_
    exact ae_volume_of_ae_flatSobolev (SchwartzMap.coeFn_toLp _ 2 νR(s))
  have hGeq : G = (M r).toLp 2 νR(s) := by
    apply Lp.ext
    refine EventuallyEq.trans ?_ (SchwartzMap.coeFn_toLp _ 2 νR(s)).symm
    exact (withDensity_absolutelyContinuous _ _).ae_le hG
  have hTend : Tendsto Gδ (𝓝[>] 0) (𝓝 G) := by
    rw [hGeq]
    have h1 : Tendsto rδ (𝓝 0) (𝓝 r) := SchwartzMap.tendsto_compSubConstCLM_nhds_zero r
    have h2 : Tendsto (fun δ ↦ M (rδ δ)) (𝓝 0) (𝓝 (M r)) := (M.continuous.tendsto r).comp h1
    have h3 : Tendsto Gδ (𝓝 0) (𝓝 ((M r).toLp 2 νR(s))) :=
      ((SchwartzMap.continuous_toLp (p := 2) (μ := νR(s))).tendsto (M r)).comp h2
    exact h3.mono_left nhdsWithin_le_nhds
  have hClosed := Submodule.isClosed_topologicalClosure ((tests(B)).map (Θ(s, ω)))
  exact hClosed.mem_of_tendsto ((Ls.continuous.tendsto G).comp hTend)
    (eventually_nhdsWithin_of_forall hMem)

/-- Paper: Theorem 12.4.1.1, pp. 515–519. The reflected coordinates of the local trace.
The hypotheses of `weightedLift_reflected_mem_sLocalFullPWSobolev` hold together: the order-zero
reflected coordinates `χ, Q, Lf, U` of `exists_sLocalFullReflectedCoordinates_uniform_orderZero`
and the weighted lift `Ls` of order `s` of `exists_sLocalWeightedLogCharacterLift` for the same
character `χ` satisfy them for every radius `B > 0`. So for these coordinates the weighted lift of
`U* r` lies in the full band of order `s` and radius `B` for every compactly supported Schwartz
profile `r` supported in `[-log B, ∞)`. -/
theorem exists_sLocalFullReflectedCoordinates_weightedLift_mem {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (ω : PontryaginDual J₁) :
    ∃ (χ : PontryaginDual Jₛ) (Q : W(0) →L[ℂ] FlatL2) (Lf : FlatL2 →ₗᵢ[ℂ] W(0))
      (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2) (Ls : FlatW(s) →ₗᵢ[ℂ] W(s)),
      χ.comp include₁ = ω ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧ ‖Q‖ ≤ 1 ∧
      (∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) ∧
      (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) ∧
      sLocalFullReflectedGenAE τ ω χ (U.toLinearIsometry.toContinuousLinearMap.comp Q) ∧
      (∀ v, (Ls v : Jₛ → ℂ) =ᵐ[ν(s)] fun q ↦ d⁻¹ * (χ q : ℂ)⁻¹ * v (ℓ q)) ∧
      ∀ B : ℝ, 0 < B → (∀ u ∈ full(0, le_rfl, ω, B), Lf (Q u) = u) ∧
        ∀ (r : 𝓢(ℝ, ℂ)), HasCompactSupport r → tsupport r ⊆ Ici (-Real.log B) →
          ∀ G : FlatW(s),
            (G : ℝ → ℂ) =ᵐ[volume] SchwartzMap.fourierMultiplierCLM ℂ (phase(χ)) r →
            Ls G ∈ full(s, hs, ω, B) := by
  obtain ⟨χ, Q, Lf, U, hχ, hsec, hQn, -, hLf, hU, hT, hBands⟩ :=
    exists_sLocalFullReflectedCoordinates_uniform_orderZero (F := F) (S := S) τ hτ ω
  obtain ⟨Ls, hLs⟩ := exists_sLocalWeightedLogCharacterLift τ hτ 0 0 s χ
  refine ⟨χ, Q, Lf, U, Ls, hχ, hsec, hQn, hLf, hU, hT, hLs, fun B hB ↦ ⟨(hBands B hB).1,
    fun r hrc hrs G hG ↦ ?_⟩⟩
  exact weightedLift_reflected_mem_sLocalFullPWSobolev hs τ hτ ω χ Q Lf U hLf hU hT hB
    (hBands B hB).1 Ls hLs r hrc hrs G hG

end RiemannMasullo
