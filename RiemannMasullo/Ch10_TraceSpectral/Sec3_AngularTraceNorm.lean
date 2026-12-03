module

public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularConvergence

/-!
# Trace-norm summation of the compact angular projections

On the global spectral Sobolev quotient the angular partial sums of any
compact Bruhat test converge in trace norm. This gives the trace decomposition
also at Sobolev orders from zero through one.
-/

public noncomputable section

open Classical Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped NNReal Pointwise BigOperators

namespace RiemannMasullo

section TraceNorm

open NumberField
open scoped NumberField.AdeleRing

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1

variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ : IsModulation m𝔽)
local notation "ν𝔽" => normOneIdeleClassTamagawaMeasure F
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local instance instNormOneTamagawaAngularConvergence : (ν𝔽).IsHaarMeasure :=
  (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
local notation "P(" ω "," φ ")" => bruhatCompactAngularProjection m𝔽 hm𝔽 ν𝔽 ω φ

private theorem traceNorm_series_of_continuous_seminorm {X I H : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : X →ₗ[ℂ] nuclearEndomorphisms H) (p : Seminorm ℂ X) (hp : Continuous p)
    (hval : ∀ x, p x = traceNorm (T x)) (u : I → X) (v : X) (hs : HasSum u v)
    (hN : Summable (fun i ↦ p (u i))) :
    Tendsto (fun J : Finset I ↦ traceNorm ((∑ i ∈ J, T (u i)) - T v)) atTop (𝓝 0) ∧
      Summable (fun i ↦ traceNorm (T (u i))) := by
  have hc : Tendsto (fun x ↦ traceNorm (T x)) (𝓝 0) (𝓝 0) := (hp.tendsto' 0 0 p.map_zero').congr hval
  have hsum : Tendsto (fun J : Finset I ↦ ∑ i ∈ J, u i) atTop (𝓝 v) := hs
  have hdiff : Tendsto (fun J : Finset I ↦ (∑ i ∈ J, u i) - v) atTop (𝓝 0) :=
    sub_self v ▸ hsum.sub tendsto_const_nhds
  refine ⟨?_, hN.congr fun i ↦ hval (u i)⟩
  simpa only [Function.comp_def, map_sub, map_sum] using hc.comp hdiff

private theorem nuclear_series_of_test_series {X I H : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : X → H →L[ℂ] H)
    (hA : ∃ T : X →ₗ[ℂ] nuclearEndomorphisms H, (∀ x, (T x).val = A x) ∧
      ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ x, p x = traceNorm (T x))
    (u : I → X) (v : X) (hs : HasSum u v) (hn : ∀ p : Seminorm ℂ X, Continuous p → Summable (fun i ↦ p (u i))) :
    ∃ T : X →ₗ[ℂ] nuclearEndomorphisms H, (∀ x, (T x).val = A x) ∧
      Tendsto (fun J : Finset I ↦ traceNorm ((∑ i ∈ J, T (u i)) - T v)) atTop (𝓝 0) ∧
        Summable (fun i ↦ traceNorm (T (u i))) := by
  obtain ⟨T,hT,p,hp,hval⟩ := hA
  exact ⟨T, hT, traceNorm_series_of_continuous_seminorm T p hp hval u v hs (hn p hp)⟩

private theorem hilbertTrace_series_of_traceNorm {X I H : Type*}
    [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : X → H →L[ℂ] H) (D : X → ℂ) (hD : ∀ x T, T.val = A x → D x = hilbertTrace (H := H) T)
    (u : I → X) (v : X)
    (hS : ∃ T : X →ₗ[ℂ] nuclearEndomorphisms H, (∀ x, (T x).val = A x) ∧
      Tendsto (fun J : Finset I ↦ traceNorm ((∑ i ∈ J, T (u i)) - T v)) atTop (𝓝 0) ∧
        Summable (fun i ↦ traceNorm (T (u i)))) : HasSum (fun i ↦ D (u i)) (D v) := by
  obtain ⟨T,hT,hS,_⟩ := hS
  have he (x : X) := hD x (T x) (hT x)
  obtain ⟨L,hL⟩ := hilbertTrace_linear (H := H)
  simp only [he, ← hL]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ hS
  intro J
  simpa only [← hL, map_sub, map_sum] using norm_hilbertTrace_le ((∑ i ∈ J, T (u i)) - T v)

set_option maxHeartbeats 800000 in
/-- The trace norm of strip convolution is a continuous test seminorm,
using the unconditional cluster proof of nuclearity. -/
theorem spectralStripConvolution_traceNorm_seminorm (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) :
    let H := spectralSobolevQuotient F a hStrip(hα) hs
    ∃ T : BruhatCompactSupport C𝔽 →ₗ[ℂ] nuclearEndomorphisms H,
      (∀ φ, (T φ).val = spectralConvolution (F := F) a hStrip(hα) hs φ) ∧
        ∃ p : Seminorm ℂ (BruhatCompactSupport C𝔽), Continuous p ∧ ∀ φ, p φ = traceNorm (T φ) := by
  exact spectralConvolution_traceNorm_seminorm_of_nuclear (F := F) (l := -α) (r := α) (s := s)
    a hStrip(hα) hs (spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) a hα hs)
private theorem ideleClass_angular_series (φ : BruhatCompactSupport C𝔽) :
    HasSum (fun ω : PontryaginDual C₁ ↦ P(ω,φ)) φ ∧
      ∀ p : Seminorm ℂ (BruhatCompactSupport C𝔽), Continuous p →
        Summable (fun ω : PontryaginDual C₁ ↦ p (P(ω,φ))) := by
  exact bruhatCompactAngularProjection_hasSum_normal m𝔽 hm𝔽 ν𝔽 φ

set_option maxHeartbeats 800000 in
/-- The angular partial sums of compact tests converge in trace norm after strip
convolution, for every center, nonnegative half-width and Sobolev order. -/
theorem spectralStripConvolution_angularPartialSums_traceNorm (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) :
    let H := spectralSobolevQuotient F a hStrip(hα) hs
    ∃ T : BruhatCompactSupport C𝔽 →ₗ[ℂ] nuclearEndomorphisms H,
      (∀ ψ, (T ψ).val = spectralConvolution (F := F) a hStrip(hα) hs ψ) ∧
        Tendsto (fun J : Finset (PontryaginDual C₁) ↦
          traceNorm ((∑ ω ∈ J, T (P(ω,φ))) - T φ)) atTop (𝓝 0) ∧
        Summable (fun ω : PontryaginDual C₁ ↦ traceNorm (T (P(ω,φ)))) := by
  intro H
  have hφ := ideleClass_angular_series φ
  exact nuclear_series_of_test_series (H := H) (spectralConvolution (F := F) a hStrip(hα) hs)
    (spectralStripConvolution_traceNorm_seminorm (F := F) a hα hs)
    (fun ω : PontryaginDual C₁ ↦ P(ω,φ)) φ hφ.1 hφ.2

set_option maxHeartbeats 800000 in
/-- The trace decomposition, obtained by trace-norm convergence of compact
angular partial sums, also holds in Sobolev orders from zero through one. -/
theorem spectralStripTestTrace_hasSum_angularProjections_nonneg (a : ℝ) {α s : ℝ} (hα : 0 ≤ α)
    (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽) :
    HasSum (fun ω : PontryaginDual C₁ ↦ spectralStripTestTrace a hα hs (P(ω,φ)))
      (spectralStripTestTrace a hα hs φ) := by
  exact hilbertTrace_series_of_traceNorm (H := spectralSobolevQuotient F a hStrip(hα) hs)
    (spectralConvolution (F := F) a hStrip(hα) hs) (spectralStripTestTrace a hα hs)
    (spectralStripTestTrace_eq_hilbertTrace a hα hs) (fun ω : PontryaginDual C₁ ↦ P(ω,φ)) φ
    (spectralStripConvolution_angularPartialSums_traceNorm a hα hs φ)

end TraceNorm

end RiemannMasullo
