module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalPolarTraceLimitOrder
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_SharpMassSmallRadius

/-!
# The cofinal trace limits of Theorem 12.4.1.1 without the small-radius hypothesis

`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero` (L13) and its polar
version `exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar` take
the small-radius sharp bound `hSharp` as a hypothesis. It holds for every compactly supported
Bruhat test (`exists_sLocalTraceSharpMass_smallRadius_bound`), so both theorems hold without it.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ContDiff ENNReal NNReal NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "H" => sProjectedDiagonal F S
local notation "J" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassT2Sec1
  instIdeleClassLocallyCompactSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1
  instCofinalPolarOrderFinite instCofinalPolarOrderInnerRegular

local instance instSIdeleT2CofinalTraceNoSharp : T2Space I :=
  (sIdeleGroup_description F S).2.1

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. Along the square-root path, the
full-band compressed traces of order `s` of the smooth annular family agree asymptotically with
the sharp orbital sum, for every Sobolev order `s ≥ 0`. This is
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero` with its small-radius
hypothesis `hSharp` discharged by `exists_sLocalTraceSharpMass_smallRadius_bound`.
Deviation: The test is a single angular type, the band is the full band of the level, and the
limit is taken along the square-root cofinal path `(L, √L)` with the smooth frequency multiplier
retained in the kernel. -/
theorem exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_noSharp
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : J) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    {s : ℝ} (hs : 0 ≤ s) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let compressedTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → J → J → ℂ)
      (C : ℝ → nuclearEndomorphisms W(s)),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ p (x y : I), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hK : MemLp (K (path L)) 2 ((ν(s) : Measure J).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hK.toLp (K (path L)))).val) ∧
      Tendsto (fun L : ℝ ↦ compressedTrace L (C L) -
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) :=
  exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero φ hPic hRam hOutside Φ f
    hLift hShared angular hΦ τ hτ D hD (exists_sLocalTraceSharpMass_smallRadius_bound f) hs

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. L13 with the polar trace correction:
along the square-root path, the full-band compressed traces of order `s` of the smooth annular
family agree asymptotically with the sharp orbital sum, and in the trivial angular character the
order-`s` polar trace difference `sLocalOrderPolarTraceDifference` of the same operators tends to
`∫ k(t) e^{-|t|/2} dt`. This is
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar` with its
small-radius hypothesis `hSharp` discharged by `exists_sLocalTraceSharpMass_smallRadius_bound`.
Deviation: The test is a single angular type, the limit is taken along the square-root cofinal
path `(L, √L)` with the smooth frequency multiplier retained in the kernel, and the polar
correction is stated for the trivial angular character. -/
theorem exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_noSharp
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : J) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    {s : ℝ} (hs : 0 ≤ s) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let compressedTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → J → J → ℂ)
      (C : ℝ → nuclearEndomorphisms W(s)),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ p (x y : I), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hK : MemLp (K (path L)) 2 ((ν(s) : Measure J).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hK.toLp (K (path L)))).val) ∧
      Tendsto (fun L : ℝ ↦ compressedTrace L (C L) -
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L)
          (C L)) atTop (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) :=
  exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar φ hPic hRam
    hOutside Φ f hLift hShared angular hΦ τ hτ D hD
    (exists_sLocalTraceSharpMass_smallRadius_bound f) hs

end RiemannMasullo
