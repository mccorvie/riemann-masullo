module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalProfileTraceLimitOrder
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_MultiTypeTraceLimitOrder
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_SharpMassSmallRadius
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_KernelDiagonalSmoothening
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ConcreteCofinalAnnularFamily
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualAnnularKernelSharpLimit
import RiemannMasullo.AppC_LCTVS.Sec3a_SchattenInclusion

/-!
# Theorem 12.4.1.1 at every Sobolev order along the cofinal filters, unconditionally

Theorem 12.4.1.1 (#7354) in the strongest form that the following pieces give together:

* `exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles`: the
  order-`s` theorem for one angular type along mrshu's cofinal filters with prescribed smooth
  survival profiles (#7854), with the polar conjunct, assuming the small-radius sharp bound
  `hSharp`;
* `exists_sLocalTraceSharpMass_smallRadius_bound`: that bound, for every compactly supported
  Bruhat test;
* `sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType` and
  `hilbertTrace_compress_iSup_sLocalFullPWSobolev_sum_eq`: the range of the order-`s` operator of
  the smooth annular orbit kernel of any cutoff pair that is a function of the norm has the type
  of the test, and the compressed trace of a sum of operators of distinct types splits over the
  types (the argument of the square-root path theorem
  `exists_sLocalTrace_sqrtPath_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`).

`exists_sLocalTrace_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_survivalProfiles`
is the theorem for a test that is a finite sum of components of pairwise distinct angular types,
along every cofinal filter `l ≤ atTop ×ˢ atTop` with `p.2 / (p.1 - ε p) → 0`, for one pair of
prescribed profiles `m`, `b₀`, at every order `s ≥ 0`, with no small-radius hypothesis.
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles_noSharp` is
the single-type theorem without `hSharp`.
`exists_sLocalTrace_multiType_kernelSmoothenedDiagonal_sub_sharpMass_tendsto_zero_of_survivalProfiles`
is the kernel-diagonal form of the multi-type theorem (ERRATA I398), the theorem of
`Sec4_KernelDiagonalSmoothening` along the same filters and profiles.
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
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "orbitOrder" =>
  (2 * (((∑ w : InfinitePlace F, InfinitePlace.mult w) + Fintype.card S) + 1) : ℕ)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "volume₁" => ((sLocalNormOneQuotientMeasure F S) univ).toReal
local notation "archTest" => ((w : InfinitePlace F) → BruhatCompactSupport w.Completionˣ)
local notation "finiteTest" => ((v : S) → BruhatCompactSupport (v.val.adicCompletion F)ˣ)
local notation "archClass(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w
local notation "finiteClass(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "finiteVolume(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v
    ((HeightOneSpectrum.adicCompletionIntegers F v).units : Set _)).toReal
local notation "principalValues(" a "," b ")" =>
  ((∑ w : InfinitePlace F, infiniteConnesWeilPrincipalValue w (a w)) +
    ∑ v : S, ((Real.log (v.val.asIdeal.absNorm : ℝ) / finiteVolume(v.val) : ℝ) : ℂ) *
      finiteConnesWeilPrincipalValue v.val 1 (b v))

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassT2Sec1
  instIdeleClassLocallyCompactSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local instance instSIdeleT2CofinalTraceUnconditional : T2Space I :=
  (sIdeleGroup_description F S).2.1

local instance instCofinalTraceUnconditionalFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

local instance instCofinalTraceUnconditionalInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

/-- A smooth antitone frequency profile `b₀`, equal to `1` below `B - ε > 0` and to `0` above
`B`, gives the hypotheses on the frequency cutoff `b = b₀` of the defect identity: smoothness,
`‖b‖ ≤ 1` on `[0, ∞)`, the plateau on `[0, B - ε]` and bounded derivatives of every finite order
on `[0, ∞)`. -/
private theorem frequencyProfile_cutoffData {b₀ : ℝ → ℝ} {B ε : ℝ}
    (hbSmooth : ContDiff ℝ (∞ : ℕ∞ω) b₀) (hbAnti : Antitone b₀)
    (hbLow : ∀ r, r ≤ B - ε → b₀ r = 1) (hbHigh : ∀ r, B ≤ r → b₀ r = 0) (hpos : 0 < B - ε) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun r ↦ (b₀ r : ℂ)) ∧ (∀ t, 0 ≤ t → ‖(b₀ t : ℂ)‖ ≤ 1) ∧
      EqOn (fun r ↦ (b₀ r : ℂ)) (fun _ ↦ (b₀ 0 : ℂ)) (Icc 0 (B - ε)) ∧
      ∀ n : ℕ, ∃ Cb : ℝ, ∀ j ≤ n, ∀ r, 0 ≤ r →
        ‖iteratedDeriv j (fun r ↦ (b₀ r : ℂ)) r‖ ≤ Cb := by
  have hBounds (r : ℝ) : 0 ≤ b₀ r ∧ b₀ r ≤ 1 := by
    have hLower := hbAnti (le_max_left r B)
    have hUpper := hbAnti (min_le_left r (B - ε))
    rw [hbHigh _ (le_max_right r B)] at hLower
    rw [hbLow _ (min_le_right r (B - ε))] at hUpper
    exact ⟨hLower, hUpper⟩
  have hb : ContDiff ℝ (∞ : ℕ∞ω) (fun r ↦ (b₀ r : ℂ)) := Complex.ofRealCLM.contDiff.comp hbSmooth
  refine ⟨hb, fun t _ ↦ ?_, fun r hr ↦ ?_, fun n ↦ ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hBounds t).1]
    exact (hBounds t).2
  · change (b₀ r : ℂ) = (b₀ 0 : ℂ)
    rw [hbLow r hr.2, hbLow 0 hpos.le]
  · refine sLocalTrace_upperProfile_derivatives_bounded ((contDiff_infty.mp hb) n)
      (B := B) fun r hr ↦ ?_
    rw [hbHigh r hr.le, Complex.ofReal_zero]

set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519, for a test that is a finite sum of
angular types, at every Sobolev order, along the cofinal filters, without the small-radius
hypothesis. The components `Φ j` have pairwise distinct angular types `χ j`, lifts `f j` and
global tests `φ j`, each as in
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles`. There are
one filter `l ≤ atTop ×ˢ atTop` with `p.2 / (p.1 - ε p) → 0`, widths `0 < ε p ≤ (1 + |p.1|)⁻¹`,
and one pair of smooth antitone profiles for all components: `m p`, equal to `1` below
`p.1 - ε p` and `0` above `p.1`, giving the spatial cutoff `ρ p q = m p (N q) + m p (N q)⁻¹ - 1`,
and `b₀ p`, equal to `1` below `p.2 - ε p` and `0` above `p.2`, the frequency cutoff. For every
Sobolev order `s ≥ 0` there are kernels `κ j p`, the smooth annular orbit kernels of `f j` with
these cutoffs, and nuclear operators `C j p` of `W(s)`, eventually the integral operators of
`K j p (x, y) = √(N x N y) κ j p x y / (c_S w_s(ℓ y))`, such that, eventually along `l`, the range
of `C j p` has the type `χ j`, and the operator `Σⱼ C j p` of the test, compressed to the closed
sum of the full bands of the types of radius `p.2`:
- has trace `Σⱼ` (trace of the compression of `C j p` to the full band of type `χ j`);
- has trace minus `Σⱼ Σ_ξ sharp(f j, ξ, p.1 p.2)` tending to zero along `l`;
- if one type `χ j₀` is trivial, minus the trace of the compression to the closed sum of the
  polar-free bands tends to `∫ k(t) e^{-|t|/2} dt`, `k` the angular average of `Φ j₀` along `τ`;
  if no type is trivial, the two compressions have the same trace.

Each component is `exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles`
with its small-radius hypothesis discharged by `exists_sLocalTraceSharpMass_smallRadius_bound`.
The cutoff pair is a function of the norm, so the range of each `C j p` has the type `χ j`
(`sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType`, with the cutoff data of
`exists_sLocalTrace_annularOrbitKernelFamily_of_survivalProfiles`), and the compressed traces split
over the types (`hilbertTrace_compress_iSup_sLocalFullPWSobolev_sum_eq`,
`hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_polarFree_of_ne_one`), as along the
square-root path in
`exists_sLocalTrace_sqrtPath_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`.
Reconstruction: as in the order-zero theorem of #7854, the limit `λ, λ' → ∞` of (12.4.1.1) is
read as a cofinal filter of spatial and frequency radii with prescribed smooth monotone cutoff
profiles.
Deviation: The test is a finite sum of angular types with pairwise distinct types; the band is
the closed sum of the full bands of the types that occur; the sharp side is the sum over the
types of the sharp orbital sums of the lifts `f j`; the smooth frequency multiplier is retained
in the kernels; the inner radius of the spatial cutoff is the inverse of the outer one. -/
theorem exists_sLocalTrace_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_survivalProfiles
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (j : ι) (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      (φ j).val (QuotientGroup.mk a.val * g) = (φ j).val g)
    (Φ : ι → BruhatCompactSupport J) (f : ι → BruhatCompactSupport I)
    (hLift : ∀ (j : ι) (x : I),
      HasSum (fun ξ : H ↦ (f j).val (ξ.val * x)) ((Φ j).val (QuotientGroup.mk x)))
    (hShared : ∀ (j : ι) (x : I), (Φ j).val (QuotientGroup.mk x) =
      (φ j).val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (χ : ι → PontryaginDual J₁) (hχ : Injective χ)
    (hΦ : ∀ (j : ι) (q : J) (h : J₁), (Φ j).val (q * h.val) = (χ j h : ℂ)⁻¹ * (Φ j).val q)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop)
    (hSmall : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l (𝓝 0))
    (m b₀ : ℝ × ℝ → ℝ → ℝ)
    (hmSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (m p))
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p))
    (hmAnti : ∀ p, Antitone (m p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hmLow : ∀ p r, r ≤ p.1 - ε p → m p r = 1)
    (hmHigh : ∀ p r, p.1 ≤ r → m p r = 0)
    (hbLow : ∀ p r, r ≤ p.2 - ε p → b₀ p r = 1)
    (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    let N (q : J) : ℝ := (Q q).val
    let ρ (p : ℝ × ℝ) (q : J) := m p (N q) + m p ((N q)⁻¹) - 1
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    let typeTrace (j : ι) (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) p.2
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let fullTrace (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) p.2).topologicalClosure
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let polarFreeTrace (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := (⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) p.2).topologicalClosure
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    ∃ (κ : ι → ℝ × ℝ → J → J → ℂ) (C : ι → ℝ × ℝ → nuclearEndomorphisms W(s)),
      let K (j : ι) (p : ℝ × ℝ) (x : J × J) : ℂ :=
        (Real.sqrt (N x.1 * N x.2) : ℂ) * κ j p x.1 x.2 /
          ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ᶠ p in l, ∀ j : ι, (∀ x y : I, κ j p (QuotientGroup.mk x) (QuotientGroup.mk y) =
          ∑' ξ : H, sLocalTraceCutoffKernel (f j) (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
            (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
        ∃ hK : MemLp (K j p) 2 ((ν(s) : Measure J).prod ν(s)),
          (C j p).val = (integralKernelOperator ν(s) (hK.toLp (K j p))).val) ∧
      (∀ᶠ p in l, ∀ (j : ι) (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
        ((C j p).val g : J → ℂ) (h.val⁻¹ * x) = (χ j h : ℂ) * ((C j p).val g : J → ℂ) x) ∧
      (∀ᶠ p in l, fullTrace p (∑ j, C j p) = ∑ j, typeTrace j p (C j p)) ∧
      Tendsto (fun p ↦ fullTrace p (∑ j, C j p) -
        ∑ j, ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (p.1 * p.2)) l (𝓝 0) ∧
      (∀ j₀ : ι, χ j₀ = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, (Φ j₀).val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun p ↦ fullTrace p (∑ j, C j p) - polarFreeTrace p (∑ j, C j p)) l
          (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) ∧
      ((∀ j : ι, χ j ≠ 1) → ∀ p : ℝ × ℝ,
        fullTrace p (∑ j, C j p) = polarFreeTrace p (∑ j, C j p)) := by
  classical
  intro N ρ b typeTrace fullTrace polarFreeTrace
  have hLiftGlobal (j : ι) (x : I) : HasSum (fun ξ : H ↦ (f j).val (ξ.val * x))
      ((φ j).val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared j x]
    exact hLift j x
  -- Each component: the single-type theorem, with the small-radius bound of its lift.
  have hType := fun j : ι ↦
    exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles
      (φ j) hPic hRam (hOutside j) (Φ j) (f j) (hLift j) (hShared j) (χ j) (hΦ j) τ hτ D hD
      (exists_sLocalTraceSharpMass_smallRadius_bound (f j)) ε hε l hl hSmall m b₀ hmSmooth
      hbSmooth hmAnti hbAnti hmLow hmHigh hbLow hbHigh hs
  choose κ C hData using hType
  -- The spatial cutoff is a function of the norm.
  have hρInv (p : ℝ × ℝ) (h : J₁) (x : J) : ρ p (h.val⁻¹ * x) = ρ p x := by
    have hh : sIdeleQuotientNorm F S h.val = 1 := MonoidHom.mem_ker.mp h.prop
    have hN : N (h.val⁻¹ * x) = N x := by
      change ((sIdeleQuotientNorm F S (h.val⁻¹ * x)).val : ℝ) =
        ((sIdeleQuotientNorm F S x).val : ℝ)
      rw [map_mul, map_inv, hh, inv_one, one_mul]
    change m p (N (h.val⁻¹ * x)) + m p ((N (h.val⁻¹ * x))⁻¹) - 1 =
      m p (N x) + m p ((N x)⁻¹) - 1
    rw [hN]
  -- The range of each operator has the type of its component.
  have hRange : ∀ᶠ p in l, ∀ (j : ι) (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
      ((C j p).val g : J → ℂ) (h.val⁻¹ * x) = (χ j h : ℂ) * ((C j p).val g : J → ℂ) x := by
    refine eventually_all.mpr fun j ↦ ?_
    obtain ⟨_, hCut, -⟩ := exists_sLocalTrace_annularOrbitKernelFamily_of_survivalProfiles
      (φ j) hPic hRam (hOutside j) (f j) (hLiftGlobal j) τ hτ D hD (s := 0) le_rfl
      (exists_sLocalTraceSharpMass_smallRadius_bound (f j)) ε hε l hl hSmall m b₀ hmSmooth
      hbSmooth hmAnti hbAnti hmLow hmHigh hbLow hbHigh
    filter_upwards [hCut, (hData j).1] with p hp hOp
    obtain ⟨hρ, hInner, hρc, hεb, -, -⟩ := hp
    obtain ⟨hRep, hK, hCeq⟩ := hOp
    obtain ⟨hb, hBdd, hPlateau, hDer⟩ :=
      frequencyProfile_cutoffData (hbSmooth p) (hbAnti p) (hbLow p) (hbHigh p) hεb
    obtain ⟨Cb, hDeriv⟩ := hDer orbitOrder
    intro g h
    rw [hCeq]
    exact sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType hs τ hτ (f j) (Φ j) (hLift j)
      (χ j) (hΦ j) (b p) hρ hInner (ae_of_all _ fun _ ↦ hρc.continuousAt) (hρInv p) hb hBdd
      hεb hPlateau hDeriv (κ j p) hRep hK g h
  -- The compressed traces split over the types.
  have hSplit : ∀ᶠ p in l,
      fullTrace p (∑ j, C j p) = ∑ j, typeTrace j p (C j p) ∧
        ∀ j₀ : ι, χ j₀ = 1 → fullTrace p (∑ j, C j p) - polarFreeTrace p (∑ j, C j p) =
          sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C j₀ p) :=
    hRange.mono fun p hp ↦
      hilbertTrace_compress_iSup_sLocalFullPWSobolev_sum_eq hs χ hχ p.2 (fun j ↦ C j p) hp
  have hFullSplit : ∀ᶠ p in l, fullTrace p (∑ j, C j p) = ∑ j, typeTrace j p (C j p) :=
    hSplit.mono fun _ hp ↦ hp.1
  refine ⟨κ, C, eventually_all.mpr fun j ↦ (hData j).1, hRange, hFullSplit, ?_, ?_, ?_⟩
  · have hLim : Tendsto (fun p ↦ ∑ j, (typeTrace j p (C j p) -
        ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (p.1 * p.2))) l (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _j : ι, (0 : ℂ) by simp]
      exact tendsto_finsetSum _ fun j _ ↦ (hData j).2.1
    refine hLim.congr' ?_
    filter_upwards [hFullSplit] with p hp
    rw [hp, Finset.sum_sub_distrib]
  · intro j₀ hj₀
    obtain ⟨k, hk, hlim⟩ := (hData j₀).2.2 hj₀
    refine ⟨k, hk, hlim.congr' ?_⟩
    filter_upwards [hSplit] with p hp
    exact (hp.2 j₀ hj₀).symm
  · intro hne p
    exact hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_polarFree_of_ne_one hs χ hne p.2
      (∑ j, C j p)

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. The compressed traces of order `s` of the
smooth annular family of prescribed cofinal profiles agree asymptotically with the sharp orbital
sum, and in the trivial angular character their order-`s` polar trace difference tends to the
polar limit, along every filter of the order-zero theorem of #7854. This is
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles` with its
small-radius hypothesis `hSharp` discharged by `exists_sLocalTraceSharpMass_smallRadius_bound`.
Reconstruction: as in the order-zero theorem, the limit `λ, λ' → ∞` of (12.4.1.1) is read as a
cofinal filter of spatial and frequency radii with prescribed smooth monotone cutoff profiles.
Deviation: The test is a single angular type, the smooth frequency multiplier is retained in the
kernel, the inner radius of the spatial cutoff is the inverse of the outer one, and the polar
correction is stated for the trivial angular character. -/
theorem exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles_noSharp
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
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop)
    (hSmall : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l (𝓝 0))
    (m b₀ : ℝ × ℝ → ℝ → ℝ)
    (hmSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (m p))
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p))
    (hmAnti : ∀ p, Antitone (m p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hmLow : ∀ p r, r ≤ p.1 - ε p → m p r = 1)
    (hmHigh : ∀ p r, p.1 ≤ r → m p r = 0)
    (hbLow : ∀ p r, r ≤ p.2 - ε p → b₀ p r = 1)
    (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    let N (q : J) : ℝ := (Q q).val
    let ρ (p : ℝ × ℝ) (q : J) := m p (N q) + m p ((N q)⁻¹) - 1
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    let compressedTrace (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular p.2
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    ∃ (κ : ℝ × ℝ → J → J → ℂ) (C : ℝ × ℝ → nuclearEndomorphisms W(s)),
      let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ᶠ p in l, (∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
          ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
            (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
        ∃ hK : MemLp (K p) 2 ((ν(s) : Measure J).prod ν(s)),
          (C p).val = (integralKernelOperator ν(s) (hK.toLp (K p))).val) ∧
      Tendsto (fun p ↦ compressedTrace p (C p) -
        ∑' ξ : H, sLocalTraceSharpMass f ξ (p.1 * p.2)) l (𝓝 0) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun p ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs p.2 (C p)) l
          (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) :=
  exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles φ hPic hRam
    hOutside Φ f hLift hShared angular hΦ τ hτ D hD
    (exists_sLocalTraceSharpMass_smallRadius_bound f) ε hε l hl hSmall m b₀ hmSmooth hbSmooth
    hmAnti hbAnti hmLow hmHigh hbLow hbHigh hs


set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 12.4.1.1, (12.4.1.1) and Steps II–III, pp. 514–519, with Proposition
12.2.2.2(2), p. 508, and Theorem 12.1.1.2(1), p. 499 (ERRATA I398), for a test that is a finite
sum of angular types, along the cofinal filters, without the small-radius hypothesis. The operator
`Σⱼ C j p` of
`exists_sLocalTrace_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_survivalProfiles`,
compressed to the closed sum of the full bands of the types of radius `p.2`, has an `L²` kernel
`k^PW_p`. For every Borel D′-sequence `U` of the quotient Haar measure and every representative
`κ^PW_p`, at every `p` the diagonal is regular almost everywhere and the smoothened diagonal is
integrable for the Sobolev measure and integrates to the compressed trace; that integral minus
`Σⱼ Σ_ξ sharp(f j, ξ, p.1 p.2)` tends to zero along `l`; and written against Haar measure it
satisfies (12.4.1.1) along `l`, in the radius `p.1 p.2`, with the log coefficient `Σⱼ φⱼ(1)` and
the sum of the local principal values of the `φⱼ`.

The proof is that of
`exists_sLocalTrace_sqrtPath_multiType_kernelSmoothenedDiagonal_sub_sharpMass_tendsto_zero`: the
kernel diagonal is Theorem 12.1.1.2(1)
(`integral_dSequenceKernelSmoothening_diagonal_intervalSobolev`), its limit is the compressed
limit of the multi-type theorem, and the asymptotic is
`sLocalTrace_asymptotic_of_sharp_comparison_multiType_of_tendsto` along `l`, on which
`p.1 p.2 → ∞`.
Reconstruction: as in the order-zero theorem of #7854, the limit `λ, λ' → ∞` of (12.4.1.1) is
read as a cofinal filter of spatial and frequency radii with prescribed smooth monotone cutoff
profiles.
Deviation: The test is a finite sum of angular types with pairwise distinct types; the band is
the closed sum of the full bands of the types that occur; the smooth frequency multiplier is
retained in the kernels; the inner radius of the spatial cutoff is the inverse of the outer one;
the PW kernel is any `L²` kernel of the compression. -/
theorem exists_sLocalTrace_multiType_kernelSmoothenedDiagonal_sub_sharpMass_tendsto_zero_of_survivalProfiles
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (j : ι) (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      (φ j).val (QuotientGroup.mk a.val * g) = (φ j).val g)
    (Φ : ι → BruhatCompactSupport J) (f : ι → BruhatCompactSupport I)
    (hLift : ∀ (j : ι) (x : I),
      HasSum (fun ξ : H ↦ (f j).val (ξ.val * x)) ((Φ j).val (QuotientGroup.mk x)))
    (hShared : ∀ (j : ι) (x : I), (Φ j).val (QuotientGroup.mk x) =
      (φ j).val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (χ : ι → PontryaginDual J₁) (hχ : Injective χ)
    (hΦ : ∀ (j : ι) (q : J) (h : J₁), (Φ j).val (q * h.val) = (χ j h : ℂ)⁻¹ * (Φ j).val q)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop)
    (hSmall : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l (𝓝 0))
    (m b₀ : ℝ × ℝ → ℝ → ℝ)
    (hmSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (m p))
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p))
    (hmAnti : ∀ p, Antitone (m p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hmLow : ∀ p r, r ≤ p.1 - ε p → m p r = 1)
    (hmHigh : ∀ p r, p.1 ≤ r → m p r = 0)
    (hbLow : ∀ p r, r ≤ p.2 - ε p → b₀ p r = 1)
    (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    let N (q : J) : ℝ := (Q q).val
    let ρ (p : ℝ × ℝ) (q : J) := m p (N q) + m p ((N q)⁻¹) - 1
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    let compress (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : nuclearEndomorphisms W(s) :=
      let B : Submodule ℂ W(s) := (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) p.2).topologicalClosure
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      Isolated.nuclearCompress B.starProjection C
    let smoothDiag (U : ℕ → Set J) (k : J × J → ℂ) (x : J) : ℂ :=
      dSequenceKernelSmoothening μJ U k (x, x)
    let regular (U : ℕ → Set J) (k : J × J → ℂ) : Prop :=
      ∀ᵐ x ∂μJ, (x, x) ∈ dSequenceRegularSet ((μJ).prod μJ) (fun n ↦ U n ×ˢ U n) k
    let sharp (p : ℝ × ℝ) : ℂ := ∑ j, ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (p.1 * p.2)
    ∃ (κ : ι → ℝ × ℝ → J → J → ℂ) (C : ι → ℝ × ℝ → nuclearEndomorphisms W(s))
      (kPW : ℝ × ℝ → Lp ℂ 2 ((ν(s) : Measure J).prod ν(s))),
      let K (j : ι) (p : ℝ × ℝ) (x : J × J) : ℂ :=
        (Real.sqrt (N x.1 * N x.2) : ℂ) * κ j p x.1 x.2 /
          ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ᶠ p in l, ∀ j : ι, (∀ x y : I, κ j p (QuotientGroup.mk x) (QuotientGroup.mk y) =
          ∑' ξ : H, sLocalTraceCutoffKernel (f j) (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
            (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
        ∃ hK : MemLp (K j p) 2 ((ν(s) : Measure J).prod ν(s)),
          (C j p).val = (integralKernelOperator ν(s) (hK.toLp (K j p))).val) ∧
      (∀ p : ℝ × ℝ,
        (integralKernelOperator ν(s) (kPW p)).val = (compress p (∑ j, C j p)).val) ∧
      (∀ U : ℕ → Set J, IsDPrimeSequence μJ U → (∀ n, MeasurableSet (U n)) →
        ∀ κPW : ℝ × ℝ → J × J → ℂ,
          (∀ p, κPW p =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW p) →
        (∀ p : ℝ × ℝ, regular U (κPW p) ∧ Integrable (smoothDiag U (κPW p)) ν(s) ∧
          ∫ x, smoothDiag U (κPW p) x ∂ν(s) = hilbertTrace (compress p (∑ j, C j p))) ∧
        (∀ p : ℝ × ℝ, Integrable (fun x ↦ (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
            smoothDiag U (κPW p) x) μJ ∧
          ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW p) x ∂μJ =
            ∫ x, smoothDiag U (κPW p) x ∂ν(s)) ∧
        Tendsto (fun p ↦ (∫ x, smoothDiag U (κPW p) x ∂ν(s)) - sharp p) l (𝓝 0)) ∧
      ∃ (a : ι → archTest) (b : ι → finiteTest),
        (∀ (j : ι) (w : InfinitePlace F) (u : w.Completionˣ),
          (a j w).val u = (φ j).val (archClass(w) u)) ∧
        (∀ (j : ι) (v : S) (u : (v.val.adicCompletion F)ˣ),
          (b j v).val u = (φ j).val (finiteClass(v.val) u)) ∧
        ∀ U : ℕ → Set J, IsDPrimeSequence μJ U → (∀ n, MeasurableSet (U n)) →
          ∀ κPW : ℝ × ℝ → J × J → ℂ,
            (∀ p, κPW p =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW p) →
          Tendsto (fun p ↦ (∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
              smoothDiag U (κPW p) x ∂μJ) / (volume₁ : ℂ) -
            (∑ j, (φ j).val 1) * (Real.log (p.1 * p.2) : ℂ)) l
            (𝓝 (∑ j, principalValues(a j, b j))) := by
  classical
  intro N ρ b compress smoothDiag regular sharp
  obtain ⟨κ, C, hOp, -, -, hLim, -, -⟩ :=
    exists_sLocalTrace_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_survivalProfiles
      φ hPic hRam hOutside Φ f hLift hShared χ hχ hΦ τ hτ D hD ε hε l hl hSmall m b₀ hmSmooth
      hbSmooth hmAnti hbAnti hmLow hmHigh hbLow hbHigh hs
  have hPW (p : ℝ × ℝ) : ∃ k : Lp ℂ 2 ((ν(s) : Measure J).prod ν(s)),
      (integralKernelOperator ν(s) k).val = (compress p (∑ j, C j p)).val := by
    obtain ⟨k, hk⟩ := (bijective_integralKernelOperator ν(s)).surjective
      ⟨(compress p (∑ j, C j p)).val,
        mem_hilbertSchmidtOperators_of_isNuclearOperator (compress p (∑ j, C j p)).property⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  choose kPW hkPW using hPW
  have hLiftGlobal (j : ι) (x : I) : HasSum (fun ξ : H ↦ (f j).val (ξ.val * x))
      ((φ j).val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared j x]
    exact hLift j x
  have hPWData (U : ℕ → Set J) (hU : IsDPrimeSequence μJ U) (hBorel : ∀ n, MeasurableSet (U n))
      (κPW : ℝ × ℝ → J × J → ℂ) (hκPW : ∀ p, κPW p =ᵐ[(ν(s) : Measure J).prod ν(s)] kPW p) :
      (∀ p : ℝ × ℝ, regular U (κPW p) ∧ Integrable (smoothDiag U (κPW p)) ν(s) ∧
        ∫ x, smoothDiag U (κPW p) x ∂ν(s) = hilbertTrace (compress p (∑ j, C j p))) ∧
      (∀ p : ℝ × ℝ, Integrable (fun x ↦ (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) *
          smoothDiag U (κPW p) x) μJ ∧
        ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW p) x ∂μJ =
          ∫ x, smoothDiag U (κPW p) x ∂ν(s)) ∧
      Tendsto (fun p ↦ (∫ x, smoothDiag U (κPW p) x ∂ν(s)) - sharp p) l (𝓝 0) := by
    have hD' (p : ℝ × ℝ) := integral_dSequenceKernelSmoothening_diagonal_intervalSobolev
      (compress p (∑ j, C j p)) (kPW p) (hkPW p) (κPW p) (hκPW p) hU hBorel
    refine ⟨hD', fun p ↦ ⟨(integrable_intervalSobolevMeasure_iff_haar _).mp (hD' p).2.1,
      (integral_intervalSobolevMeasure_eq_haar _).symm⟩, ?_⟩
    refine hLim.congr' (Eventually.of_forall fun p ↦ ?_)
    exact congrArg (· - sharp p) (hD' p).2.2.symm
  have hR : Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2) l atTop :=
    (tendsto_fst.atTop_mul_atTop₀ tendsto_snd).mono_left hl
  refine ⟨κ, C, kPW, hOp, hkPW, hPWData, ?_⟩
  obtain ⟨a, b, ha, hb, -⟩ := sLocalTrace_asymptotic_of_sharp_comparison_multiType_of_tendsto φ
    hPic hRam hOutside f hLiftGlobal l (fun p ↦ p.1 * p.2) hR
    (fun p ↦ hilbertTrace (compress p (∑ j, C j p))) hLim
  refine ⟨a, b, ha, hb, fun U hU hBorel κPW hκPW ↦ ?_⟩
  obtain ⟨-, hHaar, hLim'⟩ := hPWData U hU hBorel κPW hκPW
  obtain ⟨a', b', ha', hb', hasym⟩ := sLocalTrace_asymptotic_of_sharp_comparison_multiType_of_tendsto
    φ hPic hRam hOutside f hLiftGlobal l (fun p ↦ p.1 * p.2) hR
    (fun p ↦ ∫ x, (intervalSobolevDensity 0 0 s (ℓ x) : ℂ) * smoothDiag U (κPW p) x ∂μJ)
    (hLim'.congr fun p ↦ by rw [(hHaar p).2])
  have hab : a' = a ∧ b' = b := by
    constructor
    · funext j w
      apply Subtype.ext
      funext u
      exact (ha' j w u).trans (ha j w u).symm
    · funext j v
      apply Subtype.ext
      funext u
      exact (hb' j v u).trans (hb j v u).symm
  rw [hab.1, hab.2] at hasym
  exact hasym

end RiemannMasullo
