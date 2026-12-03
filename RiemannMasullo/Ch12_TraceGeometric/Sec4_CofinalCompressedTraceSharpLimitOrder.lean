module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalCompressedTraceSharpLimit
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualWeightedAnnularCompression
import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualAmbientAnnulusComparison
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FixedAnnulusTracePrerequisites

/-!
# Sharp comparison for the cofinal family of compressed traces at every Sobolev order

Lemma L13 of the cofinal projection comparison of Theorem 12.4.1.1 (#7354): the order-zero
theorem `exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_orderZero` at every
order `s ≥ 0`. The compressed operators are the order-`s` kernel operators of the smooth annular
orbit kernel, compressed by the orthogonal projection of `W(s)` onto the full band of order `s`
and radius `√L`. At each annulus their trace is the raw orbital diagonal plus the trace of the
projection defect `(J P - J) L A₀`
(`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`), the operator `A₀`
being the actual order-zero operator `R CΦ T* M T`
(`exists_sLocalTrace_fixedAnnulus_reflectedProductCutoff_eq_atBand_orderZero`). The diagonal tends
to the sharp orbital sum (`exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily` at order zero)
and the defect to zero (`tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath`).
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ContDiff ENNReal NNReal NumberField.AdeleRing Topology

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
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "include₁" => (ContinuousMonoidHom.mk
  (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
  continuous_subtype_val : J₁ →ₜ* J)
local notation "orbitOrder" =>
  (2 * (((∑ w : InfinitePlace F, InfinitePlace.mult w) + Fintype.card S) + 1) : ℕ)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassT2Sec1
  instIdeleClassLocallyCompactSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local instance instSIdeleT2CofinalCompressedTraceOrder : T2Space I :=
  (sIdeleGroup_description F S).2.1

private theorem sobolevDensity_continuous_order (s : ℝ) :
    Continuous (intervalSobolevDensity 0 0 s ∘ (ℓ : J → ℝ)) := by
  have hN : Continuous (fun q : J ↦ ((Q q).val : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (Q).continuous)
  have hlog : Continuous (ℓ : J → ℝ) :=
    hN.log fun q ↦ (NNReal.coe_pos.mpr (Units.zero_lt (Q q))).ne'
  have hw : Continuous (intervalSobolevDensity 0 0 s) := by
    have h (t : ℝ) : intervalSobolevDensity 0 0 s t = (1 + t ^ 2) ^ (s / 2) := by
      simp [intervalSobolevDensity]
    rw [show intervalSobolevDensity 0 0 s = fun t ↦ (1 + t ^ 2) ^ (s / 2) from funext h]
    exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  exact hw.comp hlog

local instance instCofinalOrderFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (sobolevDensity_continuous_order (F := F) (S := S) s)
  infer_instance

local instance instCofinalOrderInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (sobolevDensity_continuous_order (F := F) (S := S) s)
  infer_instance

set_option maxHeartbeats 400000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. Along the square-root path, the
full-band compressed traces of order `s` of the smooth annular family agree asymptotically with
the sharp orbital sum, for every Sobolev order `s ≥ 0`. The compressed operator at the level
`L` is the order-`s` integral operator `C L` of the smooth annular orbit kernel
`K (x, y) = √(N x N y) κ(x, y) / (c_S w_s(ℓ y))`, compressed by the orthogonal projection of
`W(s)` onto the full band `Isolated.sLocalFullPWSobolev` of order `s` and radius `√L`; the
radius law and frequency law are those of
`exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily`.

The trace of the compression is the raw orbital diagonal plus the trace of the projection defect
`(J P - J) L A₀` with the actual order-zero operator `A₀`
(`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`,
`exists_sLocalTrace_fixedAnnulus_reflectedProductCutoff_eq_atBand_orderZero`). The diagonal tends
to the sharp orbital sum by `exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily` at order zero,
and the defect to zero by `tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath`.
Deviation: The test is a single angular type, the band is the full band of the level (no polar
condition, so the polar trace correction of the trivial character in
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_orderZero` is not part of
the statement), the small-radius sharp bound `hSharp` is an explicit hypothesis, and the limit is
taken along the square-root cofinal path `(L, √L)` with the smooth frequency multiplier retained
in the kernel. -/
theorem exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero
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
    (hSharp : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : H ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : H, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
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
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) := by
  classical
  intro ε path N compressedTrace
  have hLiftGlobal (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  have hFamily :=
    @exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily F _ _ S φ hPic hRam hOutside f
      hLiftGlobal τ hτ D hD 0 le_rfl hSharp
  obtain ⟨σ, γ, κ, hLaw, hData⟩ := hFamily
  obtain ⟨hSmooth, hRep, hCut, hLimit⟩ := hData
  let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
    Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
  let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
  let diag (p : ℝ × ℝ) (q : J) := (Real.sqrt (N q * N q) : ℂ) * κ p q q /
    ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 0 (ℓ q) : ℂ))
  let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
    ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
  let Good (L : ℝ) : Prop := IsModulatedCutoff Q L (ε (path L)) (ρ (path L)) ∧
    L⁻¹ + ε (path L) < L - ε (path L) ∧ Continuous (ρ (path L)) ∧
    0 < Real.sqrt L - ε (path L) ∧ Integrable (diag (path L)) ν(0)
  have hκ (p : ℝ × ℝ) (κ' : J → J → ℂ)
      (h' : ∀ x y : I, κ' (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) : κ' = κ p := by
    funext q r
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
    exact (h' x y).trans (hRep p x y).symm
  have hPer : ∀ L : ℝ, Good L → ∃ (C : nuclearEndomorphisms W(s))
      (A0 : nuclearEndomorphisms W(0)) (Jc : W(s) →L[ℂ] W(0)) (Ll : W(0) →L[ℂ] W(s)),
      (∀ g, (Jc g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ)) ∧
      (∀ g, (Ll g : J → ℂ) =ᵐ[ν(s)] {q : J | ((Q q).val : ℝ) ∈ Icc L⁻¹ L}.indicator (g : J → ℂ)) ∧
      (∃ hK : MemLp (K (path L)) 2 ((ν(s) : Measure J).prod ν(s)),
        C.val = (integralKernelOperator ν(s) (hK.toLp (K (path L)))).val) ∧
      (∃ (hρ : IsModulatedCutoff Q L (ε (path L)) (ρ (path L)))
        (χ : PontryaginDual J) (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = angular ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ angular χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b (path L) (Real.exp (-x)) * r x) ∧
        L⁻¹ + ε (path L) < L - ε (path L) ∧
        sLocalReflectedPolarLineData (F := F) (S := S) angular (Real.sqrt L) T ∧
        let R : W(0) →L[ℂ] W(0) :=
          lpCutoffMultiplier ν(0) (ρ (path L)) hρ.measurable hρ.abs_le_one
        let CΦ : W(0) →L[ℂ] W(0) := hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ
        A0.val = (R.comp CΦ).comp (T.adjoint.comp (M.comp T))) ∧
      compressedTrace L C = (∫ q, diag (path L) q ∂ν(0)) +
        (let Kb : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
            (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L);
          letI : CompleteSpace Kb :=
            (show IsClosed (Kb : Set W(s)) from
              Submodule.isClosed_topologicalClosure _).completeSpace_coe;
          let E := (Jc.comp Kb.starProjection - Jc).comp Ll;
          hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) := by
    intro L hGood
    obtain ⟨hρ, hInner, hρContinuous, hPlateauPos, -⟩ := hGood
    let p := path L
    let B := Real.sqrt L
    let εb := B - ε p
    let : IsProbabilityMeasure (γ p) := (hLaw p).2.1
    have hSupp : γ p (Icc εb B)ᶜ = 0 := (hLaw p).2.2.2
    have hε : 0 < εb := hPlateauPos
    have hWidth : 0 ≤ ε p := by
      change 0 ≤ (1 + |p.1|)⁻¹
      positivity
    have hB : 0 < B := hε.trans_le (sub_le_self _ hWidth)
    have hCap (r : ℝ) (hr : B < r) : b p r = 0 := by
      change (Isolated.avgCutoff (γ p) r : ℂ) = 0
      rw [Isolated.avgCutoff_eq_zero _ hSupp hr, Complex.ofReal_zero]
    have hBdd (r : ℝ) (_hr : 0 ≤ r) : ‖b p r‖ ≤ 1 := by
      change ‖(Isolated.avgCutoff (γ p) r : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Isolated.avgCutoff_nonneg _ _)]
      exact Isolated.avgCutoff_le_one _ _
    have hPlateau : EqOn (b p) (fun _ ↦ b p 0) (Icc 0 εb) := by
      intro r hr
      change (Isolated.avgCutoff (γ p) r : ℂ) = (Isolated.avgCutoff (γ p) 0 : ℂ)
      rw [Isolated.avgCutoff_eq_one _ hSupp hr.2, Isolated.avgCutoff_eq_one _ hSupp hε.le]
    have hb : ContDiff ℝ (∞ : ℕ∞ω) (b p) := (hSmooth p).2
    have hFinite : ContDiff ℝ orbitOrder (b p) := (contDiff_infty.mp hb) orbitOrder
    obtain ⟨Cb, hDeriv⟩ := sLocalTrace_upperProfile_derivatives_bounded hFinite hCap
    have hρAE : ∀ᵐ q ∂μJ, ContinuousAt (ρ p) q :=
      ae_of_all _ fun _ ↦ hρContinuous.continuousAt
    let Kb : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
      (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
    let : CompleteSpace Kb :=
      (show IsClosed (Kb : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hP : Kb.starProjection * Kb.starProjection = Kb.starProjection :=
      Kb.isIdempotentElem_starProjection.eq
    have hDef := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      hs τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hε hPlateau hDeriv
      Kb.starProjection hP
    obtain ⟨κ', hRep', hDef⟩ := hDef
    obtain ⟨hK0, hKs, hDef⟩ := hDef
    obtain ⟨Jc, Ll, hA0, hAs, hJc, hLl, hDef⟩ := hDef
    obtain ⟨-, hTrace⟩ := hDef
    have hκ' := hκ p κ' hRep'
    subst hκ'
    have hBandOp := exists_sLocalTrace_fixedAnnulus_reflectedProductCutoff_eq_atBand_orderZero
      τ hτ f Φ hLift angular hΦ (b p) hρ hb hBdd hε hPlateau hDeriv B hB
    obtain ⟨χ, T, M, κ'', hBandOp⟩ := hBandOp
    obtain ⟨hχ, hsec, hGen, hM, -, hPolar, hRep'', -, hK, hEq⟩ := hBandOp
    have hκ'' := hκ p κ'' hRep''
    subst hκ''
    refine ⟨⟨_, hAs⟩, ⟨_, hA0⟩, Jc, Ll, hJc, hLl, ⟨hKs, rfl⟩,
      ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, hInner, hPolar, ?_⟩, ?_⟩
    · exact hEq
    · exact hTrace
  choose! Cf Af Jf Lf hspec using hPer
  obtain ⟨L₁, hL₁⟩ := hCut.exists
  let J₀ : W(s) →L[ℂ] W(0) := Jf L₁
  have hJ₀ : ∀ g, (J₀ g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ) := (hspec L₁ hL₁).1
  have hJeq (L : ℝ) (hL : Good L) : Jf L = J₀ := by
    ext1 g
    exact Lp.ext (((hspec L hL).1 g).trans (hJ₀ g).symm)
  refine ⟨σ, γ, κ, Cf, hLaw, hRep, ?_, ?_⟩
  · filter_upwards [hCut] with L hL
    exact (hspec L hL).2.2.1
  · have h12 := tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath hs τ hτ Φ angular σ γ
      (fun _ ↦ J₀) (fun _ ↦ hJ₀) Lf (hCut.mono fun L hL ↦ (hspec L hL).2.1) Af
      (fun p ↦ ⟨(hLaw p).2.1, (hLaw p).2.2.2⟩) (fun p ↦ (hSmooth p).2)
      (hCut.mono fun L hL ↦ (hspec L hL).2.2.2.1)
    have hsum := hLimit.add h12
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hCut] with L hL
    have htr := (hspec L hL).2.2.2.2
    rw [hJeq L hL] at htr
    rw [htr]
    ring

end RiemannMasullo
