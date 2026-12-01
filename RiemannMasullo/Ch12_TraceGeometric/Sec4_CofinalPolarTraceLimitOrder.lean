module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalCompressedTraceSharpLimitOrder
import RiemannMasullo.Ch12_TraceGeometric.Sec4_PolarProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReciprocalAnnulusCenteredPlateau
import RiemannMasullo.Ch12_TraceGeometric.Sec4_InverseRadiusLaw
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualAmbientAnnulusComparison
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FixedAnnulusTracePrerequisites

/-!
# The polar trace correction at every Sobolev order

Phase 2 of the cofinal projection comparison of Theorem 12.4.1.1 at positive Sobolev order
(#7354). `sLocalOrderPolarTraceDifference` is the order-`s` form of
`sLocalOrderZeroPolarTraceDifference`: the trace of the compression of a nuclear operator of
`W(s)` to the full band minus the trace of its compression to the polar-free band
`sLocalInvariantPWSobolev`, in the trivial angular character.
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar` is L13
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero`) with the polar
conjunct of the order-zero theorem: for the trivial character the order-`s` polar trace difference
of the same operators tends to `∫ k(t) e^{-|t|/2} dt`.

The four defect identities (orders `s` and `0`, full and polar-free bands,
`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`) give
`Δₛ = Δ₀ + D_full,s - D_full,0 - tr ((J P_pf,s - P_pf,0 J) L A₀)`, where `Δ₀` is the order-zero
polar trace difference of the actual order-zero operators `A₀`. `Δ₀` tends to the limit by
`exists_sLocalSmoothPolarTraceDifference_tendsto_orderZero`, the two full defects tend to zero by
L12 (`tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath`, at orders `s` and `0`), and the
polar-free defect by `tendsto_hilbertTrace_polarProjectionDefect_sqrtPath`.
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
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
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

local instance instSIdeleT2CofinalPolarTraceOrder : T2Space I :=
  (sIdeleGroup_description F S).2.1

/-- The Sobolev density of order `s` read in the logarithmic norm coordinate,
`q ↦ (1 + ℓ(q)²)^{s/2}` with `ℓ = logSIdeleQuotientNorm F S`, is continuous on the quotient
`SIdeleQuotient F S`. -/
theorem continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (s : ℝ) :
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

local instance instCofinalPolarOrderFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

local instance instCofinalPolarOrderInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance


/-- Paper: Theorem 12.4.1.1, Step III, p. 517. The correction for passing from the full to the
polar-free band at Sobolev order `s` in the trivial angular character: the trace of the
compression of a nuclear operator `C` of `W(s)` to the full band
`Isolated.sLocalFullPWSobolev` of radius `B` minus the trace of its compression to the polar-free
band `sLocalInvariantPWSobolev` of radius `B`. At `s = 0` this is
`sLocalOrderZeroPolarTraceDifference`. -/
@[expose] def sLocalOrderPolarTraceDifference {s : ℝ} (hs : 0 ≤ s) (B : ℝ) (C : nuclearEndomorphisms W(s)) :
    ℂ :=
  let Vfull : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
    halfPos (1 : PontryaginDual J₁) B
  let Vpolar : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
    halfPos (1 : PontryaginDual J₁) B
  letI : CompleteSpace Vfull :=
    (show IsClosed (Vfull : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : CompleteSpace Vpolar :=
    Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos
      (1 : PontryaginDual J₁) B
  hilbertTrace (Isolated.nuclearCompress Vfull.starProjection C) -
    hilbertTrace (Isolated.nuclearCompress Vpolar.starProjection C)

/-- The algebra of the four defect identities: the polar trace difference of order `s` is the
polar trace difference of order zero plus the full-band defects of orders `s` and `0` and the
polar-free defect `tr ((J P_pf,s - P_pf,0 J) L A)`, when the order-zero inclusion is the identity
and the order-zero annular lift is `J L`. -/
theorem hilbertTrace_polarDifference_eq_add_defects {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (Jm : H₁ →L[ℂ] H₂) (Lm : H₂ →L[ℂ] H₁) (Pf Pp : H₁ →L[ℂ] H₁)
    (P0f P0p J00 L00 : H₂ →L[ℂ] H₂) (Cs : nuclearEndomorphisms H₁)
    (Aop : nuclearEndomorphisms H₂) (d : ℂ) (hJ00 : J00 = 1) (hL00 : L00 = Jm.comp Lm)
    (h1 : hilbertTrace (Isolated.nuclearCompress Pf Cs) = d +
      hilbertTrace ⟨((Jm.comp Pf - Jm).comp Lm) * Aop.val, mul_mem_nuclearEndomorphisms_left _ Aop⟩)
    (h2 : hilbertTrace (Isolated.nuclearCompress Pp Cs) = d +
      hilbertTrace ⟨((Jm.comp Pp - Jm).comp Lm) * Aop.val, mul_mem_nuclearEndomorphisms_left _ Aop⟩)
    (h3 : hilbertTrace (Isolated.nuclearCompress P0f Aop) = d +
      hilbertTrace ⟨((J00.comp P0f - J00).comp L00) * Aop.val,
        mul_mem_nuclearEndomorphisms_left _ Aop⟩)
    (h4 : hilbertTrace (Isolated.nuclearCompress P0p Aop) = d +
      hilbertTrace ⟨((J00.comp P0p - J00).comp L00) * Aop.val,
        mul_mem_nuclearEndomorphisms_left _ Aop⟩) :
    hilbertTrace (Isolated.nuclearCompress Pf Cs) - hilbertTrace (Isolated.nuclearCompress Pp Cs) =
      (hilbertTrace (Isolated.nuclearCompress P0f Aop) -
          hilbertTrace (Isolated.nuclearCompress P0p Aop)) +
        hilbertTrace ⟨((Jm.comp Pf - Jm).comp Lm) * Aop.val,
          mul_mem_nuclearEndomorphisms_left _ Aop⟩ -
        hilbertTrace ⟨((J00.comp P0f - J00).comp L00) * Aop.val,
          mul_mem_nuclearEndomorphisms_left _ Aop⟩ -
        hilbertTrace ⟨((Jm.comp Pp - P0p.comp Jm).comp Lm) * Aop.val,
          mul_mem_nuclearEndomorphisms_left _ Aop⟩ := by
  obtain ⟨tr, htr⟩ : ∃ tr : nuclearEndomorphisms H₂ →ₗ[ℂ] ℂ, ∀ T, tr T = hilbertTrace T :=
    hilbertTrace_linear
  have key : hilbertTrace (⟨((Jm.comp Pp - Jm).comp Lm) * Aop.val,
        mul_mem_nuclearEndomorphisms_left _ Aop⟩ : nuclearEndomorphisms H₂) -
      hilbertTrace (⟨((J00.comp P0p - J00).comp L00) * Aop.val,
        mul_mem_nuclearEndomorphisms_left _ Aop⟩ : nuclearEndomorphisms H₂) =
      hilbertTrace (⟨((Jm.comp Pp - P0p.comp Jm).comp Lm) * Aop.val,
        mul_mem_nuclearEndomorphisms_left _ Aop⟩ : nuclearEndomorphisms H₂) := by
    rw [← htr, ← htr, ← map_sub, ← htr]
    congr 1
    apply Subtype.ext
    change ((Jm.comp Pp - Jm).comp Lm) * Aop.val - ((J00.comp P0p - J00).comp L00) * Aop.val =
      ((Jm.comp Pp - P0p.comp Jm).comp Lm) * Aop.val
    rw [← sub_mul, hJ00, hL00]
    congr 1
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply]
    abel
  rw [h1, h2, h3, h4]
  linear_combination -key


/-- An almost-everywhere statement for the quotient Sobolev measure of order `s` holds for the
order-zero one. -/
theorem ae_intervalSobolevMeasure_zero_of_ae_intervalSobolevMeasure {s : ℝ} {P : J → Prop}
    (h : ∀ᵐ q ∂ν(s), P q) : ∀ᵐ q ∂ν(0), P q := by
  have : OpensMeasurableSpace J := ⟨le_of_eq rfl⟩
  have hm : Measurable (fun q : J ↦ intervalSobolevDensity 0 0 s (ℓ q)) :=
    (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s).measurable
  have h0 : (ν(0) : Measure J) = μJ := by
    simp [intervalSobolevMeasure, intervalSobolevDensity]
  rw [h0]
  exact Isolated.levelPolarTransport_ae_of_withDensity hm.aemeasurable
    (fun q ↦ mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)) h

set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. L13 with the polar trace correction:
along the square-root path, the full-band compressed traces of order `s` of the smooth annular
family agree asymptotically with the sharp orbital sum
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero`), and in the trivial
angular character the order-`s` polar trace difference `sLocalOrderPolarTraceDifference` of the
same operators `C L` (full band minus polar-free band of radius `√L`) tends to
`∫ k(t) e^{-|t|/2} dt`, `k` the angular average of the test along the section `τ`: the limit of
the order-zero theorem
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_orderZero`).

The polar trace difference of order `s` is that of order zero of the actual order-zero operators
`A₀` plus the full-band projection defects of orders `s` and `0` and the polar-free defect
`tr ((J P_pf,s - P_pf,0 J) L A₀)`, by four applications of the defect identity
(`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`). The order-zero
difference tends to the limit (`exists_sLocalSmoothPolarTraceDifference_tendsto_orderZero`), the
full defects to zero (`tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath` at orders `s` and
`0`), and the polar-free defect to zero (`tendsto_hilbertTrace_polarProjectionDefect_sqrtPath`).
Deviation: The test is a single angular type, the small-radius sharp bound `hSharp` is an
explicit hypothesis, the limit is taken along the square-root cofinal path `(L, √L)` with the
smooth frequency multiplier retained in the kernel, and the polar correction is stated for the
trivial angular character, where the polar-free band differs from the full band. -/
theorem exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar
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
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L)
          (C L)) atTop (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) := by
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
      (A0 : nuclearEndomorphisms W(0)) (Jc : W(s) →L[ℂ] W(0)) (Ll : W(0) →L[ℂ] W(s))
      (J00 : W(0) →L[ℂ] W(0)) (L00 : W(0) →L[ℂ] W(0)),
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
          hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) ∧
      (∀ g, (J00 g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ)) ∧
      (∀ g, (L00 g : J → ℂ) =ᵐ[ν(0)]
        {q : J | ((Q q).val : ℝ) ∈ Icc L⁻¹ L}.indicator (g : J → ℂ)) ∧
      (let Kp : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
          halfPos angular (Real.sqrt L);
        letI : CompleteSpace Kp :=
          Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos angular
            (Real.sqrt L);
        let E := (Jc.comp Kp.starProjection - Jc).comp Ll;
        hilbertTrace (Isolated.nuclearCompress Kp.starProjection C) =
          (∫ q, diag (path L) q ∂ν(0)) +
            hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) ∧
      (let K0f : Submodule ℂ W(0) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0)
          le_rfl halfPos angular (Real.sqrt L);
        letI : CompleteSpace K0f :=
          (show IsClosed (K0f : Set W(0)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe;
        let E := (J00.comp K0f.starProjection - J00).comp L00;
        hilbertTrace (Isolated.nuclearCompress K0f.starProjection A0) =
          (∫ q, diag (path L) q ∂ν(0)) +
            hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) ∧
      (let K0p : Submodule ℂ W(0) := sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
          le_rfl halfPos angular (Real.sqrt L);
        letI : CompleteSpace K0p :=
          Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl
            halfPos angular (Real.sqrt L);
        let E := (J00.comp K0p.starProjection - J00).comp L00;
        hilbertTrace (Isolated.nuclearCompress K0p.starProjection A0) =
          (∫ q, diag (path L) q ∂ν(0)) +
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
    -- The polar-free band of order `s`.
    let Kp : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
      halfPos angular (Real.sqrt L)
    let : CompleteSpace Kp :=
      Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos angular
        (Real.sqrt L)
    have hPp : Kp.starProjection * Kp.starProjection = Kp.starProjection :=
      Kp.isIdempotentElem_starProjection.eq
    have hDefp := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      hs τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hε hPlateau hDeriv
      Kp.starProjection hPp
    obtain ⟨κp, hRepp, hDefp⟩ := hDefp
    obtain ⟨hK0p, hKsp, hDefp⟩ := hDefp
    obtain ⟨Jcp, Llp, hA0p, hAsp, hJcp, hLlp, hDefp⟩ := hDefp
    obtain ⟨-, hTracep⟩ := hDefp
    have hκp := hκ p κp hRepp
    subst hκp
    have hJJ : Jcp = Jc := by
      ext1 g
      exact Lp.ext ((hJcp g).trans (hJc g).symm)
    have hLL : Llp = Ll := by
      ext1 g
      exact Lp.ext ((hLlp g).trans (hLl g).symm)
    rw [hJJ, hLL] at hTracep
    -- The full and polar-free bands of order zero.
    let K0f : Submodule ℂ W(0) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0)
      le_rfl halfPos angular (Real.sqrt L)
    let : CompleteSpace K0f :=
      (show IsClosed (K0f : Set W(0)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hP0f : K0f.starProjection * K0f.starProjection = K0f.starProjection :=
      K0f.isIdempotentElem_starProjection.eq
    have hDef0f := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      le_rfl τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hε hPlateau hDeriv
      K0f.starProjection hP0f
    obtain ⟨κ0f, hRep0f, hDef0f⟩ := hDef0f
    obtain ⟨hK00f, hKs0f, hDef0f⟩ := hDef0f
    obtain ⟨J00, L00, hA00f, hAs0f, hJ00, hL00, hDef0f⟩ := hDef0f
    obtain ⟨-, hTrace0f⟩ := hDef0f
    have hκ0f := hκ p κ0f hRep0f
    subst hκ0f
    let K0p : Submodule ℂ W(0) := sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
      le_rfl halfPos angular (Real.sqrt L)
    let : CompleteSpace K0p :=
      Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl
        halfPos angular (Real.sqrt L)
    have hP0p : K0p.starProjection * K0p.starProjection = K0p.starProjection :=
      K0p.isIdempotentElem_starProjection.eq
    have hDef0p := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      le_rfl τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hε hPlateau hDeriv
      K0p.starProjection hP0p
    obtain ⟨κ0p, hRep0p, hDef0p⟩ := hDef0p
    obtain ⟨hK00p, hKs0p, hDef0p⟩ := hDef0p
    obtain ⟨J00p, L00p, hA00p, hAs0p, hJ00p, hL00p, hDef0p⟩ := hDef0p
    obtain ⟨-, hTrace0p⟩ := hDef0p
    have hκ0p := hκ p κ0p hRep0p
    subst hκ0p
    have hJJ0 : J00p = J00 := by
      ext1 g
      exact Lp.ext ((hJ00p g).trans (hJ00 g).symm)
    have hLL0 : L00p = L00 := by
      ext1 g
      exact Lp.ext ((hL00p g).trans (hL00 g).symm)
    rw [hJJ0, hLL0] at hTrace0p
    refine ⟨⟨_, hAs⟩, ⟨_, hA0⟩, Jc, Ll, J00, L00, hJc, hLl, ⟨hKs, rfl⟩,
      ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, hInner, hPolar, ?_⟩, ?_, hJ00, hL00, ?_, ?_, ?_⟩
    · exact hEq
    · exact hTrace
    · exact hTracep
    · exact hTrace0f
    · exact hTrace0p
  choose! Cf Af Jf Lf J0f L0f hspec using hPer
  obtain ⟨L₁, hL₁⟩ := hCut.exists
  let J₀ : W(s) →L[ℂ] W(0) := Jf L₁
  have hJ₀ : ∀ g, (J₀ g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ) := (hspec L₁ hL₁).1
  have hJeq (L : ℝ) (hL : Good L) : Jf L = J₀ := by
    ext1 g
    exact Lp.ext (((hspec L hL).1 g).trans (hJ₀ g).symm)
  refine ⟨σ, γ, κ, Cf, hLaw, hRep, ?_, ?_, ?_⟩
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
    have htr := (hspec L hL).2.2.2.2.1
    rw [hJeq L hL] at htr
    rw [htr]
    ring
  · intro hAngular
    subst hAngular
    have hActAf := hCut.mono fun L hL ↦ (hspec L hL).2.2.2.1
    -- The order-zero inclusions.
    let J00₀ : W(0) →L[ℂ] W(0) := J0f L₁
    have hJ00₀ : ∀ g, (J00₀ g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ) := (hspec L₁ hL₁).2.2.2.2.2.1
    have hJ00eq (L : ℝ) (hL : Good L) : J0f L = J00₀ := by
      ext1 g
      exact Lp.ext (((hspec L hL).2.2.2.2.2.1 g).trans (hJ00₀ g).symm)
    have hJ00id : J00₀ = ContinuousLinearMap.id ℂ W(0) := by
      ext1 g
      exact Lp.ext (hJ00₀ g)
    -- The order-zero polar trace difference.
    let B (L : ℝ) := Real.sqrt (max 1 L)
    let δ (L : ℝ) := ε (path L)
    let radiusProfile (L t : ℝ) :=
      Isolated.avgCutoff (σ (path L)) t -
        Isolated.avgCutoff ((σ (path L)).map (Inv.inv : ℝ → ℝ)) t
    let logMask (L : ℝ) : ℝ → ℝ :=
      (Iic (Real.log L)).indicator (fun x ↦ radiusProfile L (Real.exp x))
    have hB (L : ℝ) : 0 < B L :=
      Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
    have hBeq : ∀ᶠ L : ℝ in atTop, B L = Real.sqrt L := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      simp only [B, max_eq_right hL]
    have hWidth : Tendsto (fun L : ℝ ↦ Real.sqrt (δ L / B L)) atTop (𝓝 0) :=
      tendsto_sqrt_reciprocalAnnulus_width_div_sqrt.congr'
        (hBeq.mono fun L hL ↦ congrArg (fun d : ℝ ↦ Real.sqrt (δ L / d)) hL.symm)
    have hLogMeas (L : ℝ) : Measurable (logMask L) := by
      let : IsProbabilityMeasure (σ (path L)) := (hLaw (path L)).1
      let : IsProbabilityMeasure ((σ (path L)).map (Inv.inv : ℝ → ℝ)) :=
        inverseRadiusLaw_isProbabilityMeasure (σ (path L))
      refine (Measurable.sub ?_ ?_).indicator measurableSet_Iic
      · exact (Isolated.measurable_avgCutoff (σ (path L))).comp Real.continuous_exp.measurable
      · exact (Isolated.measurable_avgCutoff ((σ (path L)).map (Inv.inv : ℝ → ℝ))).comp
          Real.continuous_exp.measurable
    have hLogBound (L x : ℝ) : |logMask L x| ≤ 1 := by
      change |(Iic (Real.log L)).indicator (fun y ↦ radiusProfile L (Real.exp y)) x| ≤ 1
      by_cases hx : x ∈ Iic (Real.log L)
      · rw [indicator_of_mem hx]
        let : IsProbabilityMeasure (σ (path L)) := (hLaw (path L)).1
        let : IsProbabilityMeasure ((σ (path L)).map (Inv.inv : ℝ → ℝ)) :=
          inverseRadiusLaw_isProbabilityMeasure (σ (path L))
        apply abs_le.mpr
        dsimp only [radiusProfile]
        constructor
        · linarith [Isolated.avgCutoff_nonneg (σ (path L)) (Real.exp x),
            Isolated.avgCutoff_le_one ((σ (path L)).map (Inv.inv : ℝ → ℝ)) (Real.exp x)]
        · linarith [Isolated.avgCutoff_le_one (σ (path L)) (Real.exp x),
            Isolated.avgCutoff_nonneg ((σ (path L)).map (Inv.inv : ℝ → ℝ)) (Real.exp x)]
      · rw [indicator_of_notMem hx, abs_zero]
        exact zero_le_one
    have hLogUpper (L x : ℝ) (hx : Real.log L < x) : logMask L x = 0 :=
      indicator_of_notMem (not_le.mpr hx) _
    have hExpLog (q : J) : Real.exp (ℓ q) = N q :=
      Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt (Q q)))
    have hLogEq (L : ℝ) (hMod : IsModulatedCutoff Q L (δ L) (ρ (path L))) :
        logMask L ∘ ℓ = ρ (path L) := by
      funext q
      change (Iic (Real.log L)).indicator (fun x ↦ radiusProfile L (Real.exp x)) (ℓ q) =
        ρ (path L) q
      by_cases hq : ℓ q ∈ Iic (Real.log L)
      · rw [indicator_of_mem hq, hExpLog]
      · rw [indicator_of_notMem hq]
        by_contra hne
        have hMem : q ∈ tsupport (ρ (path L)) := subset_closure (mem_support.mpr (Ne.symm hne))
        have hUpper : N q ≤ L := (hMod.support_subset hMem).2
        exact hq (Real.log_le_log (NNReal.coe_pos.mpr (Units.zero_lt (Q q))) hUpper)
    have hLogOne (z : ℝ) : ∀ᶠ L : ℝ in atTop, logMask L (z + -Real.log (B L)) = 1 := by
      filter_upwards [hActAf, hBeq, eventually_mem_reciprocalAnnulus_centered_sqrt z] with L hGood hEq hz
      obtain ⟨hMod, _, _, _, _⟩ := hGood
      let x := z + -Real.log (B L)
      let q : J := QuotientGroup.mk (τ (expLog x))
      have hLog : ℓ q = x := by
        have hn := (sIdeleQuotientNorm_mk F S (τ (expLog x))).trans (hτ (expLog x))
        change Real.log ((sIdeleQuotientNorm F S q).val : ℝ) = x
        rw [hn]
        have h := congrArg Multiplicative.toAdd
          (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd x))
        exact (positiveRealLogEquiv_apply _).symm.trans h
      have hNorm : N q = Real.exp x := hLog ▸ (hExpLog q).symm
      have hRad : Real.exp x = Real.exp z / Real.sqrt L := by
        dsimp only [x]
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (hB L), hEq, div_eq_mul_inv]
      change logMask L x = 1
      rw [← hLog]
      have he : logMask L (ℓ q) = ρ (path L) q := congrFun (hLogEq L hMod) q
      rw [he]
      apply hMod.eq_one
      change N q ∈ Icc (L⁻¹ + δ L) (L - δ L)
      rw [hNorm, hRad]
      exact hz
    have hPolar := @exists_explicitPolarTraceDifference_tendsto_orderZero F _ _ S ℝ
      atTop _ τ hτ Φ B (fun L ↦ Real.log L) δ hB logMask hLogMeas hLogBound hLogUpper
      hLogOne hWidth Af
    have hActual := hActAf
    have hPlateauPos : ∀ᶠ L : ℝ in atTop, 0 < Real.sqrt L - δ L :=
      hCut.mono fun _ h ↦ h.2.2.2.1
    have hLimitPolar := hPolar (by
      filter_upwards [hActual, hBeq, hPlateauPos] with L hAct hEq hδPos
      obtain ⟨hMod, χ, T, M, hData⟩ := hAct
      obtain ⟨_, _, _, hM, hInner, hLine, hOp⟩ := hData
      let : IsProbabilityMeasure (γ (path L)) := (hLaw (path L)).2.1
      have hδ : 0 ≤ δ L := by change 0 ≤ (1 + |L|)⁻¹; positivity
      have hδB : δ L < B L := by
        rw [hEq]
        exact sub_pos.mp hδPos
      have hNuc := isNuclearOperator_sLocalTrace_fixedAnnulus_testAction_comp
        (F := F) (S := S) (s := 0) le_rfl Φ hMod
        ⟨add_pos (inv_pos.mpr hMod.radius_pos) hMod.width_pos, hInner⟩
        (ContinuousLinearMap.id ℂ W(0))
      rw [ContinuousLinearMap.comp_id] at hNuc
      have hR : logMask L ∘ ℓ = ρ (path L) := hLogEq L hMod
      simp only [hR]
      refine ⟨hNuc, hδ, hδB, T, M, Isolated.avgCutoff (γ (path L)), hM, ?_, ?_, ?_, hOp⟩
      · intro r _
        exact ⟨Isolated.avgCutoff_nonneg _ _, Isolated.avgCutoff_le_one _ _⟩
      · intro r _ hr
        rw [hEq] at hr
        exact Isolated.avgCutoff_eq_one _ (hLaw (path L)).2.2.2 hr
      · rw [hEq]
        exact hLine)
    obtain ⟨k, hk, hlim0⟩ := hLimitPolar
    let D0 : ℝ → nuclearEndomorphisms W(0) → ℂ := fun x Aop ↦
      let Vfull : Submodule ℂ W(0) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0)
        le_rfl halfPos (1 : PontryaginDual J₁) x
      let Vpolar : Submodule ℂ W(0) := sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
        le_rfl halfPos (1 : PontryaginDual J₁) x
      letI : CompleteSpace Vfull :=
        (show IsClosed (Vfull : Set W(0)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      letI : CompleteSpace Vpolar :=
        (show IsClosed (Vpolar : Set W(0)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Vfull.starProjection Aop) -
        hilbertTrace (Isolated.nuclearCompress Vpolar.starProjection Aop)
    have hlim0' : Tendsto (fun L : ℝ ↦ D0 (Real.sqrt L) (Af L)) atTop
        (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) :=
      hlim0.congr' (hBeq.mono fun L hL ↦ congrArg (fun x ↦ D0 x (Af L)) hL)
    refine ⟨k, hk, ?_⟩
    -- The three projection defects.
    have hD1 := tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath hs τ hτ Φ 1 σ γ
      (fun _ ↦ J₀) (fun _ ↦ hJ₀) Lf (hCut.mono fun L hL ↦ (hspec L hL).2.1) Af
      (fun p ↦ ⟨(hLaw p).2.1, (hLaw p).2.2.2⟩) (fun p ↦ (hSmooth p).2) hActAf
    have hD3 := tendsto_hilbertTrace_weightedProjectionDefect_sqrtPath le_rfl τ hτ Φ 1 σ γ
      (fun _ ↦ J00₀) (fun _ ↦ hJ00₀) L0f (hCut.mono fun L hL ↦ (hspec L hL).2.2.2.2.2.2.1) Af
      (fun p ↦ ⟨(hLaw p).2.1, (hLaw p).2.2.2⟩) (fun p ↦ (hSmooth p).2) hActAf
    have hD4 := tendsto_hilbertTrace_polarProjectionDefect_sqrtPath hs τ hτ Φ σ γ
      (fun _ ↦ J₀) (fun _ ↦ hJ₀) Lf (hCut.mono fun L hL ↦ (hspec L hL).2.1) Af
      (fun p ↦ ⟨(hLaw p).2.1, (hLaw p).2.2.2⟩) (fun p ↦ (hSmooth p).2) hActAf
    have hsum := ((hlim0'.add hD1).sub hD3).sub hD4
    simp only [add_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hCut] with L hL
    obtain ⟨-, -, -, -, h1, -, hL00, h2, h3, h4⟩ := hspec L hL
    rw [hJeq L hL] at h1 h2
    rw [hJ00eq L hL] at h3 h4
    -- `L00 = J L`.
    have hL0eq : L0f L = J₀.comp (Lf L) := by
      ext1 g
      apply Lp.ext
      refine (hL00 g).trans ?_
      have hLg := ae_intervalSobolevMeasure_zero_of_ae_intervalSobolevMeasure ((hspec L hL).2.1 g)
      filter_upwards [hJ₀ (Lf L g), hLg] with q h5 h6
      rw [ContinuousLinearMap.comp_apply, h5, h6]
    exact (hilbertTrace_polarDifference_eq_add_defects J₀ (Lf L) _ _ _ _ J00₀ (L0f L) (Cf L) (Af L)
      _ hJ00id hL0eq h1 h2 h3 h4).symm

end RiemannMasullo
