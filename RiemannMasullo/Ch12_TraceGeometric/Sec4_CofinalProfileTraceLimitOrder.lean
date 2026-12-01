module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalPolarTraceLimitOrder
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalProfileDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_PolarProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReciprocalAnnulusCenteredPlateau
import RiemannMasullo.Ch12_TraceGeometric.Sec4_InverseRadiusLaw
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualAmbientAnnulusComparison
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FixedAnnulusTracePrerequisites

/-!
# The cofinal compressed traces at every Sobolev order along cofinal profiles

Theorem 12.4.1.1 at every Sobolev order `s ≥ 0` (#7354) along the cofinal filters and prescribed
profiles of mrshu's order-zero theorem
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_orderZero_of_survivalProfiles`
(#7854), which is the source of the statement: for every filter `l ≤ atTop ×ˢ atTop` with
`p.2 / (p.1 - ε p) → 0`, smooth antitone spatial profiles `m p` (radius `p.1`) and frequency
profiles `b₀ p` (radius `p.2`), the order-`s` kernel operators `C p` of the smooth annular orbit
kernel of these profiles, compressed to the full band of order `s` and radius `p.2`, have trace
minus the sharp orbital sum tending to zero, and in the trivial angular character their order-`s`
polar trace difference tends to `∫ k(t) e^{-|t|/2} dt`.

This is our `exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`
(#7884), which has the square-root path `(L, √L)` and the avgCutoff laws of
`exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily`, along mrshu's filters and profiles. The
proof is the same: the four defect identities
(`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`) reduce the
order-`s` traces to the order-zero diagonal, which tends to the sharp sum
(`exists_sLocalTrace_annularOrbitKernelFamily_of_survivalProfiles`), the order-zero polar trace
difference, which tends to the polar limit (`exists_explicitPolarTraceDifference_tendsto_orderZero`
on mrshu's countably generated filter), and three projection defects, which tend to zero along the
profiles (`tendsto_hilbertTrace_weightedProjectionDefect_of_profiles` at orders `s` and `0`, and
`tendsto_hilbertTrace_polarProjectionDefect_of_profiles`).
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

local instance instSIdeleT2CofinalProfileTraceOrder : T2Space I :=
  (sIdeleGroup_description F S).2.1

/-- Copy of the private `sobolevDensity_continuous_polarOrder` of
`Sec4_CofinalPolarTraceLimitOrder.lean`: the Sobolev density of order `s` is continuous on `J`. -/
private theorem sobolevDensity_continuous_profileOrder (s : ℝ) :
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

local instance instCofinalProfileOrderFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (sobolevDensity_continuous_profileOrder (F := F) (S := S) s)
  infer_instance

local instance instCofinalProfileOrderInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (sobolevDensity_continuous_profileOrder (F := F) (S := S) s)
  infer_instance

/-- Copy of the private `hilbertTrace_polarDifference_eq_add_defects` of
`Sec4_CofinalPolarTraceLimitOrder.lean`: the algebra of the four defect identities. The polar trace
difference of order `s` is the polar trace difference of order zero plus the full-band defects of
orders `s` and `0` and the polar-free defect `tr ((J P_pf,s - P_pf,0 J) L A)`, when the order-zero
inclusion is the identity and the order-zero annular lift is `J L`. -/
private theorem hilbertTrace_polarDifference_eq_add_defects_profile {H₁ H₂ : Type*}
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

/-- Copy of the private `ae_zero_order_of_ae_polarOrder` of
`Sec4_CofinalPolarTraceLimitOrder.lean`: an almost-everywhere statement for the quotient Sobolev
measure of order `s` holds for the order-zero one. -/
private theorem ae_zero_order_of_ae_profileOrder {s : ℝ} {P : J → Prop}
    (h : ∀ᵐ q ∂ν(s), P q) : ∀ᵐ q ∂ν(0), P q := by
  have : OpensMeasurableSpace J := ⟨le_of_eq rfl⟩
  have hm : Measurable (fun q : J ↦ intervalSobolevDensity 0 0 s (ℓ q)) :=
    (sobolevDensity_continuous_profileOrder (F := F) (S := S) s).measurable
  have h0 : (ν(0) : Measure J) = μJ := by
    simp [intervalSobolevMeasure, intervalSobolevDensity]
  rw [h0]
  exact Isolated.levelPolarTransport_ae_of_withDensity hm.aemeasurable
    (fun q ↦ mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)) h

set_option maxHeartbeats 3200000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. The compressed traces of order `s` of the
smooth annular family of prescribed cofinal profiles agree asymptotically with the sharp orbital
sum, and in the trivial angular character their order-`s` polar trace difference tends to the
polar limit, along every filter of the order-zero theorem.

This is the order-`s` form of mrshu's
`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_orderZero_of_survivalProfiles`
(#7854), whose hypotheses it takes over: a filter `l ≤ atTop ×ˢ atTop` with
`p.2 / (p.1 - ε p) → 0`, widths `0 < ε p ≤ (1 + |p.1|)⁻¹`, smooth antitone spatial profiles `m p`
equal to `1` below `p.1 - ε p` and `0` above `p.1`, giving the inversion-symmetric cutoff
`ρ p q = m p (N q) + m p (N q)⁻¹ - 1`, and smooth antitone frequency profiles `b₀ p` equal to `1`
below `p.2 - ε p` and `0` above `p.2`. For every Sobolev order `s ≥ 0` there are kernels `κ p`, the
smooth annular orbit kernels of these profiles, and nuclear operators `C p` of `W(s)`, which are
eventually the integral operators of `K p (x, y) = √(N x N y) κ p x y / (c_S w_s(ℓ y))`, such that

* the trace of the compression of `C p` to the full band `Isolated.sLocalFullPWSobolev` of order
  `s` and radius `p.2`, minus the sharp orbital sum at `p.1 p.2`, tends to zero along `l`;
* in the trivial angular character the order-`s` polar trace difference
  `sLocalOrderPolarTraceDifference` of `C p` (full band minus polar-free band of radius `p.2`)
  tends to `∫ k(t) e^{-|t|/2} dt`, `k` the angular average of the test along `τ`, the limit of the
  order-zero theorem.

The square-root path of
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar` is replaced by
the general cofinal filters: the projection defects are those of
`tendsto_hilbertTrace_weightedProjectionDefect_of_profiles` and
`tendsto_hilbertTrace_polarProjectionDefect_of_profiles`, whose region bound has the frequency
floor `-log p.2` independent of the spatial radius `log p.1`.
Reconstruction: as in the order-zero theorem, the limit `λ, λ' → ∞` of (12.4.1.1) is read as a
cofinal filter of spatial and frequency radii with prescribed smooth monotone cutoff profiles.
Deviation: The test is a single angular type, the small-radius sharp bound `hSharp` is an
explicit hypothesis, the smooth frequency multiplier is retained in the kernel, the inner radius
of the spatial cutoff is the inverse of the outer one (the profiles of the order-zero theorem are
inversion symmetric), and the polar correction is stated for the trivial angular character. -/
theorem exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles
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
          (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) := by
  classical
  intro N ρ b compressedTrace
  -- A countably generated filter for the polar limit, as in the order-zero theorem.
  let l₀ : Filter (ℝ × ℝ) := (atTop ×ˢ atTop) ⊓
    comap (fun p ↦ (p.1 - ε p)⁻¹ * p.2) (𝓝 0)
  have hle : l ≤ l₀ := le_inf hl hSmall.le_comap
  have hl₀ : l₀ ≤ atTop ×ˢ atTop := inf_le_left
  have hSmall₀ : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l₀ (𝓝 0) :=
    tendsto_iff_comap.mpr inf_le_right
  let : l₀.IsCountablyGenerated := by
    dsimp [l₀]
    infer_instance
  have hLiftGlobal (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  -- The smooth annular orbit kernels of the profiles and their order-zero diagonal limit.
  obtain ⟨κ, hCut, hLimit⟩ :=
    exists_sLocalTrace_annularOrbitKernelFamily_of_survivalProfiles
      φ hPic hRam hOutside f hLiftGlobal τ hτ D hD le_rfl hSharp ε hε l₀ hl₀ hSmall₀
      m b₀ hmSmooth hbSmooth hmAnti hbAnti hmLow hmHigh hbLow hbHigh
  have hBounds (b' : ℝ → ℝ) {lo hi : ℝ} (ha : Antitone b')
      (hlo : ∀ r ≤ lo, b' r = 1) (hhi : ∀ r ≥ hi, b' r = 0) (r : ℝ) :
      0 ≤ b' r ∧ b' r ≤ 1 := by
    have hLower := ha (le_max_left r hi)
    have hUpper := ha (min_le_left r lo)
    rw [hhi _ (le_max_right r hi)] at hLower
    rw [hlo _ (min_le_right r lo)] at hUpper
    exact ⟨hLower, hUpper⟩
  have hbBounds p := hBounds (b₀ p) (hbAnti p) (hbLow p) (hbHigh p)
  have hmBounds p := hBounds (m p) (hmAnti p) (hmLow p) (hmHigh p)
  -- Eventually the frequency radius is below the spatial radius.
  have hRad₀ : ∀ᶠ p in l₀, p.2 ≤ p.1 := by
    filter_upwards [hSmall₀.eventually (gt_mem_nhds (zero_lt_one' ℝ)),
      (tendsto_fst.mono_left hl₀).eventually (eventually_ge_atTop (2 : ℝ))] with p hp hp1
    have hε1 : ε p ≤ 1 :=
      (hε p).2.trans (inv_le_one_of_one_le₀ (by linarith [abs_nonneg p.1]))
    have hpos : 0 < p.1 - ε p := by linarith
    rw [inv_mul_lt_iff₀ hpos, mul_one] at hp
    linarith [(hε p).1]
  let diag (p : ℝ × ℝ) (q : J) := (Real.sqrt (N q * N q) : ℂ) * κ p q q /
    ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 0 (ℓ q) : ℂ))
  let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
    ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
  let Good (p : ℝ × ℝ) : Prop := IsModulatedCutoff Q p.1 (ε p) (ρ p) ∧
    p.1⁻¹ + ε p < p.1 - ε p ∧ Continuous (ρ p) ∧
    0 < p.2 - ε p ∧ Integrable (diag p) ν(0) ∧
    ∀ x y : I, κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
        (fun z ↦ b p (modS(z))) x (ξ.val * y).val
  have hGood : ∀ᶠ p in l₀, Good p := hCut
  -- The four defect identities at a good stage.
  have hPer : ∀ p : ℝ × ℝ, Good p → ∃ (C : nuclearEndomorphisms W(s))
      (A0 : nuclearEndomorphisms W(0)) (Jc : W(s) →L[ℂ] W(0)) (Ll : W(0) →L[ℂ] W(s))
      (J00 : W(0) →L[ℂ] W(0)) (L00 : W(0) →L[ℂ] W(0)),
      (∀ g, (Jc g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ)) ∧
      (∀ g, (Ll g : J → ℂ) =ᵐ[ν(s)]
        {q : J | ((Q q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (g : J → ℂ)) ∧
      (∃ hK : MemLp (K p) 2 ((ν(s) : Measure J).prod ν(s)),
        C.val = (integralKernelOperator ν(s) (hK.toLp (K p))).val) ∧
      (∃ (hρ : IsModulatedCutoff Q p.1 (ε p) (ρ p))
        (χ : PontryaginDual J) (T : W(0) →L[ℂ] FlatL2) (M : FlatL2 →L[ℂ] FlatL2),
        χ.comp include₁ = angular ∧ (∀ t, χ (QuotientGroup.mk (τ t)) = 1) ∧
        sLocalFullReflectedGenAE τ angular χ T ∧
        (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b p (Real.exp (-x)) * r x) ∧
        p.1⁻¹ + ε p < p.1 - ε p ∧
        sLocalReflectedPolarLineData (F := F) (S := S) angular p.2 T ∧
        let R : W(0) →L[ℂ] W(0) :=
          lpCutoffMultiplier ν(0) (ρ p) hρ.measurable hρ.abs_le_one
        let CΦ : W(0) →L[ℂ] W(0) := hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ
        A0.val = (R.comp CΦ).comp (T.adjoint.comp (M.comp T))) ∧
      compressedTrace p C = (∫ q, diag p q ∂ν(0)) +
        (let Kb : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
            (show (0 : ℝ) < 1 / 2 by norm_num) angular p.2;
          letI : CompleteSpace Kb :=
            (show IsClosed (Kb : Set W(s)) from
              Submodule.isClosed_topologicalClosure _).completeSpace_coe;
          let E := (Jc.comp Kb.starProjection - Jc).comp Ll;
          hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) ∧
      (∀ g, (J00 g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ)) ∧
      (∀ g, (L00 g : J → ℂ) =ᵐ[ν(0)]
        {q : J | ((Q q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (g : J → ℂ)) ∧
      (let Kp : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
          halfPos angular p.2;
        letI : CompleteSpace Kp :=
          Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos angular
            p.2;
        let E := (Jc.comp Kp.starProjection - Jc).comp Ll;
        hilbertTrace (Isolated.nuclearCompress Kp.starProjection C) =
          (∫ q, diag p q ∂ν(0)) +
            hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) ∧
      (let K0f : Submodule ℂ W(0) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := 0)
          le_rfl halfPos angular p.2;
        letI : CompleteSpace K0f :=
          (show IsClosed (K0f : Set W(0)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe;
        let E := (J00.comp K0f.starProjection - J00).comp L00;
        hilbertTrace (Isolated.nuclearCompress K0f.starProjection A0) =
          (∫ q, diag p q ∂ν(0)) +
            hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) ∧
      (let K0p : Submodule ℂ W(0) := sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
          le_rfl halfPos angular p.2;
        letI : CompleteSpace K0p :=
          Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl
            halfPos angular p.2;
        let E := (J00.comp K0p.starProjection - J00).comp L00;
        hilbertTrace (Isolated.nuclearCompress K0p.starProjection A0) =
          (∫ q, diag p q ∂ν(0)) +
            hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) := by
    intro p hGoodp
    obtain ⟨hρ, hInner, hρContinuous, hPlateauPos, -, hRepp⟩ := hGoodp
    have hκ (κ' : J → J → ℂ)
        (h' : ∀ x y : I, κ' (QuotientGroup.mk x) (QuotientGroup.mk y) =
          ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
            (fun z ↦ b p (modS(z))) x (ξ.val * y).val) : κ' = κ p := by
      funext q r
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
      exact (h' x y).trans (hRepp x y).symm
    let B := p.2
    let εb := B - ε p
    have hεb : 0 < εb := hPlateauPos
    have hB : 0 < B := hPlateauPos.trans_le (sub_le_self _ (hε p).1.le)
    have hCap (r : ℝ) (hr : B < r) : b p r = 0 := by
      change (b₀ p r : ℂ) = 0
      simp [hbHigh p r hr.le]
    have hBdd (r : ℝ) (_hr : 0 ≤ r) : ‖b p r‖ ≤ 1 := by
      change ‖(b₀ p r : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbBounds p r).1]
      exact (hbBounds p r).2
    have hPlateau : EqOn (b p) (fun _ ↦ b p 0) (Icc 0 εb) := by
      intro r hr
      change (b₀ p r : ℂ) = (b₀ p 0 : ℂ)
      rw [hbLow p r hr.2, hbLow p 0 hPlateauPos.le]
    have hb : ContDiff ℝ (∞ : ℕ∞ω) (b p) := Complex.ofRealCLM.contDiff.comp (hbSmooth p)
    have hFinite : ContDiff ℝ orbitOrder (b p) := (contDiff_infty.mp hb) orbitOrder
    obtain ⟨Cb, hDeriv⟩ := sLocalTrace_upperProfile_derivatives_bounded hFinite hCap
    have hρAE : ∀ᵐ q ∂μJ, ContinuousAt (ρ p) q :=
      ae_of_all _ fun _ ↦ hρContinuous.continuousAt
    let Kb : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
      (show (0 : ℝ) < 1 / 2 by norm_num) angular p.2
    let : CompleteSpace Kb :=
      (show IsClosed (Kb : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hP : Kb.starProjection * Kb.starProjection = Kb.starProjection :=
      Kb.isIdempotentElem_starProjection.eq
    have hDef := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      hs τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hεb hPlateau hDeriv
      Kb.starProjection hP
    obtain ⟨κ', hRep', hDef⟩ := hDef
    obtain ⟨hK0, hKs, hDef⟩ := hDef
    obtain ⟨Jc, Ll, hA0, hAs, hJc, hLl, hDef⟩ := hDef
    obtain ⟨-, hTrace⟩ := hDef
    have hκ' := hκ κ' hRep'
    subst hκ'
    have hBandOp := exists_sLocalTrace_fixedAnnulus_reflectedProductCutoff_eq_atBand_orderZero
      τ hτ f Φ hLift angular hΦ (b p) hρ hb hBdd hεb hPlateau hDeriv B hB
    obtain ⟨χ, T, M, κ'', hBandOp⟩ := hBandOp
    obtain ⟨hχ, hsec, hGen, hM, -, hPolar, hRep'', -, hK, hEq⟩ := hBandOp
    have hκ'' := hκ κ'' hRep''
    subst hκ''
    -- The polar-free band of order `s`.
    let Kp : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
      halfPos angular p.2
    let : CompleteSpace Kp :=
      Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos angular p.2
    have hPp : Kp.starProjection * Kp.starProjection = Kp.starProjection :=
      Kp.isIdempotentElem_starProjection.eq
    have hDefp := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      hs τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hεb hPlateau hDeriv
      Kp.starProjection hPp
    obtain ⟨κp, hRepp', hDefp⟩ := hDefp
    obtain ⟨hK0p, hKsp, hDefp⟩ := hDefp
    obtain ⟨Jcp, Llp, hA0p, hAsp, hJcp, hLlp, hDefp⟩ := hDefp
    obtain ⟨-, hTracep⟩ := hDefp
    have hκp := hκ κp hRepp'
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
      le_rfl halfPos angular p.2
    let : CompleteSpace K0f :=
      (show IsClosed (K0f : Set W(0)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hP0f : K0f.starProjection * K0f.starProjection = K0f.starProjection :=
      K0f.isIdempotentElem_starProjection.eq
    have hDef0f := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      le_rfl τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hεb hPlateau hDeriv
      K0f.starProjection hP0f
    obtain ⟨κ0f, hRep0f, hDef0f⟩ := hDef0f
    obtain ⟨hK00f, hKs0f, hDef0f⟩ := hDef0f
    obtain ⟨J00, L00, hA00f, hAs0f, hJ00, hL00, hDef0f⟩ := hDef0f
    obtain ⟨-, hTrace0f⟩ := hDef0f
    have hκ0f := hκ κ0f hRep0f
    subst hκ0f
    let K0p : Submodule ℂ W(0) := sLocalInvariantPWSobolev (F := F) (S := S) (s := 0)
      le_rfl halfPos angular p.2
    let : CompleteSpace K0p :=
      Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) (s := 0) le_rfl
        halfPos angular p.2
    have hP0p : K0p.starProjection * K0p.starProjection = K0p.starProjection :=
      K0p.isIdempotentElem_starProjection.eq
    have hDef0p := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      le_rfl τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hεb hPlateau hDeriv
      K0p.starProjection hP0p
    obtain ⟨κ0p, hRep0p, hDef0p⟩ := hDef0p
    obtain ⟨hK00p, hKs0p, hDef0p⟩ := hDef0p
    obtain ⟨J00p, L00p, hA00p, hAs0p, hJ00p, hL00p, hDef0p⟩ := hDef0p
    obtain ⟨-, hTrace0p⟩ := hDef0p
    have hκ0p := hκ κ0p hRep0p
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
  have hActAf := hGood.mono fun p hp ↦ (hspec p hp).2.2.2.1
  have hJf : ∀ᶠ p in l₀, ∀ g, (Jf p g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ) :=
    hGood.mono fun p hp ↦ (hspec p hp).1
  have hLf : ∀ᶠ p in l₀, ∀ g, (Lf p g : J → ℂ) =ᵐ[ν(s)]
      {q : J | ((Q q).val : ℝ) ∈ Icc p.1⁻¹ p.1}.indicator (g : J → ℂ) :=
    hGood.mono fun p hp ↦ (hspec p hp).2.1
  refine ⟨κ, Cf, ?_, ?_, ?_⟩
  · filter_upwards [hGood.filter_mono hle] with p hp
    exact ⟨hp.2.2.2.2.2, (hspec p hp).2.2.1⟩
  · have h12 := tendsto_hilbertTrace_weightedProjectionDefect_of_profiles hs τ hτ Φ angular ε hε
      l₀ hl₀ hRad₀ ρ b₀ hbSmooth hbAnti hbBounds hbHigh Jf hJf Lf hLf Af hActAf
    have hsum := hLimit.add h12
    rw [zero_add] at hsum
    refine (hsum.congr' ?_).mono_left hle
    filter_upwards [hGood] with p hp
    have htr := (hspec p hp).2.2.2.2.1
    rw [htr]
    ring
  · intro hAngular
    subst hAngular
    -- The order-zero polar trace difference, as in the order-zero theorem.
    let B (p : ℝ × ℝ) := max 1 p.2
    let radialMask (p : ℝ × ℝ) (r : ℝ) := m p r + m p r⁻¹ - 1
    let logMask (p : ℝ × ℝ) : ℝ → ℝ :=
      (Iic (Real.log p.1)).indicator (fun x ↦ radialMask p (Real.exp x))
    have hB (p : ℝ × ℝ) : 0 < B p := zero_lt_one.trans_le (le_max_left _ _)
    have hBeq : ∀ᶠ p in l₀, B p = p.2 := by
      filter_upwards [(tendsto_snd.mono_left hl₀).eventually (eventually_ge_atTop (1 : ℝ))]
        with p hp
      exact max_eq_right hp
    have hWidth : Tendsto (fun p ↦ Real.sqrt (ε p / B p)) l₀ (𝓝 0) :=
      tendsto_sqrt_reciprocalAnnulus_width_div_cofinal l₀ hl₀ ε hε
    have hLogMeas (p : ℝ × ℝ) : Measurable (logMask p) := by
      refine (Measurable.sub (Measurable.add ?_ ?_) measurable_const).indicator measurableSet_Iic
      · exact (hmSmooth p).continuous.measurable.comp Real.continuous_exp.measurable
      · exact (hmSmooth p).continuous.measurable.comp
          (Real.continuous_exp.measurable.inv)
    have hLogBound (p : ℝ × ℝ) (x : ℝ) : |logMask p x| ≤ 1 := by
      change |(Iic (Real.log p.1)).indicator (fun y ↦ radialMask p (Real.exp y)) x| ≤ 1
      by_cases hx : x ∈ Iic (Real.log p.1)
      · rw [indicator_of_mem hx, abs_le]
        have hPositive := hmBounds p (Real.exp x)
        have hNegative := hmBounds p (Real.exp x)⁻¹
        dsimp only [radialMask]
        constructor <;> linarith [hPositive.1, hPositive.2, hNegative.1, hNegative.2]
      · rw [indicator_of_notMem hx, abs_zero]
        exact zero_le_one
    have hLogUpper (p : ℝ × ℝ) (x : ℝ) (hx : Real.log p.1 < x) : logMask p x = 0 :=
      indicator_of_notMem (not_le.mpr hx) _
    have hExpLog (q : J) : Real.exp (ℓ q) = N q :=
      Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt (Q q)))
    have hLogEq (p : ℝ × ℝ) (hMod : IsModulatedCutoff Q p.1 (ε p) (ρ p)) :
        logMask p ∘ ℓ = ρ p := by
      funext q
      change (Iic (Real.log p.1)).indicator (fun x ↦ radialMask p (Real.exp x)) (ℓ q) = ρ p q
      by_cases hq : ℓ q ∈ Iic (Real.log p.1)
      · rw [indicator_of_mem hq, hExpLog]
      · rw [indicator_of_notMem hq]
        by_contra hne
        have hMem : q ∈ tsupport (ρ p) := subset_closure (mem_support.mpr (Ne.symm hne))
        have hUpper : N q ≤ p.1 := (hMod.support_subset hMem).2
        exact hq (Real.log_le_log (NNReal.coe_pos.mpr (Units.zero_lt (Q q))) hUpper)
    have hLogOne (z : ℝ) : ∀ᶠ p in l₀, logMask p (z + -Real.log (B p)) = 1 := by
      filter_upwards [hActAf, eventually_mem_reciprocalAnnulus_centered_cofinal l₀ hl₀ ε hε
        hSmall₀ z] with p hp hz
      obtain ⟨hMod, _, _, _, _⟩ := hp
      let x := z + -Real.log (B p)
      let q : J := QuotientGroup.mk (τ (expLog x))
      have hLog : ℓ q = x := by
        have hn := (sIdeleQuotientNorm_mk F S (τ (expLog x))).trans (hτ (expLog x))
        change Real.log ((sIdeleQuotientNorm F S q).val : ℝ) = x
        rw [hn]
        have h := congrArg Multiplicative.toAdd
          (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd x))
        exact (positiveRealLogEquiv_apply _).symm.trans h
      have hNorm : N q = Real.exp x := hLog ▸ (hExpLog q).symm
      have hRadq : Real.exp x = Real.exp z / B p := by
        dsimp only [x]
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (hB p), div_eq_mul_inv]
      change logMask p x = 1
      have he : logMask p (ℓ q) = ρ p q := congrFun (hLogEq p hMod) q
      rw [← hLog, he]
      apply hMod.eq_one
      change N q ∈ Icc (p.1⁻¹ + ε p) (p.1 - ε p)
      rwa [hNorm, hRadq]
    have hPolar := @exists_explicitPolarTraceDifference_tendsto_orderZero F _ _ S (ℝ × ℝ)
      l₀ _ τ hτ Φ B (fun p ↦ Real.log p.1) ε hB logMask hLogMeas hLogBound hLogUpper
      hLogOne hWidth Af
    have hLimitPolar := hPolar (by
      filter_upwards [hActAf, hBeq, hGood] with p hp hEq hCuts
      have hδPos := hCuts.2.2.2.1
      obtain ⟨hMod, χ, T, M, _, _, _, hM, hInner, hLine, hOp⟩ := hp
      have hδB : ε p < B p := by rwa [hEq, ← sub_pos]
      have hNuc := isNuclearOperator_sLocalTrace_fixedAnnulus_testAction_comp
        (F := F) (S := S) (s := 0) le_rfl Φ hMod
        ⟨add_pos (inv_pos.mpr hMod.radius_pos) hMod.width_pos, hInner⟩
        (ContinuousLinearMap.id ℂ W(0))
      rw [ContinuousLinearMap.comp_id] at hNuc
      have hR : logMask p ∘ ℓ = ρ p := hLogEq p hMod
      simp only [hR]
      refine ⟨hNuc, (hε p).1.le, hδB, T, M, b₀ p, hM, ?_, ?_, ?_, hOp⟩
      · intro r _
        exact hbBounds p r
      · intro r _ hr
        rw [hEq] at hr
        exact hbLow p r hr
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
    have hlim0' : Tendsto (fun p ↦ D0 p.2 (Af p)) l₀
        (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) :=
      hlim0.congr' (hBeq.mono fun p hp ↦ congrArg (fun x ↦ D0 x (Af p)) hp)
    refine ⟨k, hk, ?_⟩
    -- The three projection defects.
    have hD1 := tendsto_hilbertTrace_weightedProjectionDefect_of_profiles hs τ hτ Φ 1 ε hε
      l₀ hl₀ hRad₀ ρ b₀ hbSmooth hbAnti hbBounds hbHigh Jf hJf Lf hLf Af hActAf
    have hD3 := tendsto_hilbertTrace_weightedProjectionDefect_of_profiles le_rfl τ hτ Φ 1 ε hε
      l₀ hl₀ hRad₀ ρ b₀ hbSmooth hbAnti hbBounds hbHigh J0f
      (hGood.mono fun p hp ↦ (hspec p hp).2.2.2.2.2.1) L0f
      (hGood.mono fun p hp ↦ (hspec p hp).2.2.2.2.2.2.1) Af hActAf
    have hD4 := tendsto_hilbertTrace_polarProjectionDefect_of_profiles hs τ hτ Φ ε hε
      l₀ hl₀ hRad₀ ρ b₀ hbSmooth hbAnti hbBounds hbHigh Jf hJf Lf hLf Af hActAf
    have hsum := ((hlim0'.add hD1).sub hD3).sub hD4
    simp only [add_zero, sub_zero] at hsum
    refine (hsum.congr' ?_).mono_left hle
    filter_upwards [hGood] with p hp
    obtain ⟨hJp, hLp, -, -, h1, hJ00p, hL00, h2, h3, h4⟩ := hspec p hp
    have hJ00id : J0f p = ContinuousLinearMap.id ℂ W(0) := by
      ext1 g
      exact Lp.ext (hJ00p g)
    -- `L00 = J L`.
    have hL0eq : L0f p = (Jf p).comp (Lf p) := by
      ext1 g
      apply Lp.ext
      refine (hL00 g).trans ?_
      have hLg := ae_zero_order_of_ae_profileOrder (hLp g)
      filter_upwards [hJp (Lf p g), hLg] with q h5 h6
      rw [ContinuousLinearMap.comp_apply, h5, h6]
    exact (hilbertTrace_polarDifference_eq_add_defects_profile (Jf p) (Lf p) _ _ _ _ (J0f p)
      (L0f p) (Cf p) (Af p) _ hJ00id hL0eq h1 h2 h3 h4).symm

end RiemannMasullo
