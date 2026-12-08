module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_AngularDefectSummable
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualWeightedAnnularCompression
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualAmbientAnnulusComparison
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualAnnularKernelSharpLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalPolarTraceLimitOrder
import RiemannMasullo.Ch12_TraceGeometric.Sec4_OrbitalMassContinuity
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothRadiusLawCofinal
import RiemannMasullo.Ch12_TraceGeometric.Sec4_InverseRadiusLaw

/-!
# The traces of the angular pieces of a lift on their bands

Row C3 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354), first half. Let `v ω` be lifts of the angular pieces `Q(ω, Φ)` of a compact
test `Φ`. At every admissible cutoff pair `p` of a cofinal filter, the order-`s` operator of the
orbit kernel of `v ω` is nuclear. The trace of its compression to the full band of type `ω` and
radius `p.2` is its raw order-zero diagonal plus a projection defect
(`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`). By row B′
(`exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_eventually_le`), the defect
is at most `Bd ω · g(p)`, with `Bd` summable over the types and `g → 0` along the filter
(`exists_summable_sLocalTrace_typeTrace_sub_rawDiagonal_eventually_le`).

The raw order-zero diagonals at one annulus are continuous in the lift, so along a convergent
series of lifts they sum to the raw diagonal of the sum
(`hasSum_integral_sLocalTrace_rawDiagonal_of_profiles`). The cutoff profiles are written as
survival functions of radius laws (`exists_radiusLaw_of_survival`), so that the smoothed
orbital masses of `Sec4_OrbitalMassContinuity` apply.
-/

@[expose] public noncomputable section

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
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "orbitOrder" =>
  (2 * (((∑ w : InfinitePlace F, InfinitePlace.mult w) + Fintype.card S) + 1) : ℕ)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "piece(" o "," Ψ ")" =>
  bruhatCompactAngularProjection (continuousSIdeleQuotientNorm F S)
    (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
    (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) o Ψ

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleLocallyCompactSec1
  instSIdeleSecondCountableSec1 instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1
  instSIdeleQuotientSecondCountableSec1 instSIdeleQuotientHaarMeasureSec1

local instance instSIdeleT2AllTypesDefects : T2Space I := (sIdeleGroup_description F S).2.1

local instance instAllTypesDefectsNormOneLocallyCompact :
    LocallyCompactSpace (continuousSIdeleQuotientNorm F S).toMonoidHom.ker :=
  (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S)).isCompact_ker.isClosed
    |>.locallyCompactSpace

local instance instAllTypesDefectsFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

local instance instAllTypesDefectsInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

/-- Paper: Theorem 12.4.1.1, p. 515. The angular piece `Q(ω, Φ)` of type `ω` of a compact test
transforms under `ω`: `Q(ω, Φ)(q h) = ω(h)⁻¹ Q(ω, Φ)(q)` for every norm-one class `h`. -/
theorem angularPiece_mul_normOne (Φ : BruhatCompactSupport J) (om : PontryaginDual J₁)
    (q : J) (h : J₁) :
    (piece(om, Φ)).val (q * h.val) = (om h : ℂ)⁻¹ * (piece(om, Φ)).val q := by
  have hh := bruhatCompactAngularProjection_homogeneous (continuousSIdeleQuotientNorm F S)
    (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
    (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) om Φ h⁻¹ q
  rw [InvMemClass.coe_inv, inv_inv, map_inv, Circle.coe_inv] at hh
  rw [mul_comm q h.val]
  exact hh

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–518. For lifts `v ω` of the angular pieces
`Q(ω, Φ)` of a compact test `Φ`, there is a summable `Bd ≥ 0` on the types with the following
property. Along every cofinal filter `l` with `p.2 ≤ p.1` eventually, there is `g → 0` such
that, eventually along `l`, for every type `ω` and every admissible cutoff pair at `p`, the
order-`s` operator of the orbit kernel `κ` of `v ω` is nuclear. The trace of its compression to
the full band of type `ω` and radius `p.2` differs from the raw order-zero diagonal of `κ` by at
most `Bd ω · g(p)`. The cutoff pair is a modulated spatial cutoff `ρ` of radius `p.1` and width
`ε` with a strict inner band, and a smooth antitone frequency profile `b₀` with values in
`[0, 1]`, equal to `1` below `p.2 - ε > 0` and to `0` above `p.2`.
Reconstruction: the paper treats one angular type at a time. This is the per-type identity of
`exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect` with the bound of
row B′, uniform in the type. -/
theorem exists_summable_sLocalTrace_typeTrace_sub_rawDiagonal_eventually_le {s : ℝ}
    (hs : 0 ≤ s) (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (Φ : BruhatCompactSupport J) (v : PontryaginDual J₁ → BruhatCompactSupport I)
    (hv : ∀ om (x : I), HasSum (fun ξ : H ↦ (v om).val (ξ.val * x))
      ((piece(om, Φ)).val (QuotientGroup.mk x))) :
    ∃ Bd : PontryaginDual J₁ → ℝ, Summable Bd ∧ (∀ om, 0 ≤ Bd om) ∧
      ∀ l : Filter (ℝ × ℝ), l ≤ atTop ×ˢ atTop → (∀ᶠ p in l, p.2 ≤ p.1) →
      ∃ g : ℝ × ℝ → ℝ, Tendsto g l (𝓝 0) ∧ ∀ᶠ p in l, ∀ (om : PontryaginDual J₁) (ε : ℝ),
      0 < ε → ε ≤ (1 + |p.1|)⁻¹ → ∀ (ρ : J → ℝ) (b₀ : ℝ → ℝ),
      IsModulatedCutoff Q p.1 ε ρ → p.1⁻¹ + ε < p.1 - ε → Continuous ρ →
      ContDiff ℝ (∞ : ℕ∞ω) b₀ → Antitone b₀ → (∀ r, 0 ≤ b₀ r ∧ b₀ r ≤ 1) →
      (∀ r, r ≤ p.2 - ε → b₀ r = 1) → (∀ r, p.2 ≤ r → b₀ r = 0) → 0 < p.2 - ε →
      ∀ κ : J → J → ℂ, (∀ x y : I, κ (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel (v om) (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
          (fun z ↦ (b₀ (modS(z)) : ℂ)) x (ξ.val * y).val) →
      let N (q : J) : ℝ := (Q q).val
      let K (r : ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 r (ℓ x.2) : ℂ))
      Integrable (fun q ↦ K 0 (q, q)) ν(0) ∧
      ∃ (hK : MemLp (K s) 2 ((ν(s) : Measure J).prod ν(s)))
        (hN : IsNuclearOperator (integralKernelOperator ν(s) (hK.toLp (K s))).val),
        ‖(let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
            one_half_pos om p.2
          letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
            Submodule.isClosed_topologicalClosure _).completeSpace_coe
          hilbertTrace (Isolated.nuclearCompress B.starProjection ⟨_, hN⟩)) -
          ∫ q, K 0 (q, q) ∂ν(0)‖ ≤ Bd om * g p := by
  obtain ⟨Bd, hBd, hBd0, hmain⟩ :=
    exists_summable_norm_hilbertTrace_weightedProjectionDefect_angular_eventually_le hs τ hτ Φ
  refine ⟨Bd, hBd, hBd0, fun l hl hRad ↦ ?_⟩
  obtain ⟨g, hg, hev⟩ := hmain l hl hRad
  refine ⟨g, hg, hev.mono fun p hp om ε hε0 hε1 ρ b₀ hρ hInner hρc hbS hbA hbB hbLow hbHigh
    hpos κ hrep ↦ ?_⟩
  intro N K
  -- The frequency cutoff data of the profile.
  let b : ℝ → ℂ := fun r ↦ (b₀ r : ℂ)
  have hb : ContDiff ℝ (∞ : ℕ∞ω) b := Complex.ofRealCLM.contDiff.comp hbS
  have hBdd (t : ℝ) (_ : 0 ≤ t) : ‖b t‖ ≤ 1 := by
    change ‖(b₀ t : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbB t).1]
    exact (hbB t).2
  have hPlateau : EqOn b (fun _ ↦ b 0) (Icc 0 (p.2 - ε)) := by
    intro r hr
    change (b₀ r : ℂ) = (b₀ 0 : ℂ)
    rw [hbLow r hr.2, hbLow 0 hpos.le]
  have hCap (r : ℝ) (hr : p.2 < r) : b r = 0 := by
    change (b₀ r : ℂ) = 0
    rw [hbHigh r hr.le, Complex.ofReal_zero]
  obtain ⟨Cb, hDeriv⟩ :=
    sLocalTrace_upperProfile_derivatives_bounded ((contDiff_infty.mp hb) orbitOrder) hCap
  have hρAE : ∀ᵐ q ∂μJ, ContinuousAt ρ q := ae_of_all _ fun _ ↦ hρc.continuousAt
  have hΨ := angularPiece_mul_normOne Φ om
  -- The defect identity on the full band of type `om`.
  let Kb : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
    one_half_pos om p.2
  let : CompleteSpace Kb :=
    (show IsClosed (Kb : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hP : Kb.starProjection * Kb.starProjection = Kb.starProjection :=
    Kb.isIdempotentElem_starProjection.eq
  have hDef := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
    hs τ hτ (v om) (piece(om, Φ)) (hv om) om hΨ b hρ hInner hρAE hb hBdd hpos hPlateau hDeriv
    Kb.starProjection hP
  obtain ⟨κ', hRep', hK0, hKs, Jc, Ll, hA0, hAs, hJc, hLl, hInt, hTrace⟩ := hDef
  have hκ' : κ' = κ := by
    funext q r
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
    exact (hRep' x y).trans (hrep x y).symm
  subst hκ'
  -- The order-zero operator factors through the reflected product cutoff.
  have hBandOp := exists_sLocalTrace_fixedAnnulus_reflectedProductCutoff_eq_atBand_orderZero
    τ hτ (v om) (piece(om, Φ)) (hv om) om hΨ b hρ hb hBdd hpos hPlateau hDeriv p.2
    (hpos.trans_le (sub_le_self _ hε0.le))
  obtain ⟨χ, T, M, κ'', hχ, hsec, hGen, hM, -, hPolar, hRep'', -, _, hEq⟩ := hBandOp
  have hκ'' : κ'' = κ' := by
    funext q r
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
    exact (hRep'' x y).trans (hRep' x y).symm
  subst hκ''
  refine ⟨hInt, hKs, hAs, ?_⟩
  have hBound := hp om ε hε0 hε1 ρ b₀ hbS hbA hbB hbHigh Jc hJc Ll hLl
    ⟨_, hA0⟩ ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, hInner, hPolar, hEq⟩
  have key : ‖hilbertTrace (Isolated.nuclearCompress Kb.starProjection ⟨_, hAs⟩) -
      ∫ q, K 0 (q, q) ∂ν(0)‖ ≤ Bd om * g p := by
    rw [hTrace, add_sub_cancel_left]
    exact hBound
  exact key

/-- Paper: Theorem 12.4.1.1, Step II, (12.4.1.22)–(12.4.1.24), pp. 515–518. At one annulus, given
by a smooth antitone spatial profile `m` (equal to `1` below `Λ - ε > 0` and to `0` above `Λ`)
and a smooth antitone frequency profile `b₀` (equal to `1` below `B - ε > 0` and to `0` above
`B`), the raw order-zero diagonals of the orbit kernels along a convergent series of compact lifts
`Σᵢ uᵢ = f` form a convergent series, with sum the raw diagonal of `f`. The spatial cutoff is
`ρ q = m (N q) + m (N q)⁻¹ - 1`.
Reconstruction: the paper sums the per-type identities over the angular types of a test without
argument (p. 515, ERRATA I394). This is that sum for the raw diagonals. -/
theorem hasSum_integral_sLocalTrace_rawDiagonal_of_profiles
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    {ι : Type*} (u : ι → BruhatCompactSupport I) (f : BruhatCompactSupport I) (hu : HasSum u f)
    {Λ B ε : ℝ} (m b₀ : ℝ → ℝ) (hmSmooth : ContDiff ℝ (∞ : ℕ∞ω) m)
    (hbSmooth : ContDiff ℝ (∞ : ℕ∞ω) b₀) (hmAnti : Antitone m) (hbAnti : Antitone b₀)
    (hmLow : ∀ r, r ≤ Λ - ε → m r = 1) (hmHigh : ∀ r, Λ ≤ r → m r = 0)
    (hbLow : ∀ r, r ≤ B - ε → b₀ r = 1) (hbHigh : ∀ r, B ≤ r → b₀ r = 0)
    (hΛ : 0 < Λ - ε) (hB : 0 < B - ε) (ρ : J → ℝ)
    (hρdef : ∀ q, ρ q = m ((Q q).val) + m ((Q q).val)⁻¹ - 1)
    {ερ : ℝ} (hρ : IsModulatedCutoff Q Λ ερ ρ)
    (κ : ι → J → J → ℂ) (κf : J → J → ℂ)
    (hκ : ∀ i (x y : I), κ i (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel (u i) (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
        (fun z ↦ (b₀ (modS(z)) : ℂ)) x (ξ.val * y).val)
    (hκf : ∀ x y : I, κf (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
        (fun z ↦ (b₀ (modS(z)) : ℂ)) x (ξ.val * y).val) :
    let N (q : J) : ℝ := (Q q).val
    let diag (κ' : J → J → ℂ) (q : J) : ℂ := (Real.sqrt (N q * N q) : ℂ) * κ' q q /
      ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 0 (ℓ q) : ℂ))
    HasSum (fun i ↦ ∫ q, diag (κ i) q ∂ν(0)) (∫ q, diag κf q ∂ν(0)) := by
  intro N diag
  obtain ⟨σ, hσprob, hσatom, hσ, hm⟩ := exists_radiusLaw_of_survival m hmSmooth.continuous hmAnti
    hmLow hmHigh
  obtain ⟨γ, hγprob, -, hγ, hbγ⟩ := exists_radiusLaw_of_survival b₀ hbSmooth.continuous hbAnti
    hbLow hbHigh
  let : IsProbabilityMeasure (σ.map (Inv.inv : ℝ → ℝ)) := inverseRadiusLaw_isProbabilityMeasure σ
  have hσF := inverseRadiusLaw_support σ hΛ hσ
  have hρLaw (q : J) : ρ q = Isolated.avgCutoff σ ((Q q).val : ℝ) -
      Isolated.avgCutoff (σ.map (Inv.inv : ℝ → ℝ)) ((Q q).val : ℝ) := by
    rw [avgCutoff_inverseRadiusLaw σ hΛ hσ (NNReal.coe_pos.mpr (Units.zero_lt (Q q))), hm,
      hρdef]
    ring
  let b : ℝ → ℂ := fun r ↦ (b₀ r : ℂ)
  have hbLaw (r : ℝ) (_ : 0 ≤ r) : b r = (Isolated.avgCutoff γ r : ℂ) := by
    rw [hbγ]
  have hb : ContDiff ℝ (∞ : ℕ∞ω) b := Complex.ofRealCLM.contDiff.comp hbSmooth
  have hPlateau : EqOn b (fun _ ↦ b 0) (Icc 0 (B - ε)) := by
    intro r hr
    change (b₀ r : ℂ) = (b₀ 0 : ℂ)
    rw [hbLow r hr.2, hbLow 0 hB.le]
  have hCap (r : ℝ) (hr : B < r) : b r = 0 := by
    change (b₀ r : ℂ) = 0
    rw [hbHigh r hr.le, Complex.ofReal_zero]
  have hbFin : ContDiff ℝ orbitOrder b := (contDiff_infty.mp hb) orbitOrder
  obtain ⟨Cb, hDeriv⟩ := sLocalTrace_upperProfile_derivatives_bounded hbFin hCap
  have hDiag (g : BruhatCompactSupport I) (κg : J → J → ℂ)
      (hκg : ∀ x y : I, κg (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel g (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
          (fun z ↦ (b₀ (modS(z)) : ℂ)) x (ξ.val * y).val) :
      ∫ q, diag κg q ∂ν(0) = ∑' ξ : H, (Isolated.sLocalSmoothMass g ξ D σ γ Λ -
        Isolated.sLocalSmoothMass g ξ D (σ.map (Inv.inv : ℝ → ℝ)) γ (Λ - ε)⁻¹) :=
    (fixedAnnulus_rawDiagonal_integral_eq_tsum τ hτ g D hD σ (σ.map (Inv.inv : ℝ → ℝ)) γ hΛ
      (inv_pos.mpr hρ.radius_pos) hB hσ hσF hγ b hρ le_rfl hρLaw hbLaw hbFin hB hPlateau hDeriv
      κg hκg).2
  have hsum := hasSum_fixedAnnulus_rawDiagonal_of_hasSum hRam D hD σ (σ.map (Inv.inv : ℝ → ℝ))
    γ hΛ (inv_pos.mpr hρ.radius_pos) hB hσ hσF hγ u f hu
  rw [hDiag f κf hκf]
  simpa only [hDiag _ _ (hκ _)] using hsum

end RiemannMasullo
