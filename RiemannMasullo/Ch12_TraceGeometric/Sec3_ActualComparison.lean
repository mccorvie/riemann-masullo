module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalPolarTraceLimitOrder
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_FixedSetTrace
import RiemannMasullo.Ch12_TraceGeometric.Sec5_SharpOrbitalDiagonal
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # §12.3 for the actual operators of Theorem 12.4.1.1, with its exact correction

Section 12.3 (p. 514) is a heading and the footnote "Include section." Page 520 uses it to
identify the S-local diagonal integral with the limit of Theorem 12.4.1.1 minus the two polar
Mellin terms (ERRATA M25). This file states that comparison for the actual nuclear operators of
Theorem 12.4.1.1 at every local Sobolev order `s ≥ 0`: the order-`s` integral operators `C L` of
the smooth annular orbit kernels, compressed to the full band of radius `√L`
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`).

* `sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction`: along `(L, √L)` the normalized,
  pole-subtracted compressed traces tend to the global geometric diagonal `G` at width `α` and
  global order `s' ≥ 3`, minus the correction `E(α)` of
  `sLocalTrace_tendsto_globalDiagonal_iff_sharp_correction`: the Mellin terms lost from width one
  half with their edge multiplicities, plus the finite-place orbital integrals outside `S`.
* `sLocalCompressedTrace_tendsto_globalDiagonal_sub_omitted_of_half_le` and
  `sLocalCompressedTrace_tendsto_globalDiagonal_of_half_le`: at `α ≥ 1/2` the limit is
  `G` minus the omitted orbital terms, and under the support condition of p. 520 it is `G`.
  This is the comparison step of p. 520 in corrected form (full band, both local polar moments)
  for the actual operators.
* `sLocalCompressedTrace_tendsto_globalDiagonal_iff_exteriorZeros`: under the support condition
  of p. 520 the limit is `G − Σ loss(α)`, so the printed comparison at width `α` holds exactly
  when `Σ loss(α) = 0`; at a width whose edges carry no zeros this is the vanishing of the
  exterior-zero sum of the test (`hasSum_exteriorZeros_stripLoss`), the conclusion of
  `traceFormula_exteriorZeros` for that test and width.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Hₛ" => sProjectedDiagonal F S
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "Qₛ" => continuousSIdeleQuotientNorm F S
local notation "ℓₛ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μₛ" => sMultiplicativeTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓₛ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓₛ 0 0 s
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : Aₛ).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : Aₛ).2 v‖)
local notation "volS" => (((sLocalNormOneQuotientMeasure F S) univ).toReal : ℂ)
local notation "volF" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "normR(" g ")" => (((ideleClassNorm F g).val : ℝ))
local notation "rootS(" g ")" => (Real.sqrt (((sIdeleNorm F S g).val : ℝ)) : ℂ)
local notation "finiteClass(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "finiteVolume(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v
    ((HeightOneSpectrum.adicCompletionIntegers F v).units : Set _)).toReal
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs₁(hs)))
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "stripK(" hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) (1 / 2) hα hs₀(hs)))
local notation "diag(" hα "," hs "," φ "," hK "," U ")" =>
  (fun x : C𝔽 ↦ dSequenceKernelSmoothening μ𝔽 U
    (globalStripGeometricKernel (F := F) (1 / 2) hα hs₁(hs) φ hK) (x, x))
local notation "localScale(" v ")" => (Real.log ((v : V).asIdeal.absNorm : ℝ) / finiteVolume(v) : ℝ)
local notation "orbitalIntegrand(" v "," φ ")" => (fun u : ((v : V).adicCompletion F)ˣ ↦
  (φ : BruhatCompactSupport C𝔽).val (finiteClass(v) u) * (Real.sqrt ‖u.val‖ : ℂ) / (‖1 - u.val‖ : ℂ))
local notation "orbitalTerm(" v "," φ ")" => ((localScale(v) : ℂ) *
  ∫ u, orbitalIntegrand(v, φ) u ∂finiteLocalMultiplicativeTamagawaMeasure F v)
local notation "mellin(" φ ", " c ")" =>
  modulatedFourierMellin m𝔽 univ
    (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ : IsModulation m𝔽) μ𝔽
    (φ : BruhatCompactSupport C𝔽).val c
local notation "twist(" χ ", " s ")" => ideleClassNormTwist (F := F) χ s
local notation "ord(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "ordAt(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "interiorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ |z.2.re - 1 / 2| < α}
local notation "exteriorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * mellin(φ, twist((z).val.1.val, (z).val.2 - 1 / 2))
local notation "restriction" =>
  (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSpectralQuotientPolynormableSec3 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instSIdeleT2Sec4 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1
  instSIdeleQuotientSecondCountableSec1 instSIdeleQuotientHaarMeasureSec1

/-- The order-`s` Sobolev density on the S-idele class group is continuous. A copy of the private
`sobolevDensity_continuous_polarOrder` of
`RiemannMasullo/Ch12_TraceGeometric/Sec4_CofinalPolarTraceLimitOrder.lean`. -/
private theorem actualComparison_sobolevDensity_continuous (s : ℝ) :
    Continuous (intervalSobolevDensity 0 0 s ∘ (ℓₛ : Jₛ → ℝ)) := by
  have hN : Continuous (fun q : Jₛ ↦ ((Qₛ q).val : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (Qₛ).continuous)
  have hlog : Continuous (ℓₛ : Jₛ → ℝ) :=
    hN.log fun q ↦ (NNReal.coe_pos.mpr (Units.zero_lt (Qₛ q))).ne'
  have hw : Continuous (intervalSobolevDensity 0 0 s) := by
    have h (t : ℝ) : intervalSobolevDensity 0 0 s t = (1 + t ^ 2) ^ (s / 2) := by
      simp [intervalSobolevDensity]
    rw [show intervalSobolevDensity 0 0 s = fun t ↦ (1 + t ^ 2) ^ (s / 2) from funext h]
    exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  exact hw.comp hlog

/-- The order-`s` Sobolev measure is finite on compacts, as in the local instance
`instCofinalPolarOrderFinite` of `Sec4_CofinalPolarTraceLimitOrder.lean`. -/
local instance instActualComparisonSobolevFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure Jₛ) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure Jₛ) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (actualComparison_sobolevDensity_continuous (F := F) (S := S) s)
  infer_instance

/-- The order-`s` Sobolev measure is inner regular, as in the local instance
`instCofinalPolarOrderInnerRegular` of `Sec4_CofinalPolarTraceLimitOrder.lean`. -/
local instance instActualComparisonSobolevInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure Jₛ) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure Jₛ) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (actualComparison_sobolevDensity_continuous (F := F) (S := S) s)
  infer_instance

/-! ### The lost Mellin terms at a zero-free width are the exterior-zero sum -/

section StripLoss

/-- A norm section gives a basepoint choice whose lifts are trivial on the section, and every
character trivial on the section is the lift of its restriction. A copy of the private
`exteriorZeros_basepoint` of `RiemannMasullo/Ch12_TraceGeometric/Sec5.lean`. -/
private theorem actualComparison_basepoint (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) :
    ∃ χ : PontryaginDual C₁ → PontryaginDual C𝔽, IsSpectralBasepointChoice χ ∧
      (∀ ω t, χ ω (τ t) = 1) ∧
      ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) → χ (ψ.comp restriction) = ψ := by
  let n : C𝔽 →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩
  let P : C𝔽 →ₜ* C𝔽 := ContinuousMonoidHom.id C𝔽 / τ.comp n
  have hP (x : C𝔽) : P x ∈ (ideleClassNorm F).ker := by
    change ideleClassNorm F (x / τ (ideleClassNorm F x)) = 1
    rw [map_div, hτ, div_self']
  let r : C𝔽 →ₜ* C₁ := ⟨P.toMonoidHom.codRestrict _ hP, P.continuous.subtype_mk _⟩
  have hr (x : C𝔽) : (r x : C𝔽) = x / τ (ideleClassNorm F x) := rfl
  refine ⟨fun ω ↦ ω.comp r, fun ω ↦ ?_, fun ω t ↦ ?_, fun ψ hψ ↦ ?_⟩
  · ext x : 1
    change ω (r (x : C𝔽)) = ω x
    apply congrArg ω
    apply Subtype.ext
    rw [hr, show ideleClassNorm F (x : C𝔽) = 1 from x.property, map_one, div_one]
  · change ω (r (τ t)) = 1
    have : r (τ t) = 1 := Subtype.ext (by rw [hr, hτ, div_self']; rfl)
    rw [this, map_one]
  · ext x : 1
    change ψ (r x : C𝔽) = ψ x
    rw [hr, map_div, hψ, div_one]

/-- The order of a continued completed Hecke L-function is finite everywhere. A copy of the
private `exteriorZeros_order_ne_top` of `RiemannMasullo/Ch12_TraceGeometric/Sec5.lean`. -/
private theorem actualComparison_order_ne_top (χ : PontryaginDual C𝔽) (z : ℂ) :
    ordAt(χ, z) ≠ ⊤ := by
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec χ
  have hfinite : ordAt(χ, (2 : ℂ)) ≠ ⊤ := by
    intro h
    have hp : 0 < ordAt(χ, (2 : ℂ)) := by rw [h]; exact WithTop.coe_lt_top (0 : ℤ)
    have := completedHeckeL_continuation_zeros χ _ hL heq (by norm_num : 0 < (2 : ℂ).re) hp
    norm_num at this
  exact hL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ z) hfinite

/-- The divisor of a continued completed Hecke L-function is its order. A copy of the private
`exteriorZeros_ord_eq` of `RiemannMasullo/Ch12_TraceGeometric/Sec5.lean`. -/
private theorem actualComparison_ord_eq (χ : PontryaginDual C𝔽) (z : ℂ) :
    ord(χ, z) = (ordAt(χ, z)).untop₀ :=
  MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec χ).1.meromorphicOn (mem_univ z)

/-- A zero in the sense of the divisor is a zero in the sense of the order. A copy of the
private `exteriorZeros_ord_pos_iff` of `RiemannMasullo/Ch12_TraceGeometric/Sec5.lean`. -/
private theorem actualComparison_ord_pos_iff (χ : PontryaginDual C𝔽) (z : ℂ) :
    0 < ord(χ, z) ↔ 0 < ordAt(χ, z) := by
  rw [actualComparison_ord_eq]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (actualComparison_order_ne_top χ z)
  rw [← hk, WithTop.untop₀_coe]
  exact_mod_cast Iff.rfl

/-- With both edges free of zeros, the closed-strip sum of (12.5.1.4) for the lifts of a norm
section is the sum over the zeros in the open strip, indexed as in `exteriorZeros`. A copy of
the private `exteriorZeros_hasSum_interior` of `RiemannMasullo/Ch12_TraceGeometric/Sec5.lean`. -/
private theorem actualComparison_hasSum_interior (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (hχτ : ∀ ω t, χ ω (τ t) = 1)
    (hlift : ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) → χ (ψ.comp restriction) = ψ)
    {β : ℝ} (s : ℝ) (hedge : ∀ ω (z : ℂ), 0 < ordAt(χ ω, z) → |z.re - 1 / 2| ≠ β)
    (φ : BruhatCompactSupport C𝔽) {T : ℂ}
    (h : HasSum (fun z : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-β) β ∧
        0 < ordAt(χ z.1, ((1 / 2 + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} ↦
      ((spectralStripMultiplicity β s z.val.2.1
        (ordAt(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
          : ℕ) : ℂ) *
        mellin(φ, twist(χ z.val.1, (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I))) T) :
    HasSum (fun z : interiorZeros(τ, β) ↦ zeroTerm(φ, z)) T := by
  let Z := {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-β) β ∧
    0 < ordAt(χ z.1, ((1 / 2 + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)}
  have hre (σ t : ℝ) : ((((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re - 1 / 2) = σ := by
    simp
  have hin (z : Z) : |z.val.2.1| < β := by
    have h1 := hedge _ _ z.property.2
    rw [hre] at h1
    exact lt_of_le_of_ne (abs_le.mpr z.property.1) h1
  let e : Z → interiorZeros(τ, β) := fun z ↦
    ⟨(⟨χ z.val.1, hχτ z.val.1⟩, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I),
      (actualComparison_ord_pos_iff _ _).mpr z.property.2, by rw [hre]; exact hin z⟩
  have he : Bijective e := by
    constructor
    · intro z z' hzz
      have h1 := congrArg (fun y : interiorZeros(τ, β) ↦ y.val.1.val) hzz
      have h2 : ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I =
          ((1 / 2 + z'.val.2.1 : ℝ) : ℂ) + (z'.val.2.2 : ℂ) * Complex.I :=
        congrArg (fun y : interiorZeros(τ, β) ↦ y.val.2) hzz
      have hω : z.val.1 = z'.val.1 := by
        rw [← hχ z.val.1, ← hχ z'.val.1]
        exact congrArg (fun ψ : PontryaginDual C𝔽 ↦ ψ.comp restriction) h1
      have hr : z.val.2.1 = z'.val.2.1 := by simpa using congrArg Complex.re h2
      have hi : z.val.2.2 = z'.val.2.2 := by simpa using congrArg Complex.im h2
      exact Subtype.ext (Prod.ext hω (Prod.ext hr hi))
    · rintro ⟨⟨ψ, ρ⟩, hpos, hlt⟩
      have hψ := hlift ψ.val ψ.property
      have hρ : (((1 / 2 + (ρ.re - 1 / 2) : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ := by
        apply Complex.ext <;> simp
      refine ⟨⟨(ψ.val.comp restriction, ρ.re - 1 / 2, ρ.im),
        ⟨⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩, ?_⟩⟩, ?_⟩
      · change 0 < ordAt(χ (ψ.val.comp restriction), _)
        rw [hψ, hρ]
        exact (actualComparison_ord_pos_iff _ _).mp hpos
      · apply Subtype.ext
        change ((⟨χ (ψ.val.comp restriction), _⟩ :
          {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1}), _) = (ψ, ρ)
        exact Prod.ext (Subtype.ext hψ) hρ
  have hterm (z : Z) : zeroTerm(φ, e z) =
      ((spectralStripMultiplicity β s z.val.2.1
        (ordAt(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
          : ℕ) : ℂ) *
        mellin(φ, twist(χ z.val.1, (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I)) := by
    have hpt : ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I - 1 / 2 =
        (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I := by
      push_cast; ring
    have hord : ((ord(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)
        : ℤ) : ℂ) = ((spectralStripMultiplicity β s z.val.2.1
          (ordAt(χ z.val.1,
            ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
            : ℕ) : ℂ) := by
      rw [spectralStripMultiplicity_interior (abs_lt.mp (hin z)) s, actualComparison_ord_eq]
      have hpos := z.property.2
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (actualComparison_order_ne_top (χ z.val.1)
        (((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I))
      rw [← hk] at hpos ⊢
      rw [WithTop.untop₀_coe]
      have hk0 : 0 ≤ k := WithTop.coe_le_coe.mp hpos.le
      rw [show ((k.toNat : ℕ) : ℂ) = ((k.toNat : ℤ) : ℂ) from rfl, Int.toNat_of_nonneg hk0]
    exact congrArg₂ (· * ·) hord (congrArg (fun c ↦ mellin(φ, twist(χ z.val.1, c))) hpt)
  have h' : HasSum (fun z : Z ↦ zeroTerm(φ, e z)) T := by
    rw [funext hterm]
    exact h
  exact ((Equiv.ofBijective e he).hasSum_iff).mp h'

/-- Two sums over a set and a subset leave the difference of their values over the rest. A
variant of the private `exteriorZeros_hasSum_diff` of
`RiemannMasullo/Ch12_TraceGeometric/Sec5.lean`, which has equal values. -/
private theorem actualComparison_hasSum_diff {X : Type*} (G : X → ℂ) (A I E : Set X)
    (hE : ∀ p, p ∈ E ↔ p ∈ A ∧ p ∉ I) (hIA : I ⊆ A) {a b : ℂ}
    (hA : HasSum (fun z : A ↦ G z) a) (hI : HasSum (fun z : I ↦ G z) b) :
    HasSum (fun z : E ↦ G z) (a - b) := by
  classical
  replace hA := (hasSum_subtype_iff_indicator (f := G) (s := A)).mp hA
  replace hI := (hasSum_subtype_iff_indicator (f := G) (s := I)).mp hI
  refine (hasSum_subtype_iff_indicator (f := G) (s := E)).mpr ?_
  have h : E.indicator G = A.indicator G - I.indicator G := by
    funext p
    by_cases hp : p ∈ I
    · simp [Set.indicator_of_mem hp, Set.indicator_of_mem (hIA hp),
        Set.indicator_of_notMem (fun h ↦ ((hE p).mp h).2 hp)]
    · by_cases ha : p ∈ A
      · simp [Set.indicator_of_mem ((hE p).mpr ⟨ha, hp⟩), Set.indicator_of_mem ha,
          Set.indicator_of_notMem hp]
      · simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (fun h ↦ ha ((hE p).mp h).1)]
  rw [h]
  exact hA.sub hI

/-- The closed-strip sum of (12.5.1.4) has the same value for every basepoint choice: it is the
trace of convolution on the strip quotient (`spectralStripConvolution_trace`), whose nuclearity
comes from the projective kernel of `stripTestAction_spectralProjection_has_projectiveKernel`. -/
private theorem actualComparison_stripSum (φ : BruhatCompactSupport C𝔽) {β s : ℝ} (hβ : 0 < β)
    (hs : 1 < s) :
    ∃ t : ℂ, ∀ ψ : PontryaginDual C₁ → PontryaginDual C𝔽, IsSpectralBasepointChoice ψ →
      HasSum (fun z : {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-β) β ∧
          0 < ordAt(ψ z.1, ((1 / 2 + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)} ↦
        ((spectralStripMultiplicity β s z.val.2.1
          (ordAt(ψ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
            : ℕ) : ℂ) *
          mellin(φ, twist(ψ z.val.1, (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I))) t := by
  have hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2) hβ.le
    (zero_le_one.trans hs.le) φ
  let T := (⟨_, spectralStripConvolution_nuclear_of_projectiveKernel hβ.le hs φ hK⟩ :
    nuclearEndomorphisms (spectralSobolevQuotient F (1 / 2) (hStrip(hβ.le))
      (le_of_lt (zero_lt_one.trans hs))))
  exact ⟨hilbertTrace T, fun ψ hψ ↦
    (spectralStripConvolution_trace (F := F) (1 / 2) ψ hψ hβ.le hs φ T rfl).2⟩

/-- Paper: §12.3, p. 514, and (12.5.1.4), p. 520. Fix a norm section `τ` and a width `α > 0`
whose edges `|Re s − 1/2| = α` carry no zero of a completed Hecke L-function of a character
trivial on `τ`. Then the Mellin terms lost from width one half to width `α`, with the edge
multiplicities of (12.5.1.4) and for any basepoint choice `χ` (the term `loss` of
`sLocalTrace_tendsto_globalDiagonal_iff_sharp_correction`), sum to the exterior-zero sum of the
test, whose vanishing is the conclusion of `traceFormula_exteriorZeros`. The Sobolev order is any
`s > 1`, and the test need not vanish on the norm-one classes.
Reconstruction: The two closed-strip sums are traces of convolution on the strip quotients
(`spectralStripConvolution_trace`). At widths one half and `α` both edges are zero-free, so the
sums are the sums over the zeros in the open strips, and their difference is the sum over the
zeros outside the strip of width `α`. -/
theorem hasSum_exteriorZeros_stripLoss (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    {α s : ℝ} (hα : 0 < α) (hs : 1 < s)
    (hedge : ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(ψ, z) → |z.re - 1 / 2| ≠ α) :
    let shift (b t : ℝ) := (b : ℂ) + (t : ℂ) * Complex.I
    let order (z : PontryaginDual C₁ × ℝ × ℝ) :=
      meromorphicOrderAt (continuedCompletedHeckeL (χ z.1)) (shift (1 / 2 + z.2.1) z.2.2)
    let retained (β : ℝ) := {z | z.2.1 ∈ Icc (-β) β ∧ 0 < order z}.indicator (fun z ↦
      (spectralStripMultiplicity β s z.2.1 (order z).untop₀.toNat : ℂ) *
        modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩
          μ𝔽 φ.val (ideleClassNormTwist (χ z.1) (shift z.2.1 z.2.2)))
    let loss := fun z ↦ retained (1 / 2) z - retained α z
    Summable (fun z ↦ ‖loss z‖) ∧
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) (∑' z, loss z) := by
  intro shift order retained loss
  obtain ⟨χτ, hχτ, hττ, hlift⟩ := actualComparison_basepoint τ hτ
  obtain ⟨t₁, h₁⟩ := actualComparison_stripSum φ one_half_pos hs
  obtain ⟨t₂, h₂⟩ := actualComparison_stripSum φ hα hs
  have hret₁ : HasSum (retained (1 / 2)) t₁ := hasSum_subtype_iff_indicator.mp (h₁ χ hχ)
  have hret₂ : HasSum (retained α) t₂ := hasSum_subtype_iff_indicator.mp (h₂ χ hχ)
  have hloss : HasSum loss (t₁ - t₂) := hret₁.sub hret₂
  have hE : IsEmpty exteriorZeros(τ, 1 / 2) :=
    (hasSum_exteriorZeros_iff_isEmpty τ hτ (1 / 2)).mp
      fun φ' _ ↦ traceFormula_exteriorZeros_of_half_le τ φ' le_rfl
  have hhalf (p : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ)
      (hp : 0 < ord(p.1.val, p.2)) : |p.2.re - 1 / 2| < 1 / 2 :=
    lt_of_not_ge fun h ↦ hE.false ⟨p, hp, h⟩
  have hint₁ : HasSum (fun z : interiorZeros(τ, 1 / 2) ↦ zeroTerm(φ, z)) t₁ :=
    actualComparison_hasSum_interior τ χτ hχτ hττ hlift s
      (fun ω z hz ↦ (hhalf (⟨χτ ω, hττ ω⟩, z) ((actualComparison_ord_pos_iff _ _).mpr hz)).ne)
      φ (h₁ χτ hχτ)
  have hint₂ : HasSum (fun z : interiorZeros(τ, α) ↦ zeroTerm(φ, z)) t₂ :=
    actualComparison_hasSum_interior τ χτ hχτ hττ hlift s
      (fun ω z hz ↦ hedge (χτ ω) (hττ ω) z ((actualComparison_ord_pos_iff _ _).mpr hz))
      φ (h₂ χτ hχτ)
  refine ⟨hloss.summable.norm, ?_⟩
  rw [hloss.tsum_eq]
  exact actualComparison_hasSum_diff
    (fun p : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ ↦
      ((ord(p.1.val, p.2) : ℤ) : ℂ) * mellin(φ, twist(p.1.val, p.2 - 1 / 2)))
    {p | 0 < ord(p.1.val, p.2) ∧ |p.2.re - 1 / 2| < 1 / 2}
    {p | 0 < ord(p.1.val, p.2) ∧ |p.2.re - 1 / 2| < α}
    {p | 0 < ord(p.1.val, p.2) ∧ α ≤ |p.2.re - 1 / 2|}
    (fun p ↦ ⟨fun h ↦ ⟨⟨h.1, hhalf p h.1⟩, fun h' ↦ (not_lt.mpr h.2) h'.2⟩,
      fun h ↦ ⟨h.1.1, not_lt.mp fun h' ↦ h.2 ⟨h.1.1, h'⟩⟩⟩)
    (fun p hp ↦ ⟨hp.1, hhalf p hp.1⟩) hint₁ hint₂

end StripLoss

/-! ### The omitted places under the support condition of p. 520 -/

/-- Paper: Theorem 12.5.1.1, p. 520, first paragraph. Under the support condition of p. 520 (the
norm and inverse norm of the support of the test are below `B`, and every finite place outside
`S` has residue cardinality at least `B`), the finite-place orbital integrals outside `S` that
enter the correction of `sLocalTrace_tendsto_globalDiagonal_iff_sharp_correction` all vanish, so
their sum is zero (`traceComparison_finiteRestriction_eq_zero`). -/
theorem sLocalTrace_omittedOrbitalTerms_eq_zero (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) {B : ℝ}
    (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ)) :
    (∑' v : {v : V // v ∉ S}, orbitalTerm(v.val, φ)) = 0 := by
  have h (v : {v : V // v ∉ S}) : orbitalTerm(v.val, φ) = 0 := by
    simp only [traceComparison_finiteRestriction_eq_zero φ hφ v.val hB (hS v.val v.property),
      zero_mul, zero_div, integral_zero, mul_zero]
  simp only [h, tsum_zero]

/-! ### The comparison for the actual operators -/

/-- Normalizing a family asymptotic to the sharp masses along `L ↦ L √L` does not change the
limit of the normalized, pole-subtracted sharp masses. -/
private theorem actualComparison_transfer {a P c : ℂ} {t M : ℝ → ℂ}
    (ht : Tendsto (fun L ↦ t L - M (L * Real.sqrt L)) atTop (𝓝 0))
    (hM : Tendsto (fun R ↦ a * (M R - P)) atTop (𝓝 c)) :
    Tendsto (fun L ↦ a * (t L - P)) atTop (𝓝 c) := by
  have hpath : Tendsto (fun L : ℝ ↦ L * Real.sqrt L) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop
  have h := (ht.const_mul a).add (hM.comp hpath)
  rw [mul_zero, zero_add] at h
  refine h.congr fun L ↦ ?_
  simp only [Function.comp_apply]
  ring

set_option maxHeartbeats 400000 in
/-- Paper: §12.3, p. 514, Theorem 12.4.1.1, pp. 514–519, and Theorem 12.5.1.1, p. 520. The
comparison of p. 520 for the actual operators of Theorem 12.4.1.1, with its exact correction.
Take the actual nuclear operators `C L` of `W(s)` at a local Sobolev order `s ≥ 0`: the integral
operators of the smooth annular orbit kernels `√(N x N y) κ(x, y) / (c_S w_s(ℓ y))`, compressed by
the orthogonal projection onto the full band of radius `√L`, whose traces agree with the sharp
orbital sum at `L √L` (`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`).
Along `(L, √L)` their traces, minus the two local polar moments `P` of the lift and normalized by
`volF / volS`, tend to the global geometric diagonal `G` at width `α` and global Sobolev order
`s' ≥ 3`, minus the correction `E(α)` of `sLocalTrace_tendsto_globalDiagonal_iff_sharp_correction`:
the Mellin terms lost from width one half to width `α` with their edge multiplicities, plus the
global norm-one volume times the finite-place orbital integrals outside `S`. The local order `s`
and the global order `s'` are independent. The polar conjunct for the trivial angular character
is that of the source theorem, for the same operators.
Reconstruction: Section 12.3 is not written (footnote 1, p. 514). Page 520 identifies the S-local
diagonal integral with the limit of Theorem 12.4.1.1 minus the two polar Mellin terms. Here the
limit of Theorem 12.4.1.1 is computed for the actual operators and compared with `G`; the
difference is `E(α)`, not zero.
Deviation: The test is a single angular type, the small-radius sharp bound `hSharp` is an explicit
hypothesis, the limit is taken along the square-root path `(L, √L)`, and the band is the full band
of the level with both local polar moments subtracted. -/
theorem sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport Jₛ) (f : BruhatCompactSupport Iₛ)
    (hLift : ∀ x : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : Iₛ, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : Jₛ) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set Iₛ) (hD : IsFundamentalDomain Hₛ D μₛ)
    (hSharp : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : Hₛ ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : Hₛ, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    {s : ℝ} (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    {α s' : ℝ} (hα : 0 < α) (hs' : 3 ≤ s') (hK : stripK(hα.le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : Jₛ) : ℝ := (Qₛ q).val
    let compressedTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let shift (b t : ℝ) := (b : ℂ) + (t : ℂ) * Complex.I
    let order (z : PontryaginDual C₁ × ℝ × ℝ) :=
      meromorphicOrderAt (continuedCompletedHeckeL (χ z.1)) (shift (1 / 2 + z.2.1) z.2.2)
    let retained (β : ℝ) := {z | z.2.1 ∈ Icc (-β) β ∧ 0 < order z}.indicator (fun z ↦
      (spectralStripMultiplicity β s' z.2.1 (order z).untop₀.toNat : ℂ) *
        modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩
          μ𝔽 φ.val (ideleClassNormTwist (χ z.1) (shift z.2.1 z.2.2)))
    let loss := fun z ↦ retained (1 / 2) z - retained α z
    let P := (∫ g : Iₛ, f.val g * rootS(g) ∂μₛ) + ∫ g : Iₛ, f.val g / rootS(g) ∂μₛ
    let G := ∫ x, diag(hα.le, hs', φ, hK, U) x ∂μ𝔽
    let E := (∑' z, loss z) + volF * ∑' v : {v : V // v ∉ S}, orbitalTerm(v.val, φ)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → Jₛ → Jₛ → ℂ)
      (C : ℝ → nuclearEndomorphisms W(s)),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : Jₛ) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (p : ℝ × ℝ) (x : Jₛ × Jₛ) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓₛ x.2) : ℂ))
      (∀ p (x y : Iₛ), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : Hₛ, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hKL : MemLp (K (path L)) 2 ((ν(s) : Measure Jₛ).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hKL.toLp (K (path L)))).val) ∧
      Tendsto (fun L : ℝ ↦ compressedTrace L (C L) -
        ∑' ξ : Hₛ, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      Summable (fun z ↦ ‖loss z‖) ∧
      Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop (𝓝 (G - E)) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L)
          (C L)) atTop (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) := by
  classical
  intro ε path N compressedTrace shift order retained loss P G E
  have hLiftGlobal (x : Iₛ) : HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  obtain ⟨hsumm, hsharp, -⟩ := sLocalTrace_tendsto_globalDiagonal_iff_sharp_correction φ hφ hPic
    hRam hOutside f hLiftGlobal χ hχ hα hs' hK U hU hBorel
  obtain ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hPolar⟩ :=
    exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar φ hPic hRam
      hOutside Φ f hLift hShared angular hΦ τ hτ D hD hSharp hs
  exact ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hsumm, actualComparison_transfer hLim hsharp, hPolar⟩

set_option maxHeartbeats 400000 in
/-- Paper: §12.3, p. 514, Theorem 12.4.1.1, pp. 514–519, and Theorem 12.5.1.1, p. 520. On a
strip of half-width `α ≥ 1/2`, for any finite set `S` as in Theorem 12.4.1.1, the normalized,
pole-subtracted full-band traces of the actual operators of Theorem 12.4.1.1 at local order
`s ≥ 0` tend along `(L, √L)` to the global geometric diagonal at width `α` and global order
`s' ≥ 3`, minus the global norm-one volume times the finite-place orbital integrals outside `S`
(`sLocalTraceSharpMass_tendsto_globalDiagonal_sub_omitted`). The operators are those of
`sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction`.
Deviation: The finite set need not meet the support bound of p. 520; the remaining deviations are
those of `sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction`. -/
theorem sLocalCompressedTrace_tendsto_globalDiagonal_sub_omitted_of_half_le
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport Jₛ) (f : BruhatCompactSupport Iₛ)
    (hLift : ∀ x : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : Iₛ, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : Jₛ) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set Iₛ) (hD : IsFundamentalDomain Hₛ D μₛ)
    (hSharp : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : Hₛ ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : Hₛ, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    {s : ℝ} (hs : 0 ≤ s)
    {α s' : ℝ} (hα : 1 / 2 ≤ α) (hs' : 3 ≤ s')
    (hK : stripK((one_half_pos.trans_le hα).le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : Jₛ) : ℝ := (Qₛ q).val
    let compressedTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let P := (∫ g : Iₛ, f.val g * rootS(g) ∂μₛ) + ∫ g : Iₛ, f.val g / rootS(g) ∂μₛ
    let Dg := diag((one_half_pos.trans_le hα).le, hs', φ, hK, U)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → Jₛ → Jₛ → ℂ)
      (C : ℝ → nuclearEndomorphisms W(s)),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : Jₛ) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (p : ℝ × ℝ) (x : Jₛ × Jₛ) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓₛ x.2) : ℂ))
      (∀ p (x y : Iₛ), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : Hₛ, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hKL : MemLp (K (path L)) 2 ((ν(s) : Measure Jₛ).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hKL.toLp (K (path L)))).val) ∧
      Tendsto (fun L : ℝ ↦ compressedTrace L (C L) -
        ∑' ξ : Hₛ, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      Integrable Dg μ𝔽 ∧
      Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop
        (𝓝 ((∫ x, Dg x ∂μ𝔽) - volF * ∑' v : {v : V // v ∉ S}, orbitalTerm(v.val, φ))) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L)
          (C L)) atTop (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) := by
  classical
  intro ε path N compressedTrace P Dg
  have hLiftGlobal (x : Iₛ) : HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  obtain ⟨hInt, hsharp⟩ := sLocalTraceSharpMass_tendsto_globalDiagonal_sub_omitted φ hφ hPic hRam
    hOutside f hLiftGlobal hα hs' hK U hU hBorel
  obtain ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hPolar⟩ :=
    exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar φ hPic hRam
      hOutside Φ f hLift hShared angular hΦ τ hτ D hD hSharp hs
  exact ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hInt, actualComparison_transfer hLim hsharp, hPolar⟩

set_option maxHeartbeats 400000 in
/-- Paper: §12.3, p. 514, Theorem 12.4.1.1, pp. 514–519, and Theorem 12.5.1.1, p. 520. The
comparison step of p. 520 in corrected form, for the actual operators of Theorem 12.4.1.1 at
every local Sobolev order `s ≥ 0`. On a strip of half-width `α ≥ 1/2`, with `S` chosen by the
support bound of p. 520 (the norm and inverse norm of the support of the test are below `B`, and
every finite place outside `S` has residue cardinality at least `B`), the full-band traces of the
operators of `sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction`, minus the two local
polar moments of the lift and normalized by `volF / volS`, tend along `(L, √L)` to the global
geometric diagonal at width `α` and global order `s' ≥ 3`
(`sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le`).
Deviation: The half-width is at least one half, the band is the full band with both local polar
moments subtracted, and the remaining deviations are those of
`sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction`. -/
theorem sLocalCompressedTrace_tendsto_globalDiagonal_of_half_le
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport Jₛ) (f : BruhatCompactSupport Iₛ)
    (hLift : ∀ x : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : Iₛ, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : Jₛ) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set Iₛ) (hD : IsFundamentalDomain Hₛ D μₛ)
    (hSharp : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : Hₛ ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : Hₛ, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    {s : ℝ} (hs : 0 ≤ s)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
    {α s' : ℝ} (hα : 1 / 2 ≤ α) (hs' : 3 ≤ s')
    (hK : stripK((one_half_pos.trans_le hα).le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : Jₛ) : ℝ := (Qₛ q).val
    let compressedTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let P := (∫ g : Iₛ, f.val g * rootS(g) ∂μₛ) + ∫ g : Iₛ, f.val g / rootS(g) ∂μₛ
    let Dg := diag((one_half_pos.trans_le hα).le, hs', φ, hK, U)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → Jₛ → Jₛ → ℂ)
      (C : ℝ → nuclearEndomorphisms W(s)),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : Jₛ) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (p : ℝ × ℝ) (x : Jₛ × Jₛ) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓₛ x.2) : ℂ))
      (∀ p (x y : Iₛ), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : Hₛ, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hKL : MemLp (K (path L)) 2 ((ν(s) : Measure Jₛ).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hKL.toLp (K (path L)))).val) ∧
      Tendsto (fun L : ℝ ↦ compressedTrace L (C L) -
        ∑' ξ : Hₛ, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      Integrable Dg μ𝔽 ∧
      Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop
        (𝓝 (∫ x, Dg x ∂μ𝔽)) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L)
          (C L)) atTop (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) := by
  classical
  intro ε path N compressedTrace P Dg
  have hLiftGlobal (x : Iₛ) : HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  obtain ⟨hInt, hsharp⟩ := sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le φ hφ hPic hRam
    hOutside hB hS f hLiftGlobal hα hs' hK U hU hBorel
  obtain ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hPolar⟩ :=
    exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar φ hPic hRam
      hOutside Φ f hLift hShared angular hΦ τ hτ D hD hSharp hs
  exact ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hInt, actualComparison_transfer hLim hsharp, hPolar⟩

set_option maxHeartbeats 400000 in
/-- Paper: §12.3, p. 514, Theorem 12.4.1.1, pp. 514–519, and Theorem 12.5.1.1, pp. 519–520.
Under the support bound of p. 520 the omitted-place term of the correction vanishes
(`sLocalTrace_omittedOrbitalTerms_eq_zero`), so the normalized, pole-subtracted full-band traces
of the actual operators of `sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction` tend
along `(L, √L)` to `G − Σ loss(α)`, `G` the global geometric diagonal at width `α > 0` and global
order `s' ≥ 3`. Hence the comparison printed on p. 520 for these operators (the limit is `G`)
holds at `α` exactly when the lost Mellin terms sum to zero. For every norm section `τC` of the
idele class group such that no completed Hecke L-function of a character trivial on `τC` vanishes
on the edges `|Re s − 1/2| = α`, this is exactly the conclusion of `traceFormula_exteriorZeros` for
this test at `α`: the exterior-zero terms sum to zero (`hasSum_exteriorZeros_stripLoss`).
Reconstruction: Section 12.3 is not written (footnote 1, p. 514); this is the comparison p. 520
needs, made exact for the actual operators.
Deviation: Those of `sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction`. -/
theorem sLocalCompressedTrace_tendsto_globalDiagonal_iff_exteriorZeros
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport Jₛ) (f : BruhatCompactSupport Iₛ)
    (hLift : ∀ x : Iₛ, HasSum (fun ξ : Hₛ ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : Iₛ, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : Jₛ) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set Iₛ) (hD : IsFundamentalDomain Hₛ D μₛ)
    (hSharp : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : Hₛ ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : Hₛ, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    {s : ℝ} (hs : 0 ≤ s)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    {α s' : ℝ} (hα : 0 < α) (hs' : 3 ≤ s') (hK : stripK(hα.le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : Jₛ) : ℝ := (Qₛ q).val
    let compressedTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let shift (b t : ℝ) := (b : ℂ) + (t : ℂ) * Complex.I
    let order (z : PontryaginDual C₁ × ℝ × ℝ) :=
      meromorphicOrderAt (continuedCompletedHeckeL (χ z.1)) (shift (1 / 2 + z.2.1) z.2.2)
    let retained (β : ℝ) := {z | z.2.1 ∈ Icc (-β) β ∧ 0 < order z}.indicator (fun z ↦
      (spectralStripMultiplicity β s' z.2.1 (order z).untop₀.toNat : ℂ) *
        modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩
          μ𝔽 φ.val (ideleClassNormTwist (χ z.1) (shift z.2.1 z.2.2)))
    let loss := fun z ↦ retained (1 / 2) z - retained α z
    let P := (∫ g : Iₛ, f.val g * rootS(g) ∂μₛ) + ∫ g : Iₛ, f.val g / rootS(g) ∂μₛ
    let G := ∫ x, diag(hα.le, hs', φ, hK, U) x ∂μ𝔽
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ℝ × ℝ → Jₛ → Jₛ → ℂ)
      (C : ℝ → nuclearEndomorphisms W(s)),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : Jₛ) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (p : ℝ × ℝ) (x : Jₛ × Jₛ) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓₛ x.2) : ℂ))
      (∀ p (x y : Iₛ), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : Hₛ, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hKL : MemLp (K (path L)) 2 ((ν(s) : Measure Jₛ).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hKL.toLp (K (path L)))).val) ∧
      Tendsto (fun L : ℝ ↦ compressedTrace L (C L) -
        ∑' ξ : Hₛ, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      Summable (fun z ↦ ‖loss z‖) ∧
      Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop
        (𝓝 (G - ∑' z, loss z)) ∧
      (Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop (𝓝 G) ↔
        ∑' z, loss z = 0) ∧
      (∀ τC : ℝ≥0ˣ →ₜ* C𝔽, RightInverse τC (ideleClassNorm F) →
        (∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τC t) = 1) →
          ∀ z : ℂ, 0 < ord(ψ, z) → |z.re - 1 / 2| ≠ α) →
        (Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop (𝓝 G) ↔
          HasSum (fun z : exteriorZeros(τC, α) ↦ zeroTerm(φ, z)) 0)) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L)
          (C L)) atTop (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) := by
  classical
  intro ε path N compressedTrace shift order retained loss P G
  obtain ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hsumm, hlim, hPolar⟩ :=
    sLocalCompressedTrace_tendsto_globalDiagonal_sub_correction φ hφ hPic hRam hOutside Φ f hLift
      hShared angular hΦ τ hτ D hD hSharp hs χ hχ hα hs' hK U hU hBorel
  have hom := sLocalTrace_omittedOrbitalTerms_eq_zero (S := S) φ hφ hB hS
  have hlim' : Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop
      (𝓝 (G - ∑' z, loss z)) := by
    have h := hlim
    rw [hom, mul_zero, add_zero] at h
    exact h
  have hiff : Tendsto (fun L : ℝ ↦ volF / volS * (compressedTrace L (C L) - P)) atTop (𝓝 G) ↔
      ∑' z, loss z = 0 := by
    constructor
    · intro h
      exact sub_eq_self.mp (tendsto_nhds_unique hlim' h)
    · intro h
      rw [h, sub_zero] at hlim'
      exact hlim'
  refine ⟨σ, γ, κ, C, hLaw, hRep, hKer, hLim, hsumm, hlim', hiff, fun τC hτC hedge ↦ ?_, hPolar⟩
  have hext := (hasSum_exteriorZeros_stripLoss τC hτC φ χ hχ hα hs₁(hs') hedge).2
  refine hiff.trans ⟨fun h ↦ ?_, fun h ↦ hext.unique h⟩
  rw [h] at hext
  exact hext

end RiemannMasullo
