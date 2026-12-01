module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalPolarTraceLimitOrder
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_SharpOrbitalDiagonal
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport

/-!
# Step (c) of p. 520 on the full band and on the polar-free level, for every number field

The proof of Theorem 12.5.1.1 (p. 520) identifies the integral of the S-local part `k_S` of the
global geometric kernel with the S-local trace of Theorem 12.4.1.1 less the two polar Mellin
values `M(φ)(|·|^(1/2)) + M(φ)(|·|^(-1/2))`. The section that should carry out this comparison,
§12.3 (p. 514), is a heading followed by "Include section." (M25, #7353). The local trace can be
read on two levels, the full band and the polar-free level `sLocalInvariantPWSobolev`, and with
or without the polar values subtracted. This file settles each reading at every width `α ≥ 1/2`,
for every number field `F`, every set `S` as on p. 520 and every Sobolev order `s ≥ 0` of the
local operators.

Write `G` for the integral of the smoothened global diagonal at width `α` and order `s' ≥ 3`,
`P` for the two S-idelic polar moments of the lift, `c = volF / volS` and
`k(t)` for the angular average of the periodized lift along a norm section.

* `levelTrace_tendsto_globalDiagonal_of_local`: any local traces `t` whose difference from the
  summed sharp masses at radius `R → ∞` tends to `δ` satisfy `c (t - P) → G + c δ`. This is
  main's `sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le` along `R`; it generalises
  `ratLevel_tendsto_globalDiagonal_of_local` of #7858 from `ℚ` with no finite place to every `F`
  and `S`.
* `sLocalPolarMoments_eq_angularAverage_max_add_min`: `P = ∫ k(t) e^{|t|/2} dt +
  ∫ k(t) e^{-|t|/2} dt`. The polar-free level removes the second term only
  (`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`, #7884).
* `polarFreeLevel_readings_of_local`: for traces on the full band and on the polar-free level
  related as the polar conjunct of #7884 relates them, the five readings
  - full band, both polar values subtracted: `→ G` (step (c), corrected);
  - full band, nothing subtracted: `→ G + c P`;
  - polar-free level, nothing subtracted: `→ G + c ∫ k(t) e^{|t|/2} dt` (the reading of #7858);
  - polar-free level, both polar values subtracted: `→ G - c ∫ k(t) e^{-|t|/2} dt`;
  - polar-free level, the value it leaves subtracted: `→ G`.
* `polarFreeLevel_not_tendsto_globalDiagonal_of_local`: for a lift with nonnegative real part,
  positive somewhere, the two polar-free readings and the uncorrected full-band reading fail.
* `exists_sLocalTrace_sqrtPath_levelReadings`: the readings for the actual nuclear operators of
  #7884 at every order `s ≥ 0`, along `(L, √L)`. On the polar-free level the traces also miss the
  summed sharp masses by `-∫ k(t) e^{-|t|/2} dt`, so Theorem 12.4.1.1 fails there by that term.
* `fullBand_readings_iff_of_correction`, `polarFreeLevel_readings_iff_of_correction`: at any width,
  if the full band with both polar values subtracted tends to `G - E`, as the §12.3 comparison with
  its correction term `E` gives (`sLocalTrace_tendsto_globalDiagonal_iff_sharp_correction`, #7783),
  then each reading holds exactly when `E` equals that reading's offset. The two readings that hold
  at widths at least one half are the two with offset zero.

The operators are those of #7884, which assume the small-radius sharp bound `hSharp`, a single
angular type and the square-root path. Nothing here uses #7783: below width one half the
correction `E` is an input.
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
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "volS" => (((sLocalNormOneQuotientMeasure F S) univ).toReal : ℂ)
local notation "volF" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "normR(" g ")" => (((ideleClassNorm F g).val : ℝ))
local notation "normS(" g ")" => (((sIdeleNorm F S g).val : ℝ))
local notation "rootS(" g ")" => (Real.sqrt (((sIdeleNorm F S g).val : ℝ)) : ℂ)
local notation "classAtS(" g ")" => (QuotientGroup.mk (sIdeleInsertion F S g) : C𝔽)
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "polarMoments(" f ")" =>
  ((∫ g : I, (f : BruhatCompactSupport I).val g * rootS(g) ∂μI) +
    ∫ g : I, (f : BruhatCompactSupport I).val g / rootS(g) ∂μI)
local notation "angularAvg(" Φ ", " τ ", " x ")" =>
  (∫ h : J₁, (Φ : BruhatCompactSupport J).val (h.val * QuotientGroup.mk (τ (expLog x))) ∂η)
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

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSpectralQuotientPolynormableSec3 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instSIdeleT2Sec4
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

/-! ### Volumes and the S-local unfolding -/

section Unfolding

/-- The norm-one S-idele quotient has positive finite mass. A copy of the private
`traceComparison_volume_ne_zero` of `Ch12_TraceGeometric/Sec5_SharpOrbitalDiagonal.lean`. -/
private theorem polarFreeLevel_volS_ne_zero : (volS : ℂ) ≠ 0 := by
  let G := (sIdeleQuotientNorm F S).ker
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let μ := sLocalNormOneQuotientMeasure F S
  have : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
  · exact isOpen_univ.measure_ne_zero μ univ_nonempty
  · exact measure_ne_top μ univ

/-- The norm-one idele classes have positive Tamagawa mass. A copy of
`Isolated.levelGlobal_normOneVolume_pos` of #7858 (`Sec5_RationalLevelGlobal.lean`). -/
private theorem polarFreeLevel_volF_pos :
    0 < ((normOneIdeleClassTamagawaMeasure F) univ).toReal := by
  rw [normOneIdeleClassTamagawaMeasure_volume]
  have := NumberField.classNumber_pos F
  have := NumberField.Units.regulator_pos F
  have := NumberField.Units.torsionOrder_pos F
  have := Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  exact ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- The normalization `volF / volS` of p. 520 is a positive real number. -/
private theorem polarFreeLevel_ratio_pos :
    0 < ((normOneIdeleClassTamagawaMeasure F) univ).toReal /
      ((sLocalNormOneQuotientMeasure F S) univ).toReal := by
  refine div_pos polarFreeLevel_volF_pos ?_
  have h : ((sLocalNormOneQuotientMeasure F S) univ).toReal ≠ 0 := by
    have := polarFreeLevel_volS_ne_zero (F := F) (S := S)
    exact_mod_cast this
  exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)

/-- A continuous weight on the S-idele quotient pairs with the periodized lift by integrating
upstairs. A copy of the private `sLocalTraceLift_weighted_integral` of
`Ch12_TraceGeometric/Sec4.lean`. -/
private theorem polarFreeLevel_weighted_integral
    (f : BruhatCompactSupport I) (φJ w : J → ℂ) (hw : Continuous w)
    (hLift : ∀ g : I, HasSum (fun ξ : H ↦ f.val (ξ.val * g)) (φJ (QuotientGroup.mk g))) :
    Integrable (fun q ↦ φJ q * w q) μJ ∧
      (∫ g : I, f.val g * w (QuotientGroup.mk g) ∂μI) = ∫ q, φJ q * w q ∂μJ := by
  let : BorelSpace I := sIdeleGroup_borelSpace
  let : LocallyCompactSpace I := (sIdeleGroup_description F S).2.2.1
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology I := (sIdeleGroup_description F S).1.secondCountableTopology
  let : (μI).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let : (μI).Regular := sMultiplicativeTamagawaMeasure_regular
  let : DiscreteTopology H := discreteTopology_sProjectedDiagonal
  let : Countable H := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let : (Measure.count : Measure H).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let : (Measure.count : Measure H).Regular := count_regular_of_discreteTopology
  let B (g : I) := f.val g * w (QuotientGroup.mk g)
  have hf : Continuous f.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 f.property.1)
  have hB : Integrable B μI :=
    (hf.mul (hw.comp continuous_quotient_mk')).integrable_of_hasCompactSupport
      (HasCompactSupport.mono f.property.2 fun g hg h0 ↦ hg (by simp [h0]))
  have hW := weilQuotientIntegral_L1 H isClosed_sProjectedDiagonal μI Measure.count μJ
    sLocalQuotientTamagawaMeasure_isWeil hB
  have he : lcaCosetIntegral H Measure.count B =ᵐ[μJ] fun q ↦ φJ q * w q := by
    filter_upwards [hW.1] with q hi
    have hq : (QuotientGroup.mk q.out : J) = q := QuotientGroup.out_eq' q
    calc
      lcaCosetIntegral H Measure.count B q = ∑' ξ : H, B (q.out * ξ.val) := by
        simpa only [lcaCosetIntegral, count_real_singleton, one_smul] using integral_countable hi
      _ = ∑' ξ : H, f.val (ξ.val * q.out) * w q := by
        apply tsum_congr
        intro ξ
        have hclass : (QuotientGroup.mk (q.out * ξ.val) : J) = q :=
          (QuotientGroup.mk_mul_of_mem q.out ξ.property).trans hq
        dsimp only [B]
        rw [hclass, mul_comm q.out]
      _ = φJ q * w q := by simpa only [hq] using ((hLift q.out).mul_right (w q)).tsum_eq
  exact ⟨hW.2.1.congr he, hW.2.2.trans (integral_congr_ae he)⟩

/-- The exponential chart of `#7884` agrees with the one that defines `dt/t`. -/
private theorem polarFreeLevel_expLog_eq (x : ℝ) :
    positiveRealLogEquiv.symm (Multiplicative.ofAdd x) =
      Units.mk0 (Real.toNNReal (Real.exp x)) (by positivity) := by
  apply positiveRealLogEquiv.injective
  rw [positiveRealLogEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  rw [positiveRealLogEquiv_apply]
  change x = Real.log ((Real.exp x).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (Real.exp_pos x).le, Real.log_exp]

/-- Paper: (3.3.1.5), p. 129, and (12.4.1.4), p. 515.
Integrating a compact S-idelic lift against a continuous function `w` of its logarithmic norm is
integrating the angular average `k(x)` of its periodization `Φ`, taken along a norm section `τ`,
against `w` on the line: `∫ f(g) w(log |g|) dg = ∫ k(x) w(x) dx`. The second integrand is
integrable. -/
theorem integral_sLocalLift_mul_logNorm_eq_angularAverage
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S)) (w : ℝ → ℂ) (hw : Continuous w) :
    Integrable (fun x : ℝ ↦ angularAvg(Φ, τ, x) * w x) ∧
      (∫ g : I, f.val g * w (Real.log normS(g)) ∂μI) =
        ∫ x : ℝ, angularAvg(Φ, τ, x) * w x := by
  classical
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : (η).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  have hℓ : Continuous (ℓ : J → ℝ) := by
    have hN : Continuous (fun q : J ↦ ((Q q).val : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp (Q).continuous)
    exact hN.log fun q ↦ (NNReal.coe_pos.mpr (Units.zero_lt (Q q))).ne'
  let Wq : J → ℂ := fun q ↦ w (ℓ q)
  have hWq : Continuous Wq := hw.comp hℓ
  obtain ⟨hInt, hEq⟩ := polarFreeLevel_weighted_integral f Φ.val Wq hWq hLift
  let p : J₁ × ℝ → J := fun z ↦
    z.1.val * (QuotientGroup.mk (τ (Units.mk0 (Real.toNNReal (Real.exp z.2)) (by positivity))) : J)
  have hp : MeasurePreserving p ((η).prod volume) μJ := Isolated.levelPolarTransport_logProduct τ hτ
  let Ψ : J → ℂ := fun q ↦ Φ.val q * Wq q
  have hΨp : Integrable (Ψ ∘ p) ((η).prod volume) := hp.integrable_comp_of_integrable hInt
  have hℓp (z : J₁ × ℝ) : ℓ (p z) = z.2 := by
    change Real.log ((sIdeleQuotientNorm F S
      (z.1.val * QuotientGroup.mk (τ (Units.mk0 (Real.toNNReal (Real.exp z.2)) _)))).val : ℝ) = z.2
    rw [map_mul, MonoidHom.mem_ker.mp z.1.property, one_mul, sIdeleQuotientNorm_mk, hτ]
    change Real.log ((Real.exp z.2).toNNReal : ℝ) = z.2
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
  have hΨeq (z : J₁ × ℝ) : (Ψ ∘ p) z =
      Φ.val (z.1.val * QuotientGroup.mk (τ (expLog z.2))) * w z.2 := by
    change Φ.val (p z) * w (ℓ (p z)) = Φ.val (z.1.val * QuotientGroup.mk
      (τ (positiveRealLogEquiv.symm (Multiplicative.ofAdd z.2)))) * w z.2
    rw [hℓp, polarFreeLevel_expLog_eq]
  have hinner (x : ℝ) : (∫ h : J₁, (Ψ ∘ p) (h, x) ∂η) = angularAvg(Φ, τ, x) * w x := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun h ↦ hΨeq (h, x))
  have hprod : (∫ q, Ψ q ∂μJ) = ∫ x : ℝ, ∫ h : J₁, (Ψ ∘ p) (h, x) ∂η := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact hInt.aestronglyMeasurable)]
    exact integral_prod_symm _ hΨp
  refine ⟨?_, ?_⟩
  · have h := hΨp.integral_prod_right
    simpa only [hinner] using h
  · calc (∫ g : I, f.val g * w (Real.log normS(g)) ∂μI)
          = ∫ g : I, f.val g * Wq (QuotientGroup.mk g) ∂μI := rfl
      _ = ∫ q, Ψ q ∂μJ := hEq
      _ = ∫ x : ℝ, angularAvg(Φ, τ, x) * w x := by
        rw [hprod]
        exact integral_congr_ae (ae_of_all _ hinner)

/-- Paper: (12.4.1.4), p. 515, and the two polar Mellin values of p. 520.
The two S-idelic polar moments of the lift are the integrals of the angular average `k` against
`e^{|t|/2}` and against `e^{-|t|/2}`:
`∫ f(g) |g|^{1/2} dg + ∫ f(g) |g|^{-1/2} dg = ∫ k(t) e^{|t|/2} dt + ∫ k(t) e^{-|t|/2} dt`.
The polar-free level of #7884 removes the second term. -/
theorem sLocalPolarMoments_eq_angularAverage_max_add_min
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S)) :
    polarMoments(f) =
      (∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (|t| / 2) : ℂ)) +
        ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ) := by
  have hc (a : ℝ) : Continuous (fun t : ℝ ↦ (Real.exp (a * t) : ℂ)) := by fun_prop
  have hca (a : ℝ) : Continuous (fun t : ℝ ↦ (Real.exp (a * |t|) : ℂ)) := by fun_prop
  have hu := integral_sLocalLift_mul_logNorm_eq_angularAverage Φ f hLift τ hτ _ (hc (1 / 2))
  have hv := integral_sLocalLift_mul_logNorm_eq_angularAverage Φ f hLift τ hτ _ (hc (-(1 / 2)))
  have hU := integral_sLocalLift_mul_logNorm_eq_angularAverage Φ f hLift τ hτ _ (hca (1 / 2))
  have hV := integral_sLocalLift_mul_logNorm_eq_angularAverage Φ f hLift τ hτ _ (hca (-(1 / 2)))
  have hi₁ : Integrable (fun t : ℝ ↦ angularAvg(Φ, τ, t) * (Real.exp (1 / 2 * t) : ℂ)) := hu.1
  have hi₂ : Integrable (fun t : ℝ ↦ angularAvg(Φ, τ, t) * (Real.exp (-(1 / 2) * t) : ℂ)) :=
    hv.1
  have hi₃ : Integrable (fun t : ℝ ↦ angularAvg(Φ, τ, t) * (Real.exp (1 / 2 * |t|) : ℂ)) := hU.1
  have hi₄ : Integrable (fun t : ℝ ↦ angularAvg(Φ, τ, t) * (Real.exp (-(1 / 2) * |t|) : ℂ)) :=
    hV.1
  have he₁ : (∫ g : I, f.val g * (Real.exp (1 / 2 * Real.log normS(g)) : ℂ) ∂μI) =
      ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (1 / 2 * t) : ℂ) := hu.2
  have he₂ : (∫ g : I, f.val g * (Real.exp (-(1 / 2) * Real.log normS(g)) : ℂ) ∂μI) =
      ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-(1 / 2) * t) : ℂ) := hv.2
  have hpos (g : I) : 0 < normS(g) := NNReal.coe_pos.mpr (Units.zero_lt (sIdeleNorm F S g))
  have hroot (g : I) : rootS(g) = (Real.exp (1 / 2 * Real.log normS(g)) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos g), mul_comm]
  have hinv (g : I) : (f.val g / rootS(g)) =
      f.val g * (Real.exp (-(1 / 2) * Real.log normS(g)) : ℂ) := by
    rw [hroot, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_mul]
  have hA : (∫ g : I, f.val g * rootS(g) ∂μI) =
      ∫ g : I, f.val g * (Real.exp (1 / 2 * Real.log normS(g)) : ℂ) ∂μI :=
    integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; rw [hroot])
  have hB : (∫ g : I, f.val g / rootS(g) ∂μI) =
      ∫ g : I, f.val g * (Real.exp (-(1 / 2) * Real.log normS(g)) : ℂ) ∂μI :=
    integral_congr_ae (ae_of_all _ fun g ↦ by dsimp only; rw [hinv])
  have hU' : (∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (|t| / 2) : ℂ)) =
      ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (1 / 2 * |t|) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [show |t| / 2 = 1 / 2 * |t| by ring])
  have hV' : (∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ)) =
      ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-(1 / 2) * |t|) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun t ↦ by
      simp only [show -|t| / 2 = -(1 / 2) * |t| by ring])
  rw [hA, hB, he₁, he₂, hU', hV', ← integral_add hi₁ hi₂, ← integral_add hi₃ hi₄]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [← mul_add]
  congr 1
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, show 1 / 2 * -t = -(1 / 2) * t by ring,
      show -(1 / 2) * -t = 1 / 2 * t by ring, add_comm]

/-- For a lift with nonnegative real part, positive somewhere, the integral of its angular
average against a positive continuous weight on the line has positive real part. -/
theorem re_integral_angularAverage_mul_pos
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (hf : ∀ g, 0 ≤ (f.val g).re) {g₀ : I} (hg₀ : 0 < (f.val g₀).re)
    (w : ℝ → ℝ) (hw : Continuous w) (hwpos : ∀ x, 0 < w x) :
    0 < (∫ t : ℝ, angularAvg(Φ, τ, t) * (w t : ℂ)).re := by
  let : BorelSpace I := sIdeleGroup_borelSpace
  let : LocallyCompactSpace I := (sIdeleGroup_description F S).2.2.1
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology I := (sIdeleGroup_description F S).1.secondCountableTopology
  let : (μI).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  have he : (∫ g : I, f.val g * (w (Real.log normS(g)) : ℂ) ∂μI) =
      ∫ t : ℝ, angularAvg(Φ, τ, t) * (w t : ℂ) :=
    (integral_sLocalLift_mul_logNorm_eq_angularAverage Φ f hLift τ hτ
      (fun t ↦ (w t : ℂ)) (Complex.continuous_ofReal.comp hw)).2
  rw [← he]
  have hf' : Continuous f.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 f.property.1)
  have hN : Continuous (fun g : I ↦ normS(g)) := by
    change Continuous (fun g : I ↦ ((Q (QuotientGroup.mk g)).val : ℝ))
    exact NNReal.continuous_coe.comp (Units.continuous_val.comp
      ((Q).continuous.comp continuous_quotient_mk'))
  have hlogc : Continuous (fun g : I ↦ Real.log normS(g)) :=
    hN.log fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt (sIdeleNorm F S g))).ne'
  have hsupp : HasCompactSupport (fun g : I ↦ f.val g * (w (Real.log normS(g)) : ℂ)) :=
    HasCompactSupport.mono f.property.2 fun g hg h0 ↦ hg (by simp [h0])
  have hint : Integrable (fun g : I ↦ f.val g * (w (Real.log normS(g)) : ℂ)) μI :=
    (hf'.mul (Complex.continuous_ofReal.comp (hw.comp hlogc))).integrable_of_hasCompactSupport
      hsupp
  have hre : (∫ g : I, f.val g * (w (Real.log normS(g)) : ℂ) ∂μI).re =
      ∫ g : I, (f.val g).re * w (Real.log normS(g)) ∂μI := by
    have h := integral_re hint
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal] at h
    exact h.symm
  rw [hre]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := g₀)
    ((Complex.continuous_re.comp hf').mul (hw.comp hlogc))
    (HasCompactSupport.mono f.property.2 fun g hg h0 ↦ hg (by simp [h0]))
    (fun g ↦ mul_nonneg (hf g) (hwpos _).le) (mul_pos hg₀ (hwpos _)).ne'

end Unfolding

/-! ### The readings of step (c) at widths at least one half -/

section Readings

/-- Transport a limit along pointwise equal functions and equal limits. -/
private theorem polarFreeLevel_tendsto_of_eq {ι : Type*} {l : Filter ι} {x y : ι → ℂ} {a b : ℂ}
    (h : Tendsto x l (𝓝 a)) (hxy : ∀ i, x i = y i) (hab : a = b) : Tendsto y l (𝓝 b) :=
  hab ▸ h.congr hxy

/-- For `z` of nonzero real part, `G + (volF / volS) z ≠ G`: the ratio is a positive real. -/
private theorem polarFreeLevel_add_ne_self {G z : ℂ} (hz : z.re ≠ 0) :
    G + volF / volS * z ≠ G := by
  intro h
  have h0 : volF / volS * z = 0 := by linear_combination h
  have hc : (volF / volS : ℂ) = ((((normOneIdeleClassTamagawaMeasure F) univ).toReal /
      ((sLocalNormOneQuotientMeasure F S) univ).toReal : ℝ) : ℂ) := by
    push_cast
    rfl
  have hre := congrArg Complex.re h0
  rw [hc, Complex.re_ofReal_mul, Complex.zero_re] at hre
  exact mul_ne_zero (polarFreeLevel_ratio_pos (F := F) (S := S)).ne' hz hre

/-- Paper: Theorem 12.4.1.1, pp. 514–519, and the proof of Theorem 12.5.1.1, step (c), p. 520,
at a width `α ≥ 1/2`.
Reconstruction: let `t` be local traces along a filter whose difference from the summed sharp
orbital masses at radius `R → ∞` tends to `δ`. Then `volF / volS` times `t` less the two
S-idelic polar moments tends to the integral of the smoothened global diagonal plus
`volF / volS · δ`. With `δ = 0` this is step (c) as p. 520 states it, for any level whose traces
follow the sharp masses. The proof is `sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le`
along `R`. This generalises `Isolated.ratLevel_tendsto_globalDiagonal_of_local` of #7858 from `ℚ`
with no finite place to every number field and every set of places meeting the support condition
of p. 520, and from the radii `L Y` to any radii tending to infinity along any filter. -/
theorem levelTrace_tendsto_globalDiagonal_of_local
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
    (f : BruhatCompactSupport I)
    (hLift : ∀ g : I, HasSum (fun ξ : H ↦ f.val (ξ.val * g)) (φ.val (classAtS(g))))
    {α s' : ℝ} (hα : 1 / 2 ≤ α) (hs' : 3 ≤ s')
    (hK : stripK((one_half_pos.trans_le hα).le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR : Tendsto R l atTop) {t : ι → ℂ} {δ : ℂ}
    (ht : Tendsto (fun i ↦ t i - ∑' ξ : H, sLocalTraceSharpMass f ξ (R i)) l (𝓝 δ)) :
    Tendsto (fun i ↦ volF / volS * (t i - polarMoments(f))) l
      (𝓝 ((∫ x, diag((one_half_pos.trans_le hα).le, hs', φ, hK, U) x ∂μ𝔽) +
        volF / volS * δ)) := by
  have h := sLocalTraceSharpMass_tendsto_globalDiagonal_of_half_le φ hφ hPic hRam hOutside hB hS f
    hLift hα hs' hK U hU hBorel
  dsimp only at h
  obtain ⟨-, hglob⟩ := h
  refine ((hglob.comp hR).add (ht.const_mul (volF / volS))).congr fun i ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- Paper: Theorem 12.4.1.1, pp. 514–519, and the proof of Theorem 12.5.1.1, step (c), p. 520,
at a width `α ≥ 1/2`.
Reconstruction: the readings of step (c) for local traces `tFull` on the full band and `tPf` on
the polar-free level, related as #7884 relates them: `tFull` follows the summed sharp masses at
radius `R → ∞`, and `tFull - tPf` tends to `∫ k(t) e^{-|t|/2} dt`, where `k` is the angular
average of the periodized lift along the norm section `τ`. Write `G` for the integral of the
smoothened global diagonal, `P` for the two S-idelic polar moments and `c = volF / volS`. Then
`P = ∫ k(t) e^{|t|/2} dt + ∫ k(t) e^{-|t|/2} dt`, and:
* full band, both polar values subtracted: `c (tFull - P) → G`;
* full band, nothing subtracted: `c tFull → G + c P`;
* polar-free level, nothing subtracted: `c tPf → G + c ∫ k(t) e^{|t|/2} dt`;
* polar-free level, both polar values subtracted: `c (tPf - P) → G - c ∫ k(t) e^{-|t|/2} dt`;
* polar-free level, the polar value it leaves subtracted: `c (tPf - ∫ k(t) e^{|t|/2} dt) → G`.

The polar-free level removes `∫ k(t) e^{-|t|/2} dt` and leaves `∫ k(t) e^{|t|/2} dt`. -/
theorem polarFreeLevel_readings_of_local
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    {α s' : ℝ} (hα : 1 / 2 ≤ α) (hs' : 3 ≤ s')
    (hK : stripK((one_half_pos.trans_le hα).le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR : Tendsto R l atTop) {tFull tPf : ι → ℂ}
    (hFull : Tendsto (fun i ↦ tFull i - ∑' ξ : H, sLocalTraceSharpMass f ξ (R i)) l (𝓝 0))
    (hPolar : Tendsto (fun i ↦ tFull i - tPf i) l
      (𝓝 (∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ)))) :
    let G := ∫ x, diag((one_half_pos.trans_le hα).le, hs', φ, hK, U) x ∂μ𝔽
    let P := polarMoments(f)
    let upper := ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (|t| / 2) : ℂ)
    let lower := ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ)
    P = upper + lower ∧
      Tendsto (fun i ↦ volF / volS * (tFull i - P)) l (𝓝 G) ∧
      Tendsto (fun i ↦ volF / volS * tFull i) l (𝓝 (G + volF / volS * P)) ∧
      Tendsto (fun i ↦ volF / volS * tPf i) l (𝓝 (G + volF / volS * upper)) ∧
      Tendsto (fun i ↦ volF / volS * (tPf i - P)) l (𝓝 (G - volF / volS * lower)) ∧
      Tendsto (fun i ↦ volF / volS * (tPf i - upper)) l (𝓝 G) := by
  intro G P upper lower
  have hLiftG (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (φ.val (classAtS(x))) := by
    rw [← hShared x]
    exact hLift x
  have hP : P = upper + lower := sLocalPolarMoments_eq_angularAverage_max_add_min Φ f hLift τ hτ
  have h1 : Tendsto (fun i ↦ volF / volS * (tFull i - P)) l (𝓝 (G + volF / volS * 0)) :=
    levelTrace_tendsto_globalDiagonal_of_local φ hφ hPic hRam hOutside hB hS f hLiftG hα
      hs' hK U hU hBorel hR hFull
  have hPf : Tendsto (fun i ↦ tPf i - ∑' ξ : H, sLocalTraceSharpMass f ξ (R i)) l
      (𝓝 (0 - lower)) :=
    (hFull.sub hPolar).congr fun i ↦ by ring
  have h2 : Tendsto (fun i ↦ volF / volS * (tPf i - P)) l
      (𝓝 (G + volF / volS * (0 - lower))) :=
    levelTrace_tendsto_globalDiagonal_of_local φ hφ hPic hRam hOutside hB hS f hLiftG hα
      hs' hK U hU hBorel hR hPf
  refine ⟨hP, polarFreeLevel_tendsto_of_eq h1 (fun i ↦ rfl) (by ring),
    polarFreeLevel_tendsto_of_eq (h1.add_const (volF / volS * P)) (fun i ↦ by ring) (by ring),
    polarFreeLevel_tendsto_of_eq (h2.add_const (volF / volS * P)) (fun i ↦ by ring)
      (by rw [hP]; ring),
    polarFreeLevel_tendsto_of_eq h2 (fun i ↦ rfl) (by ring),
    polarFreeLevel_tendsto_of_eq (h2.add_const (volF / volS * lower)) (fun i ↦ by rw [hP]; ring)
      (by ring)⟩

/-- Paper: the proof of Theorem 12.5.1.1, step (c), p. 520, at a width `α ≥ 1/2`.
Reconstruction: for a lift with nonnegative real part, positive somewhere, and traces as in
`polarFreeLevel_readings_of_local` along a nontrivial filter, three readings of step (c) fail:
the polar-free level with nothing subtracted (the reading tested by #7858 for `ℚ`), the
polar-free level with both polar values subtracted, and the full band with nothing subtracted.
Each limit differs from the global diagonal by `volF / volS` times an integral of positive real
part. This generalises `Isolated.ratLevel_not_tendsto_globalDiagonal` of #7858 to every number
field and every set of places meeting the support condition of p. 520. -/
theorem polarFreeLevel_not_tendsto_globalDiagonal_of_local
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (hf : ∀ g, 0 ≤ (f.val g).re) {g₀ : I} (hg₀ : 0 < (f.val g₀).re)
    {α s' : ℝ} (hα : 1 / 2 ≤ α) (hs' : 3 ≤ s')
    (hK : stripK((one_half_pos.trans_le hα).le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    {ι : Type*} {l : Filter ι} [l.NeBot] {R : ι → ℝ} (hR : Tendsto R l atTop)
    {tFull tPf : ι → ℂ}
    (hFull : Tendsto (fun i ↦ tFull i - ∑' ξ : H, sLocalTraceSharpMass f ξ (R i)) l (𝓝 0))
    (hPolar : Tendsto (fun i ↦ tFull i - tPf i) l
      (𝓝 (∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ)))) :
    let G := ∫ x, diag((one_half_pos.trans_le hα).le, hs', φ, hK, U) x ∂μ𝔽
    ¬ Tendsto (fun i ↦ volF / volS * tPf i) l (𝓝 G) ∧
      ¬ Tendsto (fun i ↦ volF / volS * (tPf i - polarMoments(f))) l (𝓝 G) ∧
      ¬ Tendsto (fun i ↦ volF / volS * tFull i) l (𝓝 G) := by
  intro G
  obtain ⟨hP, -, hfull, hpf, hpfP, -⟩ := polarFreeLevel_readings_of_local φ hφ hPic hRam hOutside
    hB hS Φ f hLift hShared τ hτ hα hs' hK U hU hBorel hR hFull hPolar
  have hup := re_integral_angularAverage_mul_pos Φ f hLift τ hτ hf hg₀ (fun t ↦ Real.exp (|t| / 2))
    (by fun_prop) fun _ ↦ Real.exp_pos _
  have hlo := re_integral_angularAverage_mul_pos Φ f hLift τ hτ hf hg₀
    (fun t ↦ Real.exp (-|t| / 2)) (by fun_prop) fun _ ↦ Real.exp_pos _
  have hPre : 0 < (polarMoments(f)).re := by
    rw [hP, Complex.add_re]
    exact add_pos hup hlo
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact polarFreeLevel_add_ne_self (F := F) (S := S) hup.ne' (tendsto_nhds_unique hpf h)
  · have he := tendsto_nhds_unique hpfP h
    refine polarFreeLevel_add_ne_self (F := F) (S := S) (G := G)
      (z := -∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ)) ?_ ?_
    · rw [Complex.neg_re]
      exact (neg_neg_of_pos hlo).ne
    · linear_combination he
  · exact polarFreeLevel_add_ne_self (F := F) (S := S) hPre.ne' (tendsto_nhds_unique hfull h)

end Readings

/-! ### The readings at any width, given the correction of §12.3 -/

section AnyWidth

/-- A quantity tending to `G - E + δ` tends to `G` exactly when `E = δ`. -/
private theorem polarFreeLevel_tendsto_iff_eq {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℂ}
    {G E δ : ℂ} (hx : Tendsto x l (𝓝 (G - E + δ))) : Tendsto x l (𝓝 G) ↔ E = δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := tendsto_nhds_unique hx h
    linear_combination -this
  · rw [h, sub_add_cancel] at hx
    exact hx

/-- Paper: §12.3, p. 514, and the proof of Theorem 12.5.1.1, step (c), p. 520, at any width.
Reconstruction: suppose the full band with both polar values subtracted, normalized by
`volF / volS`, tends to `G - E` along a nontrivial filter, as the §12.3 comparison with its
correction term gives for the actual operators (`E` the Mellin terms of the zeros lost from the
strip and of the omitted places; `E = 0` at widths at least one half under the support condition
of p. 520). Then the full-band reading of step (c) with both polar values subtracted holds exactly
when `E = 0`, and the full-band reading with nothing subtracted exactly when `E = (volF / volS) P`,
`P` the two S-idelic polar moments. -/
theorem fullBand_readings_iff_of_correction (f : BruhatCompactSupport I)
    {ι : Type*} {l : Filter ι} [l.NeBot] {tFull : ι → ℂ} {G E : ℂ}
    (hFullP : Tendsto (fun i ↦ volF / volS * (tFull i - polarMoments(f))) l (𝓝 (G - E))) :
    (Tendsto (fun i ↦ volF / volS * (tFull i - polarMoments(f))) l (𝓝 G) ↔ E = 0) ∧
      (Tendsto (fun i ↦ volF / volS * tFull i) l (𝓝 G) ↔ E = volF / volS * polarMoments(f)) := by
  exact ⟨polarFreeLevel_tendsto_iff_eq (polarFreeLevel_tendsto_of_eq hFullP (fun i ↦ rfl)
      (by ring)),
    polarFreeLevel_tendsto_iff_eq (polarFreeLevel_tendsto_of_eq
      (hFullP.add_const (volF / volS * polarMoments(f))) (fun i ↦ by ring) rfl)⟩

/-- Paper: §12.3, p. 514, and the proof of Theorem 12.5.1.1, step (c), p. 520, at any width.
Reconstruction: with the full-band limit `G - E` of `fullBand_readings_iff_of_correction`, let the
polar-free traces differ from the full-band traces by a quantity tending to
`∫ k(t) e^{-|t|/2} dt`, as in #7884. Then each polar-free reading of step (c) holds exactly when
`E` equals its offset (`c = volF / volS`):
* nothing subtracted: `E = c ∫ k(t) e^{|t|/2} dt`;
* both polar values subtracted: `E = -c ∫ k(t) e^{-|t|/2} dt`;
* the polar value the level leaves subtracted: `E = 0`. -/
theorem polarFreeLevel_readings_iff_of_correction
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    {ι : Type*} {l : Filter ι} [l.NeBot] {tFull tPf : ι → ℂ} {G E : ℂ}
    (hFullP : Tendsto (fun i ↦ volF / volS * (tFull i - polarMoments(f))) l (𝓝 (G - E)))
    (hPolar : Tendsto (fun i ↦ tFull i - tPf i) l
      (𝓝 (∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ)))) :
    let upper := ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (|t| / 2) : ℂ)
    let lower := ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ)
    (Tendsto (fun i ↦ volF / volS * tPf i) l (𝓝 G) ↔ E = volF / volS * upper) ∧
      (Tendsto (fun i ↦ volF / volS * (tPf i - polarMoments(f))) l (𝓝 G) ↔
        E = -(volF / volS * lower)) ∧
      (Tendsto (fun i ↦ volF / volS * (tPf i - upper)) l (𝓝 G) ↔ E = 0) := by
  intro upper lower
  have hP : polarMoments(f) = upper + lower :=
    sLocalPolarMoments_eq_angularAverage_max_add_min Φ f hLift τ hτ
  have hPolar' : Tendsto (fun i ↦ tFull i - tPf i) l (𝓝 lower) := hPolar
  have hPfP : Tendsto (fun i ↦ volF / volS * (tPf i - polarMoments(f))) l
      (𝓝 (G - E + -(volF / volS * lower))) :=
    polarFreeLevel_tendsto_of_eq (hFullP.sub (hPolar'.const_mul (volF / volS)))
      (fun i ↦ by ring) (by ring)
  exact ⟨polarFreeLevel_tendsto_iff_eq (polarFreeLevel_tendsto_of_eq
      (hPfP.add_const (volF / volS * polarMoments(f))) (fun i ↦ by ring) (by rw [hP]; ring)),
    polarFreeLevel_tendsto_iff_eq hPfP,
    polarFreeLevel_tendsto_iff_eq (polarFreeLevel_tendsto_of_eq
      (hPfP.add_const (volF / volS * lower)) (fun i ↦ by rw [hP]; ring) (by ring))⟩

end AnyWidth

/-! ### The readings for the actual operators of #7884 -/

section ActualOperators

local instance instPolarFreeLevelSIdeleT2 : T2Space I := (sIdeleGroup_description F S).2.1

private theorem polarFreeLevel_sobolevDensity_continuous (s : ℝ) :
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

local instance instPolarFreeLevelSobolevFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (polarFreeLevel_sobolevDensity_continuous (F := F) (S := S) s)
  infer_instance

local instance instPolarFreeLevelSobolevInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (polarFreeLevel_sobolevDensity_continuous (F := F) (S := S) s)
  infer_instance

set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 12.4.1.1, pp. 514–519, and the proof of Theorem 12.5.1.1, step (c), p. 520,
for every number field, every set of places `S` as on p. 520, every Sobolev order `s ≥ 0` of the
local operators and every width `α ≥ 1/2` of the global strip.
Reconstruction: the readings matrix of step (c) for the actual nuclear operators `C L` of #7884
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`), the
integral operators on `W(s)` with kernel `√(N x N y) κ(x, y) / (c_S w_s(ℓ y))`, along the
square-root path. Write `G` for the integral of the smoothened global diagonal at width `α` and
order `s' ≥ 3`, `P` for the two S-idelic polar moments and `c = volF / volS`. On the full band of
radius `√L`:
* with both polar values subtracted, `c (tr - P) → G`: step (c) holds in this form;
* with nothing subtracted, `c tr → G + c P`.

For the trivial angular character, with `k` the angular average of the periodized test along the
section `τ`, the traces on the polar-free level `sLocalInvariantPWSobolev` of radius `√L` miss the
summed sharp masses by `-∫ k(t) e^{-|t|/2} dt`, so Theorem 12.4.1.1 fails on that level by this
term. Moreover `P = ∫ k(t) e^{|t|/2} dt + ∫ k(t) e^{-|t|/2} dt`, and on the polar-free level:
* with nothing subtracted, `c tr → G + c ∫ k(t) e^{|t|/2} dt` (the reading of #7858);
* with both polar values subtracted, `c (tr - P) → G - c ∫ k(t) e^{-|t|/2} dt`;
* with the polar value the level leaves subtracted, `c (tr - ∫ k(t) e^{|t|/2} dt) → G`.

For a lift with nonnegative real part, positive somewhere, the two polar-free readings and the
uncorrected full-band reading fail.
Deviation: The hypotheses of #7884 are kept: a single angular type, the small-radius sharp bound
`hSharp` and the square-root path. The polar-free level is the trivial-character level of
`main`, where it differs from the full band. -/
theorem exists_sLocalTrace_sqrtPath_levelReadings
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (c : C𝔽),
      φ.val (QuotientGroup.mk a.val * c) = φ.val c)
    {B : ℝ} (hB : ∀ g ∈ tsupport φ.val, normR(g) < B ∧ (normR(g))⁻¹ < B)
    (hS : ∀ v : V, v ∉ S → B ≤ (v.asIdeal.absNorm : ℝ))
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
    {s : ℝ} (hs : 0 ≤ s) {α s' : ℝ} (hα : 1 / 2 ≤ α) (hs' : 3 ≤ s')
    (hK : stripK((one_half_pos.trans_le hα).le, hs', φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let fullTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let Vf : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos angular (Real.sqrt L)
      letI : CompleteSpace Vf :=
        (show IsClosed (Vf : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Vf.starProjection C)
    let polarFreeTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let Vp : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (1 : PontryaginDual J₁) (Real.sqrt L)
      letI : CompleteSpace Vp :=
        Isolated.completeSpace_sLocalInvariantPWSobolev (F := F) (S := S) hs halfPos
          (1 : PontryaginDual J₁) (Real.sqrt L)
      hilbertTrace (Isolated.nuclearCompress Vp.starProjection C)
    let G := ∫ x, diag((one_half_pos.trans_le hα).le, hs', φ, hK, U) x ∂μ𝔽
    let P := polarMoments(f)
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
      Tendsto (fun L : ℝ ↦ fullTrace L (C L) -
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      Tendsto (fun L : ℝ ↦ volF / volS * (fullTrace L (C L) - P)) atTop (𝓝 G) ∧
      Tendsto (fun L : ℝ ↦ volF / volS * fullTrace L (C L)) atTop (𝓝 (G + volF / volS * P)) ∧
      ((∀ g, 0 ≤ (f.val g).re) → ∀ g₀ : I, 0 < (f.val g₀).re →
        ¬ Tendsto (fun L : ℝ ↦ volF / volS * fullTrace L (C L)) atTop (𝓝 G)) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = angularAvg(Φ, τ, x)) ∧
        Tendsto (fun L : ℝ ↦ polarFreeTrace L (C L) -
          ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop
          (𝓝 (-∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) ∧
        P = (∫ t, k t * (Real.exp (|t| / 2) : ℂ)) + ∫ t, k t * (Real.exp (-|t| / 2) : ℂ) ∧
        Tendsto (fun L : ℝ ↦ volF / volS * polarFreeTrace L (C L)) atTop
          (𝓝 (G + volF / volS * ∫ t, k t * (Real.exp (|t| / 2) : ℂ))) ∧
        Tendsto (fun L : ℝ ↦ volF / volS * (polarFreeTrace L (C L) - P)) atTop
          (𝓝 (G - volF / volS * ∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) ∧
        Tendsto (fun L : ℝ ↦ volF / volS *
          (polarFreeTrace L (C L) - ∫ t, k t * (Real.exp (|t| / 2) : ℂ))) atTop (𝓝 G) ∧
        ((∀ g, 0 ≤ (f.val g).re) → ∀ g₀ : I, 0 < (f.val g₀).re →
          ¬ Tendsto (fun L : ℝ ↦ volF / volS * polarFreeTrace L (C L)) atTop (𝓝 G) ∧
          ¬ Tendsto (fun L : ℝ ↦ volF / volS * (polarFreeTrace L (C L) - P)) atTop (𝓝 G))) := by
  intro ε path N fullTrace polarFreeTrace G P
  have hLiftG (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (φ.val (classAtS(x))) := by
    rw [← hShared x]
    exact hLift x
  obtain ⟨σ, γ, κ, C, hLaw, hKer, hRep, hL13, hPol⟩ :=
    exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar φ hPic hRam
      hOutside Φ f hLift hShared angular hΦ τ hτ D hD hSharp hs
  have hpath : Tendsto (fun L : ℝ ↦ L * Real.sqrt L) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop
  have hFull : Tendsto (fun L : ℝ ↦ fullTrace L (C L) -
      ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) := hL13
  have h0 : Tendsto (fun L : ℝ ↦ volF / volS * (fullTrace L (C L) - P)) atTop
      (𝓝 (G + volF / volS * 0)) :=
    levelTrace_tendsto_globalDiagonal_of_local φ hφ hPic hRam hOutside hB hS f hLiftG hα
      hs' hK U hU hBorel hpath hFull
  have h1 : Tendsto (fun L : ℝ ↦ volF / volS * (fullTrace L (C L) - P)) atTop (𝓝 G) :=
    polarFreeLevel_tendsto_of_eq h0 (fun L ↦ rfl) (by ring)
  have hfullP : Tendsto (fun L : ℝ ↦ volF / volS * fullTrace L (C L)) atTop
      (𝓝 (G + volF / volS * P)) :=
    polarFreeLevel_tendsto_of_eq (h1.add_const (volF / volS * P)) (fun L ↦ by ring) rfl
  refine ⟨σ, γ, κ, C, hLaw, hKer, hRep, hFull, h1, hfullP, fun hf g₀ hg₀ h ↦ ?_, fun hang ↦ ?_⟩
  · have hup := re_integral_angularAverage_mul_pos Φ f hLift τ hτ hf hg₀
      (fun t ↦ Real.exp (|t| / 2)) (by fun_prop) fun _ ↦ Real.exp_pos _
    have hlo := re_integral_angularAverage_mul_pos Φ f hLift τ hτ hf hg₀
      (fun t ↦ Real.exp (-|t| / 2)) (by fun_prop) fun _ ↦ Real.exp_pos _
    have hPre : 0 < P.re := by
      change 0 < (polarMoments(f)).re
      rw [sLocalPolarMoments_eq_angularAverage_max_add_min Φ f hLift τ hτ, Complex.add_re]
      exact add_pos hup hlo
    exact polarFreeLevel_add_ne_self (F := F) (S := S) hPre.ne' (tendsto_nhds_unique hfullP h)
  · subst hang
    obtain ⟨k, hk, hlim⟩ := hPol rfl
    have hkU : (∫ t, k t * (Real.exp (|t| / 2) : ℂ)) =
        ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (|t| / 2) : ℂ) :=
      integral_congr_ae (ae_of_all _ fun t ↦ by simp only [hk t])
    have hkL : (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)) =
        ∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ) :=
      integral_congr_ae (ae_of_all _ fun t ↦ by simp only [hk t])
    have hlimK : Tendsto (fun L : ℝ ↦ fullTrace L (C L) - polarFreeTrace L (C L)) atTop
        (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ))) := hlim
    have hPolar : Tendsto (fun L : ℝ ↦ fullTrace L (C L) - polarFreeTrace L (C L)) atTop
        (𝓝 (∫ t : ℝ, angularAvg(Φ, τ, t) * (Real.exp (-|t| / 2) : ℂ))) := by
      rw [← hkL]
      exact hlimK
    obtain ⟨hP, -, -, hpf, hpfP, hpfU⟩ := polarFreeLevel_readings_of_local φ hφ hPic hRam
      hOutside hB hS Φ f hLift hShared τ hτ hα hs' hK U hU hBorel hpath hFull hPolar
    refine ⟨k, hk, ?_, ?_, ?_, ?_, ?_, fun hf g₀ hg₀ ↦ ?_⟩
    · have h := hFull.sub hlimK
      rw [zero_sub] at h
      exact h.congr fun L ↦ by ring
    · rw [hkU, hkL]
      exact hP
    · rw [hkU]
      exact hpf
    · rw [hkL]
      exact hpfP
    · rw [hkU]
      exact hpfU
    · obtain ⟨hn1, hn2, -⟩ := polarFreeLevel_not_tendsto_globalDiagonal_of_local φ hφ hPic hRam
        hOutside hB hS Φ f hLift hShared τ hτ hf hg₀ hα hs' hK U hU hBorel hpath hFull hPolar
      exact ⟨hn1, hn2⟩

end ActualOperators

end RiemannMasullo
