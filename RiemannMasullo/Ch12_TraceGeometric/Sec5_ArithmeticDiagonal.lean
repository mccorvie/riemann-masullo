module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_ArithmeticOperator
public import RiemannMasullo.Ch12_TraceGeometric.Sec5
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels
import RiemannMasullo.Ch12_TraceGeometric.Sec1a_ArithmeticDPrime
import RiemannMasullo.Ch12_TraceGeometric.Sec1a_ArithmeticHaarKernel
import RiemannMasullo.Ch12_TraceGeometric.Sec5_ArithmeticBruhatDescent
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Arithmetic descent of the strip geometric diagonal -/

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal InnerProductSpace NumberField.AdeleRing Pointwise

namespace RiemannMasullo

public noncomputable section

set_option quotPrecheck false
set_option maxSynthPendingDepth 8

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ" => SIdeleQuotient F S
local notation "μG" => ideleClassTamagawaMeasure F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "mG" => continuousIdeleClassNorm F
local notation "mJ" => continuousSIdeleQuotientNorm F S
local notation "νG(" a "," b "," s ")" => intervalSobolevMeasure μG (logIdeleClassNorm F) a b s
local notation "νJ(" a "," b "," s ")" => intervalSobolevMeasure μJ (logSIdeleQuotientNorm F S) a b s
local notation "WG(" a "," b "," s ")" => CompactIntervalSobolev μG (logIdeleClassNorm F) a b s
local notation "WJ(" a "," b "," s ")" => CompactIntervalSobolev μJ (logSIdeleQuotientNorm F S) a b s

local notation "AP(" a "," hα "," hs "," φ ")" =>
  (hardySobolevTestAction μG mG _ _ _ (neg_le_self hα) hs φ).comp
    (spectralProjection (F := F) a hα hs)

local notation "dG(" α "," s ")" =>
  fun x : C𝔽 ↦ intervalSobolevDensity (-α) α s (logIdeleClassNorm F x)

local instance instStageGlobalWeightLocallyFinite (α s : ℝ) :
    IsLocallyFiniteMeasure (νG(-α,α,s)) :=
  sobolevKernelWeight_locallyFinite (F := F) α s

local instance instActualLocalWeightLocallyFinite (α s : ℝ) :
    IsLocallyFiniteMeasure (νJ(-α,α,s)) :=
  IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_arithmeticKernelDensityJ (F := F) (S := S) (-α) α s)

local notation "Spec(" a "," hα "," hs "," φ "," hK ")" =>
  (globalStripSpectralKernel (F := F) a hα hs φ hK : C𝔽 × C𝔽 → ℂ)

local notation "Geom(" a "," hα "," hs "," φ "," hK ")" =>
  globalStripGeometricKernel (F := F) a hα hs φ hK

/-- Existence at a class-number-one stage, using the literal Tamagawa measures. -/
theorem nonempty_arithmeticSynchronizedStage
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F))) :
    Nonempty (ArithmeticSynchronizedStage F S) := by
  obtain ⟨q, U, V, hq, hn, hrep, hU, hV, hOpen, hImg, hNorm⟩ :=
    exists_synchronized_arithmetic_DPrimeSequence hPic
  obtain ⟨c, hc, hm, hmass⟩ := map_globalToSemilocalMeasure q hq.surjective hn
  exact ⟨⟨q, hq, hn, hrep, c, hc, hm, hmass, U, V, hU, hV, hOpen, hImg, hNorm⟩⟩

/-- The native synchronized arithmetic stage exists for every sufficiently large S. -/
theorem eventually_nonempty_arithmeticSynchronizedStage (F : Type*) [Field F] [NumberField F] :
    ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 F)) in atTop,
      Nonempty (ArithmeticSynchronizedStage F S) := by
  obtain ⟨T, hT⟩ := eventually_trivial_sIdealClassGroup F
  filter_upwards [eventually_ge_atTop T] with S hS
  exact nonempty_arithmeticSynchronizedStage (hT S hS)

/-- An outside-unit-invariant test descends through an arithmetic stage. -/
theorem exists_arithmeticSynchronizedStage_testDescent
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (φ : BruhatCompactSupport C𝔽)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (x : C𝔽),
      φ.val (QuotientGroup.mk a.val * x) = φ.val x) :
    ∃ (D : ArithmeticSynchronizedStage F S) (φJ : Jₛ → ℂ),
      Continuous φJ ∧ HasCompactSupport φJ ∧ φ.val = φJ ∘ D.quotient := by
  obtain ⟨D⟩ := nonempty_arithmeticSynchronizedStage hPic
  exact ⟨D, globalBruhatTest_descends_arithmeticQuotient hPic D.quotient D.isOpenQuotient
    D.quotient_on_representatives φ hOutside⟩

/-- Normalizing either integral by its norm-one volume cancels the Haar factor
from the integrated diagonal identity. -/
theorem ArithmeticSynchronizedStage.normOneNormalized_eq
    (D : ArithmeticSynchronizedStage F S) {x y : ℂ} (h : x = D.haarFactor • y) :
    (((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ))⁻¹ * x =
      (((sLocalNormOneQuotientMeasure F S univ).toReal : ℂ))⁻¹ * y := by
  let c : ℂ := ((D.haarFactor : ℝ) : ℂ)
  let v : ℂ := ((sLocalNormOneQuotientMeasure F S univ).toReal : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr D.haarFactor_ne_zero)
  have hx : x = c * y := by
    simpa only [NNReal.smul_def, Complex.real_smul] using h
  have hm : ((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ) = c * v := by
    rw [D.normOne_mass, ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.ofReal_mul]
  rw [hm, hx]
  change (c * v)⁻¹ * (c * y) = v⁻¹ * y
  rw [mul_inv_rev, mul_assoc, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul]

/-- Each fixed global Bruhat test descends through an arithmetic stage with synchronized
windows and native Haar measures at all sufficiently large finite sets of places. -/
theorem eventually_arithmeticSynchronizedStage_testDescent
    (φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F)) :
    ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 F)) in atTop,
      ∃ (D : ArithmeticSynchronizedStage F S) (φJ : SIdeleQuotient F S → ℂ),
        Continuous φJ ∧ HasCompactSupport φJ ∧ φ.val = φJ ∘ D.quotient := by
  obtain ⟨T, hT⟩ := eventually_trivial_sIdealClassGroup F
  filter_upwards [eventually_ge_atTop T, eventually_globalBruhatTest_outsideIntegralIdeleUnits_invariant φ]
    with S hTS hOutside
  exact exists_arithmeticSynchronizedStage_testDescent (hT S hTS) φ hOutside

section InverseWindow

variable (D : ArithmeticSynchronizedStage F S)

/-- The same quotient transports both the direct and inverse window measures. -/
theorem ArithmeticSynchronizedStage.map_inverse_normalized_window (n : ℕ) :
    (((μG (D.globalWindow n)⁻¹)⁻¹ • (μG).restrict (D.globalWindow n)⁻¹).map D.quotient) =
      (μJ (D.localWindow n)⁻¹)⁻¹ • (μJ).restrict (D.localWindow n)⁻¹ := by
  let : (μG).IsHaarMeasure := (ideleClassTamagawaMeasure_isWeil F).1
  let : (μJ).IsHaarMeasure := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).1
  let : (μG).Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  let : (μJ).Regular := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).2.1
  let : (μG).IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular (μG)
  let : (μJ).IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular (μJ)
  exact map_normalizedRestriction_inv_of_map D.quotient D.quotient.continuous.measurable μG μJ
    (D.globalWindow n) (D.localWindow n) (D.map_normalized_window n)

end InverseWindow

/-- The manuscript-facing mixed-weight representative is recovered by multiplying
its Hilbert–Schmidt representative by the input density. The equality is for Haar
measure and can therefore be used in the normalized differentiation averages. -/
private theorem globalStripSpectralKernel_has_weightedHaarRepresentative
    {a α s : ℝ} (ha : 0 < a) (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽)
    (hK : ∃ K, sobolevProjectiveKernelOperator (F := F) hα (zero_le_one.trans hs.le) K =
      AP(a,hα,zero_le_one.trans hs.le,φ)) :
    ∃ kG : Lp ℂ 2 ((νG(-α,α,s)).prod (νG(-α,α,s))),
      (integralKernelOperator (νG(-α,α,s)) kG).val = AP(a,hα,zero_le_one.trans hs.le,φ) ∧
      (globalStripSpectralKernel (F := F) a hα hs φ hK : C𝔽 × C𝔽 → ℂ) =ᵐ[(μG).prod μG]
        fun p ↦ ((dG(α,s) p.2 : ℝ) : ℂ) * kG p := by
  let K : C𝔽 × C𝔽 → ℂ := globalStripSpectralKernel (F := F) a hα hs φ hK
  let w := dG(α,s)
  obtain ⟨hk, hOp⟩ := spectralStripKernel_hilbertSchmidt (F := F) a hα hs φ ha hK
  change ∃ kG : Lp ℂ 2 ((νG(-α,α,s)).prod (νG(-α,α,s))),
      (integralKernelOperator (νG(-α,α,s)) kG).val = _ ∧
      K =ᵐ[(μG).prod μG] fun p ↦ ((w p.2 : ℝ) : ℂ) * kG p
  let kG := hk.toLp (fun p ↦ (w p.2)⁻¹ • K p)
  refine ⟨kG, hOp, ?_⟩
  have hpos (x : C𝔽) : 0 < w x := arithmeticKernelIntervalDensity_pos ..
  have hAC : μG ≪ νG(-α,α,s) := withDensity_absolutelyContinuous'
    ((continuous_arithmeticKernelDensityG (F := F) (-α) α s).measurable.ennreal_ofReal.aemeasurable)
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hpos x)).ne')
  filter_upwards [(hAC.prod hAC).ae_le hk.coeFn_toLp] with p hp
  change kG p = (w p.2)⁻¹ • K p at hp
  rw [hp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (hpos p.2).ne', Complex.ofReal_one, one_mul]

/-- The projective strip kernel and its geometric subtraction pull back from the
inherited local kernels almost everywhere for product Haar measure. Synchronized
windows transfer their smoothening pointwise. Normalizing the geometric diagonal
integrals by the norm-one volumes cancels the Haar factor. -/
theorem ArithmeticSynchronizedStage.globalStripKernel_diagonal_descent
    (D : ArithmeticSynchronizedStage F S) {a α s : ℝ} (ha : 0 < a) (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0)
    (φJ : Jₛ → ℂ) (hφJ : Continuous φJ)
    (hφJc : HasCompactSupport φJ) (hdesc : φ.val = φJ ∘ D.quotient)
    (hK : ∃ K, sobolevProjectiveKernelOperator (F := F) hα (zero_le_one.trans hs.le) K =
      AP(a,hα,zero_le_one.trans hs.le,φ)) :
    let hW := D.measurePreserving_interval (-α) α s
    let V : WJ(-α,α,s) →L[ℂ] WG(-α,α,s) :=
      (normalizedLpPullback hW D.haarFactor_ne_zero).toContinuousLinearMap
    let PJ : WJ(-α,α,s) →L[ℂ] WJ(-α,α,s) :=
      V.adjoint ∘L (spectralProjection (F := F) a hα (zero_le_one.trans hs.le)) ∘L V
    let AJ : WJ(-α,α,s) →L[ℂ] WJ(-α,α,s) := hardySobolevConvolution μJ mJ (-α) α s (neg_le_self hα) (zero_le_one.trans hs.le) φJ
      hφJ.measurable.aemeasurable hφJc (hφJc.exists_bound_of_continuous hφJ)
    ∃ kJ : Lp ℂ 2 ((νJ(-α,α,s)).prod (νJ(-α,α,s))),
      let KJ : Jₛ × Jₛ → ℂ := fun p ↦
        ((intervalSobolevDensity (-α) α s (logSIdeleQuotientNorm F S p.2) : ℝ) : ℂ) * kJ p
      let GJ : Jₛ × Jₛ → ℂ := fun p ↦ φJ (p.1 * p.2⁻¹) - KJ p
      (integralKernelOperator (νJ(-α,α,s)) kJ).val = AJ ∘L PJ ∧
      IsNuclearOperator (AJ ∘L PJ) ∧
      (Spec(a,hα,hs,φ,hK) =ᵐ[(μG).prod μG] KJ ∘ Prod.map D.quotient D.quotient) ∧
      (Geom(a,hα,hs,φ,hK) =ᵐ[(μG).prod μG] GJ ∘ Prod.map D.quotient D.quotient) ∧
      (∀ p, dSequenceKernelSmoothening μG D.globalWindow (Geom(a,hα,hs,φ,hK)) p =
        dSequenceKernelSmoothening μJ D.localWindow GJ (Prod.map D.quotient D.quotient p)) ∧
      let diagG := fun x ↦ dSequenceKernelSmoothening μG D.globalWindow (Geom(a,hα,hs,φ,hK)) (x, x)
      let diagJ := fun y ↦ dSequenceKernelSmoothening μJ D.localWindow GJ (y, y)
      Integrable diagG μG ∧ Integrable diagJ μJ ∧
      (∫ x, diagG x ∂μG) = D.haarFactor • (∫ y, diagJ y ∂μJ) ∧
      ((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ)⁻¹ * (∫ x, diagG x ∂μG) =
        ((sLocalNormOneQuotientMeasure F S univ).toReal : ℂ)⁻¹ * (∫ y, diagJ y ∂μJ) := by
  intro hW V PJ AJ
  let TG := AP(a,hα,zero_le_one.trans hs.le,φ)
  let TJ := AJ ∘L PJ
  have hfac : TG = ((D.haarFactor : ℝ) : ℂ) • (V ∘L TJ ∘L V.adjoint) :=
    D.stripTestAction_sews a hα (zero_le_one.trans hs.le) φ φJ hφJ hφJc hdesc
  obtain ⟨kG, hkG, hphysicalG⟩ :=
    globalStripSpectralKernel_has_weightedHaarRepresentative ha hα hs φ hK
  have hN : IsNuclearOperator TG := by
    change IsNuclearOperator (AP(a,hα,zero_le_one.trans hs.le,φ))
    rw [← hK.choose_spec]
    apply (isNuclearOperator_iff_isBanachNuclear _).mpr
    exact (isBanachNuclear_iff_mem_range _).mpr ⟨_, rfl⟩
  obtain ⟨kJ, hkJ, hNJ, hphysicalJ, _, _, hIntJ, _⟩ :=
    arithmetic_physicalHaarKernel_diagonal_transport D.quotient D.preservesNorm D.haarFactor_ne_zero
      D.map_haar hW TG TJ kG D.globalWindow D.localWindow D.global_dPrime D.local_dPrime
      (fun n ↦ (D.isOpen_window n).2.measurableSet) D.map_normalized_window hfac hkG hN
  let KJ : Jₛ × Jₛ → ℂ := fun p ↦
    ((intervalSobolevDensity (-α) α s (logSIdeleQuotientNorm F S p.2) : ℝ) : ℂ) * kJ p
  let GJ : Jₛ × Jₛ → ℂ := fun p ↦ φJ (p.1 * p.2⁻¹) - KJ p
  have hSpectral : Spec(a,hα,hs,φ,hK) =ᵐ[(μG).prod μG] KJ ∘ Prod.map D.quotient D.quotient :=
    hphysicalG.trans hphysicalJ
  have hGeometric : Geom(a,hα,hs,φ,hK) =ᵐ[(μG).prod μG] GJ ∘ Prod.map D.quotient D.quotient := by
    filter_upwards [hSpectral] with p hp
    change φ.val (p.1 * p.2⁻¹) - Spec(a,hα,hs,φ,hK) p =
      φJ (D.quotient p.1 * (D.quotient p.2)⁻¹) - KJ (D.quotient p.1, D.quotient p.2)
    rw [hdesc, Function.comp_apply, map_mul, map_inv]
    exact congrArg (fun z ↦ φJ (D.quotient p.1 * (D.quotient p.2)⁻¹) - z) hp
  have hw : Continuous fun y : Jₛ ↦
      ((intervalSobolevDensity (-α) α s (logSIdeleQuotientNorm F S y) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_arithmeticKernelDensityJ (F := F) (S := S) (-α) α s)
  have hKS : AEStronglyMeasurable KJ ((μJ).prod μJ) :=
    (hw.comp continuous_snd).aestronglyMeasurable.mul (Lp.stronglyMeasurable kJ).aestronglyMeasurable
  have hKG : AEStronglyMeasurable GJ ((μJ).prod μJ) :=
    (hφJ.comp (continuous_fst.mul continuous_snd.inv)).aestronglyMeasurable.sub hKS
  have hvG (n : ℕ) := (D.global_dPrime.1.1 n).2.2.1.ne'
  have hfinG (n : ℕ) := (D.global_dPrime.1.1 n).2.2.2.ne
  have hvJ (n : ℕ) := (D.local_dPrime.1.1 n).2.2.1.ne'
  have hfinJ (n : ℕ) := (D.local_dPrime.1.1 n).2.2.2.ne
  have hm : Measurable (D.quotient : C𝔽 → Jₛ) := D.quotient.continuous.measurable
  have hPoint := dSequenceKernelSmoothening_eq_of_quotient D.quotient.toMonoidHom hm hKG hGeometric
    hvG hfinG hvJ hfinJ D.map_normalized_window
  have hInt := integral_dSequenceKernelSmoothening_diagonal_eq_of_quotient D.quotient.toMonoidHom
    hm hKS hSpectral hvG hfinG hvJ hfinJ D.map_normalized_window D.map_haar
    (fun _ : Jₛ ↦ (1 : ℂ)) (by simpa only [one_mul] using hIntJ)
  have hSpecPoint := dSequenceKernelSmoothening_eq_of_quotient D.quotient.toMonoidHom
    hm hKS hSpectral hvG hfinG hvJ hfinJ D.map_normalized_window
  let diagG := fun x ↦ dSequenceKernelSmoothening μG D.globalWindow (Geom(a,hα,hs,φ,hK)) (x, x)
  let diagJ := fun y ↦ dSequenceKernelSmoothening μJ D.localWindow GJ (y, y)
  let specG := fun x ↦ dSequenceKernelSmoothening μG D.globalWindow (Spec(a,hα,hs,φ,hK)) (x, x)
  let specJ := fun y ↦ dSequenceKernelSmoothening μJ D.localWindow KJ (y, y)
  have hNegG : diagG = fun x ↦ -specG x := by
    funext x
    exact dSequenceKernelSmoothening_convolution_sub_eq_neg D.globalWindow D.global_dPrime
      (fun n ↦ (D.isOpen_window n).1.measurableSet) φ hφ (Spec(a,hα,hs,φ,hK)) x
  have hNegJ : diagJ = fun y ↦ -specJ y := by
    funext y
    obtain ⟨x, rfl⟩ := D.isOpenQuotient.surjective y
    have hG : diagG x = diagJ (D.quotient x) := hPoint (x, x)
    have hS : specG x = specJ (D.quotient x) := hSpecPoint (x, x)
    rw [← hG, ← hS, hNegG]
  have hg : Integrable diagG μG := by
    rw [hNegG]
    exact (show Integrable specG μG from by simpa only [one_mul] using hInt.1).neg
  have hj : Integrable diagJ μJ := by
    rw [hNegJ]
    exact hIntJ.neg
  have hEqSpec : (∫ x, specG x ∂μG) = D.haarFactor • ∫ y, specJ y ∂μJ := by
    simpa only [one_mul] using hInt.2
  have hEq : (∫ x, diagG x ∂μG) = D.haarFactor • (∫ y, diagJ y ∂μJ) := by
    rw [hNegG, hNegJ, integral_neg, integral_neg, hEqSpec, smul_neg]
  exact ⟨kJ, hkJ, hNJ, hSpectral, hGeometric, hPoint, hg, hj, hEq, D.normOneNormalized_eq hEq⟩

end

end RiemannMasullo
