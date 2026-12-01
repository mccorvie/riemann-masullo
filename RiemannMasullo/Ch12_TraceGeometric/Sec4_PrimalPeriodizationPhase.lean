module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedLogTransport
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_PrimalWeightedFourierMajorant
import RiemannMasullo.Ch02_AdelicTheta.Sec4
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ShiftedEtaInvertedTheta
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarComplement
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Mellin coefficients of the primal S-unit periodization -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing FourierTransform Topology SchwartzMap

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

section PrimalPeriodizationWeil

variable {F : Type*} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

local instance instPrimalPeriodizationAdeleMeasurable : MeasurableSpace (SAdeleRing F S) :=
  instMeasurableSpaceSAdeleRing F S

local notation "I" => (SAdeleRing F S)ˣ
local notation "J" => SIdeleQuotient F S
local notation "H" => sProjectedDiagonal F S
local notation "μ" => sMultiplicativeTamagawaMeasure F S
local notation "ν" => sLocalQuotientTamagawaMeasure F S

/-- The diagonal S-unit series unfolds for an arbitrary integrable S-idele
function, with absolute convergence almost everywhere on the quotient. -/
private theorem sLocal_integral_eq_tsum_projectedDiagonal_of_integrable
    (f : I → ℂ) (hf : Integrable f μ) :
    (∀ᵐ q ∂ν, Summable (fun h : H ↦ ‖f (q.out * (h : I))‖)) ∧
      Integrable (fun q : J ↦ ∑' h : H, f (q.out * (h : I))) ν ∧
      (∫ x, f x ∂μ) = ∫ q : J, ∑' h : H, f (q.out * (h : I)) ∂ν := by
  let : T2Space I := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace I := (sIdeleGroup_description F S).2.2.1
  let : BorelSpace I := sIdeleGroup_borelSpace
  let := sMultiplicativeTamagawaMeasure_isHaarMeasure (F := F) (S := S)
  let := sMultiplicativeTamagawaMeasure_regular (F := F) (S := S)
  let : DiscreteTopology H := discreteTopology_sProjectedDiagonal
  let : (Measure.count : Measure H).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
  let d : U →* I := (Units.map ((adeleProjection F S).comp
    (integralAdelesOutside F S).subtype).toMonoidHom).comp
      (Units.map (integralAdeleDiagonal F S).toMonoidHom)
  have hd : Function.Injective d := fun _ _ h ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val h))
  have hr : d.range = H := by change _ = Subgroup.map _ _; rw [MonoidHom.map_range]
  let e : U ≃ H := (MonoidHom.ofInjective hd).toEquiv.trans (MulEquiv.subgroupCongr hr).toEquiv
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable U := Units.val_injective.countable
  let : Countable H := e.surjective.countable
  have hW := weilQuotientIntegral_L1 H isClosed_sProjectedDiagonal μ Measure.count ν
    sLocalQuotientTamagawaMeasure_isWeil hf
  have hEq : lcaCosetIntegral H Measure.count f =ᵐ[ν]
      (fun q : J ↦ ∑' h : H, f (q.out * (h : I))) := by
    filter_upwards [hW.1] with q hq
    change (∫ h : H, f (q.out * (h : I)) ∂Measure.count) = _
    simpa only [count_real_singleton, one_smul] using integral_countable hq
  exact ⟨hW.1.mono fun _ hq ↦ integrable_count_iff.mp hq, hW.2.1.congr hEq,
    hW.2.2.trans (integral_congr_ae hEq)⟩

end PrimalPeriodizationWeil

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "μ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S

local instance instPrimalPeriodizationNormOneMeasurable : MeasurableSpace J₁ := borel _
local notation "expUnit" => fun x : ℝ ↦ Units.mk0 (Real.toNNReal (Real.exp x)) (by positivity)
local notation "mass" => ((Measure.real η univ : ℝ) : ℂ)
local notation "mellin[" χ "," P "," ξ "]" =>
  (∫ q : Jₛ, star (χ q : ℂ) * P q *
    (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
      ((1 / 2 : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) ∂μ)

local notation "cπ" => (2 * Real.pi : ℝ)
local notation "crit[" r "]" => ((1 / 2 : ℂ) + ((r : ℝ) : ℂ) * Complex.I)
set_option quotPrecheck false in
local notation "chart[" χ "," z "]" =>
  quasiCharacterNormTwist (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z
local notation "Rho[" χ "," z "]" => sLocalRhoFactor (chart[χ,z])
local notation "Zeta[" b "," χ "," z "]" => sLocalIdelicZetaIntegral b (chart[χ,z])

local notation "symbol[" s "]" => fun u : SAdeleRing F S ↦
  (((∏ w : InfinitePlace F, ‖u.1 w‖ ^ w.mult) * ∏ v : S, ‖u.2 v‖ : ℝ) : ℂ) ^ s
local notation "Hₛ" => sProjectedDiagonal F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "primal[" b "," s "]" =>
  fun g : Iₛ ↦ sLocalTraceFourierCutoff (symbol[s]) b (Units.val g)
local notation "period[" f "," q "]" => ∑' γ : Hₛ, f (Quotient.out q * γ.val)
local notation "Bₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))

/-- The diagonal S-unit periodization evaluated at a quotient class can use any
representative of that class. -/
theorem sLocal_periodization_mk_eq_tsum (f : Iₛ → ℂ) (g : Iₛ) :
    period[f,(QuotientGroup.mk g : Jₛ)] = ∑' γ : Hₛ, f (g * γ.val) := by
  let q : Jₛ := QuotientGroup.mk g
  have hq : (QuotientGroup.mk q.out : Jₛ) = QuotientGroup.mk g := QuotientGroup.out_eq' q
  let δ : Hₛ := ⟨q.out⁻¹ * g, QuotientGroup.eq.mp hq⟩
  have hg : q.out * δ.val = g := by simp [δ]
  change (∑' γ : Hₛ, f (q.out * γ.val)) = _
  refine ((Equiv.mulLeft δ).tsum_eq (fun γ : Hₛ ↦ f (q.out * γ.val))).symm.trans ?_
  refine tsum_congr fun γ ↦ ?_
  change f (q.out * ((δ * γ : Hₛ).val)) = f (g * γ.val)
  rw [Subgroup.coe_mul, ← mul_assoc, hg]

/-- Continuity of the S-unit series on ideles descends to its quotient series. -/
theorem continuous_sLocal_periodization_of_continuous_unitTsum (f : Iₛ → ℂ)
    (hc : Continuous (fun g : Iₛ ↦
      ∑' u : (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ,
        f (sUnitEmbedding F S u * g))) :
    Continuous (fun q : Jₛ ↦ period[f,q]) := by
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
  let d : U →* Iₛ := sUnitEmbedding F S
  have hd : Function.Injective d := fun _ _ h ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val h))
  have hr : d.range = Hₛ := by change _ = Subgroup.map _ _; rw [MonoidHom.map_range]
  let e : U ≃ Hₛ := (MonoidHom.ofInjective hd).toEquiv.trans (MulEquiv.subgroupCongr hr).toEquiv
  have he (u : U) : (e u : Iₛ) = d u := rfl
  apply (QuotientGroup.isQuotientMap_mk Hₛ).continuous_iff.mpr
  refine hc.congr fun g ↦ ?_
  change (∑' u : U, f (d u * g)) = period[f,(QuotientGroup.mk g : Jₛ)]
  rw [sLocal_periodization_mk_eq_tsum]
  refine Eq.trans ?_ (e.tsum_eq (fun γ : Hₛ ↦ f (g * γ.val)))
  exact tsum_congr fun u ↦ by rw [he, mul_comm]

private theorem sLocal_integral_weight_eq_periodization (f : Iₛ → ℂ) (W : Jₛ → ℂ)
    (h : Integrable (fun g ↦ f g * W (QuotientGroup.mk g)) μI) :
    Integrable (fun q : Jₛ ↦ period[f,q] * W q) μ ∧
      (∫ g, f g * W (QuotientGroup.mk g) ∂μI) =
        ∫ q : Jₛ, period[f,q] * W q ∂μ := by
  obtain ⟨_, hInt, hEq⟩ :=
    sLocal_integral_eq_tsum_projectedDiagonal_of_integrable S _ h
  have hClass (q : Jₛ) (γ : Hₛ) : (QuotientGroup.mk (q.out * γ.val) : Jₛ) = q :=
    (QuotientGroup.mk_mul_of_mem q.out γ.property).trans (QuotientGroup.out_eq' q)
  have he (q : Jₛ) : (∑' γ : Hₛ, f (q.out * γ.val) * W (QuotientGroup.mk (q.out * γ.val))) =
      period[f,q] * W q := by
    simp_rw [hClass]
    rw [tsum_mul_right]
  exact ⟨hInt.congr (ae_of_all _ he), hEq.trans (integral_congr_ae (ae_of_all _ he))⟩

/-- The selected quotient Mellin coefficient of the concrete primal S-unit
periodization is given by the two Tate factors. -/
theorem sLocal_primalPeriodization_mellin_eq_twoTate
    (b : Bₛ) (χ : PontryaginDual Jₛ) (w s : ℂ) (hw : w.re = 1 / 2) (hs : s.re = 0) :
    let P (q : Jₛ) := period[primal[b,s],q]
    Integrable (fun q : Jₛ ↦ P q * chart[χ,w] q) μ ∧
      (∫ q : Jₛ, P q * chart[χ,w] q ∂μ) =
        Rho[χ,w] * Rho[χ⁻¹,1+s-w] * Zeta[b,χ,w-s] := by
  intro P
  obtain ⟨h, hEq, _⟩ := sLocalTraceFourierCutoff_primalZeta_eq_twoTate b χ w s hw hs
  obtain ⟨hInt, he⟩ := sLocal_integral_weight_eq_periodization (primal[b,s]) (chart[χ,w]) h
  exact ⟨hInt, he.symm.trans hEq⟩

private theorem exists_sLocalPrimalFourierCutoff_productDecay (b : Bₛ) (s : ℂ) (hs : s.re = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SAdeleRing F S,
      ‖sLocalTraceFourierCutoff (symbol[s]) b x‖ ≤ C * sLocalProductDecay F S x := by
  obtain ⟨C, hC, hBound⟩ :=
    (sLocalTraceFourierCutoff_primalZeta_eq_twoTate b 1 (1 / 2) s (by norm_num) hs).2.2
  refine ⟨C, hC, fun x ↦ (hBound x).trans_eq ?_⟩
  rw [div_eq_mul_inv, mul_inv]
  simp only [sLocalProductDecay, Finset.prod_inv_distrib]

/-- The uncut primal S-unit series has a continuous quotient representative. -/
theorem continuous_sLocal_primalPeriodization (b : Bₛ) (s : ℂ) (hs : s.re = 0) :
    Continuous (fun q : Jₛ ↦ period[primal[b,s],q]) := by
  refine continuous_sLocal_periodization_of_continuous_unitTsum (primal[b,s]) ?_
  have hFourier := continuous_sLocalTraceFourierCutoff_productNorm_cpow b s hs
  obtain ⟨C, hC, hDecay⟩ := exists_sLocalPrimalFourierCutoff_productDecay b s hs
  exact continuous_sLocal_unitTsum_of_productDecay F S hFourier hC hDecay

private theorem sLocal_primalPeriodization_criticalTateData (b : Bₛ) (t : ℝ) :
    let P (q : Jₛ) := period[primal[b,(t : ℂ) * Complex.I],q]
    Integrable (fun q : Jₛ ↦
      (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ ∧
      ∀ χ : PontryaginDual Jₛ, ∀ ξ : ℝ,
        mellin[χ,P,ξ] = Rho[χ⁻¹,crit[-(cπ * ξ)]] *
          Rho[χ,1 + (t : ℂ) * Complex.I - crit[-(cπ * ξ)]] *
          Zeta[b,χ⁻¹,crit[-(cπ * ξ)] - (t : ℂ) * Complex.I] := by
  intro P
  let s := (t : ℂ) * Complex.I
  have hs : s.re = 0 := by simp [s, Complex.mul_re]
  have hInt : Integrable (fun q : Jₛ ↦
      (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ := by
    have hI := (sLocal_primalPeriodization_mellin_eq_twoTate b 1 (1 / 2) s (by norm_num) hs).1
    refine hI.congr (ae_of_all _ fun q ↦ ?_)
    have hp : 0 < ((sIdeleQuotientNorm F S q).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    change P q * ((1 : ℂ) *
      (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = _
    have hpow : (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
        ← Complex.ofReal_log hp.le, Complex.ofReal_exp]
      congr 1
      change ((logSIdeleQuotientNorm F S q : ℝ) : ℂ) * _ = _
      push_cast
      ring
    rw [one_mul, hpow, mul_comm]
  refine ⟨hInt, ?_⟩
  intro χ ξ
  let w := crit[-(cπ * ξ)]
  have hw : w.re = 1 / 2 := by norm_num [w, Complex.add_re, Complex.mul_re]
  have hEq := (sLocal_primalPeriodization_mellin_eq_twoTate b χ⁻¹ w s hw hs).2
  have het := hEq.trans (congrArg (fun κ : PontryaginDual Jₛ ↦
    Rho[χ⁻¹,w] * Rho[κ,1+s-w] * Zeta[b,χ⁻¹,w-s]) (inv_inv χ))
  refine Eq.trans ?_ het
  change mellin[χ,P,ξ] = ∫ q : Jₛ, P q * chart[χ⁻¹,w] q ∂μ
  apply integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have hχstar : star (χ q : ℂ) = ((χ⁻¹) q : ℂ) :=
    (Circle.coe_inv_eq_conj (χ q)).symm
  have hW : w = (1 / 2 : ℂ) - (cπ * ξ : ℝ) * Complex.I := by
    dsimp [w]
    push_cast
    ring
  change star (χ q : ℂ) * P q *
    (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
      ((1 / 2 : ℂ) - (cπ * ξ : ℝ) * Complex.I) =
    P q * (((χ⁻¹) q : ℂ) * (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ w)
  rw [hχstar, hW]
  ring

/-- The selected norm-one mean of the uncut primal S-unit periodization has
the intrinsic phase scalar for the given half-density inverted source test. -/
theorem sLocalAngularProjection_primalPeriodization_eq_twoTatePhase
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (b : Bₛ) (Φ : Jₛ → ℂ) (h : 𝓢(ℝ, ℂ))
    (hTheta : ∀ q : Jₛ, (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) *
      sLocalAdelicThetaOnClasses F S b q = Φ q⁻¹)
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) (t : ℝ) :
    let P (q : Jₛ) := period[primal[b,(t : ℂ) * Complex.I],q]
    mass⁻¹ * (∫ k : J₁, star (χ k.val : ℂ) * P k.val ∂η) =
      ∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
        (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]]) := by
  intro P
  let s := (t : ℂ) * Complex.I
  have hs : s.re = 0 := by simp [s, Complex.mul_re]
  have hP : Continuous P := continuous_sLocal_primalPeriodization b s hs
  obtain ⟨hInt, hMellin⟩ := sLocal_primalPeriodization_criticalTateData b t
  exact sLocalAngularProjection_eq_twoTatePhase τ hτ χ hχ P hP hInt b h t (hMellin χ)
    (sLocalIdelicZetaIntegral_eq_invertedAngularProfile τ hτ χ hχ b Φ h hTheta hRadial t)

section ShiftedEtaSource

attribute [local instance] instSIdeleLocallyCompactSec1 instSAdeleMeasurableSpaceSec1

local instance instPrimalPeriodizationShiftedEtaT2 : T2Space Iₛ := (sIdeleGroup_description F S).2.1

/-- The actual translated orbital source realizes the selected intrinsic phase
of the primal S-unit series at every imaginary displacement. -/
theorem exists_sLocalTraceShiftedEta_primalPeriodization_eq_twoTatePhase
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (f : BruhatCompactSupport Iₛ) (Φ : Jₛ → ℂ)
    (hLift : ∀ g : Iₛ, HasSum (fun γ : Hₛ ↦ f.val (γ.val * g)) (Φ (QuotientGroup.mk g)))
    (h : 𝓢(ℝ, ℂ))
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) :
    ∃ b : Bₛ,
      (∀ u : SAdeleRing F S, b (Multiplicative.ofAdd u) = sLocalTraceEta f 1 (u - 1)) ∧
      ∀ t : ℝ,
        let P (q : Jₛ) := period[primal[b,(t : ℂ) * Complex.I],q]
        mass⁻¹ * (∫ k : J₁, star (χ k.val : ℂ) * P k.val ∂η) =
          ∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
            (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]]) := by
  obtain ⟨b, hb, hTheta⟩ := exists_sLocalTraceShiftedEta_invertedTheta f Φ hLift
  exact ⟨b, hb, sLocalAngularProjection_primalPeriodization_eq_twoTatePhase
    τ hτ χ hχ b Φ h hTheta hRadial⟩

/-- For a homogeneous source, the full raw orbital series at imaginary Mellin
exponent sums to the intrinsic phase scalar. The source is independent of the
imaginary displacement. -/
theorem exists_sLocalTraceShiftedEta_rawFourierOrbit_hasSum_twoTatePhase
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (f : BruhatCompactSupport Iₛ) (Φ : Jₛ → ℂ)
    (hLift : ∀ g : Iₛ, HasSum (fun γ : Hₛ ↦ f.val (γ.val * g)) (Φ (QuotientGroup.mk g)))
    (hType : ∀ (k : J₁) (q : Jₛ), Φ (k.val * q) = star (χ k.val : ℂ) * Φ q)
    (h : 𝓢(ℝ, ℂ))
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) :
    ∃ b : Bₛ,
      (∀ u : SAdeleRing F S, b (Multiplicative.ofAdd u) = sLocalTraceEta f 1 (u - 1)) ∧
      ∀ t : ℝ,
        HasSum (fun γ : Hₛ ↦ ∫ w,
          (symbol[(t : ℂ) * Complex.I]) w *
            tamagawaFourier (sAdditiveTamagawaMeasure F S) (sAdeleStandardCharacter F S)
              (sLocalTraceEta f γ) w ∂sAdditiveTamagawaMeasure F S)
          (∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
            (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]])) := by
  obtain ⟨b, hb, hTheta⟩ := exists_sLocalTraceShiftedEta_invertedTheta f Φ hLift
  refine ⟨b, hb, fun t ↦ ?_⟩
  let s := (t : ℂ) * Complex.I
  let P (q : Jₛ) := period[primal[b,s],q]
  let ω : PontryaginDual J₁ := χ.comp ⟨Subgroup.subtype J₁, continuous_subtype_val⟩
  let Q := sLocalTraceFourierCutoff (symbol[s]) b
  have hs : s.re = 0 := by simp [s, Complex.mul_re]
  have hP : Continuous P := continuous_sLocal_primalPeriodization b s hs
  obtain ⟨hInt, hMellin⟩ := sLocal_primalPeriodization_criticalTateData b t
  have hPure := sLocalNormalizedAngularIntegral_eq_value_of_twoTate τ hτ ω P hP hInt b Φ t
    hTheta hType (fun κ _ ξ ↦ hMellin κ ξ)
  have hPhase := sLocalAngularProjection_primalPeriodization_eq_twoTatePhase
    τ hτ χ hχ b Φ h hTheta hRadial t
  have hGoal := hPure.symm.trans hPhase
  rw [← hGoal]
  have hInvariant (γ : Hₛ) (w : SAdeleRing F S) :
      (symbol[s]) (γ.val.val * w) = (symbol[s]) w := by
    have hγ : (QuotientGroup.mk γ.val : Jₛ) = 1 := (QuotientGroup.eq_one_iff _).mpr γ.property
    have hN : sIdeleNorm F S γ.val = 1 := by
      rw [← sIdeleQuotientNorm_mk, hγ, map_one]
    change ((Isolated.levelPolarProduct (γ.val.val * w) : ℂ) ^ s) = (Isolated.levelPolarProduct w : ℂ) ^ s
    rw [Isolated.levelPolarProduct_mul, Isolated.levelPolarProduct_unit, hN,
      Units.val_one, NNReal.coe_one, one_mul]
  apply (sLocalTrace_rawFourierOrbit_hasSum_iff f b hb (symbol[s]) hInvariant (P 1)).mpr
  have hP1 : P 1 = ∑' γ : Hₛ, Q γ.val.val := by
    simpa only [QuotientGroup.mk_one, one_mul] using
      sLocal_periodization_mk_eq_tsum (primal[b,s]) (1 : Iₛ)
  rw [hP1]
  obtain ⟨C, hC, hDecay⟩ := exists_sLocalPrimalFourierCutoff_productDecay b s hs
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
  let d : U →* Iₛ := sUnitEmbedding F S
  have hd : Function.Injective d := fun _ _ he ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val he))
  have hr : d.range = Hₛ := by change _ = Subgroup.map _ _; rw [MonoidHom.map_range]
  let e : U ≃ Hₛ := (MonoidHom.ofInjective hd).toEquiv.trans (MulEquiv.subgroupCongr hr).toEquiv
  have he (u : U) : (e u : Iₛ) = d u := rfl
  have hU : Summable (fun u : U ↦ ‖Q (d u).val‖) := by
    simpa only [mul_one] using (sLocal_productDecay_summableUniformlyOn_norm F S Q hC hDecay
      ({1} : Set Iₛ) isCompact_singleton).summable (Set.mem_singleton (1 : Iₛ))
  have hH : Summable (fun γ : Hₛ ↦ ‖Q γ.val.val‖) := by
    refine (e.summable_iff (f := fun γ : Hₛ ↦ ‖Q γ.val.val‖)).mp ?_
    refine hU.congr fun u ↦ ?_
    change ‖Q (d u).val‖ = ‖Q (e u).val.val‖
    rw [he]
  exact hH.of_norm.hasSum

end ShiftedEtaSource

end RiemannMasullo
