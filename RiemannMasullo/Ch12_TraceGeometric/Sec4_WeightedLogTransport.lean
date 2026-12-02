module

public import RiemannMasullo.Ch05_ThetaZSpaces.Sec2
public import RiemannMasullo.Ch11_ShellStructure.Sec2b
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedLogCoefficient
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import RiemannMasullo.AppD_SchwartzBruhat.Sec3a
import RiemannMasullo.Ch02_AdelicTheta.Sec3
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral

/-! # Logarithmic coordinates on the weighted S-local theta space -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing FourierTransform Topology SchwartzMap

namespace RiemannMasullo

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

private theorem exists_normalizedCharacterPullbackL2
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (M : ℝ≥0∞)
    (hM : M ≠ ∞) (hMpos : 0 < M.toReal) (hf : MeasurePreserving f μ (M • ν))
    (χ : X → ℂ) (hχ : Measurable χ) (hχnorm : ∀ x, ‖χ x‖ = 1) :
    ∃ L : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ v, (L v : X → ℂ) =ᵐ[μ] fun x ↦
        (Real.sqrt M.toReal : ℂ)⁻¹ * χ x * v (f x) := by
  let d := Real.sqrt M.toReal
  have hd : 0 < d := Real.sqrt_pos.mpr hMpos
  let form (v : Lp ℂ 2 ν) (x : X) : ℂ := χ x * v (f x)
  have hScaled (v : Lp ℂ 2 ν) : MemLp (v : Y → ℂ) 2 (M • ν) :=
    (Lp.memLp v).smul_measure hM
  have hPull (v : Lp ℂ 2 ν) : MemLp ((v : Y → ℂ) ∘ f) 2 μ :=
    (hScaled v).comp_measurePreserving hf
  have hnormForm (v : Lp ℂ 2 ν) (x : X) : ‖v (f x)‖ = ‖form v x‖ := by
    simp only [form, norm_mul, hχnorm, one_mul]
  have hForm (v : Lp ℂ 2 ν) : MemLp (form v) 2 μ :=
    (hPull v).congr_norm (hχ.aestronglyMeasurable.mul (hPull v).aestronglyMeasurable)
      (ae_of_all μ (hnormForm v))
  let A (v : Lp ℂ 2 ν) : Lp ℂ 2 μ := (hForm v).toLp (form v)
  have hA (v : Lp ℂ 2 ν) : (A v : X → ℂ) =ᵐ[μ] form v :=
    (hForm v).coeFn_toLp
  let T : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := A
      map_add' := fun v w ↦ by
        apply Lp.ext
        filter_upwards [hA (v + w), hA v, hA w, Lp.coeFn_add (A v) (A w),
          hf.quasiMeasurePreserving.ae_eq_comp (Measure.ae_smul_measure (Lp.coeFn_add v w) M)]
          with x h₁ h₂ h₃ h₄ h₅
        change (v + w) (f x) = v (f x) + w (f x) at h₅
        simp only [h₁, h₄, Pi.add_apply, h₂, h₃, form, h₅, mul_add]
      map_smul' := fun k v ↦ by
        apply Lp.ext
        filter_upwards [hA (k • v), hA v, Lp.coeFn_smul k (A v),
          hf.quasiMeasurePreserving.ae_eq_comp (Measure.ae_smul_measure (Lp.coeFn_smul k v) M)]
          with x h₁ h₂ h₃ h₄
        change (k • v) (f x) = k * v (f x) at h₄
        change (A (k • v) : X → ℂ) x = (k • A v : Lp ℂ 2 μ) x
        simp only [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₂, form, h₄]
        ring }
  have hAnorm (v : Lp ℂ 2 ν) : ‖A v‖ = d * ‖v‖ := by
    have hpow : (1 / (2 : ℝ≥0∞)).toReal = 1 / (2 : ℝ) := by
      simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    rw [Lp.norm_def, eLpNorm_congr_ae (hA v),
      ← eLpNorm_congr_norm_ae (hPull v).aestronglyMeasurable (hForm v).aestronglyMeasurable
        (ae_of_all μ (hnormForm v)),
      eLpNorm_comp_measurePreserving (hScaled v).aestronglyMeasurable hf,
      eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by simp : (2 : ℝ≥0∞) ≠ ∞),
      smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def v,
      hpow, ← Real.sqrt_eq_rpow]
  let L : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearMap := (d : ℂ)⁻¹ • T
      norm_map' := fun v ↦ by
        change ‖(d : ℂ)⁻¹ • A v‖ = ‖v‖
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
          hAnorm, inv_mul_cancel_left₀ hd.ne'] }
  refine ⟨L, fun v ↦ ?_⟩
  change (((d : ℂ)⁻¹ • A v : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul ((d : ℂ)⁻¹) (A v), hA v] with x hx hv
  simp only [hx, Pi.smul_apply, smul_eq_mul, hv, form, mul_assoc]
  rfl

section AbstractAngularCoefficient

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The unnormalized angular coefficient of a function on a compact angular group
times the real log coordinate. -/
private def compactAngularCoefficient (μ : Measure K) (χ : PontryaginDual K)
    (F : K × ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ k, star (χ k : ℂ) * F (k, x) ∂μ

private theorem continuous_compactAngularCoefficient (μ : Measure K) [IsFiniteMeasure μ]
    (χ : PontryaginDual K) {F : K × ℝ → ℂ} (hF : Continuous F) :
    Continuous (compactAngularCoefficient μ χ F) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let U := (Set.univ : Set K) ×ˢ Icc (x - 1) (x + 1)
  have hU : IsCompact U := isCompact_univ.prod isCompact_Icc
  obtain ⟨B, hB⟩ := (hU.image hF.norm).bddAbove
  have hNear : Icc (x - 1) (x + 1) ∈ 𝓝 x :=
    mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self
  unfold compactAngularCoefficient
  apply continuousAt_of_dominated (bound := fun _ => B)
  · exact Eventually.of_forall fun x' =>
      (((continuous_subtype_val.comp χ.continuous).star).mul
        (hF.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · filter_upwards [hNear] with x' hx'
    exact ae_of_all _ fun k => by
      simpa using hB ⟨(k, x'), ⟨mem_univ _, hx'⟩, rfl⟩
  · exact integrable_const B
  · exact ae_of_all _ fun k =>
      (continuous_const.mul (hF.comp (continuous_const.prodMk continuous_id))).continuousAt

private theorem integrable_compactAngularCoefficient (μ : Measure K) [IsFiniteMeasure μ]
    (χ : PontryaginDual K) {F : K × ℝ → ℂ} (hInt : Integrable F (μ.prod volume)) :
    Integrable (compactAngularCoefficient μ χ F) := by
  have hchar : Continuous (fun z : K × ℝ => star (χ z.1 : ℂ)) :=
    (continuous_subtype_val.comp (χ.continuous.comp continuous_fst)).star
  have hInt' : Integrable (fun z : K × ℝ => star (χ z.1 : ℂ) * F z) (μ.prod volume) := by
    refine hInt.mono (hchar.aestronglyMeasurable.mul hInt.aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by simp
  exact hInt'.integral_prod_right

/-- A continuous function with only one nonzero compact character coefficient
is its normalized angular projection pointwise. -/
theorem continuous_angular_eq_of_integral_vanishes_off_character
    (μ : Measure K) [μ.IsHaarMeasure] [μ.WeaklyRegular] (ω : PontryaginDual K)
    {f : K → ℂ} (hf : Continuous f)
    (hCoeff : ∀ (χ : PontryaginDual K), χ ≠ ω → ∫ j, star (χ j : ℂ) * f j ∂μ = 0)
    (k : K) : f k = (ω k : ℂ) * (((μ.real univ : ℝ) : ℂ)⁻¹ *
      ∫ j, star (ω j : ℂ) * f j ∂μ) := by
  classical
  let d : ℂ := μ.real univ
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  let a := d⁻¹ * (∫ j, star (ω j : ℂ) * f j ∂μ)
  let v (j : K) := f j - (ω j : ℂ) * a
  have hvC : Continuous v := hf.sub
    ((continuous_subtype_val.comp ω.continuous).mul_const a)
  have hv₂ : MemLp v 2 μ := hvC.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv (χ : PontryaginDual K) : (∫ j, star (χ j : ℂ) * v j ∂μ) = 0 := by
    let g (j : K) := star (χ j : ℂ) * f j
    let r (j : K) := star (χ j : ℂ) * (ω j : ℂ)
    have hχc : Continuous (fun j : K ↦ star (χ j : ℂ)) :=
      (continuous_subtype_val.comp χ.continuous).star
    have hgc : Continuous g := hχc.mul hf
    have hrc : Continuous r := hχc.mul (continuous_subtype_val.comp ω.continuous)
    have hg : Integrable g μ := hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hr : Integrable r μ := hrc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he (j : K) : star (χ j : ℂ) * v j = g j - r j * a := by
      simp only [v, g, r, mul_sub, mul_assoc]
    simp_rw [he]
    rw [integral_sub hg (hr.mul_const _), integral_mul_const]
    change (∫ j, g j ∂μ) - (∫ j, r j ∂μ) * a = 0
    rw [show (∫ j, r j ∂μ) = if χ = ω then d else 0 from integral_character_pair μ χ ω]
    by_cases h : χ = ω
    · subst χ
      rw [show (if ω = ω then d else 0) = d by simp, show d * a = (∫ j, star (ω j : ℂ) * f j ∂μ) from
        mul_inv_cancel_left₀ hd _, sub_self]
    · rw [show (if χ = ω then d else 0) = 0 by simp [h], zero_mul, sub_zero]
      exact hCoeff χ h
  have ha := ae_eq_zero_of_character_integral_eq_zero μ hv₂ hv
  have he := Measure.eq_of_ae_eq ha hvC continuous_const
  exact sub_eq_zero.mp (congrFun he k)

end AbstractAngularCoefficient

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "m" => continuousSIdeleQuotientNorm F S
local notation "μ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S

section CanonicalLogProduct

local instance instWeightedLogTransportNormOneMeasurable : MeasurableSpace J₁ := borel _
local notation "expUnit" => fun x : ℝ ↦ Units.mk0 (Real.toNNReal (Real.exp x)) (by positivity)

/-- The canonical quotient Haar measure is the product of norm-one Tamagawa
Haar measure and Lebesgue measure in logarithmic norm. -/
private theorem sLocalLogProduct_measurePreserving
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) :
    MeasurePreserving
      (fun p : J₁ × ℝ ↦ p.1.val * (QuotientGroup.mk (τ (expUnit p.2)) : Jₛ))
      ((η).prod volume) μ := by
  let : BorelSpace J₁ := ⟨rfl⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let p (z : J₁ × ℝ≥0ˣ) : Jₛ := z.1.val * QuotientGroup.mk (τ z.2)
  have hτc : Continuous (fun t : ℝ≥0ˣ ↦ (QuotientGroup.mk (τ t) : Jₛ)) :=
    QuotientGroup.continuous_mk.comp τ.continuous
  have hp : Measurable p :=
    (continuous_subtype_val.measurable.comp measurable_fst).mul (hτc.measurable.comp measurable_snd)
  have he : Measurable expUnit :=
    measurable_comap_iff.mpr (continuous_real_toNNReal.comp Real.continuous_exp).measurable
  have hExpMap : Measure.map expUnit volume = positiveRealHaar := rfl
  have hProdMap : Measure.map (Prod.map (id : J₁ → J₁) expUnit) ((η).prod volume) =
      (η).prod positiveRealHaar := by
    rw [← Measure.map_prod_map η volume measurable_id he, Measure.map_id, hExpMap]
  have hQuotient : ((η).prod positiveRealHaar).map p = μ :=
    (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).2 τ hτ
  have hProdMeasurable : Measurable (Prod.map (id : J₁ → J₁) expUnit) :=
    measurable_id.prodMap he
  change MeasurePreserving (p ∘ Prod.map id expUnit) ((η).prod volume) μ
  exact ⟨hp.comp hProdMeasurable, (Measure.map_map hp hProdMeasurable).symm.trans
    ((congrArg (Measure.map p) hProdMap).trans hQuotient)⟩

/-- The logarithmic character coefficient at the critical twist agrees with
the concrete radial theta of a Chapter 11 polar test, scaled by the square
root of the norm-one Haar mass. The equality uses the quotient Sobolev
representative from (11.2.1.1), p. 487. -/
theorem sLocalWeightedAngularLogCoefficient_onTheta {s : ℝ}
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁)
    (Q : CompactIntervalSobolev μ (logSIdeleQuotientNorm F S) 0 0 s →L[ℂ]
      Lp ℂ 2 (volume : Measure ℝ))
    (hQ : ∀ u, (Q u : ℝ → ℂ) =ᵐ[volume] fun x ↦
      (Real.sqrt (Measure.real η univ) : ℂ)⁻¹ *
        ∫ h : J₁, (ω h : ℂ) * u (h.val * QuotientGroup.mk (τ (expUnit x))) ∂η)
    (f : sAdelePolarSubspace F S) :
    let u := sLocalPWThetaSobolevMap (F := F) (S := S) (s := s)
      (a := 1 / 2) (by norm_num) ω f
    (Q u : ℝ → ℂ) =ᵐ[volume] fun x ↦
      (Real.sqrt (Measure.real η univ) : ℂ) * ((Real.exp (x / 2) : ℂ) *
        sLocalHomogeneousAdelicThetaLinearMap F S ω f.val
          (QuotientGroup.mk (τ (expUnit x)))) := by
  intro u
  let q (x : ℝ) : Jₛ := QuotientGroup.mk (τ (expUnit x))
  let θ := sLocalHomogeneousAdelicThetaLinearMap F S ω f.val
  let U := modulationWeight m (1 / 2) θ
  have hRep : (u : Jₛ → ℂ) =ᵐ[μ] U :=
    sLocalPWThetaSobolevMap_apply (F := F) (S := S) (s := s)
      (a := 1 / 2) (by norm_num) ω f
  let : BorelSpace J₁ := ⟨rfl⟩
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  let : Measure.IsHaarMeasure η :=
    (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  have hChart := sLocalLogProduct_measurePreserving τ hτ
  have hFiber : ∀ᵐ x ∂volume, ∀ᵐ h : J₁ ∂η,
      u (h.val * q x) = U (h.val * q x) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp
        (hChart.quasiMeasurePreserving.ae_eq_comp hRep))
  let c := Measure.real η univ
  let d := Real.sqrt c
  have hc : 0 < c := measureReal_univ_pos
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have hSquare : (d : ℂ) * (d : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt hc.le)
  have hScale : (d : ℂ)⁻¹ * (c : ℂ) = (d : ℂ) := by
    rw [← hSquare, inv_mul_cancel_left₀ hd]
  filter_upwards [hQ u, hFiber] with x hx hux
  let w : ℂ := (Real.exp (x / 2) : ℂ) * θ (q x)
  have hConst : (∫ h : J₁, (ω h : ℂ) * u (h.val * q x) ∂η) = (c : ℂ) * w := by
    calc
      _ = ∫ _ : J₁, w ∂η := by
        apply integral_congr_ae
        filter_upwards [hux] with h hh
        rw [hh]
        have hn : m (h.val * q x) = expUnit x := by
          change sIdeleQuotientNorm F S (h.val * q x) = _
          rw [map_mul, MonoidHom.mem_ker.mp h.property, one_mul]
          exact (sIdeleQuotientNorm_mk F S (τ (expUnit x))).trans (hτ _)
        have hv : ((expUnit x).val : ℝ) = Real.exp x :=
          Real.coe_toNNReal _ (Real.exp_pos _).le
        have hθ : (ω h : ℂ) * θ (h.val * q x) = θ (q x) := by
          symm
          simpa only [θ, sLocalHomogeneousAdelicThetaLinearMap, inv_mul_cancel_left] using
            (sLocalHomogeneousAdelicTheta_homogeneous F S η ω f.val h (h.val * q x))
        with_unfolding_all change (ω h : ℂ) *
          (((((m (h.val * q x)).val : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * θ (h.val * q x)) =
          (Real.exp (x / 2) : ℂ) * θ (q x)
        rw [hn, hv, ← Real.exp_mul, mul_one_div, mul_left_comm, hθ]
      _ = _ := by rw [integral_const, Complex.real_smul]
  change (Q u : ℝ → ℂ) x = (d : ℂ) * w
  calc
    _ = (d : ℂ)⁻¹ * (∫ h : J₁, (ω h : ℂ) * u (h.val * q x) ∂η) := hx
    _ = (d : ℂ)⁻¹ * ((c : ℂ) * w) := congrArg ((d : ℂ)⁻¹ * ·) hConst
    _ = ((d : ℂ)⁻¹ * (c : ℂ)) * w := (mul_assoc _ _ _).symm
    _ = _ := congrArg (· * w) hScale


private theorem sLocalLogNorm_measurable :
    Measurable (logSIdeleQuotientNorm F S) :=
  Real.measurable_log.comp
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (m).continuous)).measurable

/-- Logarithmic norm sends the S-local quotient Haar measure to Lebesgue
measure multiplied by the full norm-one Tamagawa mass. -/
theorem sLocalLogNorm_map_tamagawa
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) :
    Measure.map (logSIdeleQuotientNorm F S) μ =
      (η univ) • (volume : Measure ℝ) := by
  let p (z : J₁ × ℝ) : Jₛ :=
    z.1.val * QuotientGroup.mk (τ (expUnit z.2))
  have hp : MeasurePreserving p ((η).prod volume) μ :=
    sLocalLogProduct_measurePreserving τ hτ
  have hlog : Measurable (logSIdeleQuotientNorm F S) := sLocalLogNorm_measurable
  have hcoord : logSIdeleQuotientNorm F S ∘ p = Prod.snd := by
    funext z
    change Real.log ((sIdeleQuotientNorm F S
      (z.1.val * QuotientGroup.mk (τ (expUnit z.2)))).val : ℝ) = z.2
    rw [map_mul, MonoidHom.mem_ker.mp z.1.property, one_mul,
      sIdeleQuotientNorm_mk, hτ]
    change Real.log ((Real.exp z.2).toNNReal : ℝ) = z.2
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
  rw [← hp.map_eq, Measure.map_map hlog hp.measurable, hcoord, Measure.map_snd_prod]

/-- The Sobolev measure on the S-idèle quotient has the same logarithmic
radial density as the real Sobolev measure, with the norm-one Haar mass. -/
theorem sLocalLogNorm_map_intervalSobolevMeasure
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (a b s : ℝ) :
    Measure.map (logSIdeleQuotientNorm F S)
      (intervalSobolevMeasure μ (logSIdeleQuotientNorm F S) a b s) =
      (η univ) • intervalSobolevMeasure (volume : Measure ℝ) id a b s := by
  let weight (x : ℝ) := ENNReal.ofReal (intervalSobolevDensity a b s x)
  have hw : Measurable weight := by unfold weight intervalSobolevDensity; fun_prop
  have hlog : Measurable (logSIdeleQuotientNorm F S) := sLocalLogNorm_measurable
  change Measure.map (logSIdeleQuotientNorm F S)
    (Measure.withDensity μ (weight ∘ logSIdeleQuotientNorm F S)) =
      (η univ) • (volume : Measure ℝ).withDensity weight
  rw [← withDensity_smul_measure, ← sLocalLogNorm_map_tamagawa τ hτ]
  ext A hA
  rw [Measure.map_apply hlog hA, withDensity_apply _ (hlog hA), withDensity_apply _ hA]
  exact (setLIntegral_map hA hw hlog).symm

local notation "ℓ" => logSIdeleQuotientNorm F S

/-- The normalized inverse-character lift of a weighted radial function is
isometric for quotient Tamagawa measure. The normalization is the square root
of the norm-one quotient mass from Theorem 3.3.1.1(3), p. 129. -/
theorem exists_sLocalWeightedLogCharacterLift
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (a b s : ℝ) (χ : PontryaginDual Jₛ) :
    let νR := intervalSobolevMeasure (volume : Measure ℝ) id a b s
    let νJ := intervalSobolevMeasure μ ℓ a b s
    ∃ L : Lp ℂ 2 νR →ₗᵢ[ℂ] Lp ℂ 2 νJ,
      ∀ v, (L v : Jₛ → ℂ) =ᵐ[νJ] fun g ↦
        (Real.sqrt (Measure.real η univ) : ℂ)⁻¹ * (χ g : ℂ)⁻¹ * v (ℓ g) := by
  intro νR νJ
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let : Measure.IsHaarMeasure η := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  have hM : η univ ≠ ∞ := measure_ne_top _ _
  have hMpos : 0 < Measure.real η univ := measureReal_univ_pos
  have hχ : Measurable fun g : Jₛ ↦ (χ g : ℂ)⁻¹ := by
    have hcont : Continuous (fun g : Jₛ ↦ (((χ g)⁻¹ : Circle) : ℂ)) :=
      continuous_subtype_val.comp χ.continuous.inv
    simpa only [Circle.coe_inv] using hcont.measurable
  have hχnorm (g : Jₛ) : ‖(χ g : ℂ)⁻¹‖ = 1 := by
    rw [norm_inv, Circle.norm_coe, inv_one]
  have hlog : MeasurePreserving ℓ νJ ((η univ) • νR) :=
    ⟨sLocalLogNorm_measurable, sLocalLogNorm_map_intervalSobolevMeasure τ hτ a b s⟩
  exact exists_normalizedCharacterPullbackL2 νJ νR ℓ (η univ) hM hMpos hlog _ hχ hχnorm

/-- The angular Fourier coefficient of a weighted quotient function in log
coordinates equals its quotient Mellin coefficient at the corresponding exponent. -/
theorem sLocalLogAngularFourier_eq_mellin
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ)
    (hχ : ∀ t : ℝ≥0ˣ, χ (QuotientGroup.mk (τ t)) = 1)
    (P : Jₛ → ℂ) (a : ℝ)
    (hP : Integrable (fun q ↦ (Real.exp (a * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ)
    (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ∫ k : J₁, star (χ k.val : ℂ) *
      ((Real.exp (a * x) : ℂ) * P (k.val * QuotientGroup.mk (τ (expUnit x)))) ∂η) ξ =
      ∫ q : Jₛ, star (χ q : ℂ) * P q *
        (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
          ((a : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) ∂μ := by
  let C (z : J₁ × ℝ) : Jₛ := z.1.val * QuotientGroup.mk (τ (expUnit z.2))
  let W (q : Jₛ) := (Real.exp (a * logSIdeleQuotientNorm F S q) : ℂ) * P q
  let G (q : Jₛ) := star (χ q : ℂ) * P q *
    (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
      ((a : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I)
  have hC : MeasurePreserving C ((η).prod volume) μ := sLocalLogProduct_measurePreserving τ hτ
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let : (η).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  have hnorm (q : Jₛ) : 0 < ((sIdeleQuotientNorm F S q).val : ℝ) :=
    NNReal.coe_pos.mpr (Units.zero_lt _)
  have hpow (q : Jₛ) :
      (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
          ((a : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) =
        Complex.exp ((-(2 * Real.pi * (logSIdeleQuotientNorm F S q * ξ)) : ℝ) * Complex.I) *
          (Real.exp (a * logSIdeleQuotientNorm F S q) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hnorm q).ne'),
      ← Complex.ofReal_log (hnorm q).le, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    change ((logSIdeleQuotientNorm F S q : ℝ) : ℂ) * _ = _
    push_cast
    ring
  have hfreq : Continuous (fun q : Jₛ ↦ star (χ q : ℂ)) :=
    (continuous_subtype_val.comp χ.continuous).star
  have hlogMeas := sLocalLogNorm_measurable (F := F) (S := S)
  have hphase : Measurable (fun q : Jₛ ↦
      Complex.exp ((-(2 * Real.pi * (logSIdeleQuotientNorm F S q * ξ)) : ℝ) * Complex.I)) := by
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_const.mul (hlogMeas.mul_const ξ)).neg)).mul_const _)
  have hG : Integrable G μ := by
    have he (q : Jₛ) : G q =
        (star (χ q : ℂ) * Complex.exp
          ((-(2 * Real.pi * (logSIdeleQuotientNorm F S q * ξ)) : ℝ) * Complex.I)) * W q := by
      dsimp [G, W]
      rw [hpow]
      ring
    refine Integrable.congr (f := fun q ↦ _ * W q) ?_ (ae_of_all _ fun q ↦ (he q).symm)
    apply hP.mono ((hfreq.measurable.mul hphase).aestronglyMeasurable.mul hP.aestronglyMeasurable)
    exact ae_of_all _ fun q ↦ by
      change ‖_ * W q‖ ≤ ‖W q‖
      simp [Complex.norm_exp]
  have hlog (z : J₁ × ℝ) : logSIdeleQuotientNorm F S (C z) = z.2 := by
    change Real.log ((sIdeleQuotientNorm F S (C z)).val : ℝ) = _
    rw [show C z = z.1.val * QuotientGroup.mk (τ (expUnit z.2)) from rfl,
      map_mul, MonoidHom.mem_ker.mp z.1.property, one_mul, sIdeleQuotientNorm_mk, hτ]
    change Real.log ((Real.exp z.2).toNNReal : ℝ) = z.2
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
  have hchar (z : J₁ × ℝ) : χ (C z) = χ z.1.val := by
    simp [C, map_mul, hχ]
  rw [Real.fourier_eq']
  change _ = ∫ q, G q ∂μ
  have hm : AEStronglyMeasurable G (((η).prod volume).map C) :=
    hC.map_eq.symm ▸ hG.aestronglyMeasurable
  have hmap := integral_map hC.measurable.aemeasurable hm
  rw [hC.map_eq] at hmap
  refine Eq.trans ?_ hmap.symm
  refine Eq.trans ?_ (integral_prod_symm (G ∘ C) (hC.integrable_comp_of_integrable hG)).symm
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  change _ = G (C (k, x))
  dsimp only [G]
  rw [hchar (k, x), hpow, hlog (k, x)]
  simp only [RCLike.inner_apply, conj_trivial]
  unfold C
  ring_nf

/-- Every angular character extends to the quotient by requiring that it be
trivial on the selected norm section. -/
theorem exists_sLocalAngularCharacterExtension
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) : ∃ χ : PontryaginDual Jₛ,
      (∀ k : J₁, χ k.val = ω k) ∧
      (∀ t : ℝ≥0ˣ, χ (QuotientGroup.mk (τ t)) = 1) := by
  let q : Iₛ →ₜ* Jₛ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let σ := q.comp τ
  let nrm := sIdeleQuotientNorm F S
  have hσ (t : ℝ≥0ˣ) : nrm (σ t) = t :=
    (sIdeleQuotientNorm_mk F S (τ t)).trans (hτ t)
  let c (y : Jₛ) : J₁ := ⟨y * (σ (nrm y))⁻¹, by
    change nrm (y * (σ (nrm y))⁻¹) = 1
    rw [map_mul, map_inv, hσ, mul_inv_cancel]⟩
  let r : Jₛ →ₜ* J₁ := ⟨{
    toFun := c
    map_one' := by
      apply Subtype.ext
      simp [c]
    map_mul' := by
      intro y z
      apply Subtype.ext
      simp only [c, map_mul, mul_inv_rev, Subgroup.coe_mul]
      ac_rfl },
    (continuous_id.mul (σ.continuous.comp
      (isProperMap_sIdeleQuotientNorm F S).continuous).inv).subtype_mk _⟩
  refine ⟨ω.comp r, ?_, ?_⟩
  · intro k
    change ω (c k.val) = ω k
    congr 1
    apply Subtype.ext
    have hk : nrm k.val = 1 := k.property
    simp [c, hk]
  · intro t
    change ω (c (σ t)) = 1
    have ht : c (σ t) = 1 := by
      apply Subtype.ext
      simp [c, hσ]
    rw [ht, map_one]

local notation "mass" => ((Measure.real η univ : ℝ) : ℂ)
set_option quotPrecheck false in
local notation "mellin[" χ "," P "," ξ "]" =>
  (∫ q : Jₛ, star (χ q : ℂ) * P q *
    (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
      ((1 / 2 : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) ∂μ)

/-- Evaluate the normalized selected angular projection at norm one from its
critical-line quotient Mellin coefficients. -/
theorem sLocalAngularProjection_eq_mellinIntegral
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (P : Jₛ → ℂ) (hP : Continuous P)
    (hInt : Integrable (fun q ↦ (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ)
    (Z : ℝ → ℂ) (hZ : Integrable Z) (hM : ∀ ξ : ℝ, mellin[χ,P,ξ] = mass * Z ξ) :
    mass⁻¹ * (∫ k : J₁, star (χ k.val : ℂ) * P k.val ∂η) = ∫ ξ : ℝ, Z ξ := by
  let : BorelSpace J₁ := ⟨rfl⟩
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let : (η).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  let C (z : J₁ × ℝ) : Jₛ := z.1.val * QuotientGroup.mk (τ (expUnit z.2))
  let f (z : J₁ × ℝ) : ℂ := (Real.exp ((1 / 2 : ℝ) * z.2) : ℂ) * P (C z)
  let ω : PontryaginDual J₁ := χ.comp ⟨Subgroup.subtype J₁, continuous_subtype_val⟩
  let A := compactAngularCoefficient η ω f
  have hC : MeasurePreserving C ((η).prod volume) μ := sLocalLogProduct_measurePreserving τ hτ
  have hLog (z : J₁ × ℝ) : logSIdeleQuotientNorm F S (C z) = z.2 := by
    change Real.log ((sIdeleQuotientNorm F S (C z)).val : ℝ) = _
    rw [show C z = z.1.val * QuotientGroup.mk (τ (expUnit z.2)) from rfl,
      map_mul, MonoidHom.mem_ker.mp z.1.property, one_mul, sIdeleQuotientNorm_mk, hτ]
    change Real.log ((Real.exp z.2).toNNReal : ℝ) = z.2
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp]
  have hfInt : Integrable f ((η).prod volume) := by
    refine (hC.integrable_comp_of_integrable hInt).congr (ae_of_all _ fun z ↦ ?_)
    change (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S (C z)) : ℂ) * P (C z) = f z
    rw [hLog]
  have hExp : Continuous expUnit := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact continuous_real_toNNReal.comp Real.continuous_exp
  have hCc : Continuous C :=
    (continuous_subtype_val.comp continuous_fst).mul
      (QuotientGroup.continuous_mk.comp (τ.continuous.comp (hExp.comp continuous_snd)))
  have hfc : Continuous f :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul (hP.comp hCc)
  have hAc : Continuous A := continuous_compactAngularCoefficient η ω hfc
  have hAi : Integrable A := integrable_compactAngularCoefficient η ω hfInt
  have hF : 𝓕 A = fun ξ : ℝ ↦ mass * Z ξ := by
    funext ξ
    have h := sLocalLogAngularFourier_eq_mellin τ hτ χ hχ P (1 / 2) hInt ξ
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
    exact h.trans (hM ξ)
  have hFi : Integrable (𝓕 A) := hF.symm ▸ hZ.const_mul mass
  have hInv := (hAi.fourierInv_fourier_eq hFi (v := 0) hAc.continuousAt).symm
  have hInv' : A 0 = mass * ∫ ξ : ℝ, Z ξ := by
    rw [hInv, Real.fourierInv_eq, hF]
    simp [integral_const_mul]
  have h0 : A 0 = ∫ k : J₁, star (χ k.val : ℂ) * P k.val ∂η := by
    unfold A compactAngularCoefficient f
    simp [ω, C]
    rfl
  have hmass : 0 < Measure.real η univ := measureReal_univ_pos
  have hm : mass ≠ 0 := Complex.ofReal_ne_zero.mpr hmass.ne'
  rw [← h0, hInv', inv_mul_cancel_left₀ hm]

local notation "cπ" => (2 * Real.pi : ℝ)
local notation "crit[" r "]" => ((1 / 2 : ℂ) + ((r : ℝ) : ℂ) * Complex.I)
set_option quotPrecheck false in
local notation "chart[" χ "," z "]" =>
  quasiCharacterNormTwist (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z
local notation "Rho[" χ "," z "]" => sLocalRhoFactor (chart[χ,z])
local notation "Zeta[" b "," χ "," z "]" => sLocalIdelicZetaIntegral b (chart[χ,z])

/-- The selected norm-one orbital projection agrees with the two-Tate-factor
phase pairing when the source zeta integral supplies the stated Schwartz profile. -/
theorem sLocalAngularProjection_eq_twoTatePhase
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (P : Jₛ → ℂ) (hP : Continuous P)
    (hInt : Integrable (fun q ↦ (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ)
    (b : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (h : 𝓢(ℝ, ℂ)) (t : ℝ)
    (hTate : ∀ ξ : ℝ, mellin[χ,P,ξ] = Rho[χ⁻¹,crit[-(cπ * ξ)]] *
      Rho[χ,1 + (t : ℂ) * Complex.I - crit[-(cπ * ξ)]] *
      Zeta[b,χ⁻¹,crit[-(cπ * ξ)] - (t : ℂ) * Complex.I])
    (hProfile : ∀ ξ : ℝ, Zeta[b,χ⁻¹,crit[-(cπ * ξ)] - (t : ℂ) * Complex.I] =
      mass * (𝓕 h : 𝓢(ℝ, ℂ)) (-ξ - t / cπ)) :
    mass⁻¹ * (∫ k : J₁, star (χ k.val : ℂ) * P k.val ∂η) =
      ∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
        (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]]) := by
  let G (x : ℝ) : ℂ := (𝓕 h : 𝓢(ℝ, ℂ)) x *
    (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]])
  have hCrit (x : ℝ) : (crit[x]).re = 1 / 2 := by
    norm_num [Complex.add_re, Complex.mul_re]
  have hR (κ : PontryaginDual Jₛ) : Continuous (fun x : ℝ ↦ Rho[κ,crit[x]]) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hc : Continuous (fun y : ℝ ↦ crit[y]) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hr : ContinuousAt (fun z : ℂ ↦ Rho[κ,z]) (crit[x]) :=
      (sLocalRhoFactor_analyticAt_criticalLine κ _ (hCrit x)).continuousAt
    exact hr.comp (f := fun y : ℝ ↦ crit[y]) hc.continuousAt
  have hGC : Continuous G := by
    exact (𝓕 h : 𝓢(ℝ, ℂ)).continuous.mul
      (((hR χ).comp ((continuous_const.mul continuous_id).neg)).mul
        ((hR χ⁻¹).comp ((continuous_const.mul continuous_id).add continuous_const)))
  have hGI : Integrable G := by
    apply (𝓕 h : 𝓢(ℝ, ℂ)).integrable.mono hGC.aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by
      have h₁ := sLocalRhoFactor_norm_criticalLine χ _ (hCrit (-(cπ * x)))
      have h₂ := sLocalRhoFactor_norm_criticalLine χ⁻¹ _ (hCrit (cπ * x + t))
      dsimp only [G]
      rw [norm_mul, norm_mul]
      exact le_of_eq (congrArg (‖(𝓕 h : 𝓢(ℝ, ℂ)) x‖ * ·)
        ((congrArg₂ (· * ·) h₁ h₂).trans (one_mul _)) |>.trans (mul_one _))
  let X (ξ : ℝ) := -ξ - t / cπ
  have hX : MeasurePreserving X (volume : Measure ℝ) volume := by
    simpa only [X, Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-(t / cπ))).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hc : cπ ≠ 0 := by positivity
  have harg (ξ : ℝ) : cπ * X ξ = -(cπ * ξ) - t := by
    dsimp [X]
    field_simp [hc]
  have hM (ξ : ℝ) : mellin[χ,P,ξ] = mass * G (X ξ) := by
    have h₁ : 1 + (t : ℂ) * Complex.I - crit[-(cπ * ξ)] = crit[-(cπ * X ξ)] := by
      rw [harg]
      push_cast
      ring
    have h₂ : cπ * X ξ + t = -(cπ * ξ) := by rw [harg]; ring
    rw [hTate, hProfile, h₁]
    dsimp only [G, X]
    rw [show cπ * (-ξ - t / cπ) + t = -(cπ * ξ) from h₂]
    ring
  calc
    _ = ∫ ξ : ℝ, G (X ξ) :=
      sLocalAngularProjection_eq_mellinIntegral τ hτ χ hχ P hP hInt (G ∘ X)
        (hX.integrable_comp_of_integrable hGI) hM
    _ = ∫ x : ℝ, G x := by
      have hm : AEStronglyMeasurable G ((volume : Measure ℝ).map X) :=
        hX.map_eq.symm ▸ hGI.aestronglyMeasurable
      have hmap := integral_map hX.measurable.aemeasurable hm
      rw [hX.map_eq] at hmap
      exact hmap.symm

set_option maxHeartbeats 400000 in
/-- The half-density inversion of a quotient theta test turns its source zeta
integral into the Fourier transform of the normalized angular profile. -/
private theorem sLocalIdelicZetaIntegral_eq_invertedAngularProfile_aux
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (b : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (Φ : Jₛ → ℂ) (h : 𝓢(ℝ, ℂ))
    (hΘ : ∀ q : Jₛ, (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) *
      sLocalAdelicThetaOnClasses F S b q = Φ q⁻¹)
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) (ξ : ℝ) :
    Zeta[b,χ⁻¹,crit[-(cπ * ξ)]] = mass * (𝓕 h : 𝓢(ℝ, ℂ)) (-ξ) := by
  let θ (q : Jₛ) := sLocalAdelicThetaOnClasses F S b q
  let σ₀ : ℝ≥0ˣ →ₜ* Jₛ := (⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ : Iₛ →ₜ* Jₛ).comp τ
  let σ (x : ℝ) := σ₀ (expUnit x)
  have he (x : ℝ) : ((expUnit x : ℝ≥0ˣ).val : ℝ) = Real.exp x :=
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hσinv (x : ℝ) : σ (-x) = (σ x)⁻¹ := by
    have he' : expUnit (-x) = (expUnit x)⁻¹ := by
      apply Units.ext
      apply NNReal.eq
      rw [he, Units.val_inv_eq_inv_val, NNReal.coe_inv, he, Real.exp_neg]
    change σ₀ (expUnit (-x)) = (σ₀ (expUnit x))⁻¹
    rw [he', map_inv]
  have hLog (k : J₁) (x : ℝ) : logSIdeleQuotientNorm F S (k.val * σ x) = x := by
    change Real.log ((sIdeleQuotientNorm F S
      (k.val * QuotientGroup.mk (τ (expUnit x)))).val : ℝ) = _
    rw [map_mul, MonoidHom.mem_ker.mp k.property, one_mul, sIdeleQuotientNorm_mk, hτ,
      he, Real.log_exp]
  have hWPow (q : Jₛ) :
      (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) := by
    have hn : 0 < ((sIdeleQuotientNorm F S q).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
      ← Complex.ofReal_log hn.le, Complex.ofReal_exp]
    congr 1
    change ((logSIdeleQuotientNorm F S q : ℝ) : ℂ) * _ = _
    push_cast
    ring
  have hI : Integrable (fun q ↦ (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * θ q) μ := by
    have hI' := sLocalThetaMellinIntegral_integrable b (chart[(1 : PontryaginDual Jₛ),1 / 2])
      ⟨1, 1 / 2, by norm_num, rfl⟩
    refine hI'.congr (ae_of_all _ fun q ↦ ?_)
    change θ q * ((1 : ℂ) *
      (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = _
    rw [one_mul, hWPow q, mul_comm]
  let A (x : ℝ) : ℂ := ∫ k : J₁, star (χ k.val : ℂ) *
    ((Real.exp ((1 / 2 : ℝ) * x) : ℂ) * θ (k.val * σ x)) ∂η
  have hζ := sLocalLogAngularFourier_eq_mellin τ hτ χ hχ θ (1 / 2) hI ξ
  have hEq : 𝓕 A ξ = Zeta[b,χ⁻¹,crit[-(cπ * ξ)]] := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hζ
    change 𝓕 A ξ = _ at hζ
    refine hζ.trans ?_
    have hp : (crit[-(cπ * ξ)]).re > 0 := by
      norm_num [Complex.add_re, Complex.mul_re]
    have hm := sLocalThetaMellinIntegral_eq_zeta b
      (x := chart[χ⁻¹,crit[-(cπ * ξ)]]) ⟨χ⁻¹, _, hp, rfl⟩
    refine Eq.trans ?_ hm
    change _ = ∫ q : Jₛ, θ q *
      (((χ⁻¹) q : ℂ) *
        (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ crit[-(cπ * ξ)]) ∂μ
    apply integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    have hχstar : star (χ q : ℂ) = ((χ⁻¹) q : ℂ) :=
      (Circle.coe_inv_eq_conj (χ q)).symm
    have hw : crit[-(cπ * ξ)] = (1 / 2 : ℂ) - (cπ * ξ : ℝ) * Complex.I := by
      push_cast
      ring
    rw [hχstar, hw]
    ring
  have hA : A = fun x ↦ mass * h (-x) := by
    funext x
    let : BorelSpace J₁ := ⟨rfl⟩
    let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
      ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
    let : (η).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
    let : (η).Regular :=
      (sLocalNormOneQuotientMeasure_existsUnique (F := F) (S := S)).exists.choose_spec.2.1
    calc
      A x = ∫ k : J₁, star (χ k.val : ℂ) * Φ ((k.val * σ x)⁻¹) ∂η := by
        unfold A
        apply integral_congr_ae (ae_of_all _ fun k ↦ ?_)
        refine congrArg (star (χ k.val : ℂ) * ·) (Eq.trans ?_ (hΘ (k.val * σ x)))
        exact congrArg (fun y : ℝ ↦ (Real.exp ((1 / 2 : ℝ) * y) : ℂ) * θ (k.val * σ x))
          (hLog k x).symm
      _ = ∫ k : J₁, star (χ ((k⁻¹ : J₁).val) : ℂ) * Φ (((k⁻¹ : J₁).val * σ x)⁻¹) ∂η :=
        (integral_inv_eq_self (fun k : J₁ ↦ star (χ k.val : ℂ) * Φ ((k.val * σ x)⁻¹)) η).symm
      _ = ∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * σ (-x)) ∂η := by
        apply integral_congr_ae (ae_of_all _ fun k ↦ ?_)
        have hStar : star (((χ k.val)⁻¹ : Circle) : ℂ) = (χ k.val : ℂ) :=
          (congrArg star (Circle.coe_inv_eq_conj (χ k.val))).trans (star_star _)
        rw [Subgroup.coe_inv, map_inv, hStar, hσinv, mul_inv_rev, inv_inv,
          mul_comm (σ x)⁻¹ k.val]
      _ = _ := hRadial (-x)
  rw [← hEq, hA]
  have hFour : 𝓕 (fun x : ℝ ↦ mass * h (-x)) ξ = mass * 𝓕 (fun x : ℝ ↦ h (-x)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hFour, ← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg,
    ← SchwartzMap.fourier_coe]

/-- The inverted source test supplies the shifted critical-line Fourier profile
needed for the two-Tate-factor phase pairing. -/
theorem sLocalIdelicZetaIntegral_eq_invertedAngularProfile
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (b : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (Φ : Jₛ → ℂ) (h : 𝓢(ℝ, ℂ))
    (hΘ : ∀ q : Jₛ, (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) *
      sLocalAdelicThetaOnClasses F S b q = Φ q⁻¹)
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) (t ξ : ℝ) :
    Zeta[b,χ⁻¹,crit[-(cπ * ξ)] - (t : ℂ) * Complex.I] =
      mass * (𝓕 h : 𝓢(ℝ, ℂ)) (-ξ - t / cπ) := by
  have hc : cπ ≠ 0 := by positivity
  have harg : cπ * (ξ + t / cπ) = cπ * ξ + t := by
    field_simp [hc]
  have hw : crit[-(cπ * ξ)] - (t : ℂ) * Complex.I = crit[-(cπ * (ξ + t / cπ))] := by
    rw [harg]
    push_cast
    ring
  rw [hw, sLocalIdelicZetaIntegral_eq_invertedAngularProfile_aux τ hτ χ hχ b Φ h hΘ hRadial]
  congr 2
  ring

/-- Off-type vanishing on the critical line identifies the selected angular
average with the actual periodized value at the identity. -/
theorem sLocalNormalizedAngularIntegral_eq_value_of_mellin_vanishes_off_character
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) (P : Jₛ → ℂ) (hP : Continuous P)
    (hInt : Integrable (fun q ↦ (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ)
    (hOff : ∀ κ : PontryaginDual Jₛ, (∀ r : ℝ≥0ˣ, κ (QuotientGroup.mk (τ r)) = 1) →
      (∃ k : J₁, κ k.val ≠ ω k) → ∀ ξ : ℝ, mellin[κ,P,ξ] = 0) :
    mass⁻¹ * (∫ k : J₁, star (ω k : ℂ) * P k.val ∂η) = P 1 := by
  let : BorelSpace J₁ := ⟨rfl⟩
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : IsClosed (sProjectedDiagonal F S : Set Iₛ) := isClosed_sProjectedDiagonal
  let : T2Space Jₛ := inferInstance
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let : (η).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : (η).Regular :=
    (sLocalNormOneQuotientMeasure_existsUnique (F := F) (S := S)).exists.choose_spec.2.1
  have hmass : mass ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  have hType (ψ : PontryaginDual J₁) (hψ : ψ ≠ ω) :
      (∫ k : J₁, star (ψ k : ℂ) * P k.val ∂η) = 0 := by
    obtain ⟨κ, hK, hSec⟩ := exists_sLocalAngularCharacterExtension τ hτ ψ
    have hdiff : ∃ k : J₁, κ k.val ≠ ω k := by
      by_contra! hEq
      apply hψ
      exact DFunLike.ext _ _ fun k ↦ (hK k).symm.trans (hEq k)
    have he := sLocalAngularProjection_eq_mellinIntegral τ hτ κ hSec P hP hInt
      (fun _ ↦ 0) (integrable_zero _ _ _) (fun ξ ↦ by simpa using hOff κ hSec hdiff ξ)
    have hz : mass⁻¹ * (∫ k : J₁, star (ψ k : ℂ) * P k.val ∂η) = 0 := by
      simpa only [hK, integral_zero] using he
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hmass)
  have hv := continuous_angular_eq_of_integral_vanishes_off_character η ω
    (hP.comp continuous_subtype_val) hType 1
  simpa only [Function.comp_apply, Subgroup.coe_one, map_one, Circle.coe_one, one_mul] using hv.symm

set_option maxHeartbeats 600000 in
/-- The two-Tate-factor identity preserves the single angular mode of the
inverted source, so its selected angular average is the full orbital value. -/
theorem sLocalNormalizedAngularIntegral_eq_value_of_twoTate
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (ω : PontryaginDual J₁) (P : Jₛ → ℂ) (hP : Continuous P)
    (hInt : Integrable (fun q ↦ (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ)
    (b : SchwartzBruhat (Multiplicative (SAdeleRing F S))) (Φ : Jₛ → ℂ) (t : ℝ)
    (hΘ : ∀ q : Jₛ, (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) *
      sLocalAdelicThetaOnClasses F S b q = Φ q⁻¹)
    (hΦ : ∀ (k : J₁) (q : Jₛ), Φ (k.val * q) = star (ω k : ℂ) * Φ q)
    (hTate : ∀ κ : PontryaginDual Jₛ, (∀ r : ℝ≥0ˣ, κ (QuotientGroup.mk (τ r)) = 1) →
      ∀ ξ : ℝ, mellin[κ,P,ξ] = Rho[κ⁻¹,crit[-(cπ * ξ)]] *
        Rho[κ,1 + (t : ℂ) * Complex.I - crit[-(cπ * ξ)]] *
        Zeta[b,κ⁻¹,crit[-(cπ * ξ)] - (t : ℂ) * Complex.I]) :
    mass⁻¹ * (∫ k : J₁, star (ω k : ℂ) * P k.val ∂η) = P 1 := by
  classical
  apply sLocalNormalizedAngularIntegral_eq_value_of_mellin_vanishes_off_character τ hτ ω P hP hInt
  intro κ hSec ⟨k₀, hk₀⟩ ξ
  let ψ : PontryaginDual J₁ := κ.comp ⟨Subgroup.subtype J₁, continuous_subtype_val⟩
  have hψ : ω ≠ ψ := by
    intro hEq
    exact hk₀ (DFunLike.congr_fun hEq.symm k₀)
  let : BorelSpace J₁ := ⟨rfl⟩
  let : T2Space Iₛ := (sIdeleGroup_description F S).2.1
  let : IsClosed (sProjectedDiagonal F S : Set Iₛ) := isClosed_sProjectedDiagonal
  let : T2Space Jₛ := inferInstance
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let : (η).IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  have hRadial (x : ℝ) :
      (∫ k : J₁, (κ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * (0 : 𝓢(ℝ, ℂ)) x := by
    let q : Jₛ := QuotientGroup.mk (τ (expUnit x))
    calc
      _ = (∫ k : J₁, star (ω k : ℂ) * (ψ k : ℂ) ∂η) * Φ q := by
        rw [← integral_mul_const]
        apply integral_congr_ae (ae_of_all _ fun k ↦ ?_)
        change (κ k.val : ℂ) * Φ (k.val * q) = (star (ω k : ℂ) * (κ k.val : ℂ)) * Φ q
        rw [hΦ]
        ring
      _ = _ := by
        rw [integral_character_pair η ω ψ, show (if ω = ψ then mass else 0) = 0 by simp [hψ]]
        simp
  have hZ := sLocalIdelicZetaIntegral_eq_invertedAngularProfile τ hτ κ hSec b Φ 0 hΘ hRadial t ξ
  have hZ0 : Zeta[b,κ⁻¹,crit[-(cπ * ξ)] - (t : ℂ) * Complex.I] = 0 := by simpa using hZ
  rw [hTate κ hSec ξ, hZ0, mul_zero]

end CanonicalLogProduct

end RiemannMasullo
