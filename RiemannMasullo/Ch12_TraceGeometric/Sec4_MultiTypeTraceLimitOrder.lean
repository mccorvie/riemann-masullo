module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalPolarTraceLimitOrder
import RiemannMasullo.Ch09_HardySobolev.Sec3
import RiemannMasullo.Ch12_TraceGeometric.Sec4_PolarProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedProjectionDefectLimit
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ReciprocalAnnulusCenteredPlateau
import RiemannMasullo.Ch12_TraceGeometric.Sec4_InverseRadiusLaw
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarTransport
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualAmbientAnnulusComparison
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FixedAnnulusTracePrerequisites
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SmoothRadiusLawCofinal
import RiemannMasullo.Ch12_TraceGeometric.Sec4_InverseRadiusModulatedCutoff
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AngularConvolutionSupport
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularProjectionDefect
import Mathlib.Tactic.Choose

/-!
# The cofinal trace limit at every Sobolev order for a finite sum of angular types

Theorem 12.4.1.1 (#7354) for a test that is a finite sum of angular types, at every Sobolev
order `s ≥ 0`, along the square-root path, with the polar trace correction of the trivial type.

`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_laws` is L13
with its polar conjunct (`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`)
for *given* smooth radius laws `σ γ` on the path, instead of laws chosen inside the proof. It
adds two facts about the same operators: their range has the angular type of the test
(`u (h⁻¹ x) = χ(h) u(x)` almost everywhere, for every norm-one class `h`), and the trace of the
uncompressed operator is the raw orbital diagonal.

`exists_sLocalTrace_sqrtPath_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar` is
the theorem for a finite family of components of pairwise distinct angular types: one pair of
laws, hence one spatial cutoff and one frequency cutoff for all of them, the operator `Σⱼ Cⱼ`,
and its compression to the closed sum of the full bands of the types. Translations by norm-one
classes preserve the Sobolev measure, so vectors of distinct angular types are orthogonal; the
generators of each band, and the range of each `Cⱼ`, have the type of their component. The
compressed trace is therefore the sum of the single-type compressed traces, and each tends to
its sharp orbital sum (L13).

Both steps are stated once, for use along other cofinal filters as well:
`sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType` is the range statement for every
cutoff pair of the defect identity whose spatial cutoff is a function of the norm, and
`hilbertTrace_compress_iSup_sLocalFullPWSobolev_sum_eq` and
`hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_polarFree_of_ne_one` are the splitting of the
compressed traces at one radius.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ContDiff ENNReal NNReal NumberField.AdeleRing SchwartzMap Topology
  InnerProductSpace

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

local instance instSIdeleT2MultiTypeTraceOrder : T2Space I :=
  (sIdeleGroup_description F S).2.1

local instance instMultiTypeOrderFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

local instance instMultiTypeOrderInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

/-! ### Angular types of vectors of the quotient Sobolev spaces

A vector `u` of `W(s)` has angular type `χ` when `u (h⁻¹ x) = χ(h) u(x)` for Haar-almost every
`x`, for every norm-one class `h`; equivalently `u (x h) = χ(h)⁻¹ u(x)`, the convention of the
hypothesis `hΦ` on the test and of `sLocalHomogeneousAdelicThetaLinearMap_mul_normOne`. -/

section AngularType

/-- Almost everywhere for a quotient Sobolev measure is almost everywhere for Haar measure. -/
private theorem ae_sobolev_iff_haar (s : ℝ) {P : J → Prop} :
    (∀ᵐ q ∂ν(s), P q) ↔ ∀ᵐ q ∂μJ, P q := by
  have hm : Measurable (fun q : J ↦ intervalSobolevDensity 0 0 s (ℓ q)) :=
    (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s).measurable
  constructor
  · intro h
    exact Isolated.levelPolarTransport_ae_of_withDensity hm.aemeasurable
      (fun q ↦ mul_pos (lt_max_of_lt_left (Real.exp_pos _))
        (Real.rpow_pos_of_pos (by positivity) _)) h
  · intro h
    exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. The density of the quotient Sobolev measure
`ν(s)` with respect to Haar measure depends only on the norm, so it does not change under
translation by a norm-one class `h`. -/
theorem density_normOne_translate (s : ℝ) (h : J₁) (x : J) :
    intervalSobolevDensity 0 0 s (ℓ (h.val⁻¹ * x)) = intervalSobolevDensity 0 0 s (ℓ x) := by
  have hh : sIdeleQuotientNorm F S h.val = 1 := MonoidHom.mem_ker.mp h.prop
  have hn : sIdeleQuotientNorm F S (h.val⁻¹ * x) = sIdeleQuotientNorm F S x := by
    rw [map_mul, map_inv, hh, inv_one, one_mul]
  change intervalSobolevDensity 0 0 s (Real.log ((sIdeleQuotientNorm F S (h.val⁻¹ * x)).val : ℝ)) =
    intervalSobolevDensity 0 0 s (Real.log ((sIdeleQuotientNorm F S x).val : ℝ))
  rw [hn]

/-- The quotient Sobolev measure is invariant under left translation by a norm-one class. -/
private theorem integral_sobolev_translate_normOne (s : ℝ) (h : J₁) (G : J → ℂ) :
    ∫ x, G (h.val⁻¹ * x) ∂ν(s) = ∫ x, G x ∂ν(s) := by
  let w : J → ℝ≥0 := fun q ↦ (intervalSobolevDensity 0 0 s (ℓ q)).toNNReal
  have hw : Measurable w :=
    (continuous_real_toNNReal.comp
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)).measurable
  have hν : (ν(s) : Measure J) = (μJ).withDensity (fun q ↦ (w q : ℝ≥0∞)) := rfl
  have hinv (x : J) : w (h.val⁻¹ * x) = w x := by
    simp only [w, density_normOne_translate]
  rw [hν, integral_withDensity_eq_integral_smul hw, integral_withDensity_eq_integral_smul hw]
  have key := integral_mul_left_eq_self (μ := μJ) (fun y ↦ w y • G y) h.val⁻¹
  simp only [hinv] at key
  exact key

/-- Two circle values whose conjugate product is one are equal. -/
private theorem circle_eq_of_conj_mul_eq_one {a b : Circle}
    (h : (starRingEnd ℂ) (a : ℂ) * (b : ℂ) = 1) : a = b := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, Circle.coe_eq_one] at h
  exact inv_mul_eq_one.mp h

/-- A function almost everywhere equal to a function of angular type `χ` has type `χ`. -/
private theorem angularType_of_ae_eq {χ : PontryaginDual J₁} {u v : J → ℂ}
    (hv : ∀ h : J₁, ∀ᵐ x ∂μJ, v (h.val⁻¹ * x) = (χ h : ℂ) * v x) (huv : u =ᵐ[μJ] v) :
    ∀ h : J₁, ∀ᵐ x ∂μJ, u (h.val⁻¹ * x) = (χ h : ℂ) * u x := by
  intro h
  have hcomp := (measurePreserving_mul_left μJ h.val⁻¹).quasiMeasurePreserving.ae_eq_comp huv
  filter_upwards [hv h, hcomp, huv] with x hx hx' hx''
  simp only [Function.comp_apply] at hx'
  rw [hx', hx, hx'']

/-- Paper: Corollary 4.3.3.3(2), p. 183, for the norm-one classes acting on the quotient Sobolev
space. Vectors of distinct angular types are orthogonal, since the translations by norm-one
classes preserve the Sobolev measure. -/
private theorem inner_eq_zero_of_angularType {s : ℝ} {χ₁ χ₂ : PontryaginDual J₁}
    (hne : χ₁ ≠ χ₂) {u v : W(s)}
    (hu : ∀ h : J₁, ∀ᵐ x ∂μJ, (u : J → ℂ) (h.val⁻¹ * x) = (χ₁ h : ℂ) * (u : J → ℂ) x)
    (hv : ∀ h : J₁, ∀ᵐ x ∂μJ, (v : J → ℂ) (h.val⁻¹ * x) = (χ₂ h : ℂ) * (v : J → ℂ) x) :
    ⟪u, v⟫_ℂ = 0 := by
  obtain ⟨h, hh⟩ : ∃ h, χ₁ h ≠ χ₂ h := by
    by_contra! hall
    exact hne (PontryaginDual.ext hall)
  let c : ℂ := (starRingEnd ℂ) (χ₁ h : ℂ) * (χ₂ h : ℂ)
  have key : ∫ x, ⟪(u : J → ℂ) x, (v : J → ℂ) x⟫_ℂ ∂ν(s) =
      c * ∫ x, ⟪(u : J → ℂ) x, (v : J → ℂ) x⟫_ℂ ∂ν(s) := by
    calc ∫ x, ⟪(u : J → ℂ) x, (v : J → ℂ) x⟫_ℂ ∂ν(s)
        = ∫ x, ⟪(u : J → ℂ) (h.val⁻¹ * x), (v : J → ℂ) (h.val⁻¹ * x)⟫_ℂ ∂ν(s) :=
          (integral_sobolev_translate_normOne s h
            (fun x ↦ ⟪(u : J → ℂ) x, (v : J → ℂ) x⟫_ℂ)).symm
      _ = ∫ x, c * ⟪(u : J → ℂ) x, (v : J → ℂ) x⟫_ℂ ∂ν(s) := by
          refine integral_congr_ae ((ae_sobolev_iff_haar s).mpr ?_)
          filter_upwards [hu h, hv h] with x hx hx'
          rw [hx, hx']
          simp only [c, RCLike.inner_apply, map_mul]
          ring
      _ = c * ∫ x, ⟪(u : J → ℂ) x, (v : J → ℂ) x⟫_ℂ ∂ν(s) := integral_const_mul _ _
  rw [← MeasureTheory.L2.inner_def] at key
  have hc : c ≠ 1 := fun h1 ↦ hh (circle_eq_of_conj_mul_eq_one h1)
  have hz : (1 - c) * ⟪u, v⟫_ℂ = 0 := by
    rw [sub_mul, one_mul, ← key, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hc))

/-- Convolution with a test of type `χ` has type `χ` at every point. -/
private theorem lcaConvolution_normOne_translate {Φ : BruhatCompactSupport J}
    {χ : PontryaginDual J₁}
    (hΦ : ∀ (q : J) (h : J₁), Φ.val (q * h.val) = (χ h : ℂ)⁻¹ * Φ.val q)
    (g : J → ℂ) (h : J₁) (x : J) :
    lcaConvolution μJ Φ.val g (h.val⁻¹ * x) = (χ h : ℂ) * lcaConvolution μJ Φ.val g x := by
  unfold lcaConvolution
  calc (∫ y, Φ.val y * g (y⁻¹ * (h.val⁻¹ * x)) ∂μJ)
      = ∫ y, Φ.val (h.val⁻¹ * y) * g ((h.val⁻¹ * y)⁻¹ * (h.val⁻¹ * x)) ∂μJ :=
        (integral_mul_left_eq_self (μ := μJ)
          (fun y ↦ Φ.val y * g (y⁻¹ * (h.val⁻¹ * x))) h.val⁻¹).symm
    _ = ∫ y, (χ h : ℂ) * (Φ.val y * g (y⁻¹ * x)) ∂μJ := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have h1 : (h.val⁻¹ * y)⁻¹ * (h.val⁻¹ * x) = y⁻¹ * x := by
          rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        have h2 : Φ.val (h.val⁻¹ * y) = (χ h : ℂ) * Φ.val y := by
          have h3 : h.val⁻¹ * y = y * (h⁻¹ : J₁).val := by
            rw [Subgroup.coe_inv, mul_comm]
          rw [h3, hΦ y h⁻¹, map_inv, Circle.coe_inv, inv_inv]
        show Φ.val (h.val⁻¹ * y) * g ((h.val⁻¹ * y)⁻¹ * (h.val⁻¹ * x)) =
          (χ h : ℂ) * (Φ.val y * g (y⁻¹ * x))
        rw [h1, h2, mul_assoc]
    _ = (χ h : ℂ) * ∫ y, Φ.val y * g (y⁻¹ * x) ∂μJ := integral_const_mul _ _

/-- Paper: Step II of Theorem 12.4.1.1, p. 516. The action of a test of type `χ` on the
order-zero quotient Sobolev space has range of type `χ`. -/
private theorem testAction_angularType {Φ : BruhatCompactSupport J} {χ : PontryaginDual J₁}
    (hΦ : ∀ (q : J) (h : J₁), Φ.val (q * h.val) = (χ h : ℂ)⁻¹ * Φ.val q) (u : W(0)) :
    ∀ h : J₁, ∀ᵐ x ∂μJ,
      ((hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ u : W(0)) : J → ℂ) (h.val⁻¹ * x) =
        (χ h : ℂ) * ((hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ u : W(0)) : J → ℂ) x := by
  have hA : ((hardySobolevTestAction μJ Q 0 0 0 le_rfl le_rfl Φ u : W(0)) : J → ℂ) =ᵐ[μJ]
      lcaConvolution μJ Φ.val (u : J → ℂ) :=
    hardySobolevTestAction_apply μJ Q 0 0 0 le_rfl le_rfl Φ u
  exact angularType_of_ae_eq (fun h ↦ ae_of_all _ fun x ↦ lcaConvolution_normOne_translate hΦ _ h x)
    hA

/-- A cutoff multiplier by a function of the norm preserves the angular type. -/
private theorem cutoffMultiplier_angularType {χ : PontryaginDual J₁} (ρ : J → ℝ)
    (hm : Measurable ρ) (hb : ∀ x, |ρ x| ≤ 1)
    (hρ : ∀ (h : J₁) (x : J), ρ (h.val⁻¹ * x) = ρ x) {u : W(0)}
    (hu : ∀ h : J₁, ∀ᵐ x ∂μJ, (u : J → ℂ) (h.val⁻¹ * x) = (χ h : ℂ) * (u : J → ℂ) x) :
    ∀ h : J₁, ∀ᵐ x ∂μJ, ((lpCutoffMultiplier ν(0) ρ hm hb u : W(0)) : J → ℂ) (h.val⁻¹ * x) =
      (χ h : ℂ) * ((lpCutoffMultiplier ν(0) ρ hm hb u : W(0)) : J → ℂ) x := by
  refine angularType_of_ae_eq (v := fun x ↦ (ρ x : ℂ) * (u : J → ℂ) x) (fun h ↦ ?_)
    ((ae_sobolev_iff_haar 0).mp (lpCutoffMultiplier_apply ν(0) ρ hm hb u))
  filter_upwards [hu h] with x hx
  rw [hρ, hx]
  ring

/-- The order-`s` integral operator of `K₀(x, y) / w_s(y)` applies on representatives as the
order-zero integral operator of `K₀`. -/
private theorem integralKernelOperator_order_ae_eq {s : ℝ} (K0 Ks : J × J → ℂ)
    (hKs_eq : ∀ p, Ks p = K0 p / (intervalSobolevDensity 0 0 s (ℓ p.2) : ℂ))
    (hK0 : MemLp K0 2 ((ν(0) : Measure J).prod ν(0)))
    (hKs : MemLp Ks 2 ((ν(s) : Measure J).prod ν(s)))
    (Jc : W(s) →L[ℂ] W(0)) (hJc : ∀ g, (Jc g : J → ℂ) =ᵐ[ν(0)] (g : J → ℂ)) (g : W(s)) :
    ((integralKernelOperator ν(s) (hKs.toLp Ks)).val g : J → ℂ) =ᵐ[μJ]
      ((integralKernelOperator ν(0) (hK0.toLp K0)).val (Jc g) : J → ℂ) := by
  let w : J → ℝ≥0 := fun q ↦ (intervalSobolevDensity 0 0 s (ℓ q)).toNNReal
  have hw : Measurable w :=
    (continuous_real_toNNReal.comp
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)).measurable
  have hν : (ν(s) : Measure J) = (ν(0) : Measure J).withDensity (fun q ↦ (w q : ℝ≥0∞)) := by
    rw [intervalSobolevMeasure_zero_eq_sLocalQuotientTamagawaMeasure]
    rfl
  have key (G : J → ℂ) : ∫ y, G y ∂ν(s) = ∫ y, w y • G y ∂ν(0) := by
    rw [hν, integral_withDensity_eq_integral_smul hw]
  have hRows : ∀ᵐ x ∂ν(s), Integrable (fun y ↦ Ks (x, y) * (g : J → ℂ) y) ν(s) ∧
      (integralKernelOperator ν(s) (hKs.toLp Ks)).val g x =
        ∫ y, Ks (x, y) * (g : J → ℂ) y ∂ν(s) :=
    integralKernelOperator_apply_representatives ν(s) hKs g EventuallyEq.rfl
  have hRow0 : ∀ᵐ x ∂ν(0), Integrable (fun y ↦ K0 (x, y) * (g : J → ℂ) y) ν(0) ∧
      (integralKernelOperator ν(0) (hK0.toLp K0)).val (Jc g) x =
        ∫ y, K0 (x, y) * (g : J → ℂ) y ∂ν(0) :=
    integralKernelOperator_apply_representatives ν(0) hK0 (Jc g) (hJc g)
  filter_upwards [(ae_sobolev_iff_haar s).mp hRows, (ae_sobolev_iff_haar 0).mp hRow0]
    with x hxs hx0
  rw [hxs.2, hx0.2, key]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hpos : 0 < intervalSobolevDensity 0 0 s (ℓ y) :=
    mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hwy : (w y : ℝ) = intervalSobolevDensity 0 0 s (ℓ y) := Real.coe_toNNReal _ hpos.le
  have hne : (intervalSobolevDensity 0 0 s (ℓ y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  show w y • (Ks (x, y) * (g : J → ℂ) y) = K0 (x, y) * (g : J → ℂ) y
  rw [hKs_eq, NNReal.smul_def, hwy, Complex.real_smul]
  field_simp

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. The weighted theta generators of the full band of
type `χ` have type `χ`: for every norm-one class `h`, the generator of `f` at `h⁻¹ x` is `χ(h)`
times its value at `x`, for Haar-almost every `x`
(`sLocalHomogeneousAdelicThetaLinearMap_mul_normOne`). -/
theorem fullPWTheta_angularType {s : ℝ} (χ : PontryaginDual J₁)
    (f : SchwartzBruhat (Multiplicative (SAdeleRing F S))) (h : J₁) :
    ∀ᵐ x ∂μJ,
      (Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := s) one_half_pos χ f :
          J → ℂ) (h.val⁻¹ * x) =
        (χ h : ℂ) *
          (Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := s) one_half_pos χ f :
            J → ℂ) x := by
  let G : J → ℂ := fun x ↦ ((((Q x).val : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    sLocalHomogeneousAdelicThetaLinearMap F S χ f x
  have hrep : (Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := s) halfPos χ f :
      J → ℂ) =ᵐ[μJ] G :=
    (ae_sobolev_iff_haar s).mp
      (MemLp.coeFn_toLp (Isolated.sLocalFullPWTheta_memLp (F := F) (S := S) (s := s) halfPos χ f))
  refine angularType_of_ae_eq (fun h ↦ ae_of_all _ fun x ↦ ?_) hrep h
  have hh : sIdeleQuotientNorm F S h.val = 1 := MonoidHom.mem_ker.mp h.prop
  have hn : (Q (h.val⁻¹ * x)).val = (Q x).val := by
    change (sIdeleQuotientNorm F S (h.val⁻¹ * x)).val = (sIdeleQuotientNorm F S x).val
    rw [map_mul, map_inv, hh, inv_one, one_mul]
  have hθ : sLocalHomogeneousAdelicThetaLinearMap F S χ f (h.val⁻¹ * x) =
      (χ h : ℂ) * sLocalHomogeneousAdelicThetaLinearMap F S χ f x := by
    have h3 : h.val⁻¹ * x = x * (h⁻¹ : J₁).val := by
      rw [Subgroup.coe_inv, mul_comm]
    rw [h3, sLocalHomogeneousAdelicThetaLinearMap_mul_normOne, map_inv, Circle.coe_inv, inv_inv]
  simp only [G, hn, hθ]
  ring

/-- A vector of type `χ` is orthogonal to the full band of a different type `ψ`: it is orthogonal
to the generators of that band, which have type `ψ`. -/
private theorem inner_eq_zero_of_angularType_of_mem_fullBand {s : ℝ} (hs : 0 ≤ s)
    {χ ψ : PontryaginDual J₁} (hne : χ ≠ ψ) (Λ : ℝ) {u v : W(s)}
    (hu : ∀ h : J₁, ∀ᵐ x ∂μJ, (u : J → ℂ) (h.val⁻¹ * x) = (χ h : ℂ) * (u : J → ℂ) x)
    (hv : v ∈ Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs halfPos ψ Λ) :
    ⟪u, v⟫_ℂ = 0 := by
  have hmem : u ∈ ((sLocalPWTests (F := F) (S := S) (T := S) le_rfl
      (sLocalPWProductRegion S Λ)).map
        (Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := s) halfPos ψ))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    obtain ⟨f, -, rfl⟩ := Submodule.mem_map.mp hw
    exact inner_eq_zero_of_angularType hne hu (fullPWTheta_angularType ψ f)
  rw [← Submodule.orthogonal_closure] at hmem
  exact (Submodule.mem_orthogonal' _ _).mp hmem v hv

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. Full bands of distinct angular types are
orthogonal: for `χ ≠ ψ`, every vector of the full band `Isolated.sLocalFullPWSobolev` of type `χ`
and radius `Λ` is orthogonal to every vector of the full band of type `ψ` and radius `Λ'`. The
generators of the band of type `χ` have type `χ`, and translations by norm-one classes preserve
the Sobolev measure.
Reconstruction: the paper treats one angular type at a time; this is the orthogonality that
splits the compressed trace of a test with several types over the types. -/
theorem inner_eq_zero_of_mem_fullBand {s : ℝ} (hs : 0 ≤ s) {χ ψ : PontryaginDual J₁}
    (hne : χ ≠ ψ) (Λ Λ' : ℝ) {u v : W(s)}
    (hu : u ∈ Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs one_half_pos χ Λ)
    (hv : v ∈ Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs one_half_pos ψ Λ') :
    ⟪u, v⟫_ℂ = 0 := by
  have hmem : v ∈ ((sLocalPWTests (F := F) (S := S) (T := S) le_rfl
      (sLocalPWProductRegion S Λ)).map
        (Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := s) halfPos χ))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    obtain ⟨f, -, rfl⟩ := Submodule.mem_map.mp hw
    rw [inner_eq_zero_symm]
    exact inner_eq_zero_of_angularType_of_mem_fullBand hs hne Λ' (fullPWTheta_angularType χ f) hv
  rw [← Submodule.orthogonal_closure] at hmem
  rw [inner_eq_zero_symm]
  exact (Submodule.mem_orthogonal' _ _).mp hmem u hu

/-- An operator equal to a composition `(L₁ ∘ L₂) ∘ L₃` applies as `L₁ (L₂ (L₃ u))`. Stated for
an abstract space, so that the rewriting in
`sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType` does not unfold the operators of the
quotient Sobolev spaces. -/
private theorem orbitKernelOperator_apply_of_eq_comp_comp {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℂ E] {L₀ L₁ L₂ L₃ : E →L[ℂ] E} (h : L₀ = (L₁.comp L₂).comp L₃)
    (u : E) : L₀ u = L₁ (L₂ (L₃ u)) := by
  rw [h]
  rfl

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. The range of the order-`s` operator of the smooth
annular orbit kernel has the angular type of the test, for every cutoff pair `(ρ, b)` of the
defect identity `exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect`
whose spatial cutoff `ρ` is a function of the norm, that is, invariant under the norm-one classes.
If `κ` is the orbit kernel of the lift `f` of a test `Φ` of type `χ` with these cutoffs, the
integral operator `C` of `K(x, y) = √(N x N y) κ(x, y) / (c_S w_s(ℓ y))` on `W(s)` satisfies
`(C g)(h⁻¹ x) = χ(h) (C g)(x)` for almost every `x`, every `g` and every norm-one class `h`.

The cutoffs of the square-root path (`_of_laws`, radius laws) and of the cofinal survival
profiles (`exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_of_survivalProfiles`)
are both of this kind. The order-zero operator of the same kernel is `R_ρ C_Φ T* M T`
(`exists_sLocalTrace_fixedAnnulus_reflectedProductCutoff_eq_orderZero`): the test action `C_Φ`
has range of type `χ`, and `R_ρ` multiplies by a function of the norm. The order-`s` operator
acts on representatives as the order-zero one through the inclusion `W(s) → W(0)` of the defect
identity at the projection `1`. -/
theorem sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType
    {s : ℝ} (hs : 0 ≤ s)
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (f : BruhatCompactSupport I) (Φ : BruhatCompactSupport J)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (angular : PontryaginDual J₁)
    (hΦ : ∀ (q : J) (h : J₁), Φ.val (q * h.val) = (angular h : ℂ)⁻¹ * Φ.val q)
    (b : ℝ → ℂ) {Λ ερ εb Cb : ℝ} {ρ : J → ℝ}
    (hρ : IsModulatedCutoff Q Λ ερ ρ) (hInner : Λ⁻¹ + ερ < Λ - ερ)
    (hρcont : ∀ᵐ x ∂μJ, ContinuousAt ρ x)
    (hρInv : ∀ (h : J₁) (x : J), ρ (h.val⁻¹ * x) = ρ x)
    (hb : ContDiff ℝ (∞ : ℕ∞ω) b) (hbdd : ∀ t, 0 ≤ t → ‖b t‖ ≤ 1)
    (hε : 0 < εb) (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ orbitOrder, ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb)
    (κ : J → J → ℂ)
    (hRep : ∀ x y : I, κ (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
        (fun z ↦ b (modS(z))) x (ξ.val * y).val) :
    let N (q : J) : ℝ := (Q q).val
    let K (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ x.1 x.2 /
      ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
    ∀ (hK : MemLp K 2 ((ν(s) : Measure J).prod ν(s))) (g : W(s)) (h : J₁),
      ∀ᵐ x ∂μJ, ((integralKernelOperator ν(s) (hK.toLp K)).val g : J → ℂ) (h.val⁻¹ * x) =
        (angular h : ℂ) * ((integralKernelOperator ν(s) (hK.toLp K)).val g : J → ℂ) x := by
  intro N K hK g
  have hκ (κ' : J → J → ℂ)
      (h' : ∀ x y : I, κ' (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b (modS(z))) x (ξ.val * y).val) : κ' = κ := by
    funext q r
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective r
    exact (h' x y).trans (hRep x y).symm
  -- The inclusion `W(s) → W(0)` and the order-zero kernel: the defect identity at `1`.
  obtain ⟨κ₁, hRep₁, hK0, -, Jc, -, -, -, hJc, -⟩ :=
    exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      hs τ hτ f Φ hLift angular hΦ b hρ hInner hρcont hb hbdd hε hplateau hderiv
      (1 : W(s) →L[ℂ] W(s)) (mul_one 1)
  -- The order-zero operator is `R_ρ C_Φ T* M T`.
  obtain ⟨-, T, M, κ₂, -, -, -, -, hRep₂, -, hK₂, hEq⟩ :=
    exists_sLocalTrace_fixedAnnulus_reflectedProductCutoff_eq_orderZero
      τ hτ f Φ hLift angular hΦ b hρ hb hbdd hε hplateau hderiv
  have hκ₁ := hκ κ₁ hRep₁
  have hκ₂ := hκ κ₂ hRep₂
  subst κ₁ κ₂
  let K0 (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ x.1 x.2 /
    ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 0 (ℓ x.2) : ℂ))
  have hK0' : MemLp K0 2 ((ν(0) : Measure J).prod ν(0)) := hK0
  have hRange0 : ∀ (u : W(0)) (h : J₁), ∀ᵐ x ∂μJ,
      (((integralKernelOperator ν(0) (hK0'.toLp K0)).val u : W(0)) : J → ℂ) (h.val⁻¹ * x) =
        (angular h : ℂ) *
          (((integralKernelOperator ν(0) (hK0'.toLp K0)).val u : W(0)) : J → ℂ) x := by
    intro u
    rw [orbitKernelOperator_apply_of_eq_comp_comp hEq u]
    exact cutoffMultiplier_angularType ρ hρ.measurable hρ.abs_le_one hρInv
      (testAction_angularType hΦ _)
  have hKs_eq : ∀ x : J × J, K x = K0 x / (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ) := by
    intro x
    have h0 : intervalSobolevDensity 0 0 0 (ℓ x.2) = 1 := by simp [intervalSobolevDensity]
    simp only [K, K0, h0, Complex.ofReal_one, mul_one, div_div]
  exact angularType_of_ae_eq (hRange0 (Jc g))
    (integralKernelOperator_order_ae_eq K0 K hKs_eq hK0' hK Jc hJc g)

end AngularType

/-! ### Compression to a closed sum of orthogonal bands -/

section TraceSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- At a vector orthogonal to every member `V j` with `j ≠ k`, the projection onto the closed
sum of mutually orthogonal subspaces is the projection onto `V k`. -/
private theorem starProjection_closure_iSup_eq {ι : Type*} (Vs : ι → Submodule ℂ E)
    [∀ j, (Vs j).HasOrthogonalProjection]
    [((⨆ j, Vs j).topologicalClosure).HasOrthogonalProjection]
    (hV : ∀ i j, i ≠ j → ∀ u ∈ Vs i, ∀ v ∈ Vs j, ⟪u, v⟫_ℂ = 0)
    (k : ι) {y : E} (hy : ∀ j, j ≠ k → ∀ v ∈ Vs j, ⟪y, v⟫_ℂ = 0) :
    ((⨆ j, Vs j).topologicalClosure).starProjection y = (Vs k).starProjection y := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem k (Submodule.starProjection_apply_mem _ _))
  · rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro j
    rw [Submodule.mem_orthogonal']
    intro v hv
    by_cases hjk : j = k
    · subst hjk
      exact (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal y) v hv
    · rw [inner_sub_left, hy j hjk v hv,
        hV k j (Ne.symm hjk) _ (Submodule.starProjection_apply_mem _ _) v hv, sub_zero]

/-- Equal subspaces have equal orthogonal projections. -/
private theorem starProjection_congr_multiType {K K' : Submodule ℂ E} [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (h : K = K') : K.starProjection = K'.starProjection := by
  subst h
  rfl

/-- The trace of the compression of `Σₖ Cₖ` to the closed sum of mutually orthogonal subspaces
`V j`, when the range of `Cₖ` is orthogonal to every `V j` with `j ≠ k`, is the sum of the traces
of the compressions of `Cₖ` to `V k`. -/
private theorem hilbertTrace_compress_closure_iSup_sum {ι : Type*} [Fintype ι]
    (Vs : ι → Submodule ℂ E) [∀ j, (Vs j).HasOrthogonalProjection]
    [((⨆ j, Vs j).topologicalClosure).HasOrthogonalProjection]
    (hV : ∀ i j, i ≠ j → ∀ u ∈ Vs i, ∀ v ∈ Vs j, ⟪u, v⟫_ℂ = 0)
    (C : ι → nuclearEndomorphisms E)
    (hC : ∀ k x j, j ≠ k → ∀ v ∈ Vs j, ⟪(C k).val x, v⟫_ℂ = 0) :
    hilbertTrace (Isolated.nuclearCompress ((⨆ j, Vs j).topologicalClosure).starProjection
        (∑ k, C k)) =
      ∑ k, hilbertTrace (Isolated.nuclearCompress (Vs k).starProjection (C k)) := by
  obtain ⟨tr, htr⟩ : ∃ tr : nuclearEndomorphisms E →ₗ[ℂ] ℂ, ∀ T, tr T = hilbertTrace T :=
    hilbertTrace_linear
  have hsum : Isolated.nuclearCompress ((⨆ j, Vs j).topologicalClosure).starProjection
      (∑ k, C k) = ∑ k, Isolated.nuclearCompress
        ((⨆ j, Vs j).topologicalClosure).starProjection (C k) := by
    apply Subtype.ext
    change ((⨆ j, Vs j).topologicalClosure).starProjection * (∑ k, C k).val *
        ((⨆ j, Vs j).topologicalClosure).starProjection =
      ((∑ k, Isolated.nuclearCompress
        ((⨆ j, Vs j).topologicalClosure).starProjection (C k) : nuclearEndomorphisms E) :
          E →L[ℂ] E)
    rw [Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum, Finset.sum_mul]
    rfl
  rw [← htr, hsum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [htr]
  have hP := ((⨆ j, Vs j).topologicalClosure).isIdempotentElem_starProjection.eq
  have hPk := (Vs k).isIdempotentElem_starProjection.eq
  rw [hilbertTrace_nuclearCompress_eq_left_of_idempotent _ hP,
    hilbertTrace_nuclearCompress_eq_left_of_idempotent _ hPk]
  congr 1
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change ((⨆ j, Vs j).topologicalClosure).starProjection ((C k).val x) =
    (Vs k).starProjection ((C k).val x)
  exact starProjection_closure_iSup_eq Vs hV k (hC k x)

end TraceSplit

/-! ### L13 with the polar conjunct for given radius laws -/

/-- `exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily` (`Sec4_ConcreteCofinalAnnularFamily`)
for given smooth radius laws `σ γ` on the square-root path: its proof, with the laws taken as
hypotheses instead of being chosen inside it. -/
private theorem sqrtPath_annularOrbitKernelFamily_of_laws
    (φ : BruhatCompactSupport C𝔽)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)))
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (f : BruhatCompactSupport I)
    (hLift : ∀ g : I, HasSum (fun ξ : H ↦ f.val (ξ.val * g))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S g))))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI) {s : ℝ} (hs : 0 ≤ s)
    (hSharp : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : H ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : H, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    (σ γ : ℝ × ℝ → Measure ℝ)
    (hσprob : ∀ p, IsProbabilityMeasure (σ p)) (hσatom : ∀ p, NullSingletonClass (σ p))
    (hσ : ∀ p : ℝ × ℝ, σ p (Icc (p.1 - (1 + |p.1|)⁻¹) p.1)ᶜ = 0)
    (hσsmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (Isolated.avgCutoff (σ p)))
    (hγprob : ∀ p, IsProbabilityMeasure (γ p))
    (hγ : ∀ p : ℝ × ℝ, γ p (Icc (p.2 - (1 + |p.1|)⁻¹) p.2)ᶜ = 0)
    (hγsmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (Isolated.avgCutoff (γ p))) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let ν := intervalSobolevMeasure μJ ℓ 0 0 s
    let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
      Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
    ∃ κ : ℝ × ℝ → J → J → ℂ,
      let diag (p : ℝ × ℝ) (q : J) := (Real.sqrt (N q * N q) : ℂ) * κ p q q /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ q) : ℂ))
      (∀ p (x y : I), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, IsModulatedCutoff Q L (ε (path L)) (ρ (path L)) ∧
        L⁻¹ + ε (path L) < L - ε (path L) ∧ Continuous (ρ (path L)) ∧
        0 < Real.sqrt L - ε (path L) ∧ Integrable (diag (path L)) ν) ∧
      Tendsto (fun L : ℝ ↦ (∫ q, diag (path L) q ∂ν) -
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) := by
  classical
  intro ε path N ν ρ b
  have hεPos (p : ℝ × ℝ) : 0 < ε p := inv_pos.mpr (by positivity)
  have hεBound (p : ℝ × ℝ) : ε p ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(hεPos p).le, ?_⟩
    change (1 + |p.1|)⁻¹ ≤ (1 : ℝ)
    exact (inv_le_one₀ (by positivity : 0 < 1 + |p.1|)).mpr (by linarith [abs_nonneg p.1])
  have hε₁ : Tendsto (fun p : ℝ × ℝ ↦ ε p / p.1) (atTop ×ˢ atTop) (𝓝 0) :=
    bounded_annularWidth_ratio_tendsto_zero tendsto_fst hεBound
  have hε₂ : Tendsto (fun p : ℝ × ℝ ↦ ε p / p.2) (atTop ×ˢ atTop) (𝓝 0) :=
    bounded_annularWidth_ratio_tendsto_zero tendsto_snd hεBound
  let : ∀ p, IsProbabilityMeasure (σ p) := hσprob
  let : ∀ p, IsProbabilityMeasure (γ p) := hγprob
  let : ∀ p, NullSingletonClass (σ p) := hσatom
  let σFloor (p : ℝ × ℝ) := (σ p).map (Inv.inv : ℝ → ℝ)
  let : ∀ p, IsProbabilityMeasure (σFloor p) := fun p ↦
    inverseRadiusLaw_isProbabilityMeasure (σ p)
  let aFloor (p : ℝ × ℝ) := p.1⁻¹
  let floor (p : ℝ × ℝ) := (p.1 - ε p)⁻¹
  let l := Filter.map path (atTop : Filter ℝ)
  have hPath : Tendsto path atTop (atTop ×ˢ atTop) := symmetricRadiusPath_cofinal
  have hl : l ≤ atTop ×ˢ atTop := hPath
  have hLarge : ∀ᶠ p in l, (2 : ℝ) ≤ p.1 :=
    (tendsto_fst.mono_left hl).eventually (eventually_ge_atTop 2)
  have hCore {p : ℝ × ℝ} (hp : 2 ≤ p.1) : 1 ≤ p.1 - ε p := by
    linarith [(hεBound p).2]
  have hFrequencyCore : ∀ᶠ p in l, 0 < p.2 - ε p := by
    filter_upwards [(tendsto_snd.mono_left hl).eventually (eventually_ge_atTop (2 : ℝ))]
      with p hp
    linarith [(hεBound p).2]
  have hRadiusContinuous : Continuous N :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp
      (continuousSIdeleQuotientNorm F S).continuous)
  have hRadiusPos (q : J) : 0 < N q := NNReal.coe_pos.mpr (Units.zero_lt (Q q))
  have hMaskData : ∀ᶠ p in l, IsModulatedCutoff Q p.1 (ε p) (ρ p) ∧
      p.1⁻¹ + ε p < p.1 - ε p ∧ Continuous (ρ p) := by
    filter_upwards [hLarge] with p hp
    have hp₀ : 0 < p.1 := (by norm_num : (0 : ℝ) < 2).trans_le hp
    have hw : ε p < p.1⁻¹ := by
      change (1 + |p.1|)⁻¹ < p.1⁻¹
      exact (inv_lt_inv₀ (by positivity) hp₀).mpr (by linarith [le_abs_self p.1])
    refine ⟨isModulatedCutoff_avgCutoff_sub_inverseRadiusLaw Q (σ p)
      (hεPos p) hw (hCore hp) (hσ p) (hσsmooth p), ?_, ?_⟩
    · have hInv : p.1⁻¹ ≤ (2 : ℝ)⁻¹ :=
        (inv_le_inv₀ hp₀ (by norm_num : (0 : ℝ) < 2)).mpr hp
      norm_num at hInv
      linarith [hCore hp]
    · have hS := (hσsmooth p).continuous
      have hContinuous : Continuous (fun q : J ↦ Isolated.avgCutoff (σ p) (N q) -
          (1 - Isolated.avgCutoff (σ p) (N q)⁻¹)) :=
        (hS.comp hRadiusContinuous).sub (continuous_const.sub
          (hS.comp (hRadiusContinuous.inv₀ fun q ↦ (hRadiusPos q).ne')))
      have hEq : ρ p = fun q : J ↦ Isolated.avgCutoff (σ p) (N q) -
          (1 - Isolated.avgCutoff (σ p) (N q)⁻¹) := by
        funext q
        dsimp only [ρ]
        rw [avgCutoff_inverseRadiusLaw (σ p) (zero_lt_one.trans_le (hCore hp))
          (hσ p) (hRadiusPos q)]
      rw [hEq]
      exact hContinuous
  have hMask : ∀ᶠ p in l, IsModulatedCutoff Q p.1 (ε p) (ρ p) :=
    hMaskData.mono fun _ h ↦ h.1
  have hFloor : ∀ᶠ p in l, 0 < aFloor p ∧ σFloor p (Icc (aFloor p) (floor p))ᶜ = 0 := by
    filter_upwards [hLarge] with p hp
    have hp₀ : 0 < p.1 := (by norm_num : (0 : ℝ) < 2).trans_le hp
    exact ⟨inv_pos.mpr hp₀, inverseRadiusLaw_support (σ p) (zero_lt_one.trans_le (hCore hp)) (hσ p)⟩
  have hSmall : Tendsto (fun p ↦ floor p * p.2) l (𝓝 0) := by
    have hεpath : Tendsto (fun L : ℝ ↦ ε (path L) / L) atTop (𝓝 0) := hε₁.comp hPath
    apply tendsto_map'
    exact tendsto_sqrt_mul_inverseRadius hεpath
  have hbCont (p : ℝ × ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (b p) :=
    Complex.ofRealCLM.contDiff.comp (hγsmooth p)
  have hModUnit (η : H) (z : A) : modS(η.val.val * z) = modS(z) := by
    have hη : modS(η.val.val) = ((sIdeleNorm F S η.val).val : ℝ) := by
      simp [sIdeleNorm, Units.coe_prod]
    rw [Isolated.sIdeleNorm_projectedDiagonal η] at hη
    change modS(η.val.val) = 1 at hη
    change (∏ w : InfinitePlace F, ‖η.val.val.1 w * z.1 w‖ ^ w.mult) *
      (∏ v : S, ‖η.val.val.2 v * z.2 v‖) = modS(z)
    simp only [norm_mul, mul_pow, Finset.prod_mul_distrib]
    calc
      _ = modS(η.val.val) * modS(z) := by ring
      _ = _ := by rw [hη, one_mul]
  have hKernel (p : ℝ × ℝ) := exists_sLocalTraceOrbitSeries f
    (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ)) (fun z ↦ b p (modS(z)))
    (fun η x ↦ by
      rw [show (QuotientGroup.mk (η.val * x) : J) = QuotientGroup.mk x by
        rw [mul_comm η.val x, QuotientGroup.mk_mul_of_mem x η.property]])
    (fun η z ↦ congrArg (b p) (hModUnit η z))
  choose κ hRep using hKernel
  have hLimit := sLocalTrace_annularOrbitKernelFamily_sub_sharpMass_tendsto_zero
    φ hPic hRam hOutside f hLift τ hτ D hD σ γ σFloor ε aFloor floor hs ρ b κ l hl
    hσ hγ hε₁ hε₂ hFloor
    (hMask.mono fun p hp ↦
      ⟨⟨p.1, ε p, hp⟩, fun _ ↦ rfl, fun _ _ ↦ rfl, (contDiff_infty.mp (hbCont p)) _⟩)
    (Eventually.of_forall hRep) hSharp hSmall
  refine ⟨κ, hRep, ?_, ?_⟩
  · have hData := hMaskData.and (hFrequencyCore.and hLimit.1)
    have hDataPath := eventually_map.mp hData
    filter_upwards [hDataPath] with L hL
    exact ⟨hL.1.1, hL.1.2.1, hL.1.2.2, hL.2.1, hL.2.2⟩
  · exact tendsto_map'_iff.mp hLimit.2

/-- The trace of the zero nuclear operator. -/
private theorem hilbertTrace_zero_multiType {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    hilbertTrace (0 : nuclearEndomorphisms E) = 0 := by
  obtain ⟨tr, htr⟩ : ∃ tr : nuclearEndomorphisms E →ₗ[ℂ] ℂ, ∀ T, tr T = hilbertTrace T :=
    hilbertTrace_linear
  rw [← htr, map_zero]

/-- The projection defect at the projection `1` is zero. -/
private theorem hilbertTrace_projectionDefect_one_multiType {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (Jm : E₁ →L[ℂ] E₂) (Lm : E₂ →L[ℂ] E₁) (Aop : nuclearEndomorphisms E₂) :
    hilbertTrace (⟨((Jm.comp (1 : E₁ →L[ℂ] E₁) - Jm).comp Lm) * Aop.val,
      mul_mem_nuclearEndomorphisms_left _ Aop⟩ : nuclearEndomorphisms E₂) = 0 := by
  have hz : (⟨((Jm.comp (1 : E₁ →L[ℂ] E₁) - Jm).comp Lm) * Aop.val,
      mul_mem_nuclearEndomorphisms_left _ Aop⟩ : nuclearEndomorphisms E₂) = 0 := by
    apply Subtype.ext
    change ((Jm.comp (1 : E₁ →L[ℂ] E₁) - Jm).comp Lm) * Aop.val = 0
    have h1 : Jm.comp (1 : E₁ →L[ℂ] E₁) - Jm = 0 := by
      ext1 g
      simp
    rw [h1, ContinuousLinearMap.zero_comp, zero_mul]
  rw [hz, hilbertTrace_zero_multiType]

set_option maxHeartbeats 3200000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. L13 with the polar trace correction
(`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`) for given
smooth radius laws `σ γ` on the square-root path `(L, √L)`: the radius law `σ p` is carried by
`[p.1 - ε p, p.1]`, the frequency law `γ p` by `[p.2 - ε p, p.2]`, `ε p = (1 + |p.1|)⁻¹`, and
both have smooth averaged cutoffs. The spatial cutoff `ρ` and the frequency cutoff `b` are those
of the laws; they do not depend on the test.

For the order-`s` operators `C L` of the smooth annular orbit kernel
`K (x, y) = √(N x N y) κ(x, y) / (c_S w_s(ℓ y))`, eventually along the path:
- the range of `C L` has the angular type of the test: `(C L g)(h⁻¹ x) = χ(h) (C L g)(x)` for
  almost every `x` and every norm-one class `h`;
- the trace of the uncompressed operator `C L` is the raw orbital diagonal
  `∫ √(N q N q) κ(q, q) / c_S`, and it minus the sharp orbital sum at `L √L` tends to zero;
- the full-band compressed trace minus the sharp orbital sum tends to zero (L13);
- in the trivial angular character the polar trace difference tends to `∫ k(t) e^{-|t|/2} dt`.

The proof is that of `exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`
with the family `exists_sLocalTrace_sqrtPath_annularOrbitKernelFamily` built from the given laws.
The range statement holds because the order-zero operator is `R_ρ C_Φ D`, the test action `C_Φ`
has range in the type of `Φ`, `R_ρ` multiplies by a function of the norm, and the order-`s`
operator acts on representatives as the order-zero one. The uncompressed trace is the defect
identity `exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect` at the
projection `1`, whose defect is zero.
Deviation: The test is a single angular type, the small-radius sharp bound `hSharp` is an
explicit hypothesis, the limit is taken along the square-root cofinal path with the smooth
frequency multiplier retained in the kernel, and the polar correction is stated for the trivial
angular character. -/
theorem exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_laws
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
    {s : ℝ} (hs : 0 ≤ s)
    (σ γ : ℝ × ℝ → Measure ℝ)
    (hσprob : ∀ p, IsProbabilityMeasure (σ p)) (hσatom : ∀ p, NullSingletonClass (σ p))
    (hσ : ∀ p : ℝ × ℝ, σ p (Icc (p.1 - (1 + |p.1|)⁻¹) p.1)ᶜ = 0)
    (hσsmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (Isolated.avgCutoff (σ p)))
    (hγprob : ∀ p, IsProbabilityMeasure (γ p))
    (hγ : ∀ p : ℝ × ℝ, γ p (Icc (p.2 - (1 + |p.1|)⁻¹) p.2)ᶜ = 0)
    (hγsmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (Isolated.avgCutoff (γ p))) :
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let compressedTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        (show (0 : ℝ) < 1 / 2 by norm_num) angular (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
      Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
    ∃ (κ : ℝ × ℝ → J → J → ℂ) (C : ℝ → nuclearEndomorphisms W(s)),
      let K (p : ℝ × ℝ) (x : J × J) : ℂ := (Real.sqrt (N x.1 * N x.2) : ℂ) * κ p x.1 x.2 /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      let diag (p : ℝ × ℝ) (q : J) := (Real.sqrt (N q * N q) : ℂ) * κ p q q /
        ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 0 (ℓ q) : ℂ))
      (∀ p (x y : I), κ p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel f (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∃ hK : MemLp (K (path L)) 2 ((ν(s) : Measure J).prod ν(s)),
        (C L).val = (integralKernelOperator ν(s) (hK.toLp (K (path L)))).val) ∧
      (∀ᶠ L : ℝ in atTop, ∀ (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
        ((C L).val g : J → ℂ) (h.val⁻¹ * x) = (angular h : ℂ) * ((C L).val g : J → ℂ) x) ∧
      (∀ᶠ L : ℝ in atTop, Integrable (diag (path L)) ν(0) ∧
        hilbertTrace (C L) = ∫ q, diag (path L) q ∂ν(0)) ∧
      Tendsto (fun L : ℝ ↦ hilbertTrace (C L) -
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      Tendsto (fun L : ℝ ↦ compressedTrace L (C L) -
        ∑' ξ : H, sLocalTraceSharpMass f ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      (angular = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L)
          (C L)) atTop (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) := by
  classical
  intro path N compressedTrace ρ b
  let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
  have hLiftGlobal (x : I) : HasSum (fun ξ : H ↦ f.val (ξ.val * x))
      (φ.val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
    rw [← hShared x]
    exact hLift x
  obtain ⟨κ, hRep, hCut, hLimit⟩ := sqrtPath_annularOrbitKernelFamily_of_laws φ hPic hRam
    hOutside f hLiftGlobal τ hτ D hD (s := 0) le_rfl hSharp σ γ hσprob hσatom hσ hσsmooth
    hγprob hγ hγsmooth
  have hLaw (p : ℝ × ℝ) : IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
      σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0 :=
    ⟨hσprob p, hγprob p, hσ p, hγ p⟩
  have hSmooth (p : ℝ × ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (Isolated.avgCutoff (σ p)) ∧
      ContDiff ℝ (∞ : ℕ∞ω) (b p) :=
    ⟨hσsmooth p, Complex.ofRealCLM.contDiff.comp (hγsmooth p)⟩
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
  have hNInv (h : J₁) (x : J) : N (h.val⁻¹ * x) = N x := by
    have hh : sIdeleQuotientNorm F S h.val = 1 := MonoidHom.mem_ker.mp h.prop
    change ((sIdeleQuotientNorm F S (h.val⁻¹ * x)).val : ℝ) = ((sIdeleQuotientNorm F S x).val : ℝ)
    rw [map_mul, map_inv, hh, inv_one, one_mul]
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
            hilbertTrace ⟨E * A0.val, mul_mem_nuclearEndomorphisms_left E A0⟩) ∧
      (∀ (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
        (C.val g : J → ℂ) (h.val⁻¹ * x) = (angular h : ℂ) * (C.val g : J → ℂ) x) ∧
      hilbertTrace C = ∫ q, diag (path L) q ∂ν(0) := by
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
    -- The uncompressed operator: the defect identity at the projection `1`.
    have hDef1 := exists_sLocalTrace_fixedAnnulus_weightedCompression_eq_add_projectionDefect
      hs τ hτ f Φ hLift angular hΦ (b p) hρ hInner hρAE hb hBdd hε hPlateau hDeriv
      (1 : W(s) →L[ℂ] W(s)) (mul_one 1)
    obtain ⟨κ1, hRep1, hDef1⟩ := hDef1
    obtain ⟨hK01, hKs1, hDef1⟩ := hDef1
    obtain ⟨Jc1, Ll1, hA01, hAs1, -, -, hDef1⟩ := hDef1
    obtain ⟨-, hTrace1⟩ := hDef1
    have hκ1 := hκ p κ1 hRep1
    subst hκ1
    have hUn : hilbertTrace (⟨_, hAs⟩ : nuclearEndomorphisms W(s)) =
        ∫ q, diag (path L) q ∂ν(0) := by
      have hc : Isolated.nuclearCompress (1 : W(s) →L[ℂ] W(s)) ⟨_, hAs1⟩ = ⟨_, hAs⟩ := by
        apply Subtype.ext
        change 1 * _ * 1 = _
        rw [one_mul, mul_one]
      have h0 := hilbertTrace_projectionDefect_one_multiType Jc1 Ll1 ⟨_, hA01⟩
      calc hilbertTrace (⟨_, hAs⟩ : nuclearEndomorphisms W(s))
          = hilbertTrace (Isolated.nuclearCompress (1 : W(s) →L[ℂ] W(s)) ⟨_, hAs1⟩) := by
            rw [hc]
        _ = (∫ q, diag (path L) q ∂ν(0)) +
            hilbertTrace (⟨((Jc1.comp (1 : W(s) →L[ℂ] W(s)) - Jc1).comp Ll1) *
              (⟨_, hA01⟩ : nuclearEndomorphisms W(0)).val,
              mul_mem_nuclearEndomorphisms_left _ ⟨_, hA01⟩⟩ : nuclearEndomorphisms W(0)) :=
            hTrace1
        _ = ∫ q, diag (path L) q ∂ν(0) := by rw [h0, add_zero]
    -- The range of the operators has the angular type of the test.
    have hρInv (h : J₁) (x : J) : ρ p (h.val⁻¹ * x) = ρ p x := by
      change Isolated.avgCutoff (σ p) (N (h.val⁻¹ * x)) -
          Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N (h.val⁻¹ * x)) =
        Isolated.avgCutoff (σ p) (N x) - Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N x)
      rw [hNInv]
    have hRange : ∀ (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
        (((⟨_, hAs⟩ : nuclearEndomorphisms W(s)).val g : W(s)) : J → ℂ) (h.val⁻¹ * x) =
          (angular h : ℂ) *
            (((⟨_, hAs⟩ : nuclearEndomorphisms W(s)).val g : W(s)) : J → ℂ) x :=
      sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType hs τ hτ f Φ hLift angular hΦ (b p)
        hρ hInner hρAE hρInv hb hBdd hε hPlateau hDeriv (κ p) (hRep p) hKs
    refine ⟨⟨_, hAs⟩, ⟨_, hA0⟩, Jc, Ll, J00, L00, hJc, hLl, ⟨hKs, rfl⟩,
      ⟨hρ, χ, T, M, hχ, hsec, hGen, hM, hInner, hPolar, ?_⟩, ?_, hJ00, hL00, ?_, ?_, ?_,
      hRange, hUn⟩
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
  have hUnc : ∀ᶠ L : ℝ in atTop, Integrable (diag (path L)) ν(0) ∧
      hilbertTrace (Cf L) = ∫ q, diag (path L) q ∂ν(0) := by
    filter_upwards [hCut] with L hL
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hU⟩ := hspec L hL
    exact ⟨hL.2.2.2.2, hU⟩
  refine ⟨κ, Cf, hRep, ?_, ?_, hUnc, ?_, ?_, ?_⟩
  · filter_upwards [hCut] with L hL
    exact (hspec L hL).2.2.1
  · filter_upwards [hCut] with L hL
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hR, -⟩ := hspec L hL
    exact hR
  · refine hLimit.congr' ?_
    filter_upwards [hUnc] with L hL
    rw [hL.2]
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
    obtain ⟨-, -, -, -, h1, -, hL00, h2, h3, h4, -, -⟩ := hspec L hL
    rw [hJeq L hL] at h1 h2
    rw [hJ00eq L hL] at h3 h4
    -- `L00 = J L`.
    have hL0eq : L0f L = J₀.comp (Lf L) := by
      ext1 g
      apply Lp.ext
      refine (hL00 g).trans ?_
      have hLg := (ae_sobolev_iff_haar 0).mpr ((ae_sobolev_iff_haar s).mp ((hspec L hL).2.1 g))
      filter_upwards [hJ₀ (Lf L g), hLg] with q h5 h6
      rw [ContinuousLinearMap.comp_apply, h5, h6]
    exact (hilbertTrace_polarDifference_eq_add_defects J₀ (Lf L) _ _ _ _ J00₀ (L0f L)
      (Cf L) (Af L) _ hJ00id hL0eq h1 h2 h3 h4).symm

/-! ### Several angular types -/

/-- The full band and the polar-free band of the trivial type differ by the polar trace
difference `sLocalOrderPolarTraceDifference`. -/
private theorem polarDifference_eq_of_eq_one {s : ℝ} (hs : 0 ≤ s) (om : PontryaginDual J₁)
    (hom : om = 1) (B : ℝ) (C : nuclearEndomorphisms W(s)) :
    (let Vf : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos om B;
      letI : CompleteSpace Vf :=
        (show IsClosed (Vf : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe;
      hilbertTrace (Isolated.nuclearCompress Vf.starProjection C)) -
    (let Vp : Submodule ℂ W(s) := sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        halfPos om B;
      letI : CompleteSpace Vp :=
        (show IsClosed (Vp : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe;
      hilbertTrace (Isolated.nuclearCompress Vp.starProjection C)) =
    sLocalOrderPolarTraceDifference (F := F) (S := S) hs B C := by
  subst hom
  rfl

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519, for a test that is a finite sum of
angular types: the compressed trace splits over the types. Let `C j` be nuclear operators of
`W(s)` whose ranges have pairwise distinct angular types `χ j`
(`sLocalTrace_fixedAnnulus_orbitKernelOperator_angularType`). Then, at every radius `B`:
- the trace of the compression of `Σⱼ C j` to the closed sum of the full bands of the types is
  the sum over `j` of the traces of the compressions of `C j` to the full band of type `χ j`;
- if `χ j₀` is trivial, that trace minus the trace of the compression of `Σⱼ C j` to the closed
  sum of the polar-free bands is the polar trace difference `sLocalOrderPolarTraceDifference` of
  `C j₀`.

Translations by norm-one classes preserve the Sobolev measure, so vectors of distinct angular
types are orthogonal; the generators of the full band of type `χ` have type `χ`, so the full
bands of distinct types are orthogonal, and so are the range of `C j` and the bands of the other
types (the polar-free band lies in the full band). Hence the projection onto the closed sum of
the bands agrees with the projection onto the band of type `χ j` on the range of `C j`, and the
trace splits (`hilbertTrace_nuclearCompress_eq_left_of_idempotent`). For a nontrivial type the
full band is the polar-free band (`sLocalFullPWSobolev_eq_of_ne_one`). -/
theorem hilbertTrace_compress_iSup_sLocalFullPWSobolev_sum_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℝ} (hs : 0 ≤ s)
    (χ : ι → PontryaginDual J₁) (hχ : Injective χ) (B : ℝ)
    (C : ι → nuclearEndomorphisms W(s))
    (hC : ∀ (j : ι) (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
      ((C j).val g : J → ℂ) (h.val⁻¹ * x) = (χ j h : ℂ) * ((C j).val g : J → ℂ) x) :
    let typeTrace (j : ι) (T : nuclearEndomorphisms W(s)) : ℂ :=
      let Band : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) B
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)
    let fullTrace (T : nuclearEndomorphisms W(s)) : ℂ :=
      let Band : Submodule ℂ W(s) := (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) B).topologicalClosure
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)
    let polarFreeTrace (T : nuclearEndomorphisms W(s)) : ℂ :=
      let Band : Submodule ℂ W(s) := (⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) B).topologicalClosure
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)
    fullTrace (∑ j, C j) = ∑ j, typeTrace j (C j) ∧
      ∀ j₀ : ι, χ j₀ = 1 → fullTrace (∑ j, C j) - polarFreeTrace (∑ j, C j) =
        sLocalOrderPolarTraceDifference (F := F) (S := S) hs B (C j₀) := by
  intro typeTrace fullTrace polarFreeTrace
  let Vfull (j : ι) : Submodule ℂ W(s) :=
    Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs halfPos (χ j) B
  let Vpf (j : ι) : Submodule ℂ W(s) :=
    sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs halfPos (χ j) B
  have hSplit (Vs : ι → Submodule ℂ W(s)) (hVs : ∀ j, IsClosed (Vs j : Set W(s)))
      (hVT : ∀ j, Vs j ≤ Vfull j) :
      (letI : CompleteSpace (⨆ j, Vs j).topologicalClosure :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe;
      hilbertTrace (Isolated.nuclearCompress
        ((⨆ j, Vs j).topologicalClosure).starProjection (∑ j, C j))) =
      ∑ j, (letI : CompleteSpace (Vs j) := (hVs j).completeSpace_coe;
        hilbertTrace (Isolated.nuclearCompress (Vs j).starProjection (C j))) := by
    let : ∀ j, CompleteSpace (Vs j) := fun j ↦ (hVs j).completeSpace_coe
    let : CompleteSpace (⨆ j, Vs j).topologicalClosure :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    exact hilbertTrace_compress_closure_iSup_sum Vs
      (fun i j hij u hu v hv ↦ inner_eq_zero_of_mem_fullBand hs (hχ.ne hij) _ _
        (hVT i hu) (hVT j hv))
      C
      (fun k x j hjk v hv ↦ inner_eq_zero_of_angularType_of_mem_fullBand hs
        (hχ.ne (Ne.symm hjk)) _ (hC k x) (hVT j hv))
  have hFull : fullTrace (∑ j, C j) = ∑ j, typeTrace j (C j) :=
    hSplit Vfull (fun _ ↦ Submodule.isClosed_topologicalClosure _) (fun _ ↦ le_rfl)
  have hPolar : polarFreeTrace (∑ j, C j) =
      ∑ j, (let Band : Submodule ℂ W(s) := Vpf j;
        letI : CompleteSpace Band :=
          (show IsClosed (Band : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe;
        hilbertTrace (Isolated.nuclearCompress Band.starProjection (C j))) :=
    hSplit Vpf (fun _ ↦ Submodule.isClosed_topologicalClosure _)
      (fun j ↦ (Isolated.sLocalPWSobolev_polarComplement hs halfPos (χ j) B).1)
  -- For a nontrivial type the full band is the polar-free band.
  have hTypeEq (j : ι) (hj : χ j ≠ 1) (c : nuclearEndomorphisms W(s)) :
      typeTrace j c = (let Band : Submodule ℂ W(s) := Vpf j;
        letI : CompleteSpace Band :=
          (show IsClosed (Band : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe;
        hilbertTrace (Isolated.nuclearCompress Band.starProjection c)) := by
    have hV : Vfull j = Vpf j :=
      Isolated.sLocalFullPWSobolev_eq_of_ne_one hs halfPos (χ j) hj B
    let : CompleteSpace (Vfull j) :=
      (show IsClosed (Vfull j : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let : CompleteSpace (Vpf j) :=
      (show IsClosed (Vpf j : Set W(s)) from
        Submodule.isClosed_topologicalClosure _).completeSpace_coe
    change hilbertTrace (Isolated.nuclearCompress (Vfull j).starProjection c) =
      hilbertTrace (Isolated.nuclearCompress (Vpf j).starProjection c)
    rw [starProjection_congr_multiType hV]
  refine ⟨hFull, fun j₀ hj₀ ↦ ?_⟩
  rw [hFull, hPolar, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
  · exact polarDifference_eq_of_eq_one hs (χ j₀) hj₀ B (C j₀)
  · intro j _ hj
    have hne : χ j ≠ 1 := fun h ↦ hj (hχ (h.trans hj₀.symm))
    rw [hTypeEq j hne, sub_self]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519, for a test that is a finite sum of
angular types none of which is trivial. The full band of a nontrivial type is its polar-free band
(`sLocalFullPWSobolev_eq_of_ne_one`), so the compressions of any nuclear operator of `W(s)` to
the closed sum of the full bands of the types and to the closed sum of their polar-free bands, at
any radius `B`, have the same trace. -/
theorem hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_polarFree_of_ne_one
    {ι : Type*} {s : ℝ} (hs : 0 ≤ s) (χ : ι → PontryaginDual J₁) (hne : ∀ j, χ j ≠ 1) (B : ℝ)
    (T : nuclearEndomorphisms W(s)) :
    (let Band : Submodule ℂ W(s) := (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) B).topologicalClosure;
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe;
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)) =
    (let Band : Submodule ℂ W(s) := (⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) B).topologicalClosure;
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe;
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)) := by
  have hV : (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs halfPos (χ j) B) =
      ⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs halfPos (χ j) B :=
    iSup_congr fun j ↦ Isolated.sLocalFullPWSobolev_eq_of_ne_one hs halfPos (χ j) (hne j) B
  let : CompleteSpace (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs halfPos
      (χ j) B).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace (⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs halfPos
      (χ j) B).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change hilbertTrace (Isolated.nuclearCompress
      ((⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs halfPos
        (χ j) B).topologicalClosure).starProjection T) =
    hilbertTrace (Isolated.nuclearCompress
      ((⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs halfPos
        (χ j) B).topologicalClosure).starProjection T)
  rw [starProjection_congr_multiType (congrArg Submodule.topologicalClosure hV)]

set_option maxHeartbeats 1600000 in
/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519, for a test that is a finite sum of
angular types. The components `Φ j` have pairwise distinct angular types `χ j`, lifts `f j` and
global tests `φ j`, each as in
`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar`. There are
one pair of smooth radius laws `σ γ` on the square-root path `(L, √L)`, hence one spatial cutoff
`ρ` and one frequency cutoff `b` for all components, kernels `κ j` and order-`s` operators
`C j L` of the smooth annular orbit kernels of `f j` with these cutoffs. The operator of the
test is `Σⱼ C j L`, the integral operator of `Σⱼ K j`. Its compression to the closed sum of the
full bands of the types, of radius `√L`:
- has trace `Σⱼ` (trace of the compression of `C j L` to the full band of type `χ j`),
  eventually;
- has trace minus `Σⱼ Σ_ξ sharp(f j, ξ, L √L)` tending to zero;
- if one type `χ j₀` is trivial, minus the trace of the compression to the closed sum of the
  polar-free bands tends to `∫ k(t) e^{-|t|/2} dt`, `k` the angular average of `Φ j₀`; if no
  type is trivial, the two compressions have the same trace.

Translations by norm-one classes preserve the Sobolev measure, so vectors of distinct angular
types are orthogonal; the generators of the full band of type `χ` have type `χ`, so the full
bands of distinct types are orthogonal, and so are the range of `C j L` and the bands of the
other types (the polar-free band lies in the full band). Hence the projection onto the closed sum of
the bands agrees with the projection onto the band of type `χ j` on the range of `C j L`, and the
trace splits (`hilbertTrace_nuclearCompress_eq_left_of_idempotent`). Each summand is L13 for the
common laws (`exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_laws`).
For a nontrivial type the full band is the polar-free band (`sLocalFullPWSobolev_eq_of_ne_one`).
Deviation: The test is a finite sum of angular types; the band is the closed sum of the full
bands of the types that occur; the sharp side is the sum over the types of the sharp orbital
sums of the lifts `f j`; each lift has its own small-radius sharp bound `hSharp j`; the limit
is taken along the square-root cofinal path with the smooth frequency multiplier retained in
the kernels. -/
theorem exists_sLocalTrace_sqrtPath_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar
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
    (hSharp : ∀ j : ι, ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : H ↦ ‖sLocalTraceSharpMass (f j) ξ R‖) ∧
      (∑' ξ : H, ‖sLocalTraceSharpMass (f j) ξ R‖) ≤ C * R ^ (1 / 2 : ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    let ε (p : ℝ × ℝ) := (1 + |p.1|)⁻¹
    let path (L : ℝ) := (L, Real.sqrt L)
    let N (q : J) : ℝ := (Q q).val
    let typeTrace (j : ι) (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) (Real.sqrt L)
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let fullTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) (Real.sqrt L)).topologicalClosure
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    let polarFreeTrace (L : ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
      let B : Submodule ℂ W(s) := (⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
        halfPos (χ j) (Real.sqrt L)).topologicalClosure
      letI : CompleteSpace B :=
        (show IsClosed (B : Set W(s)) from Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress B.starProjection C)
    ∃ (σ γ : ℝ × ℝ → Measure ℝ) (κ : ι → ℝ × ℝ → J → J → ℂ)
      (C : ι → ℝ → nuclearEndomorphisms W(s)),
      (∀ p, IsProbabilityMeasure (σ p) ∧ IsProbabilityMeasure (γ p) ∧
        σ p (Icc (p.1 - ε p) p.1)ᶜ = 0 ∧ γ p (Icc (p.2 - ε p) p.2)ᶜ = 0) ∧
      let ρ (p : ℝ × ℝ) (q : J) := Isolated.avgCutoff (σ p) (N q) -
        Isolated.avgCutoff ((σ p).map (Inv.inv : ℝ → ℝ)) (N q)
      let b (p : ℝ × ℝ) (r : ℝ) : ℂ := Isolated.avgCutoff (γ p) r
      let K (j : ι) (p : ℝ × ℝ) (x : J × J) : ℂ :=
        (Real.sqrt (N x.1 * N x.2) : ℂ) * κ j p x.1 x.2 /
          ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
      (∀ (j : ι) p (x y : I), κ j p (QuotientGroup.mk x) (QuotientGroup.mk y) =
        ∑' ξ : H, sLocalTraceCutoffKernel (f j) (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
          (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
      (∀ᶠ L : ℝ in atTop, ∀ j : ι, ∃ hK : MemLp (K j (path L)) 2 ((ν(s) : Measure J).prod ν(s)),
        (C j L).val = (integralKernelOperator ν(s) (hK.toLp (K j (path L)))).val) ∧
      (∀ᶠ L : ℝ in atTop, fullTrace L (∑ j, C j L) = ∑ j, typeTrace j L (C j L)) ∧
      Tendsto (fun L : ℝ ↦ fullTrace L (∑ j, C j L) -
        ∑ j, ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (L * Real.sqrt L)) atTop (𝓝 0) ∧
      (∀ j₀ : ι, χ j₀ = 1 → ∃ k : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, k x = ∫ h : J₁, (Φ j₀).val (h.val * QuotientGroup.mk (τ (expLog x)))
          ∂(sLocalNormOneQuotientMeasure F S)) ∧
        Tendsto (fun L : ℝ ↦ fullTrace L (∑ j, C j L) - polarFreeTrace L (∑ j, C j L)) atTop
          (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) ∧
      ((∀ j : ι, χ j ≠ 1) → ∀ L : ℝ,
        fullTrace L (∑ j, C j L) = polarFreeTrace L (∑ j, C j L)) := by
  classical
  intro ε path N typeTrace fullTrace polarFreeTrace
  have hεPos (p : ℝ × ℝ) : 0 < ε p := inv_pos.mpr (by positivity)
  choose σ hσprob hσatom hσ hσsmooth using fun p : ℝ × ℝ ↦
    exists_smoothRadiusLaw (sub_lt_self p.1 (hεPos p))
  choose γ hγprob _ hγ hγsmooth using fun p : ℝ × ℝ ↦
    exists_smoothRadiusLaw (sub_lt_self p.2 (hεPos p))
  have hType := fun j : ι ↦
    exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_laws
      (φ j) hPic hRam (hOutside j) (Φ j) (f j) (hLift j) (hShared j) (χ j) (hΦ j) τ hτ D hD
      (hSharp j) hs σ γ hσprob hσatom hσ hσsmooth hγprob hγ hγsmooth
  choose κ C hData using hType
  have hRangeAll : ∀ᶠ L : ℝ in atTop, ∀ (j : ι) (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
      ((C j L).val g : J → ℂ) (h.val⁻¹ * x) = (χ j h : ℂ) * ((C j L).val g : J → ℂ) x := by
    refine eventually_all.mpr fun j ↦ ?_
    obtain ⟨-, -, hR, -⟩ := hData j
    exact hR
  -- The compressed traces split over the types.
  have hSplit : ∀ᶠ L : ℝ in atTop,
      fullTrace L (∑ j, C j L) = ∑ j, typeTrace j L (C j L) ∧
        ∀ j₀ : ι, χ j₀ = 1 → fullTrace L (∑ j, C j L) - polarFreeTrace L (∑ j, C j L) =
          sLocalOrderPolarTraceDifference (F := F) (S := S) hs (Real.sqrt L) (C j₀ L) :=
    hRangeAll.mono fun L hL ↦
      hilbertTrace_compress_iSup_sLocalFullPWSobolev_sum_eq hs χ hχ (Real.sqrt L)
        (fun j ↦ C j L) hL
  have hFullSplit : ∀ᶠ L : ℝ in atTop, fullTrace L (∑ j, C j L) = ∑ j, typeTrace j L (C j L) :=
    hSplit.mono fun _ hL ↦ hL.1
  refine ⟨σ, γ, κ, C, fun p ↦ ⟨hσprob p, hγprob p, hσ p, hγ p⟩, fun j ↦ (hData j).1,
    eventually_all.mpr fun j ↦ (hData j).2.1, hFullSplit, ?_, ?_, ?_⟩
  · have hLim : Tendsto (fun L : ℝ ↦ ∑ j, (typeTrace j L (C j L) -
        ∑' ξ : H, sLocalTraceSharpMass (f j) ξ (L * Real.sqrt L))) atTop (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _j : ι, (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      obtain ⟨-, -, -, -, -, hL13, -⟩ := hData j
      exact hL13
    refine hLim.congr' ?_
    filter_upwards [hFullSplit] with L hL
    rw [hL, Finset.sum_sub_distrib]
  · intro j₀ hj₀
    obtain ⟨-, -, -, -, -, -, hPol⟩ := hData j₀
    obtain ⟨k, hk, hlim⟩ := hPol hj₀
    refine ⟨k, hk, hlim.congr' ?_⟩
    filter_upwards [hSplit] with L hL
    exact (hL.2 j₀ hj₀).symm
  · intro hne L
    exact hilbertTrace_compress_iSup_sLocalFullPWSobolev_eq_polarFree_of_ne_one hs χ hne
      (Real.sqrt L) (∑ j, C j L)

end RiemannMasullo
