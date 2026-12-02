module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ProductFrequencyCutoff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSAdeleMeasurableSpaceSec1

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "Bₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "hmₛ" => (isProperMap_sIdeleQuotientNorm F S).continuous
local notation "μₛ" => sMultiplicativeTamagawaMeasure F S
local notation "chart(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ hmₛ
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
local notation "normℂ(" g ")" => ((((sIdeleNorm F S g).val : ℝ)) : ℂ)
local notation "classOf(" g ")" => (QuotientGroup.mk g : Jₛ)

private theorem dual_sLocalWeightChart (χ : PontryaginDual Jₛ) (z : ℂ) :
    dualQuasiCharacter mₛ hmₛ (chart(χ) z) = chart(χ⁻¹) (1 - z) := by
  ext1 g
  let N : ℂ := (((mₛ g).val : ℝ) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (mₛ g).ne_zero)
  change N * chart(χ) z g⁻¹ = (χ g : ℂ)⁻¹ * N ^ (1 - z)
  rw [map_inv]
  change N * ((χ g : ℂ) * N ^ z)⁻¹ = (χ g : ℂ)⁻¹ * N ^ (1 - z)
  rw [Complex.cpow_sub _ _ hN, Complex.cpow_one, div_eq_mul_inv, mul_inv_rev]
  ac_rfl

private theorem sLocalZetaIntegral_doubleFourier (f : Bₛ) (χ : PontryaginDual Jₛ) (z : ℂ) :
    sLocalIdelicZetaIntegral (sAdeleSchwartzFourier (sAdeleSchwartzFourier f)) (chart(χ) z) =
      sLocalIdelicZetaIntegral f (chart(χ) z) := by
  let : BorelSpace Iₛ := sIdeleGroup_borelSpace
  let := sMultiplicativeTamagawaMeasure_isHaarMeasure (F := F) (S := S)
  have hneg : classOf((-1 : Iₛ)) = 1 := by
    refine (sIdeleQuotient_mk_eq_one F S _).2 ⟨-1, ?_⟩
    apply Units.ext
    simp
  let φ (x : Iₛ) := f (Multiplicative.ofAdd x.val) * chart(χ) z (classOf(x))
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μₛ) φ (-1 : Iₛ))
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change sAdeleSchwartzFourier (sAdeleSchwartzFourier f) (Multiplicative.ofAdd x.val) *
      chart(χ) z (classOf(x)) =
    f (Multiplicative.ofAdd ((-1 : Iₛ) * x).val) * chart(χ) z (classOf((-1 : Iₛ) * x))
  rw [sLocal_fourier_inversion, QuotientGroup.mk_mul, hneg, one_mul,
    Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]

private theorem sLocalWeightChart_add (χ : PontryaginDual Jₛ) (z s : ℂ) (g : Iₛ) :
    normℂ(g) ^ s * chart(χ) z (classOf(g)) = chart(χ) (z + s) (classOf(g)) := by
  let N := normℂ(g)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (sIdeleNorm F S g).ne_zero)
  change N ^ s * ((χ classOf(g) : ℂ) * (((mₛ classOf(g)).val : ℝ) : ℂ) ^ z) =
    (χ classOf(g) : ℂ) * (((mₛ classOf(g)).val : ℝ) : ℂ) ^ (z + s)
  rw [sIdeleQuotientNorm_mk]
  change N ^ s * ((χ classOf(g) : ℂ) * N ^ z) = (χ classOf(g) : ℂ) * N ^ (z + s)
  rw [Complex.cpow_add _ _ hN]
  ac_rfl

set_option maxHeartbeats 900000 in
/-- Paper: (12.4.1.22)–(12.4.1.28), pp. 518–519.
Two pointwise Tate equations identify the limit of realizable, bounded
cutoffs of the imaginary product-norm weight. The cutoff on the additive
side is the actual inverse Fourier cutoff. The normalized cutoff coefficients
on S-ideles converge to one and are bounded by one. -/
theorem tendsto_sLocalZetaIntegral_twoTate_weightedFourierCutoff
    (η : Bₛ) (χ : PontryaginDual Jₛ) (w s : ℂ)
    (hw : w.re = 1 / 2) (hs : s.re = 0)
    (ρ : ℕ → Aₛ → ℂ) (q : ℕ → Iₛ → ℂ)
    (hρ : ∀ n (g : Iₛ), ρ n g.val = q n g * normℂ(g) ^ s)
    (hqBound : ∀ n g, ‖q n g‖ ≤ 1) (hqLim : ∀ g, Tendsto (fun n ↦ q n g) atTop (𝓝 1))
    (hRealize : ∀ n, ∃ h : Bₛ, ∀ u : Aₛ,
      h (Multiplicative.ofAdd u) = ρ n u * sAdeleSchwartzFourier η (Multiplicative.ofAdd u)) :
    Tendsto (fun n ↦ ∫ g : Iₛ,
      sLocalTraceFourierCutoff (ρ n) η g.val * chart(χ) w (classOf(g)) ∂μₛ)
      atTop (𝓝 (sLocalRhoFactor (chart(χ) w) * sLocalRhoFactor (chart(χ⁻¹) (1 + s - w)) *
        sLocalIdelicZetaIntegral η (chart(χ) (w - s)))) := by
  choose h hWeighted using hRealize
  choose f hCut hFourier using fun n ↦
    sLocalTraceFourierCutoff_exists_of_mul_fourier (ρ n) η (h n) (hWeighted n)
  have hwStrip : w ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := by
    change 0 < w.re ∧ w.re < 1
    norm_num [hw]
  have hShift : (1 + s - w).re = 1 / 2 := by norm_num [Complex.add_re, Complex.sub_re, hs, hw]
  have hShiftStrip : 1 + s - w ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 := by
    change 0 < (1 + s - w).re ∧ (1 + s - w).re < 1
    norm_num [hShift]
  let dual := chart(χ⁻¹) (1 - w)
  let shiftedDual := chart(χ⁻¹) (1 + s - w)
  let H (n : ℕ) (g : Iₛ) := h n (Multiplicative.ofAdd g.val) * dual (classOf(g))
  let G (g : Iₛ) := sAdeleSchwartzFourier η (Multiplicative.ofAdd g.val) * shiftedDual (classOf(g))
  have hHG (n : ℕ) (g : Iₛ) : H n g = q n g * G g := by
    dsimp only [H, G, dual, shiftedDual]
    rw [hWeighted, hρ]
    calc
      _ = q n g * (sAdeleSchwartzFourier η (Multiplicative.ofAdd g.val) *
          (normℂ(g) ^ s * chart(χ⁻¹) (1 - w) (classOf(g)))) := by ac_rfl
      _ = _ := by
        exact congrArg (fun z ↦ q n g * (sAdeleSchwartzFourier η (Multiplicative.ofAdd g.val) * z))
          ((sLocalWeightChart_add χ⁻¹ (1 - w) s g).trans
            (congrArg (fun z ↦ chart(χ⁻¹) z (classOf(g))) (by ring)))
  have hH (n : ℕ) : Integrable (H n) μₛ :=
    sLocalIdelicZetaIntegral_integrable (h n) dual
      ⟨χ⁻¹, 1 - w, by norm_num [Complex.sub_re, hw], rfl⟩
  have hG : Integrable G μₛ :=
    sLocalIdelicZetaIntegral_integrable (sAdeleSchwartzFourier η) shiftedDual
      ⟨χ⁻¹, 1 + s - w, by norm_num [hShift], rfl⟩
  have hLimit : Tendsto (fun n ↦ ∫ g, H n g ∂μₛ) atTop (𝓝 (∫ g, G g ∂μₛ)) := by
    apply tendsto_integral_of_dominated_convergence (fun g ↦ ‖G g‖)
    · exact fun n ↦ (hH n).aestronglyMeasurable
    · exact hG.norm
    · intro n
      refine ae_of_all _ fun g ↦ ?_
      rw [hHG, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hqBound n g)
    · refine ae_of_all _ fun g ↦ ?_
      simpa only [hHG, one_mul] using (hqLim g).mul_const (G g)
  have hFirst (n : ℕ) : (∫ g : Iₛ,
      sLocalTraceFourierCutoff (ρ n) η g.val * chart(χ) w (classOf(g)) ∂μₛ) =
        sLocalRhoFactor (chart(χ) w) * ∫ g, H n g ∂μₛ := by
    have hRewrite : (∫ g : Iₛ,
        sLocalTraceFourierCutoff (ρ n) η g.val * chart(χ) w (classOf(g)) ∂μₛ) =
          sLocalIdelicZetaIntegral (f n) (chart(χ) w) :=
      integral_congr_ae (ae_of_all _ fun g ↦ congrArg (· * chart(χ) w (classOf(g))) (hCut n g.val))
    rw [hRewrite]
    have hEq := sLocalIdelicZetaIntegral_functionalEquation (f n) χ w hwStrip
    dsimp only at hEq
    rw [dual_sLocalWeightChart, hFourier] at hEq
    exact hEq
  have hSecond : (∫ g, G g ∂μₛ) =
      sLocalRhoFactor shiftedDual * sLocalIdelicZetaIntegral η (chart(χ) (w - s)) := by
    have hEq := sLocalIdelicZetaIntegral_functionalEquation (sAdeleSchwartzFourier η) χ⁻¹
      (1 + s - w) hShiftStrip
    have hChart : chart(χ⁻¹⁻¹) (1 - (1 + s - w)) = chart(χ) (w - s) :=
      congrArg₂ (fun ψ z ↦ chart(ψ) z) (inv_inv χ) (by ring)
    have hDual := (dual_sLocalWeightChart χ⁻¹ (1 + s - w)).trans hChart
    calc
      _ = sLocalRhoFactor shiftedDual * sLocalIdelicZetaIntegral
          (sAdeleSchwartzFourier (sAdeleSchwartzFourier η))
          (dualQuasiCharacter mₛ hmₛ shiftedDual) := hEq
      _ = sLocalRhoFactor shiftedDual * sLocalIdelicZetaIntegral
          (sAdeleSchwartzFourier (sAdeleSchwartzFourier η)) (chart(χ) (w - s)) :=
        congrArg (fun c ↦ sLocalRhoFactor shiftedDual * sLocalIdelicZetaIntegral
          (sAdeleSchwartzFourier (sAdeleSchwartzFourier η)) c) hDual
      _ = _ := congrArg (sLocalRhoFactor shiftedDual * ·)
        (sLocalZetaIntegral_doubleFourier η χ (w - s))
  have hMain := (hLimit.const_mul (sLocalRhoFactor (chart(χ) w))).congr (fun n ↦ (hFirst n).symm)
  simpa only [hSecond, ← mul_assoc] using hMain

end RiemannMasullo
