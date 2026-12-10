module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_RadialBandTrace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Signature-independent radial tests in arbitrary first norm bands -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3 instFiniteCompletionUnitsLocallyCompactSec4b

variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))

local notation "classVol" => ((normOneIdeleClassTamagawaMeasure F) univ).toReal

/-- The formal adjoint of the logarithmic derivative minus j. Under the
exponential moment with exponent z it acts by multiplication by z − j. -/
private def momentDerivative (j : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := -(deriv g x) - j*g x

private def expMoment (g : ℝ → ℝ) (z : ℝ) : ℝ := ∫ x, g x * Real.exp (z*x)

private theorem expMoment_integrable {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (z : ℝ) : Integrable (fun x ↦ g x * Real.exp (z*x)) :=
  (hg.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hc.mul_right

private theorem momentDerivative_spec (j : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (momentDerivative j g) ∧ HasCompactSupport (momentDerivative j g) ∧
    tsupport (momentDerivative j g) ⊆ tsupport g ∧
    ∀ z, expMoment (momentDerivative j g) z = (z-j)*expMoment g z := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hsup : tsupport (momentDerivative j g) ⊆ tsupport g := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have hdn := image_eq_zero_of_notMem_tsupport (fun h ↦ hn (tsupport_deriv_subset h))
    exact hx (by simp [momentDerivative, image_eq_zero_of_notMem_tsupport hn, hdn])
  refine ⟨hd.neg.sub (contDiff_const.mul hg), hc.of_isClosed_subset (isClosed_tsupport _) hsup, hsup, ?_⟩
  intro z
  let e (x : ℝ) := Real.exp (z*x)
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have he' (x : ℝ) : HasDerivAt e (z*e x) x := by
    simpa [e, mul_comm] using ((hasDerivAt_id x).const_mul z).exp
  have hi := expMoment_integrable hg.continuous hc z
  have hd' := expMoment_integrable hd.continuous hc.deriv z
  have hz : Integrable (fun x ↦ g x * (z*e x)) :=
    ((hg.continuous.mul (continuous_const.mul he)).integrable_of_hasCompactSupport hc.mul_right)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g) (v := e) (u' := deriv g) (v' := fun x ↦ z * e x)
    (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt) (fun x _ ↦ he' x) hz hd' hi
  have hze : (∫ x, g x * (z*e x)) = z*expMoment g z := by
    rw [expMoment, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp [e]; ring)
  rw [hze] at h
  change (∫ x, (-(deriv g x) - j*g x)*e x) = _
  have hmul (x) : (-(deriv g x) - j*g x)*e x = -(deriv g x*e x) - j*(g x*e x) := by ring
  simp_rw [hmul]
  have hdneg : Integrable (fun x ↦ -(deriv g x * e x)) := hd'.neg
  have hj : Integrable (fun x ↦ j*(g x*e x)) := hi.const_mul _
  rw [integral_sub hdneg hj, integral_neg, integral_const_mul]
  change -(∫ x, deriv g x * e x) - j*expMoment g z = _
  rw [← h]
  ring

/-- A profile supported on positive logarithmic norms pairs against the
signature cubic after multiplication by exp(x/2)(exp(2x)−1). -/
private theorem polynomial_trace_pairing {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioi 0) (r₁ r₂ : ℕ) :
    (∫ x, (g x * Real.exp (x/2) * ((Real.exp x)^2-1)) * radialBandTraceDensity r₁ r₂ x) =
      expMoment g 3 + (1-(r₁:ℝ)-r₂)*expMoment g 2 - (1+r₂)*expMoment g 1 - expMoment g 0 := by
  have h (x : ℝ) : (g x * Real.exp (x/2) * ((Real.exp x)^2-1)) * radialBandTraceDensity r₁ r₂ x =
      g x * Real.exp (3*x) + (1-(r₁:ℝ)-r₂)*(g x*Real.exp (2*x)) -
        (1+r₂)*(g x*Real.exp (1*x)) - g x*Real.exp (0*x) := by
    by_cases hx : x ∈ tsupport g
    · have he := radialBandTraceDensity_mul r₁ r₂ (hs hx)
      rw [show (3:ℝ)*x = (3:ℕ)*x by norm_num, Real.exp_nat_mul,
        show (2:ℝ)*x = (2:ℕ)*x by norm_num, Real.exp_nat_mul, one_mul, zero_mul, Real.exp_zero]
      linear_combination g x * he
    · rw [image_eq_zero_of_notMem_tsupport hx]; ring
  simp_rw [h]
  let I := expMoment_integrable hg hc
  let M (k : ℝ) (x : ℝ) := g x * Real.exp (k*x)
  let A : ℝ := 1-r₁-r₂
  let B : ℝ := 1+r₂
  have i₂ : Integrable (fun x ↦ A*M 2 x) := (I 2).const_mul _
  have i₁ : Integrable (fun x ↦ B*M 1 x) := (I 1).const_mul _
  have iA : Integrable (fun x ↦ M 3 x + A*M 2 x) := (I 3).add i₂
  have iB : Integrable (fun x ↦ M 3 x + A*M 2 x - B*M 1 x) := iA.sub i₁
  change (∫ x, M 3 x + A*M 2 x - B*M 1 x - M 0 x) = _
  rw [integral_sub iB (I 0), integral_sub iA i₁, integral_add (I 3) i₂, integral_const_mul, integral_const_mul]
  rfl


/-- In any open log-norm interval inside (0,log 2), one real smooth profile
has the same strictly positive wide-strip trace divided by the norm-one volume
over *every* number field. Applying three logarithmic derivatives to a bump
eliminates the signature-dependent moments exactly. -/
theorem exists_universal_radialTest_constant_wideStripTrace {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hb : b ≤ 2) :
    ∃ (f : ℝ → ℝ) (d : ℝ), ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ioo (Real.log a) (Real.log b) ∧ 0 < d ∧
      ∀ (F : Type*) [Field F] [NumberField F], ∃ φ : BruhatCompactSupport (IdeleClassGroup (𝓞 F) F),
        (∀ g, φ.val g = (f (Real.log (((ideleClassNorm F g).val : ℝ))) : ℂ)) ∧
        ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s),
          spectralStripTestTrace (1 / 2) (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) φ =
            ((((normOneIdeleClassTamagawaMeasure F) univ).toReal * d : ℝ) : ℂ) := by
  have ha' := zero_lt_one.trans_le ha
  have hl := Real.log_lt_log ha' hab
  obtain ⟨c, hc⟩ := exists_between hl
  obtain ⟨B, hBsub, hBc, hBs, hBn, hBc₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (isOpen_Ioo.mem_nhds hc)
  let g₀ := momentDerivative 0 B
  let g₁ := momentDerivative 1 g₀
  let g := momentDerivative 2 g₁
  obtain ⟨hs₀, hc₀, hsub₀, hM₀⟩ := momentDerivative_spec 0 hBs hBc
  obtain ⟨hs₁, hc₁, hsub₁, hM₁⟩ := momentDerivative_spec 1 hs₀ hc₀
  obtain ⟨hsg, hcg, hsub, hM⟩ := momentDerivative_spec 2 hs₁ hc₁
  have hg (z) : expMoment g z = (z-2)*(z-1)*z*expMoment B z := by
    rw [hM, hM₁, hM₀]; ring
  have hs : tsupport g ⊆ Ioo (Real.log a) (Real.log b) := hsub.trans (hsub₁.trans (hsub₀.trans hBsub))
  have hs' : tsupport g ⊆ Ioi 0 := fun x hx ↦ (Real.log_nonneg ha).trans_lt (hs hx).1
  let f (x : ℝ) := g x * Real.exp (x/2) * ((Real.exp x)^2-1)
  have hsf : ContDiff ℝ (⊤ : ℕ∞) f := (hsg.mul (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul
    ((Real.contDiff_exp.pow 2).sub contDiff_const)
  have hcf : HasCompactSupport f := hcg.mul_right.mul_right
  have hsubf : tsupport f ⊆ Ioo (Real.log a) (Real.log b) :=
    tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hs)
  have hdpos : 0 < expMoment B 3 := by
    apply (hBs.continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := volume) hBc.mul_right
    · exact fun x ↦ mul_nonneg (hBn (mem_range_self x)).1 (Real.exp_pos _).le
    · exact (mul_pos (by rw [hBc₀]; norm_num : 0 < B c) (Real.exp_pos _)).ne'
  refine ⟨f, 6 * expMoment B 3, hsf, hcf, hsubf, by positivity, ?_⟩
  intro F _ _
  obtain ⟨φ, hφ⟩ := exists_normTest (F := F) (fun x ↦ (f x : ℂ))
    (Complex.ofRealCLM.contDiff.comp hsf) (hcf.comp_left Complex.ofReal_zero)
  refine ⟨φ, hφ, fun {α s} hα hs'α ↦ ?_⟩
  have hband : tsupport (fun x ↦ (f x : ℂ)) ⊆ Ioo 0 (Real.log 2) :=
    (tsupport_comp_subset Complex.ofReal_zero f).trans (hsubf.trans fun x hx ↦
      ⟨(Real.log_nonneg ha).trans_lt hx.1, hx.2.trans_le (Real.log_le_log (ha'.trans hab) hb)⟩)
  rw [spectralStripTrace_radial_band _ (Complex.continuous_ofReal.comp hsf.continuous)
    (hcf.comp_left Complex.ofReal_zero) hband φ hφ hα hs'α]
  simp only [Function.comp_apply, ← Complex.ofReal_mul, integral_complex_ofReal]
  congr 2
  rw [show (∫ x, f x * radialBandTraceDensity (InfinitePlace.nrRealPlaces F) (InfinitePlace.nrComplexPlaces F) x) =
    _ from polynomial_trace_pairing hsg.continuous hcg hs' _ _]
  rw [hg, hg, hg, hg]
  ring

end RiemannMasullo
