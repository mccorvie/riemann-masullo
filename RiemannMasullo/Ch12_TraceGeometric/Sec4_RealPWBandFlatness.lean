module

public import RiemannMasullo.Ch05_ThetaZSpaces.Sec3a
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform

/-! # Flat representatives of the rational real-place compressed output

An annular spatial cutoff can put the ambient output in the flat space. A subsequent
orthogonal compression puts it back in the Paley–Wiener band. In the rational
real-place model, a vector in that band with a flat representative is zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology

namespace RiemannMasullo

/-- Integrating an exponential against an integrable profile on a finite real band
gives an entire function of the complex spatial variable. -/
private theorem differentiable_bandIntegral (B : ℝ) (hB : 0 ≤ B) (b : ℝ → ℂ)
    (hb : IntegrableOn b (Icc (-B) B)) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ ξ in Icc (-B) B,
      Complex.exp (z * ((2 * (Real.pi : ℂ) * Complex.I) * (ξ : ℂ))) * b ξ) := by
  let μ : Measure ℝ := volume.restrict (Icc (-B) B)
  have hbμ : Integrable b μ := hb
  let a : ℝ → ℂ := fun ξ ↦ (2 * (Real.pi : ℂ) * Complex.I) * (ξ : ℂ)
  let A := ‖2 * (Real.pi : ℂ) * Complex.I‖ * B
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) hB
  have ha : Continuous a := by fun_prop
  have haB : ∀ᵐ ξ ∂μ, ‖a ξ‖ ≤ A := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with ξ hξ
    change ‖(2 * (Real.pi : ℂ) * Complex.I) * (ξ : ℂ)‖ ≤ A
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using (abs_le.mpr hξ : |ξ| ≤ B)) (norm_nonneg _)
  intro z
  let C := Real.exp ((‖z‖ + 1) * A)
  have hC (w ξ : ℂ) (hw : w ∈ Metric.ball z 1) (hξ : ‖ξ‖ ≤ A) :
      ‖Complex.exp (w * ξ)‖ ≤ C := by
    have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
      have hd : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc
        ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + 1 := by linarith
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_mul]
      exact mul_le_mul hw' hξ (norm_nonneg _) (by positivity)))
  have hmeas (w : ℂ) : AEStronglyMeasurable (fun ξ ↦ Complex.exp (w * a ξ) * b ξ) μ :=
    ((Complex.continuous_exp.comp (continuous_const.mul ha)).aestronglyMeasurable).mul
      hbμ.aestronglyMeasurable
  have hint : Integrable (fun ξ ↦ Complex.exp (z * a ξ) * b ξ) μ :=
    (hbμ.norm.const_mul C).mono' (hmeas z) (haB.mono fun ξ hξ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC z _ (Metric.mem_ball_self zero_lt_one) hξ)
        (norm_nonneg _))
  have hderiv (w : ℂ) (ξ : ℝ) :
      HasDerivAt (fun w ↦ Complex.exp (w * a ξ) * b ξ)
        (Complex.exp (w * a ξ) * a ξ * b ξ) w := by
    have hd := ((hasDerivAt_id w).mul_const (a ξ)).cexp.mul_const (b ξ)
    simpa only [id_eq, one_mul] using hd
  have hdmeas : AEStronglyMeasurable
      (fun ξ ↦ Complex.exp (z * a ξ) * a ξ * b ξ) μ :=
    (((Complex.continuous_exp.comp (continuous_const.mul ha)).mul ha).aestronglyMeasurable).mul
      hbμ.aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (bound := fun ξ ↦ (C * A) * ‖b ξ‖) (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall hmeas) hint hdmeas
    (haB.mono fun ξ hξ w hw ↦ by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hC w _ hw hξ) hξ (norm_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _))
    (hbμ.norm.const_mul _) (Filter.Eventually.of_forall fun ξ w _ ↦ hderiv w ξ)).2.differentiableAt

/-- A real analytic function agreeing on the positive ray with a flat Schwartz
function has zero Taylor coefficients at the origin and hence vanishes. -/
private theorem eq_zero_of_ae_eq_flat (h : 𝓢(ℝ, ℂ)) (hh : h ∈ realSchwartzFlatAtOrigin)
    (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f univ)
    (hae : (h : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f) : f = 0 := by
  have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    h.continuous.continuousOn hf.continuous.continuousOn
  have hzero (n : ℕ) : iteratedDeriv n f 0 = 0 := by
    have hderiv := (heq.iteratedDeriv_of_isOpen isOpen_Ioi n).closure
      (ContDiff.continuous_iteratedDeriv' n (h.smooth n))
      (ContDiff.continuous_iteratedDeriv' n hf.contDiff)
    have hmem : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
      simpa only [closure_Ioi] using (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    exact (hderiv hmem).symm.trans ((mem_realSchwartzFlatAtOrigin_iff h).mp hh n)
  apply (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0
    (fun x ↦ hf x (mem_univ x))).mp
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := n)
    (hf 0 (mem_univ 0))).mpr (fun i _ ↦ hzero i)

/-- Paper: Theorem 12.4.1.1, p. 515. In the rational real-place chart, the inverse
Fourier transform of an integrable profile on the band has no nonzero flat
representative, even up to almost-everywhere equality on the positive ray.
Reconstruction: This is the range obstruction for a factor through the natural
inclusion of `E` after projection back onto the band. It applies independently of
whether the preceding spatial multiplier has a positive inner radius.
Deviation: The bands and representatives are expressed in untwisted additive
coordinates. The conclusion concerns the projected output. -/
theorem sLocalTrace_realBand_eq_zero_of_flatRepresentative (B : ℝ) (hB : 0 ≤ B)
    (b : ℝ → ℂ) (hb : IntegrableOn b (Icc (-B) B))
    (hb_support : ∀ᵐ ξ ∂volume, ξ ∉ Icc (-B) B → b ξ = 0)
    (h : 𝓢(ℝ, ℂ)) (hh : h ∈ realSchwartzFlatAtOrigin)
    (hae : (h : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 𝓕⁻ b) :
    (𝓕⁻ b : ℝ → ℂ) = 0 := by
  let G (z : ℂ) := ∫ ξ in Icc (-B) B,
    Complex.exp (z * ((2 * (Real.pi : ℂ) * Complex.I) * (ξ : ℂ))) * b ξ
  have hG : Differentiable ℂ G := differentiable_bandIntegral B hB b hb
  have hreal : (𝓕⁻ b : ℝ → ℂ) = fun x : ℝ ↦ G x := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    change (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * -x) * Complex.I) • b ξ) =
      ∫ ξ in Icc (-B) B,
        Complex.exp ((x : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) * (ξ : ℂ))) * b ξ
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [hb_support] with ξ hξ
    by_cases hmem : ξ ∈ Icc (-B) B
    · have hphase :
          (↑(-2 * Real.pi * ξ * -x) : ℂ) * Complex.I =
            (x : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) * (ξ : ℂ)) := by
        push_cast
        ring
      rw [indicator_of_mem hmem, smul_eq_mul, hphase]
    · rw [indicator_of_notMem hmem, hξ hmem, smul_zero]
  refine eq_zero_of_ae_eq_flat h hh _ ?_ hae
  rw [hreal]
  exact fun x _ ↦ (hG.analyticAt (x : ℂ)).restrictScalars.comp (Complex.ofRealCLM.analyticAt x)

end RiemannMasullo
