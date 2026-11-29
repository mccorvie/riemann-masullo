module

import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Fredholm essential spectrum of an annular operator -/

public noncomputable section

open Set Function ContinuousLinearMap
namespace RiemannMasullo

/-- Deleting countably many spectral parameters from an open complex annulus leaves
every point of the closed annulus in its closure, including both boundary circles. -/
private theorem mem_closure_open_annulus_sdiff_countable {l u : ℝ} (hl : 0 < l) (hlu : l < u)
    {D : Set ℂ} (hD : D.Countable) {z : ℂ} (hz : l ≤ ‖z‖ ∧ ‖z‖ ≤ u) :
    z ∈ closure ({w : ℂ | l < ‖w‖ ∧ ‖w‖ < u} \ D) := by
  let O := {w : ℂ | l < ‖w‖ ∧ ‖w‖ < u}
  have hopen : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hin : O ⊆ closure (O \ D) := by
    simpa only [sdiff_eq, inter_comm] using (hD.dense_compl ℂ).open_subset_closure_inter hopen
  let f (r : ℝ) : ℂ := (r / ‖z‖) • z
  have hpos := hl.trans_le hz.1
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hi : Ioo l u ⊆ f ⁻¹' closure (O \ D) := by
    intro r hr
    apply hin
    have hn : ‖f r‖ = r := by
      rw [show f r = (r / ‖z‖) • z from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (hl.trans hr.1) hpos), div_mul_cancel₀ _ hpos.ne']
    change l < ‖f r‖ ∧ ‖f r‖ < u
    rwa [hn]
  have hcl := closure_minimal hi (isClosed_closure.preimage hc)
  rw [closure_Ioo hlu.ne] at hcl
  simpa [f, hpos.ne'] using hcl (show ‖z‖ ∈ Icc l u from hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Spectral points at which the pencil is injective with dense range have nonclosed
range. Their closure is contained in the Fredholm essential spectrum. -/
private theorem not_isFredholm_of_mem_closure_continuous_spectrum (A : E →L[ℂ] E)
    (S : Set ℂ) (hs : S ⊆ spectrum ℂ A)
    (hi : ∀ z ∈ S, Injective (algebraMap ℂ (E →L[ℂ] E) z - A))
    (hd : ∀ z ∈ S, DenseRange (algebraMap ℂ (E →L[ℂ] E) z - A))
    {z : ℂ} (hz : z ∈ closure S) :
    ¬(algebraMap ℂ (E →L[ℂ] E) z - A).IsFredholm := by
  let B (w : ℂ) : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) w - A
  have hcont : Continuous B := (continuous_algebraMap ℂ (E →L[ℂ] E)).sub continuous_const
  have hc : IsClosed {w : ℂ | ¬ (B w).IsFredholm} :=
    (isOpen_setOfPred_isFredholm.preimage hcont).isClosed_compl
  apply closure_minimal _ hc hz
  intro w hw hF
  have hr : IsClosed (range (B w)) := hF.isClosed_range
  have hsur : Surjective (B w) := range_eq_univ.mp (hr.dense_iff.mp (hd w hw))
  exact (spectrum.mem_iff.mp (hs hw)) (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi w hw, hsur⟩)

/-- An annular spectrum is entirely Fredholm essential if its open annulus has
injective, dense-range pencils away from a countable exceptional set. -/
theorem fredholm_essentialSpectrum_eq_annulus
    (A : E →L[ℂ] E) {l u : ℝ} (hl : 0 < l) (hlu : l < u)
    (hσ : spectrum ℂ A = {w : ℂ | l ≤ ‖w‖ ∧ ‖w‖ ≤ u})
    {D : Set ℂ} (hD : D.Countable)
    (hreg : ∀ w ∉ D, Function.Injective (algebraMap ℂ (E →L[ℂ] E) w - A) ∧
      DenseRange (algebraMap ℂ (E →L[ℂ] E) w - A)) :
    {w : ℂ | ¬ (algebraMap ℂ (E →L[ℂ] E) w - A).IsFredholm} =
      {w : ℂ | l ≤ ‖w‖ ∧ ‖w‖ ≤ u} := by
  ext w
  constructor
  · intro hw
    rw [← hσ]
    by_contra h
    obtain ⟨v, hv⟩ := spectrum.notMem_iff.mp h
    apply hw
    rw [← hv]
    exact (ContinuousLinearEquiv.ofUnit v).isFredholm
  · intro hw
    apply not_isFredholm_of_mem_closure_continuous_spectrum A
      ({v : ℂ | l < ‖v‖ ∧ ‖v‖ < u} \ D)
    · intro v hv
      rw [hσ]
      exact ⟨hv.1.1.le, hv.1.2.le⟩
    · exact fun v hv ↦ (hreg v hv.2).1
    · exact fun v hv ↦ (hreg v hv.2).2
    · exact mem_closure_open_annulus_sdiff_countable hl hlu hD hw

end RiemannMasullo
