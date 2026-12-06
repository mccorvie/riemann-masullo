module

import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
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

private theorem isUnit_of_injective_of_isUnit_add_compact (S K : E →L[ℂ] E)
    (hK : IsCompactOperator K) (hi : Injective S) (h : IsUnit (S + K)) : IsUnit S := by
  obtain ⟨v, hv⟩ := h
  let C : E →L[ℂ] E := (↑v⁻¹ : E →L[ℂ] E) * K
  have hC : IsCompactOperator C := hK.clm_comp _
  have hfac : (v : E →L[ℂ] E) * (1 - C) = S := by
    simp only [C, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hv, add_sub_cancel_right]
  have hn : ¬ Module.End.HasEigenvalue C.toLinearMap (1 : ℂ) := by
    intro he
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hCx : C x = x := by simpa using hx.apply_eq_smul
    apply hx.2
    apply hi
    rw [map_zero, ← hfac, mul_apply_eq_comp]
    simp [hCx]
  have hr := (hC.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0)).resolve_left hn
  have hu : IsUnit (1 - C) := by simpa using spectrum.mem_resolventSet_iff.mp hr
  exact hfac ▸ v.isUnit.mul hu

/-- A spectral value with an injective pencil persists under every compact perturbation. -/
private theorem mem_spectrum_add_compact_of_injective (A K : E →L[ℂ] E)
    (hK : IsCompactOperator K) {z : ℂ} (hz : z ∈ spectrum ℂ A)
    (hi : Injective (algebraMap ℂ (E →L[ℂ] E) z - A)) : z ∈ spectrum ℂ (A + K) := by
  apply spectrum.mem_iff.mpr
  intro hu
  apply spectrum.mem_iff.mp hz
  apply isUnit_of_injective_of_isUnit_add_compact _ (-K) hK.neg hi
  simpa only [sub_add_eq_sub_sub, ← sub_eq_add_neg] using hu

/-- If an operator's spectrum contains an annulus and its pencil is injective off
a countable set, every compact perturbation retains the closed annulus. -/
theorem annulus_subset_spectrum_add_compact
    (A K : E →L[ℂ] E) (hK : IsCompactOperator K) {l u : ℝ} (hl : 0 < l) (hlu : l < u)
    (hσ : {z : ℂ | l ≤ ‖z‖ ∧ ‖z‖ ≤ u} ⊆ spectrum ℂ A)
    {D : Set ℂ} (hD : D.Countable) (hi : ∀ z ∉ D, Injective (algebraMap ℂ (E →L[ℂ] E) z - A)) :
    {z : ℂ | l ≤ ‖z‖ ∧ ‖z‖ ≤ u} ⊆ spectrum ℂ (A + K) := by
  intro z hz
  apply closure_minimal _ (spectrum.isClosed (𝕜 := ℂ) (A + K))
    (mem_closure_open_annulus_sdiff_countable hl hlu hD hz)
  intro w hw
  exact mem_spectrum_add_compact_of_injective A K hK (hσ ⟨hw.1.1.le, hw.1.2.le⟩) (hi w hw.2)

end RiemannMasullo
