module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Convex

/-! # Continuity of translation on Schwartz space

For a Schwartz function `f`, the translates `f (· - a)` tend to `f` in the Schwartz topology as
`a → 0` (`SchwartzMap.tendsto_compSubConstCLM_nhds_zero`). The proof bounds every seminorm of the
difference by the mean value theorem: for `‖a‖ ≤ 1`,
`‖x‖ ^ k ‖Dⁿ f (x - a) - Dⁿ f x‖ ≤ 2 ^ k (sup of the seminorms up to (k, n + 1)) ‖a‖`.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology SchwartzMap

namespace RiemannMasullo

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]

/-- A seminorm of the difference between a Schwartz function and its translate by `a`, with
`‖a‖ ≤ 1`, is at most `‖a‖` times a constant depending only on `f`. -/
theorem SchwartzMap.seminorm_compSubConstCLM_sub_le (f : 𝓢(E, F)) (k n : ℕ) {a : E}
    (ha : ‖a‖ ≤ 1) :
    SchwartzMap.seminorm ℝ k n (SchwartzMap.compSubConstCLM 𝕜 a f - f) ≤
      2 ^ k * (Finset.Iic (k, n + 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f * ‖a‖ := by
  set C : ℝ := 2 ^ k * (Finset.Iic (k, n + 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hC : 0 ≤ C := by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n + 1)) le_rfl le_rfl f 0
    exact le_trans (by positivity) this
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := f.smooth ⊤
  have hdiff : iteratedFDeriv ℝ n (⇑(SchwartzMap.compSubConstCLM 𝕜 a f - f)) x =
      iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f x := by
    have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ f (z - a)) :=
      hsmooth.comp (contDiff_id.sub contDiff_const)
    change iteratedFDeriv ℝ n ((fun z ↦ f (z - a)) - ⇑f) x = _
    rw [iteratedFDeriv_sub_apply (hcomp.contDiffAt.of_le (by exact_mod_cast le_top))
      (hsmooth.contDiffAt.of_le (by exact_mod_cast le_top)), iteratedFDeriv_comp_sub]
  rw [hdiff]
  let g : E → (ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F) :=
    fun y ↦ (‖x‖ ^ k) • iteratedFDeriv ℝ n f y
  have hD : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hsmooth.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  have hg (y : E) : HasFDerivAt g ((‖x‖ ^ k) • fderiv ℝ (iteratedFDeriv ℝ n f) y) y :=
    (hD y).hasFDerivAt.const_smul (‖x‖ ^ k)
  have hbound : ∀ y ∈ Metric.closedBall x 1,
      ‖(‖x‖ ^ k) • fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤ C := by
    intro y hy
    rw [norm_smul, norm_fderiv_iteratedFDeriv, norm_pow, norm_norm]
    have hxy : ‖x‖ ≤ 1 + ‖y‖ := by
      have h1 : ‖x - y‖ ≤ 1 := by rw [← dist_eq_norm, dist_comm]; exact hy
      have h2 := norm_le_norm_add_norm_sub' x y
      rw [norm_sub_rev] at h1
      linarith [norm_sub_rev x y]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n + 1) f y‖
        ≤ (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ (n + 1) f y‖ := by gcongr
      _ ≤ C := SchwartzMap.one_add_le_sup_seminorm_apply (m := (k, n + 1)) le_rfl le_rfl f y
  have hxs : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  have hys : x - a ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact ha
  have hmvt := (convex_closedBall x 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (hg y).hasFDerivWithinAt) hbound hxs hys
  have hnorm : ‖g (x - a) - g x‖ =
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x - a) - iteratedFDeriv ℝ n f x‖ := by
    simp only [g, ← smul_sub, norm_smul, norm_pow, norm_norm]
  rw [← hnorm]
  calc ‖g (x - a) - g x‖ ≤ C * ‖x - a - x‖ := hmvt
    _ = C * ‖a‖ := by rw [sub_sub_cancel_left, norm_neg]

/-- Translation is continuous on Schwartz space: the translates `f (· - a)` of a Schwartz function
`f` tend to `f` in the Schwartz topology as `a → 0`. -/
theorem SchwartzMap.tendsto_compSubConstCLM_nhds_zero (f : 𝓢(E, F)) :
    Tendsto (fun a : E ↦ SchwartzMap.compSubConstCLM 𝕜 a f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds _ f]
  rintro ⟨k, n⟩ ε hε
  set C : ℝ := 2 ^ k * (Finset.Iic (k, n + 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hC : 0 ≤ C := by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n + 1)) le_rfl le_rfl f 0
    exact le_trans (by positivity) this
  have hδ : 0 < min 1 (ε / (C + 1)) := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with a ha
  rw [Metric.mem_ball, dist_zero_right] at ha
  have ha1 : ‖a‖ ≤ 1 := (ha.trans_le (min_le_left _ _)).le
  have ha2 : ‖a‖ < ε / (C + 1) := ha.trans_le (min_le_right _ _)
  change SchwartzMap.seminorm ℝ k n (SchwartzMap.compSubConstCLM 𝕜 a f - f) < ε
  calc SchwartzMap.seminorm ℝ k n (SchwartzMap.compSubConstCLM 𝕜 a f - f) ≤ C * ‖a‖ :=
        SchwartzMap.seminorm_compSubConstCLM_sub_le f k n ha1
    _ ≤ C * (ε / (C + 1)) := by gcongr
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

end RiemannMasullo
