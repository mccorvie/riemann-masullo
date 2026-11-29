module

public import Mathlib.Order.SuccPred.LinearLocallyFinite

/-! # `toZ` and the successor -/

@[expose] public section

namespace RiemannMasullo

/-- In a linear succ-archimedean order, `toZ` counts the successor of a non-maximal element
one step further. -/
theorem toZ_succ_of_not_isMax {ι : Type*} [LinearOrder ι] [SuccOrder ι] [IsSuccArchimedean ι]
    [PredOrder ι] {i0 i : ι} (hi : ¬IsMax i) : toZ i0 (Order.succ i) = toZ i0 i + 1 := by
  have hlt : toZ i0 i < toZ i0 (Order.succ i) := toZ_strictMono (Order.lt_succ_of_not_isMax hi)
  have hps : Order.pred (Order.succ i) = i := Order.pred_succ_of_not_isMax hi
  refine le_antisymm ?_ hlt
  rcases le_or_gt i0 i with h0 | h0
  · have hn := toZ_nonneg h0
    have he : Order.succ i = Order.succ^[(toZ i0 i).toNat + 1] i0 := by
      rw [Function.iterate_succ_apply', iterate_succ_toZ i h0]
    have := toZ_iterate_succ_le (i0 := i0) ((toZ i0 i).toNat + 1)
    rw [← he] at this
    push_cast at this
    rwa [Int.toNat_of_nonneg hn] at this
  · obtain ⟨m, hm, hz⟩ : ∃ m : ℕ, Order.pred^[m] i0 = Order.succ i ∧
        toZ i0 (Order.succ i) = -(m : ℤ) := by
      rcases (Order.succ_le_of_lt h0).eq_or_lt with heq | hlt'
      · exact ⟨0, by simp [heq], by simp [heq]⟩
      · refine ⟨(-toZ i0 (Order.succ i)).toNat, iterate_pred_toZ _ hlt', ?_⟩
        have hneg := toZ_neg hlt'
        rw [Int.toNat_of_nonneg (by omega), neg_neg]
    have he : i = Order.pred^[m + 1] i0 := by
      rw [Function.iterate_succ_apply', hm, hps]
    have := toZ_iterate_pred_ge (i0 := i0) (m + 1)
    rw [← he] at this
    push_cast at this
    omega

end RiemannMasullo
