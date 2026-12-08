module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Continuous characters of the units of a proper ultrametric field

No small subgroups in `ℂ`: a continuous character `ψ : Kˣ →ₜ* ℂ` of the units of a proper
ultrametric normed field has finite order, with one exponent, on the elements of norm one
(`exists_pow_eq_one_of_norm_eq_one`). It is used for the rational case of Theorem 7.1.2.3 (#7279).
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped BigOperators

namespace RiemannMasullo

/-- No small subgroups in `ℂ`: a number all of whose powers lie within `1/2` of `1` is `1`.
The averages `(1/n) ∑_{k<n} w^k` have real part at least `1/2`, but they are
`(w^n - 1) / (n (w - 1))`, which tends to zero unless `w = 1`. -/
private theorem eq_one_of_forall_norm_pow_sub_one_lt {w : ℂ}
    (h : ∀ n : ℕ, ‖w ^ n - 1‖ < 1 / 2) : w = 1 := by
  by_contra hw
  have hw1 : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖w - 1‖)
  have hre : (n : ℝ) / 2 ≤ (∑ k ∈ Finset.range n, w ^ k).re := by
    rw [Complex.re_sum]
    have hk : ∀ k ∈ Finset.range n, (1 / 2 : ℝ) ≤ (w ^ k).re := by
      intro k _
      have h2 := Complex.abs_re_le_norm (w ^ k - 1)
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith [neg_abs_le ((w ^ k).re - 1), h k]
    calc (n : ℝ) / 2 = ∑ _k ∈ Finset.range n, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hk
  have hnorm := hre.trans (Complex.re_le_norm _)
  have hlt := h n
  rw [← geom_sum_mul, norm_mul] at hlt
  have h3 : (n : ℝ) / 2 * ‖w - 1‖ < 1 / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hnorm hw1.le) hlt
  rw [div_lt_iff₀ hw1] at hn
  linarith

/-- Continuity at `1` of a character of the units of a normed field, in terms of the norm. -/
private theorem exists_norm_sub_one_lt_of_continuous {K : Type*} [NormedField K]
    (ψ : Kˣ →ₜ* ℂ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ g : Kˣ, ‖(g : K) - 1‖ < r → ‖ψ g - 1‖ < 1 / 2 := by
  have hc : ContinuousAt (ψ : Kˣ → ℂ) 1 := (map_continuous ψ).continuousAt
  have hmem : (ψ : Kˣ → ℂ) ⁻¹' Metric.ball 1 (1 / 2) ∈ 𝓝 (1 : Kˣ) :=
    hc.preimage_mem_nhds (by rw [map_one]; exact Metric.ball_mem_nhds _ (by norm_num))
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Units.val_one] at hmem
  obtain ⟨V, hV, hsub⟩ := Filter.mem_comap.mp hmem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun g hg ↦ ?_⟩
  have hg' : (g : K) ∈ Metric.ball 1 r := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hg.trans_le (min_le_left _ _)
  have := hsub (hball hg')
  simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using this

/-- In an ultrametric field the principal units `‖x - 1‖ < r ≤ 1` are closed under powers. -/
private theorem norm_pow_sub_one_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K}
    {r : ℝ} (hr : r ≤ 1) (hx : ‖x - 1‖ < r) (n : ℕ) : ‖x ^ n - 1‖ < r := by
  have hx1 : ‖x‖ = 1 := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
      (by rw [norm_one]; exact (hx.trans_le hr).ne)
    rw [sub_add_cancel, norm_one, max_eq_right (hx.trans_le hr).le] at h
    exact h
  induction n with
  | zero => simpa using lt_of_le_of_lt (norm_nonneg _) hx
  | succ n ih =>
    have he : x ^ (n + 1) - 1 = x ^ n * (x - 1) + (x ^ n - 1) := by ring
    rw [he]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ih)
    rw [norm_mul, norm_pow, hx1, one_pow, one_mul]
    exact hx

/-- In a proper normed field, there is one bound `k` such that every element of norm one has a
power of exponent `1 ≤ m ≤ k` within `r` of `1`: cover the unit ball by finitely many balls of
radius `r / 2`, and two of the first `k + 1` powers lie in one of them. -/
private theorem exists_pow_norm_sub_one_lt_uniform {K : Type*} [NormedField K] [ProperSpace K]
    {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, 0 < k ∧ ∀ x : K, ‖x‖ = 1 → ∃ m : ℕ, 0 < m ∧ m ≤ k ∧ ‖x ^ m - 1‖ < r := by
  obtain ⟨t, -, ht, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : K) 1) (half_pos hr)
  refine ⟨ht.toFinset.card + 1, Nat.succ_pos _, fun x hx ↦ ?_⟩
  have hmem (n : ℕ) : ∃ c ∈ ht.toFinset, x ^ n ∈ Metric.ball c (r / 2) := by
    have h := hcover (show x ^ n ∈ Metric.closedBall (0 : K) 1 by simp [norm_pow, hx])
    simp only [Set.mem_iUnion] at h
    obtain ⟨c, hc, hb⟩ := h
    exact ⟨c, ht.mem_toFinset.mpr hc, hb⟩
  choose c hc hball using hmem
  have key (i j : ℕ) (hij : i < j) (hj : j ≤ ht.toFinset.card + 1) (he : c i = c j) :
      ∃ m : ℕ, 0 < m ∧ m ≤ ht.toFinset.card + 1 ∧ ‖x ^ m - 1‖ < r := by
    refine ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.sub_le j i).trans hj, ?_⟩
    have h1 := hball i
    have h2 := hball j
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    rw [he] at h1
    have hsplit : x ^ j - x ^ i = x ^ i * (x ^ (j - i) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hij.le, mul_one]
    have hn : ‖x ^ j - x ^ i‖ < r := by
      calc ‖x ^ j - x ^ i‖ = ‖(x ^ j - c j) - (x ^ i - c j)‖ := by congr 1; ring
        _ ≤ ‖x ^ j - c j‖ + ‖x ^ i - c j‖ := norm_sub_le _ _
        _ < r / 2 + r / 2 := add_lt_add h2 h1
        _ = r := add_halves r
    rwa [hsplit, norm_mul, norm_pow, hx, one_pow, one_mul] at hn
  obtain ⟨i, hi, j, hj, hij, hcij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (ht.toFinset.card + 1)) (t := ht.toFinset) (by simp)
    (fun n _ ↦ hc n)
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj.le hcij
  · exact key j i h hi.le hcij.symm

/-- A continuous character of the units of a proper ultrametric field has finite order, with
one exponent, on the elements of norm one: it is trivial on small principal units, and a fixed
power of every element of norm one is such a unit. -/
theorem exists_pow_eq_one_of_norm_eq_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] [ProperSpace K] (ψ : Kˣ →ₜ* ℂ) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : Kˣ, ‖(x : K)‖ = 1 → ψ x ^ M = 1 := by
  obtain ⟨r, hr, hr1, hψ⟩ := exists_norm_sub_one_lt_of_continuous ψ
  obtain ⟨k, -, hk⟩ := exists_pow_norm_sub_one_lt_uniform (K := K) hr
  refine ⟨k.factorial, Nat.factorial_pos k, fun x hx ↦ ?_⟩
  obtain ⟨m, hm, hmk, hxm⟩ := hk x hx
  obtain ⟨j, hj⟩ := Nat.dvd_factorial hm hmk
  have h1 : ψ (x ^ m) = 1 := eq_one_of_forall_norm_pow_sub_one_lt fun n ↦ by
    rw [← map_pow, ← pow_mul]
    apply hψ
    rw [Units.val_pow_eq_pow_val, pow_mul]
    exact norm_pow_sub_one_lt hr1 hxm n
  rw [hj, pow_mul, ← map_pow, h1, one_pow]

/-- A continuous character of the units of a proper ultrametric field takes values of finite
order at the elements of norm one. -/
theorem isOfFinOrder_apply_of_norm_eq_one {K : Type*} [NormedField K]
    [IsUltrametricDist K] [ProperSpace K] (ψ : Kˣ →ₜ* ℂ) {x : Kˣ} (hx : ‖(x : K)‖ = 1) :
    IsOfFinOrder (ψ x) := by
  obtain ⟨M, hM, h⟩ := exists_pow_eq_one_of_norm_eq_one ψ
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM, h x hx⟩

end RiemannMasullo
