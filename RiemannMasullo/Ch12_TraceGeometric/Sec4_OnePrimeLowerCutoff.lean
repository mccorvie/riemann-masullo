module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Geometric shell completion for the one-prime lower cutoff

At bandwidth one, the exterior part of the sharp floor trace is a sum over two
nonnegative shell indices. Completing both to integer indices gives a
multiplicatively periodic density. The extra shells cost a quadratic error in
the density and a cubic error in the integrated trace.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace RiemannMasullo.OnePrimePW

/-- The common small-argument and large-argument bound for a paired shell row. -/
def shellEnvelope (x : ℝ) : ℝ := min (x ^ 2) x⁻¹

private theorem shellEnvelope_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shellEnvelope x :=
  le_min (sq_nonneg x) (inv_nonneg.mpr hx)

/-- The exterior density from the nonnegative boundary-cell copies. -/
def exteriorDensity (p : ℝ) (K : ℝ → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' (j : ℕ) (k : ℕ), K (p ^ j * x) (p ^ k * x)

/-- Completing both shell indices makes the exterior density periodic in log radius. -/
def completedDensity (p : ℝ) (K : ℝ → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' (j : ℤ) (k : ℤ), K (p ^ j * x) (p ^ k * x)

/-- Translation by one in each integer shell index gives exact multiplicative periodicity. -/
theorem completedDensity_mul (p : ℝ) (hp : 1 < p) (K : ℝ → ℝ → ℂ) (x : ℝ) :
    completedDensity p K (p * x) = completedDensity p K x := by
  let e := Equiv.addRight (1 : ℤ)
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hs (j : ℤ) : p ^ j * (p * x) = p ^ (e j) * x := by
    change _ = p ^ (j + 1 : ℤ) * x
    rw [zpow_add₀ hp₀, zpow_one, mul_assoc]
  simp only [completedDensity, hs]
  calc
    _ = ∑' j : ℤ, ∑' k : ℤ, K (p ^ (e j) * x) (p ^ k * x) :=
      tsum_congr fun j ↦ e.tsum_eq (fun k : ℤ ↦ K (p ^ (e j) * x) (p ^ k * x))
    _ = _ := e.tsum_eq (fun j : ℤ ↦ ∑' k : ℤ, K (p ^ j * x) (p ^ k * x))

private theorem shellSeries_bounds (p : ℝ) (hp : 1 < p) :
    ∃ U T : ℝ, 0 ≤ U ∧ 0 ≤ T ∧ ∀ x : ℝ, 0 < x →
      Summable (fun j : ℤ ↦ shellEnvelope (p ^ j * x)) ∧
      (∑' j : ℤ, shellEnvelope (p ^ j * x)) ≤ U ∧
      (∑' j : ℕ, shellEnvelope (p ^ (-((j : ℤ) + 1)) * x)) ≤ T * x ^ 2 := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let a : ℕ → ℝ := fun n ↦ (p⁻¹) ^ n
  let b : ℕ → ℝ := fun n ↦ (p⁻¹ ^ 2) ^ (n + 1)
  have ha : Summable a := summable_geometric_of_lt_one (inv_nonneg.mpr hp₀.le) (inv_lt_one_of_one_lt₀ hp)
  have hb : Summable b := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (inv_nonneg.mpr hp₀.le)
      (inv_lt_one_of_one_lt₀ hp) (by decide)))
  have ha₀ (n : ℕ) : 0 ≤ a n := pow_nonneg (inv_nonneg.mpr hp₀.le) _
  have hb₀ (n : ℕ) : 0 ≤ b n := pow_nonneg (sq_nonneg _) _
  let T := ∑' n, b n
  let U := (∑' n, a n) + p ^ 2 * T
  have hT : 0 ≤ T := tsum_nonneg hb₀
  have hneg (x : ℝ) (n : ℕ) :
      shellEnvelope (p ^ (-((n : ℤ) + 1)) * x) ≤ x ^ 2 * b n := by
    apply (min_le_left _ _).trans
    have hn : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hn, zpow_neg, zpow_natCast, ← inv_pow]
    simp only [b, ← pow_mul]
    rw [mul_pow, mul_comm, Nat.mul_comm]
    rw [pow_mul]
  have hnsum (x : ℝ) (hx : 0 < x) :
      Summable (fun n : ℕ ↦ shellEnvelope (p ^ (-((n : ℤ) + 1)) * x)) :=
    (hb.mul_left (x ^ 2)).of_nonneg_of_le
      (fun _ ↦ shellEnvelope_nonneg (by positivity)) (hneg x)
  have hnb (x : ℝ) (hx : 0 < x) :
      (∑' n : ℕ, shellEnvelope (p ^ (-((n : ℤ) + 1)) * x)) ≤ T * x ^ 2 := by
    calc
      _ ≤ ∑' n, x ^ 2 * b n := (hnsum x hx).tsum_le_tsum (hneg x) (hb.mul_left (x ^ 2))
      _ = _ := (hb.tsum_mul_left _).trans (mul_comm _ _)
  have hnorm (y : ℝ) (hy : y ∈ Ico (1 : ℝ) p) :
      Summable (fun j : ℤ ↦ shellEnvelope (p ^ j * y)) ∧
      (∑' j : ℤ, shellEnvelope (p ^ j * y)) ≤ U := by
    have hy₀ : 0 < y := zero_lt_one.trans_le hy.1
    have hpos (n : ℕ) : shellEnvelope (p ^ (n : ℤ) * y) ≤ a n := by
      apply (min_le_right _ _).trans
      rw [zpow_natCast, mul_inv_rev, ← inv_pow]
      exact mul_le_of_le_one_left (ha₀ n) (inv_le_one_of_one_le₀ hy.1)
    have hps : Summable (fun n : ℕ ↦ shellEnvelope (p ^ (n : ℤ) * y)) :=
      ha.of_nonneg_of_le (fun _ ↦ shellEnvelope_nonneg (by positivity)) hpos
    refine ⟨.of_nat_of_neg_add_one hps (hnsum y hy₀), ?_⟩
    rw [tsum_of_nat_of_neg_add_one hps (hnsum y hy₀)]
    refine add_le_add (hps.tsum_le_tsum hpos ha) ((hnb y hy₀).trans ?_)
    dsimp only [T]
    rw [mul_comm (∑' n, b n)]
    gcongr
    exact hy.2.le
  refine ⟨U, T, add_nonneg (tsum_nonneg ha₀) (mul_nonneg (sq_nonneg _) hT), hT, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow hx hp
  let y := x / p ^ n
  have hy : y ∈ Ico (1 : ℝ) p := by
    refine ⟨(le_div_iff₀ (zpow_pos hp₀ _)).mpr (by simpa using hn.1),
      (div_lt_iff₀ (zpow_pos hp₀ _)).mpr ?_⟩
    simpa [zpow_add₀ hp₀.ne', mul_comm] using hn.2
  let e := Equiv.addRight (-n)
  have he (j : ℤ) : p ^ j * y = p ^ (e j) * x := by
    change p ^ j * (x / p ^ n) = p ^ (j + -n) * x
    rw [zpow_add₀ hp₀.ne', zpow_neg, div_eq_mul_inv]
    ring
  obtain ⟨hs, hu⟩ := hnorm y hy
  simp only [he] at hs hu
  exact ⟨e.summable_iff.mp hs, (e.tsum_eq _).symm.trans_le hu, hnb x hx⟩

/-- All positive shell truncations admit one summable envelope, with total
mass bounded uniformly in the positive spatial coordinate. -/
theorem exists_shellEnvelope_nat_sum_bound {p : ℝ} (hp : 1 < p) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ x : ℝ, 0 < x →
      Summable (fun j : ℕ ↦ shellEnvelope (p ^ j * x)) ∧
      (∑' j : ℕ, shellEnvelope (p ^ j * x)) ≤ U := by
  obtain ⟨U, _, hU, _, h⟩ := shellSeries_bounds p hp
  refine ⟨U, hU, fun x hx ↦ ?_⟩
  obtain ⟨hs, hsum, _⟩ := h x hx
  let w : ℤ → ℝ := fun j ↦ shellEnvelope (p ^ j * x)
  have hn : Summable (fun n : ℕ ↦ w (n : ℤ)) := hs.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ ↦ w (-((n : ℤ) + 1))) := hs.comp_injective (by
    intro m n hmn
    change -((m : ℤ) + 1) = -((n : ℤ) + 1) at hmn
    exact_mod_cast (show (m : ℤ) = n by omega))
  have hle : (∑' n : ℕ, w (n : ℤ)) ≤ U := by
    refine le_trans ?_ hsum
    change _ ≤ ∑' j : ℤ, w j
    rw [tsum_of_nat_of_neg_add_one hn hneg]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ shellEnvelope_nonneg (by positivity))
  simpa only [w, zpow_natCast] using And.intro hn hle

private theorem shellRow_bounds {ι : Type*} (q : ι → ℂ) (w : ι → ℝ) (hw : Summable w)
    {A : ℝ} (h : ∀ i, ‖q i‖ ≤ A * w i) :
    Summable (fun i ↦ ‖q i‖) ∧ ‖∑' i, q i‖ ≤ A * ∑' i, w i := by
  have hs := (hw.mul_left A).of_nonneg_of_le (fun i ↦ norm_nonneg (q i)) h
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (by
    rw [← tsum_mul_left]
    exact hs.tsum_le_tsum h (hw.mul_left A))⟩

/-- A product bound on the paired kernel gives a uniform bound on the completed
density and a quadratic bound on the error from completing the two shell indices. -/
theorem completedDensity_bounds {p : ℝ} (hp : 1 < p) {K : ℝ → ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ u v : ℝ, 0 < u → 0 < v → ‖K u v‖ ≤ M * shellEnvelope u * shellEnvelope v) :
    ∃ U C : ℝ, 0 ≤ U ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      ‖completedDensity p K x‖ ≤ U ∧
      ‖exteriorDensity p K x - completedDensity p K x‖ ≤ C * x ^ 2 := by
  obtain ⟨U, T, hU₀, hT₀, hb⟩ := shellSeries_bounds p hp
  refine ⟨M * U * U, 2 * M * U * T, by positivity, by positivity, ?_⟩
  intro x hx
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let w (j : ℤ) := shellEnvelope (p ^ j * x)
  let pos (n : ℕ) : ℤ := n
  let neg (n : ℕ) : ℤ := -((n : ℤ) + 1)
  let Q (j k : ℤ) := K (p ^ j * x) (p ^ k * x)
  obtain ⟨hw, hwu, hwn⟩ := hb x hx
  have hw₀ (j : ℤ) : 0 ≤ w j := shellEnvelope_nonneg (by positivity)
  have hwp : Summable (w ∘ pos) := hw.comp_injective Nat.cast_injective
  have hws : Summable (w ∘ neg) := hw.comp_injective (by
    intro a b h
    exact_mod_cast (show (a : ℤ) = b by dsimp [neg] at h; omega))
  have hwpU : (∑' n, w (pos n)) ≤ U := by
    refine le_trans ?_ hwu
    rw [tsum_of_nat_of_neg_add_one hwp hws]
    exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ hw₀ (neg n))
  have hq (j k : ℤ) : ‖Q j k‖ ≤ M * w j * w k := hK _ _ (by positivity) (by positivity)
  let V := ∑' n, w n
  let P := ∑' n, w (pos n)
  let N := ∑' n, w (neg n)
  have hV₀ : 0 ≤ V := tsum_nonneg hw₀
  have hN₀ : 0 ≤ N := tsum_nonneg fun n ↦ hw₀ (neg n)
  have hrow (j : ℤ) := shellRow_bounds (Q j) w hw (hq j)
  have hrowp (j : ℤ) := shellRow_bounds (Q j ∘ pos) (w ∘ pos) hwp (fun n ↦ hq j (pos n))
  have hrown (j : ℤ) := shellRow_bounds (Q j ∘ neg) (w ∘ neg) hws (fun n ↦ hq j (neg n))
  let R (j : ℤ) := ∑' k : ℤ, Q j k
  let Rpos (j : ℤ) := ∑' k : ℕ, Q j (pos k)
  let Rneg (j : ℤ) := ∑' k : ℕ, Q j (neg k)
  have hsplit (j : ℤ) : R j = Rpos j + Rneg j :=
    tsum_of_nat_of_neg_add_one (hrowp j).1.of_norm (hrown j).1.of_norm
  have hR (j : ℤ) : ‖R j‖ ≤ (M * V) * w j := by
    simpa only [mul_right_comm] using (hrow j).2
  have hRp (j : ℤ) : ‖Rpos j‖ ≤ (M * P) * w j := by
    simpa only [Rpos, P, Function.comp_apply, mul_right_comm] using (hrowp j).2
  have hRn (j : ℤ) : ‖Rneg j‖ ≤ (M * N) * w j := by
    simpa only [Rneg, N, Function.comp_apply, mul_right_comm] using (hrown j).2
  have hD : ‖completedDensity p K x‖ ≤ (M * V) * V :=
    (shellRow_bounds R w hw hR).2
  refine ⟨hD.trans (mul_le_mul (mul_le_mul_of_nonneg_left hwu hM) hwu hV₀
    (mul_nonneg hM hU₀)), ?_⟩
  have hsRpos := shellRow_bounds (R ∘ pos) (w ∘ pos) hwp (fun n ↦ hR (pos n))
  have hsRneg := shellRow_bounds (R ∘ neg) (w ∘ neg) hws (fun n ↦ hR (neg n))
  have hsP := shellRow_bounds (Rpos ∘ pos) (w ∘ pos) hwp (fun n ↦ hRp (pos n))
  have hsN := shellRow_bounds (Rneg ∘ pos) (w ∘ pos) hwp (fun n ↦ hRn (pos n))
  have hplus : (∑' n, R (pos n)) = (∑' n, Rpos (pos n)) + ∑' n, Rneg (pos n) := by
    simp_rw [hsplit]
    exact hsP.1.of_norm.tsum_add hsN.1.of_norm
  have hdiff : exteriorDensity p K x - completedDensity p K x =
      -((∑' n, Rneg (pos n)) + ∑' n, R (neg n)) := by
    change (∑' (j : ℕ) (k : ℕ), K (p ^ j * x) (p ^ k * x)) - (∑' j, R j) = _
    simp_rw [← zpow_natCast]
    change (∑' n, Rpos (pos n)) - (∑' j, R j) = _
    rw [tsum_of_nat_of_neg_add_one hsRpos.1.of_norm hsRneg.1.of_norm, hplus]
    abel
  rw [hdiff, norm_neg]
  calc
    _ ≤ ‖∑' n, Rneg (pos n)‖ + ‖∑' n, R (neg n)‖ := norm_add_le _ _
    _ ≤ M * N * P + M * V * N := add_le_add hsN.2 hsRneg.2
    _ ≤ M * (T * x ^ 2) * U + M * U * (T * x ^ 2) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hwn hM) hwpU
        (tsum_nonneg fun n ↦ hw₀ (pos n)) (mul_nonneg hM (mul_nonneg hT₀ (sq_nonneg _))))
        (mul_le_mul (mul_le_mul_of_nonneg_left hwu hM) hwn hN₀ (mul_nonneg hM hU₀))
    _ = _ := by ring

private theorem intervalIntegrable_of_bound {X C : ℝ} (hX : 0 ≤ X)
    {f : ℝ → ℂ} (hf : Measurable f) (h : ∀ x ∈ Ioc 0 X, ‖f x‖ ≤ C) :
    IntervalIntegrable f volume 0 X := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX]
  have hc : IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 X) :=
    (intervalIntegrable_const (c := C) (μ := volume)).1
  exact hc.mono' hf.aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono h)

/-- Paper: Theorem 12.4.1.1, p. 514 n. 2. The one-prime lower-cutoff density
has a bounded, multiplicatively periodic coefficient after integration.
Reconstruction: The low band is supplied with its quadratic remainder and the
exterior density with a paired-shell bound. From those two scalar estimates,
Lean proves the explicit cubic remainder for the integrated density. -/
theorem integratedDensity_lowerCutoff {p : ℝ} (hp : 1 < p) {K : ℝ → ℝ → ℂ}
    (hKmeas : Measurable fun z : ℝ × ℝ ↦ K z.1 z.2) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ u v : ℝ, 0 < u → 0 < v → ‖K u v‖ ≤ M * shellEnvelope u * shellEnvelope v)
    (low : ℝ → ℂ) (hlow : Measurable low) (c : ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hsmall : ∀ x ∈ Ioc 0 1, ‖low x - c‖ ≤ C₀ * x ^ 2) :
    ∃ A : ℝ → ℂ, (∀ X, A X = c + ∫ u in 0..1, completedDensity p K (X * u)) ∧
      (∀ X, A (p * X) = A X) ∧ (∃ U : ℝ, ∀ X > 0, ‖A X‖ ≤ U) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ Ioc 0 1,
        ‖(∫ x in 0..X, low x + exteriorDensity p K x) - (X : ℂ) * A X‖ ≤ C * X ^ 3 := by
  obtain ⟨U, C, hU, hC, hbound⟩ := completedDensity_bounds hp hM hK
  let D := completedDensity p K
  let density := fun x ↦ low x + exteriorDensity p K x
  let reference := fun x ↦ c + D x
  let A := fun X : ℝ ↦ c + ∫ u in 0..1, D (X * u)
  have hm (a b : ℝ) : Measurable fun x : ℝ ↦ K (a * x) (b * x) :=
    hKmeas.comp ((measurable_const.mul measurable_id).prodMk (measurable_const.mul measurable_id))
  have hDmeas : Measurable D := Measurable.tsum fun j ↦ Measurable.tsum fun k ↦ hm (p ^ j) (p ^ k)
  have hDensity : Measurable density :=
    hlow.add (Measurable.tsum fun j ↦ Measurable.tsum fun k ↦ hm (p ^ j) (p ^ k))
  have hRef : Measurable reference := measurable_const.add hDmeas
  have hRbound (x : ℝ) (hx : 0 < x) : ‖reference x‖ ≤ ‖c‖ + U :=
    (norm_add_le _ _).trans (add_le_add (le_refl _) (hbound x hx).1)
  have herror (x : ℝ) (hx : x ∈ Ioc 0 1) : ‖density x - reference x‖ ≤ (C₀ + C) * x ^ 2 := by
    have he : density x - reference x = (low x - c) + (exteriorDensity p K x - D x) := by
      dsimp [density, reference]
      abel
    rw [he, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hsmall x hx) (hbound x hx.1).2)
  refine ⟨A, fun _ ↦ rfl, ?_, ⟨‖c‖ + U, ?_⟩, (C₀ + C) / 3, by positivity, ?_⟩
  · intro X
    simp only [A, D, mul_assoc, completedDensity_mul p hp]
  · intro X hX
    apply (norm_add_le _ _).trans
    refine add_le_add (le_refl _) ?_
    have h (u : ℝ) (hu : u ∈ uIoc (0 : ℝ) 1) : ‖D (X * u)‖ ≤ U := by
      rw [uIoc_of_le zero_le_one] at hu
      exact (hbound _ (mul_pos hX hu.1)).1
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const h
  intro X hX
  have hpos : 0 < X := hX.1
  have hsub (x : ℝ) (hx : x ∈ Ioc 0 X) : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hX.2⟩
  have hRi := intervalIntegrable_of_bound hpos.le hRef fun x hx ↦ hRbound x hx.1
  have hDi := intervalIntegrable_of_bound hpos.le hDensity (C := C₀ + C + (‖c‖ + U)) fun x hx ↦ by
    calc
      _ = ‖(density x - reference x) + reference x‖ := by rw [sub_add_cancel]
      _ ≤ (C₀ + C) * x ^ 2 + (‖c‖ + U) :=
        (norm_add_le _ _).trans (add_le_add (herror x (hsub x hx)) (hRbound x hx.1))
      _ ≤ _ := add_le_add (mul_le_of_le_one_right (add_nonneg hC₀ hC)
        (pow_le_one₀ hx.1.le (hsub x hx).2)) (le_refl _)
  have hscale : X • (∫ u in 0..1, D (X * u)) = ∫ x in 0..X, D x := by
    simpa only [mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (f := D) (a := 0) (b := 1) X)
  have hA : (X : ℂ) * A X = ∫ x in 0..X, reference x := by
    have hDi' := intervalIntegrable_of_bound hpos.le hDmeas fun x hx ↦ (hbound x hx.1).1
    rw [show reference = (fun x ↦ c + D x) from rfl,
      intervalIntegral.integral_add intervalIntegrable_const hDi', intervalIntegral.integral_const,
      sub_zero, ← hscale]
    simp [A, Complex.real_smul, mul_add]
    simpa only [Complex.real_smul] using hscale
  change ‖(∫ x in 0..X, density x) - (X : ℂ) * A X‖ ≤ _
  rw [hA, ← intervalIntegral.integral_sub hDi hRi]
  calc
    _ ≤ ∫ x in 0..X, (C₀ + C) * x ^ 2 :=
      intervalIntegral.norm_integral_le_of_norm_le hpos.le
        (.of_forall fun x hx ↦ herror x (hsub x hx))
        ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      ring

end RiemannMasullo.OnePrimePW
