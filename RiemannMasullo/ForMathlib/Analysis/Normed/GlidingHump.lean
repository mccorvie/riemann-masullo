module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A gliding hump for rapidly decreasing coefficients

Given a bounded kernel `K` with `K 0 ≠ 0` and a function `D` that is smaller than every inverse
polynomial at points of arbitrarily large norm on the imaginary axis, `exists_glidingHump`
chooses a sparse sequence of such points and rapidly decreasing coefficients whose kernel sums are
bounded below by `‖D‖`. It is used for the converse of Theorem 7.1.2.3 (#7279) in
`Ch07_SchauderBasesZeta/Sec1a_Isolated.lean`.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped BigOperators

namespace RiemannMasullo

/-! ### The gliding hump -/

/-- The signs of the gliding hump. The sign at `j` is chosen so that the main term
`m_j K_{jj}` does not cancel against the earlier part `Σ_{k<j} σ_k m_k K_{jk}` of the sum. -/
private noncomputable def glidingHumpSign (m : ℕ → ℝ) (Kmat : ℕ → ℕ → ℂ) : ℕ → ℂ
  | j => if ‖(m j : ℂ) * Kmat j j +
      ∑ k : Fin j, glidingHumpSign m Kmat k * (m k : ℂ) * Kmat j k‖ ≥ ‖(m j : ℂ) * Kmat j j‖
    then 1 else -1
termination_by j => j
decreasing_by exact k.isLt

/-- The gliding-hump sign is `±1`, and the main term plus the earlier part has norm at least the
norm of the main term. -/
private theorem glidingHumpSign_spec (m : ℕ → ℝ) (Kmat : ℕ → ℕ → ℂ) (j : ℕ) :
    ‖glidingHumpSign m Kmat j‖ = 1 ∧
      ‖(m j : ℂ) * Kmat j j‖ ≤ ‖glidingHumpSign m Kmat j * ((m j : ℂ) * Kmat j j) +
        ∑ k : Fin j, glidingHumpSign m Kmat k * (m k : ℂ) * Kmat j k‖ := by
  set a : ℂ := (m j : ℂ) * Kmat j j
  set e : ℂ := ∑ k : Fin j, glidingHumpSign m Kmat k * (m k : ℂ) * Kmat j k
  have hdef : glidingHumpSign m Kmat j = if ‖a + e‖ ≥ ‖a‖ then 1 else -1 := by
    rw [glidingHumpSign]
  rw [hdef]
  split_ifs with h
  · exact ⟨norm_one, by simpa using h⟩
  · refine ⟨by simp, ?_⟩
    have htri : ‖(2 : ℂ) * a‖ ≤ ‖a + e‖ + ‖-1 * a + e‖ := by
      have : (2 : ℂ) * a = (a + e) - (-1 * a + e) := by ring
      rw [this]
      exact norm_sub_le _ _
    rw [norm_mul, Complex.norm_two] at htri
    push Not at h
    linarith

/-- The points of the gliding hump: points `s_j` with `P s_j`, `Re s_j = 0`,
`0 < ‖D(s_j)‖ < ρ^j (1 + ‖s_j‖)^{-j}`, and norms increasing by more than `1` at each step. -/
private theorem exists_glidingHump_points (D : ℂ → ℂ) (P : ℂ → Prop) {ρ : ℝ} (hρ : 0 < ρ)
    (hfail : ∀ c : ℝ, 0 < c → ∀ (d : ℕ) (R : ℝ),
      ∃ s, P s ∧ s.re = 0 ∧ R < ‖s‖ ∧ D s ≠ 0 ∧ ‖D s‖ < c / (1 + ‖s‖) ^ d) :
    ∃ s : ℕ → ℂ, (∀ j, P (s j) ∧ (s j).re = 0 ∧ D (s j) ≠ 0 ∧
      ‖D (s j)‖ < ρ ^ j / (1 + ‖s j‖) ^ j) ∧ ∀ j, ‖s j‖ + 1 < ‖s (j + 1)‖ := by
  choose pick hpickP hpickre hpickR hpickD hpicklt using
    fun (n : ℕ) (R : ℝ) ↦ hfail (ρ ^ n) (pow_pos hρ n) n R
  let s : ℕ → ℂ := fun j ↦ Nat.rec (pick 0 0) (fun j prev ↦ pick (j + 1) (‖prev‖ + 1)) j
  have hsS (j : ℕ) : s (j + 1) = pick (j + 1) (‖s j‖ + 1) := rfl
  refine ⟨s, fun j ↦ ?_, fun j ↦ by rw [hsS]; exact hpickR _ _⟩
  cases j with
  | zero => exact ⟨hpickP 0 0, hpickre 0 0, hpickD 0 0, hpicklt 0 0⟩
  | succ j =>
    rw [hsS]
    exact ⟨hpickP _ _, hpickre _ _, hpickD _ _, hpicklt _ _⟩

/-- The magnitudes `ρ^j (1 + ‖s_j‖)^{-j}` of the gliding hump decrease at least by the factor
`ρ` at each step. -/
private theorem glidingHump_mag_step (s : ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hgrow : ∀ j, ‖s j‖ + 1 < ‖s (j + 1)‖) (j : ℕ) :
    ρ ^ (j + 1) / (1 + ‖s (j + 1)‖) ^ (j + 1) ≤ ρ * (ρ ^ j / (1 + ‖s j‖) ^ j) := by
  have h1 : (1 + ‖s j‖) ^ j ≤ (1 + ‖s (j + 1)‖) ^ (j + 1) := by
    calc (1 + ‖s j‖) ^ j ≤ (1 + ‖s (j + 1)‖) ^ j := by
          gcongr; linarith [hgrow j]
      _ ≤ (1 + ‖s (j + 1)‖) ^ (j + 1) :=
          pow_le_pow_right₀ (by linarith [norm_nonneg (s (j + 1))]) (Nat.le_succ j)
  rw [pow_succ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have : ρ ^ j * ρ * (1 + ‖s j‖) ^ j ≤ ρ ^ j * ρ * (1 + ‖s (j + 1)‖) ^ (j + 1) := by gcongr
  calc ρ ^ j * ρ * (1 + ‖s j‖) ^ j ≤ ρ ^ j * ρ * (1 + ‖s (j + 1)‖) ^ (j + 1) := this
    _ = ρ * ρ ^ j * (1 + ‖s (j + 1)‖) ^ (j + 1) := by ring

/-- A sequence decreasing at least by the factor `ρ < 1` at each step has tails after `j` of sum
at most `ρ / (1 - ρ)` times its value at `j`. -/
private theorem glidingHump_tail_le (m : ℕ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hstep : ∀ j, m (j + 1) ≤ ρ * m j) (hsum : Summable m) (j : ℕ) :
    ∑' i, m (i + (j + 1)) ≤ ρ / (1 - ρ) * m j := by
  have htail (i : ℕ) : m (i + (j + 1)) ≤ ρ ^ (i + 1) * m j := by
    induction i with
    | zero => simpa [add_comm] using hstep j
    | succ i ih =>
      rw [show i + 1 + (j + 1) = i + (j + 1) + 1 by ring]
      calc m (i + (j + 1) + 1) ≤ ρ * m (i + (j + 1)) := hstep _
        _ ≤ ρ * (ρ ^ (i + 1) * m j) := by gcongr
        _ = ρ ^ (i + 1 + 1) * m j := by ring
  have hgeom : Summable fun i : ℕ ↦ ρ ^ (i + 1) * m j :=
    ((summable_geometric_of_lt_one hρ.le hρ1).mul_left ρ |>.congr fun i ↦ by ring).mul_right _
  calc ∑' i, m (i + (j + 1)) ≤ ∑' i : ℕ, ρ ^ (i + 1) * m j :=
        ((summable_nat_add_iff (j + 1)).mpr hsum).tsum_le_tsum htail hgeom
    _ = ρ / (1 - ρ) * m j := by
        rw [tsum_mul_right]
        simp_rw [pow_succ]
        rw [tsum_mul_right, tsum_geometric_of_lt_one hρ.le hρ1]
        field_simp

/-- The estimate of the gliding hump at `j`: with the signs of `glidingHumpSign`, the main term
`m_j K(0)` survives the earlier terms, and the later terms are at most half of it. -/
private theorem glidingHump_estimate (K : ℝ → ℂ) {M ρ : ℝ} (hK : ∀ u, ‖K u‖ ≤ M)
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hρM : ρ * M ≤ ‖K 0‖ / 4) (s : ℕ → ℂ) (m : ℕ → ℝ)
    (hm : ∀ j, 0 < m j) (hsum : Summable m) (hstep : ∀ j, m (j + 1) ≤ ρ * m j) (j : ℕ) :
    m j * ‖K 0‖ / 2 ≤ ‖∑' k, glidingHumpSign m (fun j k ↦ K ((s j).im - (s k).im)) k *
      (m k : ℂ) * K ((s j).im - (s k).im)‖ := by
  set Kmat : ℕ → ℕ → ℂ := fun j k ↦ K ((s j).im - (s k).im) with hKmat
  set σ := glidingHumpSign m Kmat
  set f : ℕ → ℂ := fun k ↦ σ k * (m k : ℂ) * Kmat j k with hf
  have hfn (k : ℕ) : ‖f k‖ ≤ M * m k := by
    rw [hf, norm_mul, norm_mul, (glidingHumpSign_spec m Kmat k).1, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hm k), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _) (hm k).le
  have hfsum : Summable f := Summable.of_norm_bounded (hsum.mul_left M) hfn
  have hsplit := (hfsum.sum_add_tsum_nat_add (j + 1)).symm
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hsplit
  have hsign : ‖(m j : ℂ) * Kmat j j‖ ≤ ‖σ j * ((m j : ℂ) * Kmat j j) +
      ∑ k : Fin j, σ k * (m k : ℂ) * Kmat j k‖ := (glidingHumpSign_spec m Kmat j).2
  have hKjj : ‖(m j : ℂ) * Kmat j j‖ = m j * ‖K 0‖ := by
    simp only [hKmat, sub_self, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm j)]
  have htail : ‖∑' i, f (i + (j + 1))‖ ≤ m j * ‖K 0‖ / 2 := by
    have hs1 : Summable fun i ↦ M * m (i + (j + 1)) :=
      ((summable_nat_add_iff (j + 1)).mpr hsum).mul_left M
    have hT := glidingHump_tail_le m hρ (by linarith) hstep hsum j
    have hMpos : 0 ≤ M := (norm_nonneg _).trans (hK 0)
    calc ‖∑' i, f (i + (j + 1))‖ ≤ ∑' i, M * m (i + (j + 1)) :=
          tsum_of_norm_bounded hs1.hasSum fun i ↦ hfn _
      _ ≤ M * (ρ / (1 - ρ) * m j) := by rw [tsum_mul_left]; gcongr
      _ ≤ m j * ‖K 0‖ / 2 := by
          rw [← mul_assoc, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          have h1 : M * ρ * m j ≤ ‖K 0‖ / 4 * m j :=
            mul_le_mul_of_nonneg_right (by linarith [hρM]) (hm j).le
          have h2 : (1 : ℝ) / 2 ≤ 1 - ρ := by linarith
          have h3 : m j * ‖K 0‖ / 2 * (1 / 2) ≤ m j * ‖K 0‖ / 2 * (1 - ρ) :=
            mul_le_mul_of_nonneg_left h2 (by have := hm j; positivity)
          linarith
  change _ ≤ ‖∑' k, f k‖
  rw [hsplit]
  have hmain : f j = σ j * ((m j : ℂ) * Kmat j j) := by simp only [hf]; ring
  rw [hmain]
  have h := norm_sub_le (∑ k : Fin j, f k + σ j * ((m j : ℂ) * Kmat j j) +
    ∑' i, f (i + (j + 1))) (∑' i, f (i + (j + 1)))
  rw [add_sub_cancel_right] at h
  have hae : ‖σ j * ((m j : ℂ) * Kmat j j) + ∑ k : Fin j, σ k * (m k : ℂ) * Kmat j k‖ =
      ‖∑ k : Fin j, f k + σ j * ((m j : ℂ) * Kmat j j)‖ := by
    rw [add_comm]
  linarith [hsign, hKjj, htail]

/-- Paper: Theorem 7.1.2.3, pp. 318, 322–323 (the converse, #7279).
Reconstruction: The gliding hump. Let `K` be bounded with `K 0 ≠ 0`, and let `D` take values smaller
than every inverse polynomial at points `s` with `P s` and `Re s = 0` of arbitrarily large norm.
Then there are such points `s_j`, of norm increasing by more than `1` at each step, and rapidly
decreasing coefficients `c_j` with `Σ_k c_k K(Im s_j - Im s_k)` of norm at least
`‖D(s_j)‖ ‖K 0‖ / 2` for every `j`. -/
theorem exists_glidingHump (K : ℝ → ℂ) {M : ℝ} (hK : ∀ u, ‖K u‖ ≤ M) (hK0 : K 0 ≠ 0)
    (D : ℂ → ℂ) (P : ℂ → Prop)
    (hfail : ∀ c : ℝ, 0 < c → ∀ (d : ℕ) (R : ℝ),
      ∃ s, P s ∧ s.re = 0 ∧ R < ‖s‖ ∧ D s ≠ 0 ∧ ‖D s‖ < c / (1 + ‖s‖) ^ d) :
    ∃ (s : ℕ → ℂ) (c : ℕ → ℂ), (∀ j, P (s j) ∧ (s j).re = 0 ∧ D (s j) ≠ 0) ∧
      StrictMono (fun j ↦ ‖s j‖) ∧ (∀ j : ℕ, (j : ℝ) ≤ ‖s j‖) ∧
      (∀ k : ℕ, Summable fun j ↦ ‖c j‖ * (1 + ‖s j‖) ^ k) ∧
      ∀ j, ‖D (s j)‖ * ‖K 0‖ / 2 ≤ ‖∑' k, c k * K ((s j).im - (s k).im)‖ := by
  have hκpos : 0 < ‖K 0‖ := norm_pos_iff.mpr hK0
  have hMpos : 0 < M := hκpos.trans_le (hK 0)
  set ρ : ℝ := min (1 / 2) (‖K 0‖ / (4 * M)) with hρ
  have hρpos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρhalf : ρ ≤ 1 / 2 := min_le_left _ _
  have hρM : ρ * M ≤ ‖K 0‖ / 4 := by
    have : ρ ≤ ‖K 0‖ / (4 * M) := min_le_right _ _
    calc ρ * M ≤ ‖K 0‖ / (4 * M) * M := by gcongr
      _ = ‖K 0‖ / 4 := by field_simp
  obtain ⟨s, hspec, hgrow⟩ := exists_glidingHump_points D P hρpos hfail
  have hlin (j : ℕ) : (j : ℝ) ≤ ‖s j‖ := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [hgrow j]
  let m : ℕ → ℝ := fun j ↦ ρ ^ j / (1 + ‖s j‖) ^ j
  have hmpos (j : ℕ) : 0 < m j := by positivity
  have hgeom : Summable fun j : ℕ ↦ ρ ^ j :=
    summable_geometric_of_lt_one hρpos.le (hρhalf.trans_lt (by norm_num))
  have hmsum : Summable m :=
    Summable.of_nonneg_of_le (fun j ↦ (hmpos j).le) (fun j ↦ by
      simp only [m]
      exact div_le_self (by positivity) (one_le_pow₀ (by linarith [norm_nonneg (s j)])))
      hgeom
  let c : ℕ → ℂ := fun j ↦ glidingHumpSign m (fun j k ↦ K ((s j).im - (s k).im)) j * (m j : ℂ)
  have hcnorm (j : ℕ) : ‖c j‖ = m j := by
    change ‖glidingHumpSign m _ j * (m j : ℂ)‖ = m j
    rw [norm_mul, (glidingHumpSign_spec m _ j).1, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hmpos j)]
  refine ⟨s, c, fun j ↦ ⟨(hspec j).1, (hspec j).2.1, (hspec j).2.2.1⟩,
    strictMono_nat_of_lt_succ fun j ↦ (lt_add_one _).trans (hgrow j), hlin, fun k ↦ ?_,
    fun j ↦ ?_⟩
  · refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hcnorm]
    simp only [m]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg (s j)]) hj) (by positivity)
  · refine le_trans ?_ (glidingHump_estimate K hK hρpos hρhalf hρM s m hmpos hmsum
      (glidingHump_mag_step s hρpos hgrow) j)
    gcongr
    exact (hspec j).2.2.2.le

end RiemannMasullo
