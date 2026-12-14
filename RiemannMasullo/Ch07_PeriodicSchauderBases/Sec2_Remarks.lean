module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec2

/-! # Interleaving rapidly decreasing sequences -/

public section

namespace RiemannMasullo

/-- The natural-index weights before taking powers. -/
private theorem interleaving_base_weight_bounds (m d : ℕ) (hd : d ≤ 1) :
    1 + m ≤ 1 + (2 * m + d) ∧ 1 + (2 * m + d) ≤ 2 * (1 + m) := by
  constructor <;> omega

/-- Compare the lattice weights at an index and at either doubled index. -/
private theorem interleaving_lattice_weight_bounds (m d : ℕ) (hd : d ≤ 1) :
    ENNReal.ofReal (latticeWeight m) ≤ 2 * ENNReal.ofReal (latticeWeight (2 * m + d)) ∧
    ENNReal.ofReal (latticeWeight (2 * m + d)) ≤ 4 * ENNReal.ofReal (latticeWeight m) := by
  obtain ⟨hl, hu⟩ := interleaving_base_weight_bounds m d hd
  have hl' : (m : ℝ) + 1 ≤ ((2 * m + d : ℕ) : ℝ) + 1 := by
    rw [add_comm (m : ℝ) 1, add_comm ((2 * m + d : ℕ) : ℝ) 1]
    exact_mod_cast hl
  have hu' : ((2 * m + d : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
    rw [add_comm (m : ℝ) 1, add_comm ((2 * m + d : ℕ) : ℝ) 1]
    exact_mod_cast hu
  have hm := latticeWeight_bounds m
  have hmd := latticeWeight_bounds (2 * m + d)
  constructor
  · have h := hm.2.1.trans (hl'.trans hmd.2.2)
    simpa only [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal h
  · have h : latticeWeight (2 * m + d) ≤ 4 * latticeWeight m := calc
      latticeWeight (2 * m + d) ≤ ((2 * m + d : ℕ) : ℝ) + 1 := hmd.2.1
      _ ≤ 2 * ((m : ℝ) + 1) := hu'
      _ ≤ 2 * (2 * latticeWeight m) := mul_le_mul_of_nonneg_left hm.2.2 (by norm_num)
      _ = 4 * latticeWeight m := by ring
    simpa only [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal h

/-- Reindex a rank-one weighted sum by the enumeration used for interleaving. -/
private theorem interleaving_bound_eq (j : ℕ) (s : (Fin 1 → ℤ) → ℂ) :
    rapidDecaySequenceBound j s =
      ∑' n, ENNReal.ofReal (latticeWeight n) ^ j * (‖s (latticeIndex n)‖₊ : ENNReal) := by
  rw [rapidDecaySequenceBound, ← latticeIndex.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i ↦ (latticeIndex n i : ℝ))
  change (1 + ‖x‖ₑ) ^ j * (‖s (latticeIndex n)‖₊ : ENNReal) = _
  have hx : ‖x‖ = |((Equiv.intEquivNat.symm n : ℤ) : ℝ)| := by
    rw [EuclideanSpace.norm_eq]
    simp [x, latticeIndex, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  rw [← ofReal_norm, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (norm_nonneg x), hx]
  rfl

/-- Splitting the weighted sum into even and odd indices controls both restrictions. -/
private theorem interleaving_bound_comparison (s : (Fin 1 → ℤ) → ℂ) (j : ℕ) :
    let pick (d : ℕ) (i : Fin 1 → ℤ) := s (latticeIndex (2 * latticeIndex.symm i + d))
    let splitBound := rapidDecaySequenceBound j (pick 0) + rapidDecaySequenceBound j (pick 1)
    splitBound ≤ 2 ^ j * rapidDecaySequenceBound j s ∧
      rapidDecaySequenceBound j s ≤ 4 ^ j * splitBound := by
  let pick (d : ℕ) (i : Fin 1 → ℤ) := s (latticeIndex (2 * latticeIndex.symm i + d))
  let term (n : ℕ) := ENNReal.ofReal (latticeWeight n) ^ j * (‖s (latticeIndex n)‖₊ : ENNReal)
  have hsplit : (∑' n, term (2 * n)) + (∑' n, term (2 * n + 1)) = rapidDecaySequenceBound j s :=
    (tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable).trans
      (interleaving_bound_eq j s).symm
  have h (d : ℕ) (hd : d ≤ 1) :
      rapidDecaySequenceBound j (pick d) ≤ 2 ^ j * (∑' n, term (2 * n + d)) ∧
      (∑' n, term (2 * n + d)) ≤ 4 ^ j * rapidDecaySequenceBound j (pick d) := by
    simp only [interleaving_bound_eq j (pick d), pick, latticeIndex.symm_apply_apply]
    constructor
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      simp only [term, ← mul_assoc, ← mul_pow]
      gcongr
      exact (interleaving_lattice_weight_bounds n d hd).1
    · rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      simp only [term, ← mul_assoc, ← mul_pow]
      gcongr
      exact (interleaving_lattice_weight_bounds n d hd).2
  obtain ⟨he₁, he₂⟩ := h 0 (by decide)
  obtain ⟨ho₁, ho₂⟩ := h 1 (by decide)
  dsimp only
  rw [← hsplit, mul_add, mul_add]
  exact ⟨add_le_add (by simpa only [pick, Nat.add_zero] using he₁) ho₁,
    add_le_add (by simpa only [pick, Nat.add_zero] using he₂) ho₂⟩

/-- Paper: Remark 7.2.2.6, p. 325. The interleaving isomorphism takes its even
coordinates from the first sequence and its odd coordinates from the second.
Its inverse restricts a sequence to those two subsequences.
Deviation: The library indexes sequences by the rank-one lattice. The natural
indices in the remark are read through its enumeration `latticeIndex`. -/
theorem rapidDecaySequence_interleaving_equiv :
    ∃ e : (RapidDecaySequence 1 × RapidDecaySequence 1) ≃L[ℂ] RapidDecaySequence 1,
      (∀ (u v : RapidDecaySequence 1) (m : ℕ),
        e (u, v) (latticeIndex (2 * m)) = u (latticeIndex m) ∧
        e (u, v) (latticeIndex (2 * m + 1)) = v (latticeIndex m)) ∧
      (∀ (w : RapidDecaySequence 1) (m : ℕ),
        (e.symm w).1 (latticeIndex m) = w (latticeIndex (2 * m)) ∧
        (e.symm w).2 (latticeIndex m) = w (latticeIndex (2 * m + 1))) := by
  let R := RapidDecaySequence 1
  let B := rapidDecaySequenceBound (r := 1)
  let p (j : ℕ) : Seminorm ℂ R := rapidDecaySequenceSeminorm j
  have hp : WithSeminorms p := rapidDecaySequence_withSeminorms
  let pick (d : ℕ) (s : (Fin 1 → ℤ) → ℂ) (i : Fin 1 → ℤ) :=
    s (latticeIndex (2 * latticeIndex.symm i + d))
  let join (a : R × R) (i : Fin 1 → ℤ) :=
    let n := latticeIndex.symm i
    if n % 2 = 0 then a.1 (latticeIndex (n / 2)) else a.2 (latticeIndex (n / 2))
  have he (a : R × R) : pick 0 (join a) = a.1.val := by
    funext i
    obtain ⟨n, rfl⟩ := latticeIndex.surjective i
    simp [pick, join]
  have ho (a : R × R) : pick 1 (join a) = a.2.val := by
    funext i
    obtain ⟨n, rfl⟩ := latticeIndex.surjective i
    simp [pick, join, Nat.add_div]
  have hjoin (a : R × R) (j : ℕ) :
      B j (join a) ≤ 4 ^ j * (B j a.1.val + B j a.2.val) := by
    have h := (interleaving_bound_comparison (join a) j).2
    change B j (join a) ≤ 4 ^ j * (B j (pick 0 (join a)) + B j (pick 1 (join a))) at h
    simpa only [he, ho] using h
  have hjoin_finite (a : R × R) (j : ℕ) : 4 ^ j * (B j a.1.val + B j a.2.val) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp))
      (ENNReal.add_lt_top.mpr ⟨a.1.property j, a.2.property j⟩)
  let interleave : R × R →L[ℂ] R := by
    let f : R × R →ₗ[ℂ] R :=
      { toFun a := ⟨join a, fun j ↦ (hjoin a j).trans_lt (hjoin_finite a j)⟩
        map_add' a b := Subtype.ext (funext fun i ↦ by
          change join (a + b) i = join a i + join b i
          simp only [join]
          split <;> rfl)
        map_smul' c a := Subtype.ext (funext fun i ↦ by
          change join (c • a) i = c • join a i
          simp only [join]
          split <;> rfl) }
    refine ⟨f, hp.continuous_of_continuous_comp f fun j ↦ ?_⟩
    let q := (p j).comp (LinearMap.fst ℂ R R) + (p j).comp (LinearMap.snd ℂ R R)
    have hq : Continuous q :=
      ((hp.continuous_seminorm j).comp continuous_fst).add
        ((hp.continuous_seminorm j).comp continuous_snd)
    refine Seminorm.continuous_of_le (q := (4 ^ j : NNReal) • q) (hq.const_smul _) fun a ↦ ?_
    change (B j (join a)).toReal ≤ (4 : ℝ) ^ j * ((B j a.1.val).toReal + (B j a.2.val).toReal)
    have ha : B j a.1.val ≠ ⊤ := (a.1.property j).ne
    have hb : B j a.2.val ≠ ⊤ := (a.2.property j).ne
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_add ha hb] using
      ENNReal.toReal_mono (hjoin_finite a j).ne (hjoin a j)
  let restrict (d : ℕ) (hd : d = 0 ∨ d = 1) : R →L[ℂ] R := by
    have hb (w : R) (j : ℕ) : B j (pick d w) ≤ 2 ^ j * B j w.val := by
      have h : B j (pick 0 w) + B j (pick 1 w) ≤ 2 ^ j * B j w.val :=
        (interleaving_bound_comparison w.val j).1
      rcases hd with rfl | rfl
      · exact (le_add_of_nonneg_right (zero_le : 0 ≤ B j (pick 1 w))).trans h
      · exact (le_add_of_nonneg_left (zero_le : 0 ≤ B j (pick 0 w))).trans h
    have hfinite (w : R) (j : ℕ) : 2 ^ j * B j w.val < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) (w.property j)
    let f : R →ₗ[ℂ] R :=
      { toFun w := ⟨pick d w, fun j ↦ (hb w j).trans_lt (hfinite w j)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    refine ⟨f, hp.continuous_of_continuous_comp f fun j ↦ ?_⟩
    refine Seminorm.continuous_of_le (q := (2 ^ j : NNReal) • p j)
      ((hp.continuous_seminorm j).const_smul _) fun w ↦ ?_
    change (B j (pick d w)).toReal ≤ (2 : ℝ) ^ j * (B j w.val).toReal
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (hfinite w j).ne (hb w j)
  let restrictPair := (restrict 0 (Or.inl rfl)).prod (restrict 1 (Or.inr rfl))
  have hleft : Function.LeftInverse restrictPair interleave := fun a ↦
    Prod.ext (Subtype.ext (he a)) (Subtype.ext (ho a))
  have hright : Function.RightInverse restrictPair interleave := by
    intro w
    apply Subtype.ext
    funext i
    obtain ⟨n, rfl⟩ := latticeIndex.surjective i
    change join (restrictPair w) (latticeIndex n) = w (latticeIndex n)
    simp only [join, latticeIndex.symm_apply_apply]
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn]
      change pick 0 w (latticeIndex (n / 2)) = _
      simp only [pick, latticeIndex.symm_apply_apply, show 2 * (n / 2) + 0 = n by omega]
    · rw [ite_eq_right hn]
      change pick 1 w (latticeIndex (n / 2)) = _
      simp only [pick, latticeIndex.symm_apply_apply, show 2 * (n / 2) + 1 = n by omega]
  refine ⟨ContinuousLinearEquiv.equivOfInverse interleave restrictPair hleft hright,
    fun u v m ↦ ?_, fun w m ↦ ?_⟩
  · change join (u, v) (latticeIndex (2 * m)) = u (latticeIndex m) ∧
      join (u, v) (latticeIndex (2 * m + 1)) = v (latticeIndex m)
    simpa only [pick, latticeIndex.symm_apply_apply, Nat.add_zero] using
      And.intro (congrFun (he (u, v)) (latticeIndex m)) (congrFun (ho (u, v)) (latticeIndex m))
  · change pick 0 w (latticeIndex m) = _ ∧ pick 1 w (latticeIndex m) = _
    simp only [pick, latticeIndex.symm_apply_apply, Nat.add_zero, and_self]

/-- Paper: Remark 7.2.2.6, p. 325. The degree-`N` weight at the even index
`2m` lies between the weight at `m` and `2 ^ N` times that weight. -/
theorem interleaving_even_weight_bounds (N m : ℕ) :
    (1 + 2 * m) ^ N ∈ Set.Icc ((1 + m) ^ N) (2 ^ N * (1 + m) ^ N) := by
  obtain ⟨hl, hu⟩ := interleaving_base_weight_bounds m 0 (by decide)
  simp only [Nat.add_zero] at hl hu
  rw [← mul_pow]
  exact ⟨pow_le_pow_left' hl N, pow_le_pow_left' hu N⟩

/-- Paper: Remark 7.2.2.6, p. 325. The degree-`N` weight at the odd index
`2m + 1` lies between the weight at `m` and `2 ^ N` times that weight. -/
theorem interleaving_odd_weight_bounds (N m : ℕ) :
    (2 + 2 * m) ^ N ∈ Set.Icc ((1 + m) ^ N) (2 ^ N * (1 + m) ^ N) := by
  rw [show 2 + 2 * m = 1 + (2 * m + 1) by omega, ← mul_pow]
  obtain ⟨hl, hu⟩ := interleaving_base_weight_bounds m 1 (by decide)
  exact ⟨pow_le_pow_left' hl N, pow_le_pow_left' hu N⟩

end RiemannMasullo
