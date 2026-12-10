module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Unconditional block decompositions from dilations on jets

Masullo, (11.3.1.3)–(11.3.1.4), p. 494: the subquotients carry "Schauder bases analogous to the
exponential system" of Example 1.8.1.1; the paper omits the proof. This is the Hilbert-space
step of #7351, `hasSum_blocks_of_jordan_dilation`.

Pure Hilbert space. A biorthogonal system indexed by jets `(t, n)` whose ordinates lie in
finitely many cosets of `(2π / per) ℤ`, with dense span, and a locally bounded family of
operators `T y`, `y ≥ 0`, acting on the jet coordinates of each ordinate by `e^{ity}` times the
binomial unipotent matrix, is an unconditional decomposition into ordinate blocks.

Proof. Hermite interpolation of exponential polynomials at the finitely many classes
`e^{i t per}` (through the independence of generalized eigenspaces of the shift) gives, for each
class and each `y ∈ [0, per]`, a combination of the `T (y + k per)` with coefficients polynomial
in `y` that acts on every block of the class as the scalar `e^{ity}` and kills the other
classes, even at repeated modes, where the action on a block is a Jordan block. Orthogonality
of the characters on `[0, per]` then gives the two Riesz bounds of the blocks on the span, and
density does the rest. No continuity in `y` and no semigroup law are used.
-/

@[expose] public noncomputable section

open Finset Filter Topology

namespace RiemannMasullo

section JordanDilationInterpolation

open fwdDiff

/-- The forward differences of order `n` of `k ↦ k ^ j` on the naturals vanish for `j < n`. -/
private theorem jordanDilation_fwdDiff_pow {n j : ℕ} (h : j < n) :
    Δ_[1]^[n] (fun k : ℕ ↦ (k : ℂ) ^ j) = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have e : (Δ_[1] fun k : ℕ ↦ (k : ℂ) ^ j) =
        ∑ i ∈ range j, j.choose i • fun k : ℕ ↦ (k : ℂ) ^ i := by
      ext x
      simp [nsmul_eq_mul, fwdDiff, add_pow, sum_range_succ, mul_comm]
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum]
    exact sum_eq_zero fun i hi ↦ by
      rw [fwdDiff_iter_const_smul, ih (by have := mem_range.1 hi; omega), smul_zero]

/-- The shift minus `z` acts on `q k * z ^ k` as `z` times the forward difference. -/
private theorem jordanDilation_shift_pow (z : ℂ) (n : ℕ) (q : ℕ → ℂ) :
    ((LinearMap.funLeft ℂ ℂ Nat.succ - z • 1 : Module.End ℂ (ℕ → ℂ)) ^ n)
      (fun k ↦ q k * z ^ k) = fun k ↦ z ^ n * (Δ_[1]^[n] q) k * z ^ k := by
  induction n generalizing q with
  | zero => ext k; simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have e : (LinearMap.funLeft ℂ ℂ Nat.succ - z • 1 : Module.End ℂ (ℕ → ℂ))
        (fun k ↦ q k * z ^ k) = fun k ↦ (z • Δ_[1] q) k * z ^ k := by
      ext k
      simp only [LinearMap.sub_apply, LinearMap.funLeft_apply, LinearMap.smul_apply,
        one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fwdDiff, pow_succ,
        Nat.succ_eq_add_one]
      ring
    rw [e, ih]
    ext k
    rw [Function.iterate_succ_apply, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
      pow_succ]
    ring

/-- The exponential-polynomial sequences `k ↦ z ^ k * k ^ l`, for `z` in a finite set of
nonzero numbers and `l < r`, are linearly independent. -/
private theorem jordanDilation_expPoly_eq_zero (Zs : Finset ℂ) (hZ : ∀ z ∈ Zs, z ≠ 0) (r : ℕ)
    (c : ℂ → ℕ → ℂ)
    (h : ∀ k : ℕ, ∑ z ∈ Zs, ∑ l ∈ range r, c z l * z ^ k * (k : ℂ) ^ l = 0) :
    ∀ z ∈ Zs, ∀ l < r, c z l = 0 := by
  classical
  let S : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ
  let q : ℂ → ℕ → ℂ := fun z k ↦ ∑ l ∈ range r, c z l * (k : ℂ) ^ l
  let v : ℂ → ℕ → ℂ := fun z k ↦ q z k * z ^ k
  have hv (z : ℂ) : v z ∈ S.genEigenspace z r := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    have hq : Δ_[1]^[r] (q z) = 0 := by
      have e : q z = ∑ l ∈ range r, c z l • fun k : ℕ ↦ (k : ℂ) ^ l := by
        ext k
        simp [q, Finset.sum_apply]
      rw [e, fwdDiff_iter_finsetSum]
      exact sum_eq_zero fun l hl ↦ by
        rw [fwdDiff_iter_const_smul, jordanDilation_fwdDiff_pow (mem_range.1 hl), smul_zero]
    change ((LinearMap.funLeft ℂ ℂ Nat.succ - z • 1 : Module.End ℂ (ℕ → ℂ)) ^ r)
      (fun k ↦ q z k * z ^ k) = 0
    rw [jordanDilation_shift_pow, hq]
    ext k
    simp
  have hsum : ∑ z ∈ Zs, v z = 0 := by
    ext k
    rw [Finset.sum_apply, Pi.zero_apply, ← h k]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [v, q, Finset.sum_mul]
    exact sum_congr rfl fun l _ ↦ by ring
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (S.independent_genEigenspace r) Zs v (fun z _ ↦ hv z) hsum
  intro z hz l hl
  have hvz := hzero z hz
  let P : Polynomial ℂ := ∑ i ∈ range r, Polynomial.C (c z i) * Polynomial.X ^ i
  have hroot (k : ℕ) : P.IsRoot (k : ℂ) := by
    have h1 := congrFun hvz k
    simp only [v, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', hZ z hz, false_and,
      or_false] at h1
    simp [P, Polynomial.IsRoot, Polynomial.eval_finsetSum, ← h1, q]
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    (Set.infinite_of_injective_forall_mem Nat.cast_injective hroot)
  have hc := congrArg (fun P : Polynomial ℂ ↦ P.coeff l) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hc
  rwa [Finset.sum_ite_eq (range r) l, ite_eq_left (mem_range.2 hl)] at hc

/-- Hermite interpolation for exponential polynomials on the naturals: for distinct nonzero
nodes `Zs` and an order `r`, there are finitely supported sequences `γ z₀ l₀` dual to the
functionals `γ ↦ ∑ₖ γ k z ^ k k ^ l`. The proof is by duality from the linear independence of
the sequences `k ↦ z ^ k k ^ l`. -/
private theorem jordanDilation_exists_expPoly_dual (Zs : Finset ℂ) (hZ : ∀ z ∈ Zs, z ≠ 0) (r : ℕ) :
    ∃ (K : ℕ) (γ : ℂ → ℕ → ℕ → ℂ), ∀ z₀ ∈ Zs, ∀ l₀ < r, ∀ z ∈ Zs, ∀ l < r,
      ∑ k ∈ range K, γ z₀ l₀ k * z ^ k * (k : ℂ) ^ l = if z = z₀ ∧ l = l₀ then 1 else 0 := by
  classical
  let σ := {z // z ∈ Zs} × Fin r
  let w : ℕ → σ → ℂ := fun k s ↦ (s.1.val) ^ k * (k : ℂ) ^ (s.2 : ℕ)
  have hspan : Submodule.span ℂ (Set.range w) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    let c : ℂ → ℕ → ℂ := fun z l ↦
      if h : z ∈ Zs ∧ l < r then f (Pi.single (⟨z, h.1⟩, ⟨l, h.2⟩) 1) else 0
    have hfw (k : ℕ) : f (w k) = 0 := hf (Submodule.subset_span ⟨k, rfl⟩)
    have hrep (x : σ → ℂ) : f x = ∑ s : σ, x s * f (Pi.single s 1) := by
      conv_lhs => rw [show x = ∑ s : σ, x s • Pi.single s (1 : ℂ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul]
    have hc0 := jordanDilation_expPoly_eq_zero Zs hZ r c (fun k ↦ by
      rw [← hfw k, hrep]
      rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort Zs]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun l _ ↦ ?_
      simp only [c, w, dite_eq_left (And.intro z.property l.isLt)]
      ring)
    refine LinearMap.ext fun x ↦ ?_
    rw [hrep, LinearMap.zero_apply]
    refine sum_eq_zero fun s _ ↦ ?_
    have := hc0 s.1.val s.1.property s.2 s.2.isLt
    simp only [c, dite_eq_left (And.intro s.1.property s.2.isLt)] at this
    rw [this, mul_zero]
  have hsurj (y : σ → ℂ) : ∃ g : ℕ →₀ ℂ, (g.sum fun k a ↦ a • w k) = y := by
    have hy : y ∈ Submodule.span ℂ (Set.range w) := hspan ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  choose g hg using fun s : σ ↦ hsurj (Pi.single s 1)
  let K : ℕ := (Finset.univ : Finset σ).sup fun s ↦ (g s).support.sup id + 1
  have hK (s : σ) : (g s).support ⊆ range K := by
    intro k hk
    have h1 : k ≤ (g s).support.sup id := Finset.le_sup (f := id) hk
    have h2 : (g s).support.sup id + 1 ≤ K :=
      Finset.le_sup (f := fun s ↦ (g s).support.sup id + 1) (Finset.mem_univ s)
    exact mem_range.2 (by omega)
  let γ : ℂ → ℕ → ℕ → ℂ := fun z₀ l₀ k ↦
    if h : z₀ ∈ Zs ∧ l₀ < r then g (⟨z₀, h.1⟩, ⟨l₀, h.2⟩) k else 0
  refine ⟨K, γ, fun z₀ hz₀ l₀ hl₀ z hz l hl ↦ ?_⟩
  let s₀ : σ := (⟨z₀, hz₀⟩, ⟨l₀, hl₀⟩)
  have h0 := hg s₀
  rw [Finsupp.sum_of_support_subset (g s₀) (hK s₀) (fun k a ↦ a • w k)
    (fun k _ ↦ zero_smul ℂ (w k))] at h0
  have h1 := congrFun h0 (⟨z, hz⟩, ⟨l, hl⟩)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w] at h1
  simp only [γ, dite_eq_left (And.intro hz₀ hl₀)]
  convert h1 using 1
  · exact sum_congr rfl fun k _ ↦ by ring
  · have e : ((⟨z, hz⟩, ⟨l, hl⟩) : σ) = s₀ ↔ z = z₀ ∧ l = l₀ := by
      constructor
      · intro h
        exact ⟨congrArg (fun s : σ ↦ s.1.val) h, congrArg (fun s : σ ↦ (s.2 : ℕ)) h⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    rw [Pi.single_apply]
    by_cases h : z = z₀ ∧ l = l₀
    · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (e.mp h'))]

end JordanDilationInterpolation

section JordanDilationBlocks

open Complex

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {m : ℝ → ℕ} {r : ℕ}

set_option quotPrecheck false in
local notation "Jm" => {j : ℝ × ℕ // j.2 < m j.1}

/-- The block projection at an ordinate: the jets of that ordinate times their vectors. -/
private noncomputable def jordanDilationBlock (m : ℝ → ℕ) (r : ℕ) (e : {j : ℝ × ℕ // j.2 < m j.1} → Q)
    (ℓ : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ Q) (t : ℝ) : Q →L[ℂ] Q :=
  ∑ n ∈ range r, if h : n < m t then (ℓ ⟨(t, n), h⟩).smulRight (e ⟨(t, n), h⟩) else 0

private theorem jordanDilationBlock_apply (e : Jm → Q) (ℓ : Jm → StrongDual ℂ Q) (t : ℝ)
    (x : Q) : jordanDilationBlock m r e ℓ t x =
      ∑ n ∈ range r, if h : n < m t then ℓ ⟨(t, n), h⟩ x • e ⟨(t, n), h⟩ else 0 := by
  simp only [jordanDilationBlock, FunLike.coe_sum, Finset.sum_apply]
  refine sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

private theorem jordanDilationBlock_coord (hm : ∀ t, m t ≤ r) (e : Jm → Q)
    (ℓ : Jm → StrongDual ℂ Q) (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0) (t : ℝ)
    (i : Jm) (x : Q) :
    ℓ i (jordanDilationBlock m r e ℓ t x) = if i.val.1 = t then ℓ i x else 0 := by
  rw [jordanDilationBlock_apply, map_sum]
  have hterm (n : ℕ) : ℓ i (if h : n < m t then ℓ ⟨(t, n), h⟩ x • e ⟨(t, n), h⟩ else 0) =
      if h : n < m t then (if i = ⟨(t, n), h⟩ then ℓ i x else 0) else 0 := by
    by_cases h : n < m t
    · rw [dite_eq_left h, dite_eq_left h, map_smul, hbi, smul_eq_mul]
      by_cases hi : i = ⟨(t, n), h⟩
      · rw [ite_eq_left hi, ite_eq_left hi, mul_one, hi]
      · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
    · rw [dite_eq_right h, dite_eq_right h, map_zero]
  simp only [hterm]
  by_cases hit : i.val.1 = t
  · rw [ite_eq_left hit]
    obtain ⟨⟨t', n'⟩, hn'⟩ := i
    simp only at hit
    subst hit
    rw [sum_eq_single n']
    · rw [dite_eq_left hn', ite_eq_left rfl]
    · intro b _ hb
      by_cases h : b < m t'
      · rw [dite_eq_left h, ite_eq_right]
        intro he
        exact hb (congrArg (fun j : Jm ↦ j.val.2) he).symm
      · rw [dite_eq_right h]
    · intro hn
      exact absurd (mem_range.2 (lt_of_lt_of_le hn' (hm _))) hn
  · rw [ite_eq_right hit]
    refine sum_eq_zero fun n _ ↦ ?_
    by_cases h : n < m t
    · rw [dite_eq_left h, ite_eq_right]
      intro he
      exact hit (congrArg (fun j : Jm ↦ j.val.1) he)
    · rw [dite_eq_right h]

private theorem jordanDilation_coord_of_mem_span (e : Jm → Q) (ℓ : Jm → StrongDual ℂ Q)
    (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0) {w : Q}
    (hw : w ∈ Submodule.span ℂ (Set.range e)) :
    ∃ c : Jm →₀ ℂ, w = c.sum (fun j a ↦ a • e j) ∧ ∀ i, ℓ i w = c i := by
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  refine ⟨c, rfl, fun i ↦ ?_⟩
  rw [Finsupp.sum, map_sum]
  simp only [map_smul, hbi, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases h : i ∈ c.support
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, Finsupp.notMem_support_iff.mp h]

private theorem jordanDilation_eq_zero_of_coord (e : Jm → Q) (ℓ : Jm → StrongDual ℂ Q)
    (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0) {w : Q}
    (hw : w ∈ Submodule.span ℂ (Set.range e)) (h0 : ∀ j, ℓ j w = 0) : w = 0 := by
  obtain ⟨c, rfl, hc⟩ := jordanDilation_coord_of_mem_span e ℓ hbi hw
  have : c = 0 := by
    ext j
    rw [← hc j, h0 j, Finsupp.coe_zero, Pi.zero_apply]
  rw [this, Finsupp.sum_zero_index]

private theorem jordanDilation_exists_support (e : Jm → Q) (ℓ : Jm → StrongDual ℂ Q)
    (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0) {w : Q}
    (hw : w ∈ Submodule.span ℂ (Set.range e)) :
    ∃ G : Finset ℝ, ∀ t ∉ G, jordanDilationBlock m r e ℓ t w = 0 := by
  classical
  obtain ⟨c, -, hc⟩ := jordanDilation_coord_of_mem_span e ℓ hbi hw
  refine ⟨c.support.image (fun j ↦ j.val.1), fun t ht ↦ ?_⟩
  rw [jordanDilationBlock_apply]
  refine sum_eq_zero fun n _ ↦ ?_
  by_cases h : n < m t
  · rw [dite_eq_left h, hc, Finsupp.notMem_support_iff.mp
      (fun hm ↦ ht (mem_image.2 ⟨_, hm, rfl⟩)), zero_smul]
  · rw [dite_eq_right h]

private theorem jordanDilationBlock_mem_span (e : Jm → Q) (ℓ : Jm → StrongDual ℂ Q) (t : ℝ)
    (x : Q) : jordanDilationBlock m r e ℓ t x ∈ Submodule.span ℂ (Set.range e) := by
  rw [jordanDilationBlock_apply]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  by_cases h : n < m t
  · rw [dite_eq_left h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [dite_eq_right h]
    exact Submodule.zero_mem _

/-- An operator that maps the span to itself and acts on the coordinates of each block by a
scalar is, on the span, the corresponding combination of the block projections. -/
private theorem jordanDilation_diag (hm : ∀ t, m t ≤ r) (e : Jm → Q) (ℓ : Jm → StrongDual ℂ Q)
    (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0) (R : Q →L[ℂ] Q)
    (hR : ∀ w ∈ Submodule.span ℂ (Set.range e), R w ∈ Submodule.span ℂ (Set.range e))
    (c : ℝ → ℂ) (hc : ∀ j w, ℓ j (R w) = c j.val.1 * ℓ j w) {w : Q}
    (hw : w ∈ Submodule.span ℂ (Set.range e)) (G : Finset ℝ)
    (hG : ∀ t ∉ G, jordanDilationBlock m r e ℓ t w = 0) :
    R w = ∑ t ∈ G, c t • jordanDilationBlock m r e ℓ t w := by
  classical
  rw [← sub_eq_zero]
  apply jordanDilation_eq_zero_of_coord e ℓ hbi
  · exact Submodule.sub_mem _ (hR w hw) (Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (jordanDilationBlock_mem_span e ℓ t w))
  · intro j
    rw [map_sub, map_sum, hc]
    simp only [map_smul, jordanDilationBlock_coord hm e ℓ hbi, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases hj : j.val.1 ∈ G
    · rw [ite_eq_left hj, sub_self]
    · have h0 : ℓ j w = 0 := by
        have := jordanDilationBlock_coord hm e ℓ hbi j.val.1 j w
        rw [hG _ hj, map_zero, ite_eq_left rfl] at this
        exact this.symm
      rw [ite_eq_right hj, h0, mul_zero, sub_zero]

/-- The coordinate identity of the combination of dilations: the moments of `γ` against the
binomial expansion of `(y + k per) ^ L` collapse to `0 ^ L`. -/
private theorem jordanDilation_bracket {K : ℕ} (γ : ℕ → ℕ → ℂ) (z ε : ℂ) {per : ℝ}
    (hper : per ≠ 0) (y : ℝ)
    (hγ : ∀ l < r, ∀ i < r, ∑ k ∈ range K, γ l k * z ^ k * (k : ℂ) ^ i =
      if i = l then ε else 0) {L : ℕ} (hL : L < r) :
    ∑ k ∈ range K, (∑ l ∈ range r, ((-y / per : ℝ) : ℂ) ^ l * γ l k) * z ^ k *
      ((y + k * per : ℝ) : ℂ) ^ L = if L = 0 then ε else 0 := by
  set c : ℂ := ((-y / per : ℝ) : ℂ) with hc
  have hcp : c * per = -y := by
    have hper' : (per : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hper
    rw [hc, Complex.ofReal_div, Complex.ofReal_neg, div_mul_cancel₀ _ hper']
  have hexp (k : ℕ) : ((y + k * per : ℝ) : ℂ) ^ L =
      ∑ i ∈ range (L + 1), (k : ℂ) ^ i * ((per : ℂ) ^ i * (y : ℂ) ^ (L - i) * (L.choose i : ℂ)) := by
    push_cast
    rw [add_comm, add_pow]
    exact sum_congr rfl fun i _ ↦ by ring
  have step : ∑ k ∈ range K, (∑ l ∈ range r, c ^ l * γ l k) * z ^ k *
      ((y + k * per : ℝ) : ℂ) ^ L =
      ∑ i ∈ range (L + 1), ((per : ℂ) ^ i * (y : ℂ) ^ (L - i) * (L.choose i : ℂ)) *
        ∑ l ∈ range r, c ^ l * ∑ k ∈ range K, γ l k * z ^ k * (k : ℂ) ^ i := by
    let f : ℕ → ℕ → ℕ → ℂ := fun k l i ↦
      c ^ l * γ l k * z ^ k * ((k : ℂ) ^ i * ((per : ℂ) ^ i * (y : ℂ) ^ (L - i) * (L.choose i : ℂ)))
    calc _ = ∑ k ∈ range K, ∑ l ∈ range r, ∑ i ∈ range (L + 1), f k l i := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [hexp, Finset.sum_mul, Finset.sum_mul_sum]
      _ = ∑ l ∈ range r, ∑ k ∈ range K, ∑ i ∈ range (L + 1), f k l i := Finset.sum_comm
      _ = ∑ l ∈ range r, ∑ i ∈ range (L + 1), ∑ k ∈ range K, f k l i :=
          sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ = ∑ i ∈ range (L + 1), ∑ l ∈ range r, ∑ k ∈ range K, f k l i := Finset.sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          simp only [f]
          ring
  rw [step]
  have hin (i : ℕ) (hi : i ∈ range (L + 1)) :
      ((per : ℂ) ^ i * (y : ℂ) ^ (L - i) * (L.choose i : ℂ)) *
        ∑ l ∈ range r, c ^ l * ∑ k ∈ range K, γ l k * z ^ k * (k : ℂ) ^ i =
      ε * ((c * per) ^ i * (y : ℂ) ^ (L - i) * (L.choose i : ℂ)) := by
    have hir : i < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hL
    rw [sum_congr rfl fun l hl ↦ by rw [hγ l (mem_range.mp hl) i hir]]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq (range r) i, ite_eq_left (mem_range.mpr hir)]
    ring
  rw [sum_congr rfl hin, ← Finset.mul_sum, ← add_pow, hcp, neg_add_cancel]
  by_cases hL0 : L = 0
  · rw [ite_eq_left hL0, hL0, pow_zero, mul_one]
  · rw [ite_eq_right hL0, zero_pow hL0, mul_zero]

/-- Parseval on one class of ordinates: their characters are orthogonal on `[0, per]`. -/
private theorem jordanDilation_parseval {per : ℝ} (G : Finset ℝ) (z₀ : ℂ)
    (hG : ∀ t ∈ G, cexp (t * per * I) = z₀) (v : ℝ → Q) :
    ∫ y in (0 : ℝ)..per, ‖∑ t ∈ G, cexp (t * y * I) • v t‖ ^ 2 =
      per * ∑ t ∈ G, ‖v t‖ ^ 2 := by
  classical
  have hint (t s : ℝ) (ht : t ∈ G) (hs : s ∈ G) :
      ∫ y in (0 : ℝ)..per, cexp (((s - t : ℝ) * I) * y) = if s = t then (per : ℂ) else 0 := by
    by_cases hst : s = t
    · rw [ite_eq_left hst, hst, sub_self, Complex.ofReal_zero, zero_mul]
      simp
    · rw [ite_eq_right hst, integral_exp_mul_complex]
      · have h1 : cexp (((s - t : ℝ) * I) * per) = 1 := by
          have e : ((s - t : ℝ) * I) * (per : ℂ) = s * per * I - t * per * I := by
            push_cast
            ring
          rw [e, Complex.exp_sub, hG s hs, hG t ht, div_self]
          rw [← hG t ht]
          exact Complex.exp_ne_zero _
        rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
      · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hst)) Complex.I_ne_zero
  have key (y : ℝ) : ((‖∑ t ∈ G, cexp (t * y * I) • v t‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ G, ∑ s ∈ G, inner ℂ (v t) (v s) * cexp (((s - t : ℝ) * I) * y) := by
    have hn : ((‖∑ t ∈ G, cexp (t * y * I) • v t‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (∑ t ∈ G, cexp (t * y * I) • v t) (∑ t ∈ G, cexp (t * y * I) • v t) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hn, sum_inner]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← Complex.exp_conj]
    have e1 : (starRingEnd ℂ) ((t : ℂ) * y * I) = -((t : ℂ) * y * I) := by
      simp [Complex.conj_ofReal]
    rw [e1, ← mul_assoc, ← Complex.exp_add, mul_comm]
    congr 2
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [key]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · rw [sum_congr rfl fun s hs ↦ by rw [intervalIntegral.integral_const_mul, hint t s ht hs]]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' G t, ite_eq_left ht, inner_self_eq_norm_sq_to_K]
      push_cast
      rw [mul_comm]
      rfl
    · intro s _
      exact (Continuous.const_mul (by fun_prop) _).intervalIntegrable _ _
  · intro t _
    refine (continuous_finsetSum _ fun s _ ↦ ?_).intervalIntegrable _ _
    exact Continuous.const_mul (by fun_prop) _

/-- Regroup a sum over ordinates by the classes `zt t`, dropping the ordinates outside the
classes, where the summand vanishes. -/
private theorem jordanDilation_sum_fiber {M : Type*} [AddCommMonoid M] (G : Finset ℝ)
    (Zs : Finset ℂ) (zt : ℝ → ℂ) (f : ℝ → M) (hf : ∀ t, zt t ∉ Zs → f t = 0) :
    ∑ t ∈ G, f t = ∑ z₀ ∈ Zs, ∑ t ∈ G.filter (fun t ↦ zt t = z₀), f t := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun t ↦ zt t ∈ Zs)
      (fun t _ h ↦ not_not.mp fun hc ↦ h (hf t hc)),
    ← Finset.sum_fiberwise_of_maps_to (g := zt) (t := Zs) (fun t ht ↦ (mem_filter.1 ht).2)]
  refine sum_congr rfl fun z₀ hz₀ ↦ ?_
  rw [Finset.filter_filter]
  refine sum_congr (Finset.filter_congr fun t _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hz₀, h⟩⟩)
    fun _ _ ↦ rfl

/-- The Riesz bounds of the blocks on the span of the system. The proof builds, for each class
of ordinates and each `y ∈ [0, per]`, a fixed finite combination of the operators `T` that acts
on every block of that class as the scalar `e^{ity}` and kills the other classes; Parseval on
`[0, per]` then gives both bounds. -/
private theorem jordanDilation_span_bounds (hm : ∀ t, m t ≤ r) {per : ℝ} (hper : 0 < per)
    (A : Finset ℝ)
    (hA : ∀ t, 0 < m t → ∃ a ∈ A, ∃ n : ℤ, t = a + n * (2 * Real.pi / per))
    (e : Jm → Q) (ℓ : Jm → StrongDual ℂ Q)
    (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0)
    (T : ℝ → Q →L[ℂ] Q)
    (hT : ∀ Y : ℝ, ∃ C : ℝ, ∀ y, 0 ≤ y → y ≤ Y → ‖T y‖ ≤ C)
    (hspan : ∀ y, 0 ≤ y → ∀ j, T y (e j) ∈ Submodule.span ℂ (e '' {i | i.val.1 = j.val.1}))
    (hjet : ∀ (y : ℝ), 0 ≤ y → ∀ (j : Jm) (x : Q),
      ℓ j (T y x) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i : Fin (j.val.2 + 1), ((j.val.2).choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          ℓ ⟨(j.val.1, i), lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) j.property⟩ x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ Submodule.span ℂ (Set.range e), ∀ G : Finset ℝ,
      (∀ t ∉ G, jordanDilationBlock m r e ℓ t w = 0) →
      ∑ t ∈ G, ‖jordanDilationBlock m r e ℓ t w‖ ^ 2 ≤ B * ‖w‖ ^ 2 ∧
      ‖w‖ ^ 2 ≤ B * ∑ t ∈ G, ‖jordanDilationBlock m r e ℓ t w‖ ^ 2 := by
  classical
  let P := jordanDilationBlock m r e ℓ
  let span := Submodule.span ℂ (Set.range e)
  let zt : ℝ → ℂ := fun t ↦ cexp (t * per * I)
  let Zs : Finset ℂ := A.image zt
  have hZ : ∀ z ∈ Zs, z ≠ 0 := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := mem_image.1 hz
    exact Complex.exp_ne_zero _
  have hZ1 : ∀ z ∈ Zs, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := mem_image.1 hz
    change ‖cexp (a * per * I)‖ = 1
    rw [show (a : ℂ) * per * I = ((a * per : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hzt (t : ℝ) (ht : 0 < m t) : zt t ∈ Zs := by
    obtain ⟨a, ha, n, rfl⟩ := hA t ht
    refine mem_image.2 ⟨a, ha, ?_⟩
    have hper' : (per : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hper.ne'
    have e1 : ((a + n * (2 * Real.pi / per) : ℝ) : ℂ) * per * I =
        a * per * I + n * (2 * Real.pi * I) := by
      push_cast
      field_simp
    change cexp (a * per * I) = cexp (((a + n * (2 * Real.pi / per) : ℝ) : ℂ) * per * I)
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hP0 (t : ℝ) (ht : zt t ∉ Zs) (x : Q) : P t x = 0 := by
    change jordanDilationBlock m r e ℓ t x = 0
    rw [jordanDilationBlock_apply]
    refine sum_eq_zero fun n _ ↦ ?_
    have h : ¬ n < m t := fun h ↦ ht (hzt t (by omega))
    rw [dite_eq_right h]
  obtain ⟨K, γ, hγ⟩ := jordanDilation_exists_expPoly_dual Zs hZ r
  obtain ⟨CT, hCT⟩ := hT (per * (K + 1))
  let α : ℂ → ℝ → ℕ → ℂ := fun z₀ y k ↦ ∑ l ∈ range r, ((-y / per : ℝ) : ℂ) ^ l * γ z₀ l k
  let ρ : ℂ → ℝ → Q →L[ℂ] Q := fun z₀ y ↦ ∑ k ∈ range K, α z₀ y k • T (y + k * per)
  let Bρ : ℝ := max CT 0 * ∑ z₀ ∈ Zs, ∑ k ∈ range K, ∑ l ∈ range r, ‖γ z₀ l k‖
  have hBρ : 0 ≤ Bρ := mul_nonneg (le_max_right _ _)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
  -- the combinations are uniformly bounded on `[0, per]`
  have hρn (z₀ : ℂ) (hz₀ : z₀ ∈ Zs) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ per) :
      ‖ρ z₀ y‖ ≤ Bρ := by
    have hα (k : ℕ) : ‖α z₀ y k‖ ≤ ∑ l ∈ range r, ‖γ z₀ l k‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, norm_pow]
      refine mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hy0,
        abs_of_pos hper]
      exact div_le_one_of_le₀ hy1 hper.le
    have hTk (k : ℕ) (hk : k ∈ range K) : ‖T (y + k * per)‖ ≤ max CT 0 := by
      refine (hCT _ (by positivity) ?_).trans (le_max_left _ _)
      have : (k : ℝ) + 1 ≤ K := by exact_mod_cast mem_range.1 hk
      nlinarith
    calc ‖ρ z₀ y‖ ≤ ∑ k ∈ range K, ‖α z₀ y k‖ * ‖T (y + k * per)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ norm_smul_le _ _)
      _ ≤ ∑ k ∈ range K, (∑ l ∈ range r, ‖γ z₀ l k‖) * max CT 0 :=
          sum_le_sum fun k hk ↦ mul_le_mul (hα k) (hTk k hk) (norm_nonneg _)
            (sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = max CT 0 * ∑ k ∈ range K, ∑ l ∈ range r, ‖γ z₀ l k‖ := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun k _ ↦ mul_comm _ _
      _ ≤ Bρ := mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun z ↦ ∑ k ∈ range K, ∑ l ∈ range r, ‖γ z l k‖)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) hz₀)
          (le_max_right _ _)
  -- the combinations act on the coordinates of a block of class `z₀` by `e^{ity}`
  have hρc (z₀ : ℂ) (hz₀ : z₀ ∈ Zs) (y : ℝ) (hy0 : 0 ≤ y) (j : Jm) (x : Q) :
      ℓ j (ρ z₀ y x) = (if zt j.val.1 = z₀ then cexp (j.val.1 * y * I) else 0) * ℓ j x := by
    obtain ⟨⟨t, n⟩, hn⟩ := j
    have hz : zt t ∈ Zs := hzt t (by simp only at hn; omega)
    have hnr : n < r := lt_of_lt_of_le hn (hm t)
    let ε : ℂ := if zt t = z₀ then 1 else 0
    have hb (L : ℕ) (hL : L < r) :
        ∑ k ∈ range K, α z₀ y k * zt t ^ k * ((y + k * per : ℝ) : ℂ) ^ L =
          if L = 0 then ε else 0 := by
      refine jordanDilation_bracket (γ z₀) (zt t) ε hper.ne' y (fun l hl i hi ↦ ?_) hL
      rw [hγ z₀ hz₀ l hl (zt t) hz i hi]
      by_cases h1 : zt t = z₀ <;> by_cases h2 : i = l <;> simp [ε, h1, h2]
    have hexp (k : ℕ) : cexp (t * ((y + k * per : ℝ) : ℂ) * I) = cexp (t * y * I) * zt t ^ k := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    let c (i : Fin (n + 1)) : ℂ := (n.choose i : ℂ) *
      ℓ ⟨(t, i), lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) hn⟩ x
    calc ℓ ⟨(t, n), hn⟩ (ρ z₀ y x)
        = ∑ k ∈ range K, α z₀ y k * ℓ ⟨(t, n), hn⟩ (T (y + k * per) x) := by
          simp only [ρ, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
      _ = ∑ k ∈ range K, ∑ i : Fin (n + 1), cexp (t * y * I) * c i *
            (α z₀ y k * zt t ^ k * ((y + k * per : ℝ) : ℂ) ^ (n - i)) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [hjet _ (by positivity), hexp, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          simp only [c]
          ring
      _ = ∑ i : Fin (n + 1), cexp (t * y * I) * c i *
            ∑ k ∈ range K, α z₀ y k * zt t ^ k * ((y + k * per : ℝ) : ℂ) ^ (n - i) := by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin (n + 1), cexp (t * y * I) * c i * (if n - i = 0 then ε else 0) :=
          sum_congr rfl fun i _ ↦ by rw [hb _ (by omega)]
      _ = cexp (t * y * I) * c (Fin.last n) * ε := by
          rw [Finset.sum_eq_single (Fin.last n)]
          · rw [Fin.val_last, Nat.sub_self, ite_eq_left rfl]
          · intro i _ hi
            have : (i : ℕ) < n := Fin.val_lt_last hi
            rw [ite_eq_right (by omega), mul_zero]
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = _ := by
          simp only [c, ε, Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul]
          by_cases h1 : zt t = z₀
          · rw [ite_eq_left h1, ite_eq_left h1, mul_one]
          · rw [ite_eq_right h1, ite_eq_right h1, mul_zero, zero_mul]
  -- the operators preserve the span
  have hTs (y : ℝ) (hy : 0 ≤ y) : ∀ w ∈ span, T y w ∈ span := by
    intro w hw
    have hle : span ≤ span.comap (T y).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.span_mono (Set.image_subset_range _ _) (hspan y hy j)
    exact hle hw
  have hρs (z₀ : ℂ) (y : ℝ) (hy : 0 ≤ y) : ∀ w ∈ span, ρ z₀ y w ∈ span := by
    intro w hw
    simp only [ρ, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hTs _ (by positivity) w hw)
  -- the two bounds on one class
  have hclass (z₀ : ℂ) (hz₀ : z₀ ∈ Zs) (w : Q) (hw : w ∈ span) (G : Finset ℝ)
      (hG : ∀ t ∉ G, P t w = 0) :
      ∑ t ∈ G.filter (fun t ↦ zt t = z₀), ‖P t w‖ ^ 2 ≤ Bρ ^ 2 * ‖w‖ ^ 2 ∧
      ‖∑ t ∈ G.filter (fun t ↦ zt t = z₀), P t w‖ ^ 2 ≤
        Bρ ^ 2 * ∑ t ∈ G.filter (fun t ↦ zt t = z₀), ‖P t w‖ ^ 2 := by
    set Gz := G.filter (fun t ↦ zt t = z₀) with hGz_def
    have hGz : ∀ t ∈ Gz, cexp (t * per * I) = z₀ := fun t ht ↦ (mem_filter.1 ht).2
    have hpars := jordanDilation_parseval Gz z₀ hGz (fun t ↦ P t w)
    have hρw (y : ℝ) (hy : 0 ≤ y) : ρ z₀ y w = ∑ t ∈ Gz, cexp (t * y * I) • P t w := by
      rw [jordanDilation_diag hm e ℓ hbi (ρ z₀ y) (hρs z₀ y hy)
        (fun t ↦ if zt t = z₀ then cexp (t * y * I) else 0) (hρc z₀ hz₀ y hy) hw G hG,
        hGz_def, Finset.sum_filter]
      refine sum_congr rfl fun t _ ↦ ?_
      by_cases h : zt t = z₀
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, zero_smul]
    have hcont : Continuous fun y : ℝ ↦ ‖∑ t ∈ Gz, cexp (t * y * I) • P t w‖ ^ 2 := by
      fun_prop
    constructor
    · have hle : ∫ y in (0 : ℝ)..per, ‖∑ t ∈ Gz, cexp (t * y * I) • P t w‖ ^ 2 ≤
          ∫ y in (0 : ℝ)..per, Bρ ^ 2 * ‖w‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hper.le (hcont.intervalIntegrable _ _)
          intervalIntegrable_const fun y hy ↦ ?_
        rw [← hρw y hy.1]
        have h1 := (ρ z₀ y).le_opNorm w
        have h2 := hρn z₀ hz₀ y hy.1 hy.2
        calc ‖ρ z₀ y w‖ ^ 2 ≤ (Bρ * ‖w‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _)
                (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) 2
          _ = Bρ ^ 2 * ‖w‖ ^ 2 := by ring
      rw [hpars, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      exact le_of_mul_le_mul_left hle hper
    · have hle : ∫ y in (0 : ℝ)..per, ‖∑ t ∈ Gz, P t w‖ ^ 2 ≤
          ∫ y in (0 : ℝ)..per, Bρ ^ 2 * ‖∑ t ∈ Gz, cexp (t * y * I) • P t w‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hper.le intervalIntegrable_const
          ((hcont.const_mul _).intervalIntegrable _ _) fun y hy ↦ ?_
        have hy' : 0 ≤ per - y := by linarith [hy.2]
        have hcomp : (ρ z₀ (per - y)).comp (ρ z₀ y) w = z₀ • ∑ t ∈ Gz, P t w := by
          rw [jordanDilation_diag hm e ℓ hbi ((ρ z₀ (per - y)).comp (ρ z₀ y))
            (fun v hv ↦ hρs z₀ (per - y) hy' ((ρ z₀ y) v) (hρs z₀ y hy.1 v hv))
            (fun t ↦ (if zt t = z₀ then cexp (t * (per - y : ℝ) * I) else 0) *
              (if zt t = z₀ then cexp (t * y * I) else 0))
            (fun j x ↦ by
              rw [ContinuousLinearMap.comp_apply, hρc z₀ hz₀ _ hy', hρc z₀ hz₀ y hy.1]
              ring) hw G hG,
            Finset.smul_sum, hGz_def, Finset.sum_filter]
          refine sum_congr rfl fun t _ ↦ ?_
          by_cases h : zt t = z₀
          · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ← h, ← Complex.exp_add]
            congr 2
            push_cast
            ring
          · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_mul, zero_smul]
        have hnorm : ‖∑ t ∈ Gz, P t w‖ ≤ Bρ * ‖∑ t ∈ Gz, cexp (t * y * I) • P t w‖ := by
          calc ‖∑ t ∈ Gz, P t w‖ = ‖z₀ • ∑ t ∈ Gz, P t w‖ := by
                rw [norm_smul, hZ1 z₀ hz₀, one_mul]
            _ = ‖(ρ z₀ (per - y)) (ρ z₀ y w)‖ := by rw [← hcomp]; rfl
            _ ≤ ‖ρ z₀ (per - y)‖ * ‖ρ z₀ y w‖ := (ρ z₀ (per - y)).le_opNorm _
            _ ≤ Bρ * ‖ρ z₀ y w‖ := mul_le_mul_of_nonneg_right
                (hρn z₀ hz₀ _ hy' (by linarith [hy.1])) (norm_nonneg _)
            _ = _ := by rw [hρw y hy.1]
        calc ‖∑ t ∈ Gz, P t w‖ ^ 2 ≤ (Bρ * ‖∑ t ∈ Gz, cexp (t * y * I) • P t w‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = _ := by ring
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hpars,
        smul_eq_mul, sub_zero] at hle
      exact le_of_mul_le_mul_left (hle.trans_eq (by ring)) hper
  -- assemble the classes
  refine ⟨Zs.card * Bρ ^ 2, by positivity, fun w hw G hG ↦ ?_⟩
  have hfib := jordanDilation_sum_fiber G Zs zt (fun t ↦ ‖P t w‖ ^ 2)
    (fun t ht ↦ by simp only [hP0 t ht w, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow])
  constructor
  · change ∑ t ∈ G, ‖P t w‖ ^ 2 ≤ _
    rw [hfib]
    calc ∑ z₀ ∈ Zs, ∑ t ∈ G.filter (fun t ↦ zt t = z₀), ‖P t w‖ ^ 2
        ≤ ∑ z₀ ∈ Zs, Bρ ^ 2 * ‖w‖ ^ 2 := sum_le_sum fun z₀ hz₀ ↦ (hclass z₀ hz₀ w hw G hG).1
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · change ‖w‖ ^ 2 ≤ _ * ∑ t ∈ G, ‖P t w‖ ^ 2
    have hwG : w = ∑ t ∈ G, P t w := by
      have := jordanDilation_diag hm e ℓ hbi (ContinuousLinearMap.id ℂ Q) (fun v hv ↦ hv)
        (fun _ ↦ 1) (fun j x ↦ by rw [ContinuousLinearMap.id_apply, one_mul]) hw G hG
      simpa only [ContinuousLinearMap.id_apply, one_smul] using this
    have hwZ : w = ∑ z₀ ∈ Zs, ∑ t ∈ G.filter (fun t ↦ zt t = z₀), P t w := by
      rw [← jordanDilation_sum_fiber G Zs zt (fun t ↦ P t w) (fun t ht ↦ hP0 t ht w)]
      exact hwG
    have h1 : ‖w‖ ≤ ∑ z₀ ∈ Zs, ‖∑ t ∈ G.filter (fun t ↦ zt t = z₀), P t w‖ := by
      conv_lhs => rw [hwZ]
      exact norm_sum_le _ _
    calc ‖w‖ ^ 2 ≤ (∑ z₀ ∈ Zs, ‖∑ t ∈ G.filter (fun t ↦ zt t = z₀), P t w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ Zs.card * ∑ z₀ ∈ Zs, ‖∑ t ∈ G.filter (fun t ↦ zt t = z₀), P t w‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ Zs.card * ∑ z₀ ∈ Zs, Bρ ^ 2 * ∑ t ∈ G.filter (fun t ↦ zt t = z₀), ‖P t w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z₀ hz₀ ↦ (hclass z₀ hz₀ w hw G hG).2)
            (Nat.cast_nonneg _)
      _ = Zs.card * Bρ ^ 2 * ∑ t ∈ G, ‖P t w‖ ^ 2 := by
          rw [hfib, ← Finset.mul_sum]
          ring

/-- The block projection of a block projection. -/
private theorem jordanDilationBlock_block (hm : ∀ t, m t ≤ r) (e : Jm → Q)
    (ℓ : Jm → StrongDual ℂ Q) (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0) (s t : ℝ)
    (x : Q) : jordanDilationBlock m r e ℓ s (jordanDilationBlock m r e ℓ t x) =
      if s = t then jordanDilationBlock m r e ℓ t x else 0 := by
  rw [jordanDilationBlock_apply e ℓ s (jordanDilationBlock m r e ℓ t x)]
  by_cases hst : s = t
  · rw [ite_eq_left hst]
    subst hst
    conv_rhs => rw [jordanDilationBlock_apply e ℓ s x]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : n < m s
    · rw [dite_eq_left h, dite_eq_left h, jordanDilationBlock_coord hm e ℓ hbi,
        ite_eq_left rfl]
    · rw [dite_eq_right h, dite_eq_right h]
  · rw [ite_eq_right hst]
    refine sum_eq_zero fun n _ ↦ ?_
    by_cases h : n < m s
    · rw [dite_eq_left h, jordanDilationBlock_coord hm e ℓ hbi, ite_eq_right hst, zero_smul]
    · rw [dite_eq_right h]


end JordanDilationBlocks

section JordanDilationTheorem

/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494, the step "Schauder bases analogous to the
exponential system of Example 1.8.1.1". A biorthogonal system indexed by jets `(t, n)`, `n < m t`, with dense span, whose
ordinates lie in finitely many cosets of `(2π / per) ℤ`, is an unconditional decomposition into
its ordinate blocks as soon as there are locally bounded operators `T y`, `y ≥ 0`, that
preserve the span of each block and act on the coordinates like a dilation on jets: by the
character `e^{ity}` times the binomial unipotent matrix. No continuity and no semigroup law is
assumed.
Reconstruction: the paper omits the proof ("we are going to omit all of this"). The proof
combines finitely many of the operators, with coefficients from Hermite interpolation of
exponential polynomials at the classes `e^{i t per}`, into operators that act on each block
of one class as the scalar `e^{ity}` and kill the other classes; orthogonality of the
characters on `[0, per]` then gives the Riesz bounds of the blocks on the span. -/
theorem hasSum_blocks_of_jordan_dilation
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (m : ℝ → ℕ) {r : ℕ} (hm : ∀ t, m t ≤ r) {per : ℝ} (hper : 0 < per) (A : Finset ℝ)
    (hA : ∀ t, 0 < m t → ∃ a ∈ A, ∃ n : ℤ, t = a + n * (2 * Real.pi / per))
    (e : {j : ℝ × ℕ // j.2 < m j.1} → Q) (ℓ : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ Q)
    (hbi : ∀ i j, ℓ i (e j) = if i = j then 1 else 0)
    (hdense : Dense (Submodule.span ℂ (Set.range e) : Set Q))
    (T : ℝ → Q →L[ℂ] Q)
    (hT : ∀ Y : ℝ, ∃ C : ℝ, ∀ y, 0 ≤ y → y ≤ Y → ‖T y‖ ≤ C)
    (hspan : ∀ y, 0 ≤ y → ∀ j, T y (e j) ∈ Submodule.span ℂ (e '' {i | i.val.1 = j.val.1}))
    (hjet : ∀ (y : ℝ), 0 ≤ y → ∀ (j : {j : ℝ × ℕ // j.2 < m j.1}) (x : Q),
      ℓ j (T y x) = Complex.exp ((j.val.1 : ℂ) * (y : ℂ) * Complex.I) *
        ∑ i : Fin (j.val.2 + 1), ((j.val.2).choose i : ℂ) * (y : ℂ) ^ (j.val.2 - i) *
          ℓ ⟨(j.val.1, i), lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) j.property⟩ x) :
    (∃ K : ℝ, ∀ (Z : Finset ℝ) (x : Q), ‖∑ t ∈ Z, ∑ n ∈ Finset.range r,
        if h : n < m t then ℓ ⟨(t, n), h⟩ x • e ⟨(t, n), h⟩ else 0‖ ≤ K * ‖x‖) ∧
      ∀ x : Q, HasSum (fun t : ℝ ↦ ∑ n ∈ Finset.range r,
        if h : n < m t then ℓ ⟨(t, n), h⟩ x • e ⟨(t, n), h⟩ else 0) x := by
  classical
  let P := jordanDilationBlock m r e ℓ
  have hPe (t : ℝ) (x : Q) : (∑ n ∈ Finset.range r,
      if h : n < m t then ℓ ⟨(t, n), h⟩ x • e ⟨(t, n), h⟩ else 0) = P t x :=
    (jordanDilationBlock_apply e ℓ t x).symm
  simp only [hPe]
  obtain ⟨B, hB0, hB⟩ :=
    jordanDilation_span_bounds hm hper A hA e ℓ hbi T hT hspan hjet
  -- the partial sums are bounded on the span
  have hS (Z : Finset ℝ) (x : Q) (hx : x ∈ Submodule.span ℂ (Set.range e)) :
      ‖∑ t ∈ Z, P t x‖ ≤ B * ‖x‖ := by
    obtain ⟨G, hG⟩ := jordanDilation_exists_support e ℓ hbi hx
    let v := ∑ t ∈ Z, P t x
    have hv : v ∈ Submodule.span ℂ (Set.range e) :=
      Submodule.sum_mem _ fun t _ ↦ jordanDilationBlock_mem_span e ℓ t x
    have hPv (s : ℝ) : P s v = if s ∈ Z then P s x else 0 := by
      change jordanDilationBlock m r e ℓ s (∑ t ∈ Z, jordanDilationBlock m r e ℓ t x) = _
      rw [map_sum]
      simp only [jordanDilationBlock_block hm e ℓ hbi]
      rw [Finset.sum_ite_eq]
    have hvG : ∀ t ∉ G, P t v = 0 := by
      intro t ht
      rw [hPv]
      split_ifs
      · exact hG t ht
      · rfl
    have h1 := (hB v hv G hvG).2
    have h2 := (hB x hx G hG).1
    have h3 : ∑ t ∈ G, ‖P t v‖ ^ 2 ≤ ∑ t ∈ G, ‖P t x‖ ^ 2 := by
      refine sum_le_sum fun t _ ↦ ?_
      rw [hPv]
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]
        positivity
    have h4 : ‖v‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
      calc ‖v‖ ^ 2 ≤ B * ∑ t ∈ G, ‖P t v‖ ^ 2 := h1
        _ ≤ B * (B * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (h3.trans h2) hB0
        _ = (B * ‖x‖) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  -- by density, everywhere
  have hS' (Z : Finset ℝ) (x : Q) : ‖∑ t ∈ Z, P t x‖ ≤ B * ‖x‖ := by
    have hcl : IsClosed {x : Q | ‖∑ t ∈ Z, P t x‖ ≤ B * ‖x‖} :=
      isClosed_le (continuous_norm.comp (continuous_finsetSum _ fun t _ ↦ (P t).continuous))
        (continuous_const.mul continuous_norm)
    have hsub := closure_minimal (fun x hx ↦ hS Z x hx) hcl
    rw [hdense.closure_eq] at hsub
    exact hsub (Set.mem_univ x)
  refine ⟨⟨B, hS'⟩, fun x ↦ ?_⟩
  -- convergence: approximate by the span, where the block sums are eventually constant
  change Tendsto (fun Z : Finset ℝ ↦ ∑ t ∈ Z, P t x) (SummationFilter.unconditional ℝ).filter
    (𝓝 x)
  rw [SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have hB1 : 0 < B + 1 := by linarith
  obtain ⟨w, hw, hxw⟩ : ∃ w ∈ (Submodule.span ℂ (Set.range e) : Set Q), dist x w < ε / (B + 1) :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ x) _ (div_pos hε hB1)
  obtain ⟨G, hG⟩ := jordanDilation_exists_support e ℓ hbi hw
  refine ⟨G, fun Z hZ ↦ ?_⟩
  have hwZ : ∑ t ∈ Z, P t w = w := by
    have := jordanDilation_diag hm e ℓ hbi (ContinuousLinearMap.id ℂ Q) (fun v hv ↦ hv)
      (fun _ ↦ 1) (fun j x ↦ by rw [ContinuousLinearMap.id_apply, one_mul]) hw Z
      (fun t ht ↦ hG t fun h ↦ ht (hZ h))
    simpa only [ContinuousLinearMap.id_apply, one_smul] using this.symm
  have hxw' : ‖x - w‖ < ε / (B + 1) := by rwa [← dist_eq_norm]
  calc dist (∑ t ∈ Z, P t x) x = ‖∑ t ∈ Z, P t (x - w) + (w - x)‖ := by
        rw [dist_eq_norm]
        congr 1
        simp only [map_sub, Finset.sum_sub_distrib, hwZ]
        abel
    _ ≤ B * ‖x - w‖ + ‖x - w‖ := by
        refine (norm_add_le _ _).trans (add_le_add (hS' Z _) (le_of_eq ?_))
        rw [norm_sub_rev]
    _ = (B + 1) * ‖x - w‖ := by ring
    _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hxw' hB1
    _ = ε := by field_simp

end JordanDilationTheorem

end RiemannMasullo
