module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A horizontal segment with a polynomial lower bound

For an entire function of polynomial growth in a vertical strip, a lower
bound at one point gives a uniform lower bound on a nearby horizontal segment.
The proof interpolates on a separated grid and bounds the error at its center. -/

public noncomputable section

open Function Set

namespace Complex

namespace HorizontalWindow

open Metric

/-- Neville interpolation on consecutive nodes. -/
private def interpolate (z v : ℕ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, i, _ => v i
  | m + 1, i, w =>
    ((w - z i) * interpolate z v m (i + 1) w -
      (w - z (i + (m + 1))) * interpolate z v m i w) /
        (z (i + (m + 1)) - z i)

private theorem interpolate_diff (z v : ℕ → ℂ) (m i : ℕ) :
    Differentiable ℂ (interpolate z v m i) := by
  induction m generalizing i with
  | zero => exact differentiable_const _
  | succ m ih =>
    change Differentiable ℂ (fun w ↦ ((w - z i) * interpolate z v m (i + 1) w -
      (w - z (i + (m + 1))) * interpolate z v m i w) / (z (i + (m+1)) - z i))
    fun_prop (disch := exact ih _)

private theorem interpolate_node {z v : ℕ → ℂ} (hz : Function.Injective z) (m i j : ℕ)
    (hj : j ≤ m) : interpolate z v m i (z (i + j)) = v (i + j) := by
  induction m generalizing i j with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [interpolate]
  | succ m ih =>
    unfold interpolate
    have hne : z (i + (m + 1)) - z i ≠ 0 := sub_ne_zero.mpr (hz.ne (by omega))
    by_cases hj₀ : j = 0
    · subst j
      simp only [Nat.add_zero, sub_self, zero_mul, zero_sub]
      rw [show interpolate z v m i (z i) = v i by simpa using ih i 0 (Nat.zero_le _)]
      field_simp
      ring
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
      have hfirst : interpolate z v m (i + 1) (z (i + (j + 1))) = v (i + (j + 1)) := by
        simpa only [show i + 1 + j = i + (j + 1) by omega] using ih (i + 1) j (by omega)
      rw [hfirst]
      by_cases heq : j = m
      · subst j
        simp only [sub_self, zero_mul, sub_zero]
        field_simp
      · rw [ih i (j + 1) (by omega)]
        field_simp
        ring

/-- Across equally spaced imaginary coordinates, the denominator at depth m is at least m/D.
The factorial compensates for grid refinement. -/
private theorem interpolate_norm {z v : ℕ → ℂ} {N : ℕ} {D L E : ℝ} {w : ℂ}
    (hD : 0 < D) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hs : ∀ i m : ℕ, i + (m + 1) ≤ N →
      ((m : ℝ) + 1) / D ≤ ‖z (i + (m + 1)) - z i‖)
    (hz : ∀ i ≤ N, ‖w - z i‖ ≤ L) (hv : ∀ i ≤ N, ‖v i‖ ≤ E)
    (m i : ℕ) (hi : i + m ≤ N) :
    ‖interpolate z v m i w‖ ≤ E * (2 * L * D) ^ m / (m.factorial : ℝ) := by
  induction m generalizing i with
  | zero => simpa [interpolate] using hv i (by omega)
  | succ m ih =>
    let A := E * (2 * L * D) ^ m / (m.factorial : ℝ)
    have hb₁ : ‖interpolate z v m (i + 1) w‖ ≤ A := ih (i+1) (by omega)
    have hb₂ : ‖interpolate z v m i w‖ ≤ A := ih i (by omega)
    have hd : 0 < ((m : ℝ) + 1) / D := by positivity
    rw [interpolate, norm_div]
    calc
      _ ≤ (‖(w - z i) * interpolate z v m (i + 1) w‖ +
            ‖(w - z (i + (m + 1))) * interpolate z v m i w‖) /
          ‖z (i + (m + 1)) - z i‖ :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (L * A + L * A) / (((m : ℝ) + 1) / D) := by
        rw [norm_mul, norm_mul]
        gcongr
        · exact hz _ (by omega)
        · exact hz _ hi
        · exact hs i m hi
      _ = _ := by
        dsimp [A]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
        field_simp
        ring

/-- Each specified zero reduces the central modulus by r/(R-r). The divided slope removes
one known zero at a time without factoring the original function into all of its zeros. -/
private theorem norm_center_of_zeros {c : ℂ} {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (z : ℕ → ℂ) (hinj : Function.Injective z) (n : ℕ) {f : ℂ → ℂ} {M : ℝ}
    (hf : Differentiable ℂ f) (hb : ∀ w ∈ sphere c R, ‖f w‖ ≤ M)
    (hnodes : ∀ j < n, ‖z j - c‖ ≤ r) (hzeros : ∀ j < n, f (z j) = 0) :
    ‖f c‖ ≤ M * (r / (R-r)) ^ n := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  induction n generalizing f M with
  | zero =>
    simp only [pow_zero, mul_one]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl
      (fun w hw ↦ hb w (frontier_ball_subset_sphere hw)) (subset_closure (mem_ball_self hR))
  | succ n ih =>
    let g := dslope f (z n)
    have hg : Differentiable ℂ g :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
    have hfn := hzeros n (by omega)
    have hfg (w : ℂ) : (w - z n) * g w = f w := by
      simpa only [g, smul_eq_mul, hfn, sub_zero] using sub_smul_dslope f (z n) w
    have hgb (w : ℂ) (hw : w ∈ sphere c R) : ‖g w‖ ≤ M / (R-r) := by
      apply (le_div_iff₀ (by linarith)).mpr
      have hdist : R-r ≤ ‖w - z n‖ := by
        have htri := norm_sub_le (w-z n) (c-z n)
        rw [show w-z n-(c-z n) = w-c by ring, mem_sphere_iff_norm.mp hw,
          norm_sub_rev c (z n)] at htri
        linarith [hnodes n (by omega)]
      calc
        _ ≤ ‖g w‖ * ‖w - z n‖ := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
        _ = ‖f w‖ := by rw [mul_comm, ← norm_mul, hfg]
        _ ≤ M := hb w hw
    have hg0 (j : ℕ) (hj : j < n) : g (z j) = 0 := by
      have heq := hfg (z j)
      rw [hzeros j (by omega)] at heq
      exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr (hinj.ne (by omega)))
    have hc := ih hg hgb (fun j hj ↦ hnodes j (by omega)) hg0
    calc
      ‖f c‖ = ‖c - z n‖ * ‖g c‖ := by rw [← hfg c, norm_mul]
      _ ≤ r * (M / (R-r) * (r/(R-r))^n) :=
        mul_le_mul (by rw [norm_sub_rev]; exact hnodes n (by omega)) hc (norm_nonneg _) hr
      _ = _ := by rw [pow_succ]; ring

private theorem grid_factorial_le (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (2 * L * (4 * ((n : ℝ) + 1)))^n / (n.factorial : ℝ) ≤
      (8 * L * Real.exp 2)^n := by
  rcases n with _ | n
  · simp
  have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have he := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ) + 1) (n+1)
  have h2 : Real.exp (((n+1 : ℕ) : ℝ) + 1) ≤ Real.exp 2 ^ (n+1) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ = (8 * L)^(n+1) * ((((n+1 : ℕ) : ℝ) + 1)^(n+1) / ((n+1).factorial : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow]
      ring
    _ ≤ (8 * L)^(n+1) * Real.exp 2^(n+1) :=
      mul_le_mul_of_nonneg_left (he.trans h2) (by positivity)
    _ = _ := (mul_pow _ _ _).symm

private theorem grid_center_bound {z : ℕ → ℂ} {f : ℂ → ℂ} {c : ℂ} {R r L E : ℝ} {n : ℕ}
    (hf : Differentiable ℂ f) (hb : ∀ w ∈ sphere c R, ‖f w‖ ≤ 1)
    (hr : 0 ≤ r) (hrR : r < R) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hRL : R + r ≤ L) (hinj : Function.Injective z)
    (hnodes : ∀ i ≤ n, ‖z i - c‖ ≤ r)
    (hsep : ∀ i m : ℕ, i + (m + 1) ≤ n →
      ((m : ℝ) + 1) / (4*((n : ℝ)+1)) ≤ ‖z (i + (m + 1)) - z i‖)
    (hsmall : ∀ i ≤ n, ‖f (z i)‖ ≤ E) :
    ‖f c‖ ≤ E * (8 * L * Real.exp 2)^n +
      (1 + E * (8 * L * Real.exp 2)^n) * (r / (R-r))^(n+1) := by
  let P := interpolate z (f ∘ z) n 0
  have hP (w : ℂ) (hw : ‖w-c‖ ≤ R) : ‖P w‖ ≤ E * (8 * L * Real.exp 2)^n := by
    have hz (i : ℕ) (hi : i ≤ n) : ‖w - z i‖ ≤ L := by
      calc
        _ ≤ ‖w - c‖ + ‖c - z i‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (w - c) (c - z i)
        _ ≤ L := by rw [norm_sub_rev c (z i)]; linarith [hnodes i hi]
    calc
      _ ≤ E * (2 * L * (4*((n : ℝ)+1)))^n / (n.factorial : ℝ) :=
        interpolate_norm (by positivity) hL hE hsep hz hsmall n 0 (by omega)
      _ = E * ((2 * L * (4*((n : ℝ)+1)))^n / (n.factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (grid_factorial_le n hL) hE
  let g := f - P
  have hg : Differentiable ℂ g := hf.sub (interpolate_diff z (f ∘ z) n 0)
  have hgb (w : ℂ) (hw : w ∈ sphere c R) :
      ‖g w‖ ≤ 1 + E * (8 * L * Real.exp 2)^n :=
    (norm_sub_le (f w) (P w)).trans (add_le_add (hb w hw) (hP w (mem_sphere_iff_norm.mp hw).le))
  have hzeros (j : ℕ) (hj : j < n+1) : g (z j) = 0 := by
    change f (z j) - interpolate z (f ∘ z) n 0 (z j) = 0
    rw [show interpolate z (f ∘ z) n 0 (z j) = f (z j) by
      simpa using interpolate_node (v := f ∘ z) hinj n 0 j (by omega)]
    exact sub_self _
  have hg0 := norm_center_of_zeros hr hrR z hinj (n+1) hg hgb (fun j hj ↦ hnodes j (by omega)) hzeros
  calc
    ‖f c‖ = ‖P c + g c‖ := by simp [g]
    _ ≤ ‖P c‖ + ‖g c‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hP c (by simp; linarith)) hg0

private theorem small_grid_error {δ B q : ℝ} {e n : ℕ} (hd : 0 < δ) (hq : 0 < q)
    (hB : 0 ≤ B) (he : q^e * B ≤ 1) (hn : δ/4 ≤ q^n) :
    (δ/4)^(e+1) * B^n ≤ δ/4 := by
  have hpower := pow_le_pow_left₀ (by positivity : 0 ≤ δ/4) hn e
  calc
    _ = (δ/4) * ((δ/4)^e * B^n) := by rw [pow_succ]; ring
    _ ≤ (δ/4) * ((q^n)^e * B^n) := by gcongr
    _ = (δ/4) * (q^e*B)^n := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n e]
    _ ≤ (δ/4) * 1 := by
      gcongr
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity) he n
    _ = _ := mul_one _

/-- A polynomial central lower bound on one point gives a power lower bound along an entire
horizontal segment at some height of the unit interval. -/
private theorem exists_height {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∃ e : ℕ, ∀ {f : ℂ → ℂ} {x T δ : ℝ}, Differentiable ℂ f → 0 < δ →
      δ ≤ ‖f ⟨x,T⟩‖ → (∀ w : ℂ, x - 6*ρ ≤ w.re → w.re ≤ x + 6*ρ → ‖f w‖ ≤ 1) →
      ∃ t ∈ Icc T (T+1), ∀ σ ∈ Icc (x-5/2*ρ) (x+5/2*ρ), (δ/4)^e ≤ ‖f ⟨σ,t⟩‖ := by
  let q : ℝ := 11/13
  let L := 9*ρ
  let B := 8 * L * Real.exp 2
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hL : 0 < L := by dsimp [L]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨e, he⟩ : ∃ e : ℕ, q^e < 1/B := exists_pow_lt_of_lt_one (by positivity) hq1
  refine ⟨e+1, ?_⟩
  intro f x T δ hf hd hfc hfstrip
  let c : ℂ := ⟨x,T⟩
  have hδ1 : δ ≤ 1 := hfc.trans (hfstrip c (by dsimp [c]; linarith) (by dsimp [c]; linarith))
  obtain ⟨n,hn₁,hn₂⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < δ/4)
    (by linarith : δ/4 ≤ 1) hq hq1
  let D := 4*((n : ℝ)+1)
  let t (i : ℕ) : ℝ := T + i/D
  have hD : 0 < D := by dsimp [D]; positivity
  have ht (i : ℕ) (hi : i ≤ n) : 0 ≤ (i : ℝ)/D ∧ (i : ℝ)/D ≤ 1/4 := by
    refine ⟨by positivity, (div_le_iff₀ hD).mpr ?_⟩
    dsimp [D]
    linarith [show (i : ℝ) ≤ n by exact_mod_cast hi]
  by_contra! hbad
  have hchoice (i : ℕ) : ∃ σ : ℝ, i ≤ n → σ ∈ Icc (x-5/2*ρ) (x+5/2*ρ) ∧
      ‖f ⟨σ,t i⟩‖ < (δ/4)^(e+1) := by
    by_cases hi : i ≤ n
    · have hti : t i ∈ Icc T (T+1) := by
        dsimp [t]
        exact ⟨by linarith [(ht i hi).1], by linarith [(ht i hi).2]⟩
      obtain ⟨σ,hσ,hv⟩ := hbad (t i) hti
      exact ⟨σ,fun _ ↦ ⟨hσ,hv⟩⟩
    · exact ⟨x,fun h ↦ (hi h).elim⟩
  choose σ hσ using hchoice
  let z (i : ℕ) : ℂ := ⟨σ i, t i⟩
  have hsep (i m : ℕ) : ((m : ℝ)+1)/D ≤ ‖z (i+(m+1)) - z i‖ := by
    calc
      _ = (z (i+(m+1)) - z i).im := by simp [z,t]; ring
      _ ≤ _ := Complex.im_le_norm _
  have hinj : Function.Injective z := by
    intro i j hij
    have him := congrArg Complex.im hij
    change T + i/D = T + j/D at him
    exact_mod_cast (div_left_inj₀ hD.ne').mp (add_left_cancel him)
  let r := 11*ρ/4
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrR : r < 6*ρ := by dsimp [r]; linarith
  have hinterior (i : ℕ) (hi : i ≤ n) : ‖z i - c‖ ≤ r := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |σ i - x| + |T + i/D - T| ≤ r
    have hreal := (hσ i hi).1
    rw [add_sub_cancel_left, abs_of_nonneg (ht i hi).1]
    have : |σ i-x| ≤ 5/2*ρ := abs_le.mpr ⟨by linarith [hreal.1],by linarith [hreal.2]⟩
    dsimp [r]
    linarith [(ht i hi).2]
  have hb (w : ℂ) (hw : w ∈ sphere c (6*ρ)) : ‖f w‖ ≤ 1 := by
    have ha := (Complex.abs_re_le_norm (w-c)).trans_eq (mem_sphere_iff_norm.mp hw)
    change |w.re-x| ≤ 6*ρ at ha
    exact hfstrip _ (by linarith [(abs_le.mp ha).1]) (by linarith [(abs_le.mp ha).2])
  have hcenter := grid_center_bound hf hb hr hrR hL.le (by positivity : 0 ≤ (δ/4)^(e+1))
    (by dsimp [r,L]; linarith) hinj hinterior (fun i m _ ↦ hsep i m)
    (fun i hi ↦ (hσ i hi).2.le)
  have hratio : r / (6*ρ-r) = q := by
    apply (div_eq_iff (by linarith : 6*ρ-r ≠ 0)).mpr
    dsimp [r,q]; ring
  rw [hratio] at hcenter
  change ‖f c‖ ≤ (δ/4)^(e+1) * B^n + (1+(δ/4)^(e+1)*B^n)*q^(n+1) at hcenter
  have herr := small_grid_error hd hq hB.le ((lt_div_iff₀ hB).mp he).le hn₂
  have ha : 1+(δ/4)^(e+1)*B^n ≤ 2 := by linarith
  have hc := mul_le_mul_of_nonneg_right ha (pow_nonneg hq.le (n+1))
  change δ ≤ ‖f c‖ at hfc
  linarith


end HorizontalWindow

/-- Polynomial strip bounds give a common lower bound along a horizontal side in
each half-unit window. The Gaussian makes the rescaled factor bounded on the strip
used for interpolation. -/
theorem exists_horizontal_segment_of_polynomial_growth {C : ℝ} (hC : 1 ≤ C) (m : ℕ) :
    ∃ (c : ℝ) (b : ℕ), 0 < c ∧
      ∀ (D : ℂ → ℂ) (x T Q : ℝ), 1 ≤ Q → Differentiable ℂ D →
        (∀ z : ℂ, z.re ∈ Icc (x - 6) (x + 6) → ‖D z‖ ≤ C * (Q + |z.im - T|) ^ m) →
        1 ≤ C * Q ^ m * ‖D ⟨x, T⟩‖ →
        ∃ t ∈ Icc T (T + 1 / 2), ∀ σ ∈ Icc (x - 9 / 4) x,
          c / Q ^ b ≤ ‖D ⟨σ, t⟩‖ := by
  obtain ⟨e, he⟩ := HorizontalWindow.exists_height (ρ := 2) (by norm_num)
  let d := Real.exp (-(144 * (m : ℝ))) / (C * C * 2 ^ m)
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨(d / 4) ^ e, (m + m) * e, by positivity, fun D x T Q hQ hD hup hcenter ↦ ?_⟩
  let p : ℂ → ℂ := fun w ↦ (⟨x, T⟩ : ℂ) + (1 / 2 : ℂ) * w
  let E : ℂ → ℂ := fun w ↦ Complex.exp ((m : ℂ) * (w ^ 2 - 144))
  let A := C * (2 * Q) ^ m
  let G : ℂ → ℂ := fun w ↦ E w * D (p w) / (A : ℂ)
  have hA : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hG : Differentiable ℂ G := by dsimp only [G, E, p]; fun_prop
  have hp_re (w : ℂ) : (p w).re = x + w.re / 2 := by
    simp [p, div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    ring
  have hp_im (w : ℂ) : (p w).im = T + w.im / 2 := by
    simp [p, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
    ring
  have hE (w : ℂ) (hw : |w.re| ≤ 12) : ‖E w‖ ≤ Real.exp (-(m : ℝ) * w.im ^ 2) := by
    have hw2 : w.re ^ 2 ≤ 144 := by
      simpa only [sq_abs, show (12 : ℝ) ^ 2 = 144 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg w.re) hw 2
    dsimp only [E]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, show (144 : ℂ).re = 144 by norm_num]
    rw [← pow_two, ← pow_two]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m)
      (sub_nonpos.mpr hw2)]
  have hstrip (w : ℂ) (hw : |w.re| ≤ 12) : ‖G w‖ ≤ 1 := by
    have hh := hup (p w) (by
      rw [hp_re]
      obtain ⟨h₁, h₂⟩ := abs_le.mp hw
      exact ⟨by linarith, by linarith⟩)
    rw [hp_im, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    have hbase : Q + |w.im| / 2 ≤ (2 * Q) * Real.exp (w.im ^ 2) := by
      calc
        _ ≤ (2 * Q) * (1 + w.im ^ 2) := by
          have h₁ : |w.im| ≤ 1 + w.im ^ 2 := by
            nlinarith [sq_nonneg (|w.im| - 1 / 2), sq_abs w.im]
          nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg w.im)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (w.im ^ 2)]) (by positivity)
    have hD' : ‖D (p w)‖ ≤ A * Real.exp ((m : ℝ) * w.im ^ 2) := by
      refine hh.trans ?_
      dsimp only [A]
      rw [Real.exp_nat_mul, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase m) (by positivity)
    dsimp only [G]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le, div_le_iff₀ hA0, one_mul]
    calc
      _ ≤ Real.exp (-(m : ℝ) * w.im ^ 2) * (A * Real.exp ((m : ℝ) * w.im ^ 2)) :=
        mul_le_mul (hE w hw) hD' (norm_nonneg _) (Real.exp_nonneg _)
      _ = A := by rw [mul_left_comm, ← Real.exp_add]; simp
  have hGcenter : d / Q ^ (m + m) ≤ ‖G ⟨0, 0⟩‖ := by
    have heq : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [heq]
    dsimp only [G]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
    have hE0 : ‖E 0‖ = Real.exp (-(144 * (m : ℝ))) := by
      dsimp only [E]
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
      ring
    have hp0 : p 0 = ⟨x, T⟩ := by simp [p]
    rw [hE0, hp0]
    dsimp only [d, A]
    rw [pow_add, mul_pow]
    have hD0 : 1 / (C * Q ^ m) ≤ ‖D ⟨x, T⟩‖ := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact hcenter
    calc
      _ = Real.exp (-(144 * (m : ℝ))) * (1 / (C * Q ^ m)) / (C * (2 ^ m * Q ^ m)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨u, hu, hlow⟩ := he (x := 0) (T := 0) (δ := d / Q ^ (m+m))
    hG (by positivity) hGcenter (fun w hl hr ↦ hstrip w (abs_le.mpr (by constructor <;> linarith)))
  refine ⟨T + u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun σ hσ ↦ ?_⟩
  let w : ℂ := ⟨2 * (σ - x), u⟩
  have hwre : w.re ∈ Icc (0 - 5 / 2 * 2) (0 + 5 / 2 * 2) := by
    exact ⟨by dsimp [w]; linarith [hσ.1], by dsimp [w]; linarith [hσ.2]⟩
  have hwabs : |w.re| ≤ 12 := abs_le.mpr ⟨by linarith [hwre.1], by linarith [hwre.2]⟩
  have hE1 : ‖E w‖ ≤ 1 :=
    (hE w hwabs).trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)))
  have hpw : p w = ⟨σ, T + u / 2⟩ :=
    Complex.ext (by rw [hp_re]; dsimp [w]; ring) (hp_im w)
  calc
    _ = ((d / Q ^ (m + m)) / 4) ^ e := by rw [pow_mul, ← div_pow]; congr 1; ring
    _ ≤ ‖G w‖ := hlow w.re hwre
    _ ≤ _ := by
      dsimp only [G]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le, hpw, div_le_iff₀ hA0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hE1).trans (le_mul_of_one_le_right (norm_nonneg _) hA)


end Complex
