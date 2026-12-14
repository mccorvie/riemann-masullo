module

public import RiemannMasullo.Ch11_TraceSpectral.Sec3_Clusters
public import RiemannMasullo.Ch11_TraceSpectral.Sec3_HeckeMultipliers
import RiemannMasullo.Ch11_TraceSpectral.Sec3_MellinDecay
import RiemannMasullo.Ch11_TraceSpectral.Sec3_ArchimedeanFlows
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import RiemannMasullo.ForMathlib.Analysis.Fourier.PaleyWienerStrip
import RiemannMasullo.ForMathlib.Topology.Algebra.InfiniteSum.PolynomialCount

/-! # Spectral convolution on strip rectangles
At a fixed finite level the contour bounds for the pole-cleared finite factor
give logarithmic zero counts and summable trace norms. For the all-orders
nuclearity lemma used by §11.4 this file also constructs bounds on wider,
symmetric rectangles using normalized completed products. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped BigOperators NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F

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

/-- A family of unit height windows with polynomial lower bounds on horizontal segments. -/
private theorem windows {x₀ ρ c : ℝ} {n : ℕ} (hρ : 1 ≤ ρ) (hc : 0 < c) :
    ∃ (c' : ℝ) (n' : ℕ), 0 < c' ∧ ∀ (ϑ : ℂ → ℂ) (X : ℝ), Differentiable ℂ ϑ → 1 ≤ X →
      (∀ s : ℂ, x₀ - 6 * ρ ≤ s.re → s.re ≤ x₀ + 6 * ρ → ‖ϑ s‖ ≤ 1) →
      (∀ s : ℂ, s.re = x₀ → c / (‖s‖ + X) ^ n ≤ ‖ϑ s‖) →
      ∃ T : ℤ → ℝ, (∀ k : ℤ, T k ∈ Icc (2 * (k : ℝ)) (2 * k + 1)) ∧
        ∀ k : ℤ, ∀ σ ∈ Icc (x₀ - 5 / 2 * ρ) (x₀ + 5 / 2 * ρ),
          c' / (X + |T k| + 2) ^ n' ≤ ‖ϑ ⟨σ, T k⟩‖ := by
  obtain ⟨e, he⟩ := exists_height hρ
  let C := |x₀| + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨((c/4)/C^n)^e,n*e,by positivity,?_⟩
  intro ϑ X hf hX hstrip hline
  let a (k : ℤ) : ℂ := ⟨x₀, 2*(k:ℝ)⟩
  have hpos (k : ℤ) : 0 < ‖a k‖ + X := by linarith [norm_nonneg (a k)]
  have h (k : ℤ) := he hf (div_pos hc (pow_pos (hpos k) n)) (hline (a k) rfl) hstrip
  choose T hT hlower using h
  refine ⟨T,hT,?_⟩
  intro k σ hσ
  let Y := X + |T k| + 2
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [abs_nonneg (T k)]
  have hYpos : 0 < Y := by linarith
  have him : |2*(k:ℝ)| ≤ |T k|+1 := by
    have ha : |2*(k : ℝ)-T k| ≤ 1 := abs_le.mpr ⟨by linarith [(hT k).2],by linarith [(hT k).1]⟩
    calc
      _ = |(2*(k:ℝ)-T k) + T k| := by rw [sub_add_cancel]
      _ ≤ |2*(k:ℝ)-T k| + |T k| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hnorm : ‖a k‖ + X ≤ C*Y := by
    have hs := Complex.norm_le_abs_re_add_abs_im (a k)
    change ‖a k‖ ≤ |x₀| + |2*(k:ℝ)| at hs
    have haux := mul_nonneg (abs_nonneg x₀) (sub_nonneg.mpr hY)
    dsimp [C,Y] at *
    nlinarith [abs_nonneg (T k)]
  have hbase : ((c/4)/C^n) / Y^n ≤ (c/(‖a k‖+X)^n)/4 := by
    calc
      _ = (c/4) / (C*Y)^n := by rw [div_div, mul_pow]
      _ ≤ (c/4) / (‖a k‖+X)^n :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos (hpos k) n)
          (pow_le_pow_left₀ (hpos k).le hnorm n)
      _ = _ := by ring
  calc
    _ = (((c/4)/C^n)/Y^n)^e := by simp only [div_pow, ← pow_mul, Y]
    _ ≤ ((c/(‖a k‖+X)^n)/4)^e := pow_le_pow_left₀ (by positivity) hbase e
    _ ≤ _ := hlower k σ hσ

end HorizontalWindow

section BoundaryData

/-- A weaker lower bound: a smaller constant and a larger exponent over a base at least one. -/
private theorem uniform_div_pow_le_div_pow {c c' b : ℝ} {n n' : ℕ} (hc : 0 ≤ c) (hcc : c ≤ c')
    (hb : 1 ≤ b) (hn : n' ≤ n) : c / b ^ n ≤ c' / b ^ n' := by
  have hb0 : 0 < b := by linarith
  exact div_le_div₀ (hc.trans hcc) hcc (pow_pos hb0 n') (pow_le_pow_right₀ hb hn)

open Classical in
/-- The auxiliary cluster proof in Sec3_TraceClass uses normalized completed products on symmetric rectangles. -/
theorem exists_uniform_heckeMultiplier_rectBoundary_prev (F : Type*) [Field F] [NumberField F]
    (a α : ℝ) :
    ∃ β X : ℝ, α < β ∧ β < X ∧ ∀ A₀ : ℝ, ∃ (c : ℝ) (n : ℕ), 0 < c ∧
      ∀ ψ : PontryaginDual (IdeleClassGroup (𝓞 F) F),
        (ψ = 1 ∨ (ψ.toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 ∧
          heckeLogDiscriminantConductor ψ ≤ A₀)) →
        ∀ Y : ℝ, 1 ≤ Y →
          (∀ w : InfinitePlace F, if hw : w.IsReal then
              ‖(realHeckeCharacter_parameters ψ w hw).exists.choose.1‖ ≤ Y
            else
              let p := (complexHeckeCharacter_parameters ψ w
                (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
              ‖p.1‖ ≤ Y ∧ (p.2.natAbs : ℝ) ≤ Y) →
          ∃ (ϑ : ℂ → ℂ) (T : ℤ → ℝ), Differentiable ℂ ϑ ∧
            (∀ u : ℂ, (((meromorphicOrderAt (continuedCompletedHeckeL ψ)
              ((a : ℂ) + u)).untop₀.toNat : ℕ) : ℕ∞) ≤ analyticOrderAt ϑ u) ∧
            (∀ u : ℂ, |u.re| ≤ X + 2 → ‖ϑ u‖ ≤ 1) ∧
            (∀ k : ℤ, T k ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) ∧
            ∀ k : ℤ, ∀ w ∈ rectBoundary (-X) X (T k) (T (k + 1)),
              c / (Y + |(k : ℝ)| + 1) ^ n ≤ ‖ϑ w‖ := by
  let k₀ : ℕ := ⌈2 * |a| + |α| + 1⌉₊
  have hk₀ : 2 * |a| + |α| + 1 ≤ k₀ := Nat.le_ceil _
  let X : ℝ := a + k₀ + 1 / 2
  have hαX : α < X := by
    dsimp only [X]
    linarith [le_abs_self α, neg_abs_le a, abs_nonneg a]
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    linarith [neg_abs_le a, abs_nonneg a, abs_nonneg α]
  have hline : (3 / 2 : ℝ) ≤ 2 * a + k₀ + 1 / 2 := by
    linarith [neg_abs_le a, abs_nonneg α]
  let W : ℝ := 7 * X + 6
  refine ⟨(α + X) / 2, X, by linarith, by linarith, fun A₀ ↦ ?_⟩
  obtain ⟨c₂, n₂, hc₂, hmult⟩ := exists_uniform_heckeMultiplier_strip_of_line_prev F a k₀ hline W A₀
  obtain ⟨c₁, n₁, ϑ₁, hc₁, hd₁, hord₁, hup₁, hr₁, hl₁⟩ :=
    exists_trivial_heckeMultiplier_strip_of_line_prev F a k₀ hline W
  let cs : ℝ := min c₁ c₂
  have hcs : 0 < cs := lt_min hc₁ hc₂
  let ns : ℕ := n₁ + n₂
  obtain ⟨c', n', hc', hgood⟩ := HorizontalWindow.windows (x₀ := X)
    (ρ := X + 1) (c := cs) (n := ns) (by linarith) hcs
  let c : ℝ := min (cs / (X + 6) ^ ns) (c' / 7 ^ n')
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, ns + n', hc, fun ψ hψ Y hY harch ↦ ?_⟩
  -- One multiplier with the common constants `cs`, `ns`.
  have hex : ∃ ϑ : ℂ → ℂ, Differentiable ℂ ϑ ∧
      (∀ u : ℂ, (((meromorphicOrderAt (continuedCompletedHeckeL ψ)
        ((a : ℂ) + u)).untop₀.toNat : ℕ) : ℕ∞) ≤ analyticOrderAt ϑ u) ∧
      (∀ u : ℂ, |u.re| ≤ W → ‖ϑ u‖ ≤ 1) ∧
      (∀ u : ℂ, X ≤ u.re → cs / (‖u‖ + Y) ^ ns ≤ ‖ϑ u‖) ∧
      (∀ u : ℂ, u.re = -X → cs / (‖u‖ + Y) ^ ns ≤ ‖ϑ u‖) := by
    rcases hψ with rfl | ⟨hne, hcond⟩
    · refine ⟨ϑ₁, hd₁, hord₁, hup₁, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · refine le_trans ?_ (hr₁ u hu)
        refine (uniform_div_pow_le_div_pow hcs.le (min_le_left _ _)
          (by linarith [norm_nonneg u]) (Nat.le_add_right n₁ n₂)).trans ?_
        exact div_le_div_of_nonneg_left hc₁.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) n₁)
      · refine le_trans ?_ (hl₁ u hu)
        refine (uniform_div_pow_le_div_pow hcs.le (min_le_left _ _)
          (by linarith [norm_nonneg u]) (Nat.le_add_right n₁ n₂)).trans ?_
        exact div_le_div_of_nonneg_left hc₁.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) n₁)
    · obtain ⟨ϑ, hd, hord, hup, hlow⟩ := hmult ψ hne hcond
      refine ⟨ϑ, hd, hord, hup, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · exact (uniform_div_pow_le_div_pow hcs.le (min_le_right _ _)
          (by linarith [norm_nonneg u]) (Nat.le_add_left n₂ n₁)).trans
          ((hlow Y hY harch).1 u hu)
      · exact (uniform_div_pow_le_div_pow hcs.le (min_le_right _ _)
          (by linarith [norm_nonneg u]) (Nat.le_add_left n₂ n₁)).trans
          ((hlow Y hY harch).2 u hu)
  obtain ⟨ϑ, hd, hord, hup, hright, hleft⟩ := hex
  -- Heights with a lower bound on the horizontal segments.
  obtain ⟨T, hT, hTlow⟩ := hgood ϑ Y hd hY
    (fun s h1 h2 ↦ hup s (abs_le.mpr ⟨by dsimp only [W]; linarith, by dsimp only [W]; linarith⟩))
    (fun s hs ↦ hright s hs.ge)
  have hTabs (j : ℤ) : |T j| ≤ 2 * |(j : ℝ)| + 1 := by
    have h1 := (hT j).1
    have h2 := (hT j).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (j : ℝ)]
    · linarith [le_abs_self (j : ℝ)]
  have hk1 (k : ℤ) : |((k + 1 : ℤ) : ℝ)| ≤ |(k : ℝ)| + 1 := by
    push_cast
    exact (abs_add_le _ _).trans (by rw [abs_one])
  refine ⟨ϑ, T, hd, hord, fun u hu ↦ hup u (by dsimp only [W]; linarith), hT, fun k w hw ↦ ?_⟩
  have hL1 : 1 ≤ Y + |(k : ℝ)| + 1 := by linarith [abs_nonneg (k : ℝ)]
  have hL0 : 0 < Y + |(k : ℝ)| + 1 := by linarith
  -- The two kinds of sides.
  have hhor (j : ℤ) (hj : |(j : ℝ)| ≤ |(k : ℝ)| + 1) (hre : w.re ∈ Icc (-X) X)
      (him : w.im = T j) : c / (Y + |(k : ℝ)| + 1) ^ (ns + n') ≤ ‖ϑ w‖ := by
    have hw' : w = ⟨w.re, T j⟩ := Complex.ext rfl him
    have h1 := hTlow j w.re ⟨by linarith [hre.1], by linarith [hre.2]⟩
    rw [← hw'] at h1
    refine le_trans ?_ h1
    have hbase : Y + |T j| + 2 ≤ 7 * (Y + |(k : ℝ)| + 1) := by
      linarith [hTabs j, abs_nonneg (k : ℝ)]
    have hpos : 0 < Y + |T j| + 2 := by linarith [abs_nonneg (T j)]
    calc c / (Y + |(k : ℝ)| + 1) ^ (ns + n')
        ≤ (c' / 7 ^ n') / (Y + |(k : ℝ)| + 1) ^ n' :=
          uniform_div_pow_le_div_pow hc.le (min_le_right _ _) hL1 (Nat.le_add_left n' ns)
      _ = c' / (7 * (Y + |(k : ℝ)| + 1)) ^ n' := by rw [div_div, ← mul_pow]
      _ ≤ c' / (Y + |T j| + 2) ^ n' :=
          div_le_div_of_nonneg_left hc'.le (pow_pos hpos n') (pow_le_pow_left₀ hpos.le hbase n')
  have hver (him : w.im ∈ Icc (T k) (T (k + 1)))
      (hlow : cs / (‖w‖ + Y) ^ ns ≤ ‖ϑ w‖) (hre : |w.re| = X) :
      c / (Y + |(k : ℝ)| + 1) ^ (ns + n') ≤ ‖ϑ w‖ := by
    refine le_trans ?_ hlow
    have h1 := hTabs k
    have h2 : |T (k + 1)| ≤ 2 * |(k : ℝ)| + 3 := (hTabs (k + 1)).trans (by linarith [hk1 k])
    have him' : |w.im| ≤ 2 * |(k : ℝ)| + 3 := by
      rw [abs_le]
      constructor
      · linarith [him.1, (abs_le.mp h1).1]
      · linarith [him.2, (abs_le.mp h2).2]
    have hnorm : ‖w‖ ≤ X + (2 * |(k : ℝ)| + 3) := by
      have := Complex.norm_le_abs_re_add_abs_im w
      rw [hre] at this
      linarith
    have hbase : ‖w‖ + Y ≤ (X + 6) * (Y + |(k : ℝ)| + 1) := by
      nlinarith [abs_nonneg (k : ℝ), norm_nonneg w]
    have hpos : 0 < ‖w‖ + Y := by linarith [norm_nonneg w]
    calc c / (Y + |(k : ℝ)| + 1) ^ (ns + n')
        ≤ (cs / (X + 6) ^ ns) / (Y + |(k : ℝ)| + 1) ^ ns :=
          uniform_div_pow_le_div_pow hc.le (min_le_left _ _) hL1 (Nat.le_add_right ns n')
      _ = cs / ((X + 6) * (Y + |(k : ℝ)| + 1)) ^ ns := by rw [div_div, ← mul_pow]
      _ ≤ cs / (‖w‖ + Y) ^ ns :=
          div_le_div_of_nonneg_left hcs.le (pow_pos hpos ns) (pow_le_pow_left₀ hpos.le hbase ns)
  have hX0 : 0 < X := by linarith
  rcases mem_rectBoundary_iff.mp hw with ⟨hre, him | him⟩ | ⟨him, hre | hre⟩
  · exact hhor k (by linarith) hre him
  · exact hhor (k + 1) (hk1 k) hre him
  · exact hver him (hleft w hre) (by rw [hre, abs_neg, abs_of_pos hX0])
  · exact hver him (hright w hre.ge) (by rw [hre, abs_of_pos hX0])

end BoundaryData

section Level

/-- If each of finitely many nonnegative quantities, raised to the power `N`, times `g` is
bounded, and `g` is bounded, then one plus their sum, raised to the power `N`, times `g` is
bounded. -/
private theorem uniform_one_add_sum_pow_mul_le {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (N : ℕ) {g K₀ : ℝ} (K : ι → ℝ) (hg : 0 ≤ g) (h0 : g ≤ K₀)
    (hK : ∀ i, x i ^ N * g ≤ K i) :
    (1 + ∑ i, x i) ^ N * g ≤ ((Fintype.card ι : ℝ) + 1) ^ N * (K₀ + ∑ i, K i) := by
  have hK0 (i : ι) : 0 ≤ K i := (mul_nonneg (pow_nonneg (hx i) N) hg).trans (hK i)
  have hK₀ : 0 ≤ K₀ := hg.trans h0
  have hsumK : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ ↦ hK0 i
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hs : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ ↦ (hι.false i).elim
    rw [hs, add_zero, one_pow, one_mul]
    calc g ≤ K₀ := h0
      _ ≤ 1 * (K₀ + ∑ i, K i) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hcard) (by linarith)
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max x
    have hsum : ∑ i, x i ≤ Fintype.card ι * x i₀ := by
      calc ∑ i, x i ≤ ∑ _i : ι, x i₀ := Finset.sum_le_sum fun i _ ↦ hi₀ i
        _ = Fintype.card ι * x i₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases le_or_gt (x i₀) 1 with h1 | h1
    · have hbase : 1 + ∑ i, x i ≤ (Fintype.card ι : ℝ) + 1 := by
        have : (Fintype.card ι : ℝ) * x i₀ ≤ Fintype.card ι :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) h1
        linarith
      have hnn : 0 ≤ 1 + ∑ i, x i :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hx i)
      calc (1 + ∑ i, x i) ^ N * g ≤ ((Fintype.card ι : ℝ) + 1) ^ N * g :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hbase N) hg
        _ ≤ ((Fintype.card ι : ℝ) + 1) ^ N * (K₀ + ∑ i, K i) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have hbase : 1 + ∑ i, x i ≤ ((Fintype.card ι : ℝ) + 1) * x i₀ := by linarith
      have hnn : 0 ≤ 1 + ∑ i, x i :=
        add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hx i)
      have hKi : K i₀ ≤ K₀ + ∑ i, K i := by
        have := Finset.single_le_sum (f := K) (fun i _ ↦ hK0 i) (Finset.mem_univ i₀)
        linarith
      calc (1 + ∑ i, x i) ^ N * g ≤ (((Fintype.card ι : ℝ) + 1) * x i₀) ^ N * g :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hbase N) hg
        _ = ((Fintype.card ι : ℝ) + 1) ^ N * (x i₀ ^ N * g) := by rw [mul_pow, mul_assoc]
        _ ≤ ((Fintype.card ι : ℝ) + 1) ^ N * (K₀ + ∑ i, K i) :=
            mul_le_mul_of_nonneg_left ((hK i₀).trans hKi) (by positivity)

/-- A unitary character with a nonzero Mellin coefficient of a test is trivial on every period
subgroup of the test that lies in the norm-one classes. This is the argument of the private
`idelicExplicitFormula_summable_spectral_characters_annihilator` of `AppB_AnalyticNT/Sec4b`,
proved again here because that lemma is private. -/
private theorem uniform_active_eq_one_of_period (φ : BruhatCompactSupport C𝔽) (kg : Subgroup C𝔽)
    (hkg : IsBruhatGoodSubgroup kg) (hinv : ∀ h : kg, ∀ x, φ.val (h.val * x) = φ.val x)
    (ψ : PontryaginDual C𝔽) (w : ℂ)
    (hw : (∫ g : C𝔽, φ.val g * ideleClassNormTwist (F := F) ψ w g ∂μ𝔽) ≠ 0) (h : C𝔽)
    (hh : h ∈ kg) : ψ h = 1 := by
  let m : C𝔽 →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩
  have hn : ideleClassNorm F h = 1 :=
    MonoidHom.mem_ker.mp (compactSubgroup_le_modulation_ker m kg hkg.isCompact hh)
  let f (g : C𝔽) := φ.val g * ideleClassNormTwist (F := F) ψ w g
  have htw : ideleClassNormTwist (F := F) ψ w h = (ψ h : ℂ) := by
    change ((ψ h : Circle) : ℂ) * (((ideleClassNorm F h).val : ℝ) : ℂ) ^ w = _
    rw [hn]
    simp
  have hm (g : C𝔽) : f (h * g) = (ψ h : ℂ) * f g := by
    dsimp only [f]
    rw [hinv ⟨h, hh⟩ g, map_mul, htw]
    ring
  have he := integral_mul_left_eq_self (μ := μ𝔽) f h
  simp_rw [hm, integral_const_mul] at he
  exact Circle.ext ((mul_eq_right₀ hw).mp he)

/-- The logarithm of the discriminant–conductor product (the quantity `log A_χ` of
(B.4.2.3), p. 753) is bounded on the unitary characters that have a nonzero Mellin coefficient
of a fixed test: these characters have a common finite conductor level
(`bruhatCompactSupport_mellin_conductor_level`). The paper does not state this bound.
The passage from the common level to the bound is the computation in the proof of
`bruhatCompactSupport_bounded_angular_logConductor` of `AppB_AnalyticNT/Sec4b`. That theorem is
not used here because its hypothesis is another one: a nonzero angular profile, the integral of
the test times the character over a coset of the norm-one classes. A nonzero Mellin
coefficient gives a nonzero angular profile only through the disintegration of the class
measure over the norm-one classes, which is longer than the computation. -/
theorem bruhatCompactSupport_mellin_logConductor_le (φ : BruhatCompactSupport C𝔽) :
    ∃ A₀ : ℝ, ∀ (ψ : PontryaginDual C𝔽) (w : ℂ),
      (∫ g : C𝔽, φ.val g * ideleClassNormTwist (F := F) ψ w g ∂μ𝔽) ≠ 0 →
      heckeLogDiscriminantConductor ψ ≤ A₀ := by
  obtain ⟨N, hN, hlevel⟩ := bruhatCompactSupport_mellin_conductor_level φ μ𝔽
  refine ⟨Real.log (Int.natAbs (NumberField.discr F)) +
    ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      Real.log (v.asIdeal.absNorm : ℝ) * (N v : ℝ), fun ψ w hw ↦ ?_⟩
  have hlog (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
      0 ≤ Real.log (v.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
  have support_weight (b : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) (h : ∀ v, b v ≤ N v) :
      (Function.support (fun v ↦ Real.log (v.asIdeal.absNorm : ℝ) * (b v : ℝ))).Finite := by
    apply hN.subset
    intro v hv hn
    have hb : b v = 0 := Nat.eq_zero_of_le_zero ((h v).trans_eq hn)
    exact hv (by simp [hb])
  unfold heckeLogDiscriminantConductor
  apply add_le_add_right
  refine finsum_le_finsum (support_weight _ fun v ↦ Nat.sInf_le (hlevel ψ w hw v))
    (support_weight N fun _ ↦ le_rfl) fun v ↦ ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sInf_le (hlevel ψ w hw v)) (hlog v)

open Classical in
/-- The auxiliary contour argument in Sec3_TraceClass bounds archimedean parameters,
counts the visible characters and estimates their Mellin coefficients using frequencies
along finitely many one-parameter subgroups. -/
theorem exists_spectralLevel (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) :
    ∃ κ : PontryaginDual C𝔽 → ℝ, (∀ ψ, 0 ≤ κ ψ) ∧
      (∀ ψ : PontryaginDual C𝔽, (∀ t : ℝ≥0ˣ, ψ (τ t) = 1) →
        ∀ w : InfinitePlace F, if hw : w.IsReal then
            ‖(realHeckeCharacter_parameters ψ w hw).exists.choose.1‖ ≤ 1 + κ ψ
          else
            let p := (complexHeckeCharacter_parameters ψ w
              (InfinitePlace.not_isReal_iff_isComplex.mp hw)).exists.choose
            ‖p.1‖ ≤ 1 + κ ψ ∧ (p.2.natAbs : ℝ) ≤ 1 + κ ψ) ∧
      (∃ C d : ℕ, ∀ T : ℕ, {ψ : PontryaginDual C𝔽 | (∀ t : ℝ≥0ˣ, ψ (τ t) = 1) ∧
          (∃ w : ℂ, (∫ g : C𝔽, φ.val g * ideleClassNormTwist (F := F) ψ w g ∂μ𝔽) ≠ 0) ∧
          κ ψ ≤ (T : ℝ)}.encard ≤ ((C * (T + 1) ^ d : ℕ) : ℕ∞)) ∧
      ∀ (W : ℝ) (N : ℕ), ∃ K : ℝ, ∀ ψ : PontryaginDual C𝔽, (∀ t : ℝ≥0ˣ, ψ (τ t) = 1) →
        ∀ w : ℂ, |w.re| ≤ W →
          (1 + ‖w‖ + κ ψ) ^ N *
            ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (F := F) ψ w g ∂μ𝔽‖ ≤ K := by
  obtain ⟨kg, hkg, hinv, -⟩ := (mem_bruhatSmoothSubmodule_iff _).mp φ.property.1 0
  obtain ⟨r, b, hb, C, d, hcount⟩ := idelicExplicitFormula_normOneFourier_count τ hτ kg hkg
  obtain ⟨m, Yf, hYf, hlink⟩ := exists_flows_archimedean_parameters_le τ hτ
  let fb (j : Fin r) (ψ : PontryaginDual C𝔽) : ℝ :=
    ‖bruhatDirectionalDeriv (b j) (fun x : C𝔽 ↦ (ψ x : ℂ)) 1‖
  let fY (i : Fin m) (ψ : PontryaginDual C𝔽) : ℝ :=
    ‖bruhatDirectionalDeriv (Yf i) (fun x : C𝔽 ↦ (ψ x : ℂ)) 1‖
  let κ (ψ : PontryaginDual C𝔽) : ℝ := ∑ j, fb j ψ + ∑ i, fY i ψ
  have hfb0 (ψ : PontryaginDual C𝔽) : 0 ≤ ∑ j, fb j ψ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hfY0 (ψ : PontryaginDual C𝔽) : 0 ≤ ∑ i, fY i ψ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hfb (ψ : PontryaginDual C𝔽) (j : Fin r) : fb j ψ ≤ κ ψ := by
    have := Finset.single_le_sum (f := fun j ↦ fb j ψ) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)
    linarith [hfY0 ψ]
  have hfY (ψ : PontryaginDual C𝔽) (i : Fin m) : fY i ψ ≤ κ ψ := by
    have := Finset.single_le_sum (f := fun i ↦ fY i ψ) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)
    linarith [hfb0 ψ]
  refine ⟨κ, fun ψ ↦ add_nonneg (hfb0 ψ) (hfY0 ψ), fun ψ hψ ↦ hlink ψ hψ (1 + κ ψ)
    (fun i ↦ by linarith [hfY ψ i]), ⟨C, d, fun T ↦ ?_⟩, fun W N ↦ ?_⟩
  · -- The count, through the characters trivial on the section as a subtype.
    refine le_trans ?_ (hcount T)
    refine le_trans (Set.encard_mono ?_) (Subtype.val_injective.injOn.encard_image).le
    rintro ψ ⟨hψ, ⟨w, hw⟩, hκ⟩
    exact ⟨⟨ψ, hψ⟩, ⟨fun u hu ↦ uniform_active_eq_one_of_period φ kg hkg hinv ψ w hw u hu,
      fun j ↦ (hfb ψ j).trans hκ⟩, rfl⟩
  · -- The decay, along the section and along each of the flows.
    obtain ⟨K0, hK0⟩ := bruhatCompactSupport_mellin_frequency_pow_le φ
      (τ.comp (positiveRealLogEquiv.symm : _ →ₜ* _)) W 0
    obtain ⟨Krad, hKrad⟩ := bruhatCompactSupport_mellin_frequency_pow_le φ
      (τ.comp (positiveRealLogEquiv.symm : _ →ₜ* _)) W N
    choose Kb hKb using fun j ↦ bruhatCompactSupport_mellin_frequency_pow_le φ (b j) W N
    choose KY hKY using fun i ↦ bruhatCompactSupport_mellin_frequency_pow_le φ (Yf i) W N
    let Kall : Option (Fin r ⊕ Fin m) → ℝ := fun o ↦ o.elim Krad (Sum.elim Kb KY)
    refine ⟨((Fintype.card (Option (Fin r ⊕ Fin m)) : ℝ) + 1) ^ N * (K0 + ∑ o, Kall o),
      fun ψ hψ w hw ↦ ?_⟩
    let x : Option (Fin r ⊕ Fin m) → ℝ := fun o ↦
      o.elim ‖w‖ (Sum.elim (fun j ↦ fb j ψ) (fun i ↦ fY i ψ))
    have hsum : 1 + ‖w‖ + κ ψ = 1 + ∑ o, x o := by
      simp only [x, Fintype.sum_option, Fintype.sum_sum_type, Option.elim_none, Option.elim_some,
        Sum.elim_inl, Sum.elim_inr, κ]
      ring
    rw [hsum]
    refine uniform_one_add_sum_pow_mul_le x (fun o ↦ ?_) N Kall (norm_nonneg _) ?_ fun o ↦ ?_
    · rcases o with _ | (j | i)
      · exact norm_nonneg _
      · exact norm_nonneg _
      · exact norm_nonneg _
    · simpa only [pow_zero, one_mul] using hK0 ψ w hw
    · rcases o with _ | (j | i)
      · have h := hKrad ψ w hw
        rwa [bruhatDirectionalDeriv_ideleClassNormTwist_normSection τ hτ ψ hψ w] at h
      · have h := hKb j ψ w hw
        rwa [bruhatDirectionalDeriv_ideleClassNormTwist_of_mem_ker (b j) (hb j) ψ w] at h
      · have h := hKY i ψ w hw
        rwa [bruhatDirectionalDeriv_ideleClassNormTwist_of_mem_ker (Yf i) (hYf i) ψ w] at h

end Level

section Assembly

local notation "Q(" a ", " hI ", " hs ")" => spectralSobolevQuotient F a hI hs
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "order(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "mult(" χ ", " z ")" => (order(χ, z)).untop₀.toNat

variable (a : ℝ)

local notation "Z(" χ ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
local notation "N(" χ ", " α ", " s ", " z ")" => spectralStripMultiplicity α s (z).val.2.1
  (mult(χ (z).val.1, shift(a + (z).val.2.1, (z).val.2.2)))

/-- The jets of the zeros of one angular component with heights in a window of length three are
at most the zeros of its completed L-function in a disc around `2 + i (τ₀ + 3/2)`, counted with
multiplicity. -/
private theorem uniform_jetCount_le_of_closedBall
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) {α s : ℝ} (ω : PontryaginDual C₁) {τ₀ C : ℝ}
    (hC : ∀ S : Finset ℂ,
      (∀ z ∈ S, z ∈ Metric.closedBall (⟨2, τ₀ + 3 / 2⟩ : ℂ) (|a - 2| + α + 2)) →
      ∑ z ∈ S, ((mult(χ ω, z) : ℕ) : ℝ) ≤ C)
    (K : Finset Z(χ, α)) (hK : ∀ z ∈ K, z.val.1 = ω ∧ τ₀ ≤ z.val.2.2 ∧ z.val.2.2 ≤ τ₀ + 3) :
    ((∑ z ∈ K, N(χ, α, s, z) : ℕ) : ℝ) ≤ C := by
  classical
  let pt (z : Z(χ, α)) : ℂ := shift(a + z.val.2.1, z.val.2.2)
  have hre (z : Z(χ, α)) : (pt z).re = a + z.val.2.1 := by simp [pt]
  have him (z : Z(χ, α)) : (pt z).im = z.val.2.2 := by simp [pt]
  have hinj : Set.InjOn pt K := by
    intro z hz z' hz' h
    have h1 : a + z.val.2.1 = a + z'.val.2.1 := by rw [← hre z, ← hre z', h]
    have h2 : z.val.2.2 = z'.val.2.2 := by rw [← him z, ← him z', h]
    exact Subtype.ext (Prod.ext ((hK z hz).1.trans (hK z' hz').1.symm)
      (Prod.ext (add_left_cancel h1) h2))
  have hle (z : Z(χ, α)) (hz : z ∈ K) :
      ((N(χ, α, s, z) : ℕ) : ℝ) ≤ ((mult(χ ω, pt z) : ℕ) : ℝ) := by
    have h1 : N(χ, α, s, z) ≤ mult(χ z.val.1, shift(a + z.val.2.1, z.val.2.2)) := by
      unfold spectralStripMultiplicity spectralBoundaryMultiplicity
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
      · exact Nat.zero_le _
    have h2 : mult(χ z.val.1, shift(a + z.val.2.1, z.val.2.2)) = mult(χ ω, pt z) := by
      rw [(hK z hz).1]
    exact Nat.cast_le.mpr (h1.trans h2.le)
  have hball (z : Z(χ, α)) (hz : z ∈ K) :
      pt z ∈ Metric.closedBall (⟨2, τ₀ + 3 / 2⟩ : ℂ) (|a - 2| + α + 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hb := z.property.1
    obtain ⟨-, h1, h2⟩ := hK z hz
    have hr : |(pt z - (⟨2, τ₀ + 3 / 2⟩ : ℂ)).re| ≤ |a - 2| + α := by
      rw [Complex.sub_re, hre z]
      have : a + z.val.2.1 - 2 = (a - 2) + z.val.2.1 := by ring
      change |a + z.val.2.1 - 2| ≤ _
      rw [this]
      refine (abs_add_le _ _).trans ?_
      have : |z.val.2.1| ≤ α := abs_le.mpr ⟨hb.1, hb.2⟩
      linarith
    have hi : |(pt z - (⟨2, τ₀ + 3 / 2⟩ : ℂ)).im| ≤ 3 / 2 := by
      rw [Complex.sub_im, him z]
      change |z.val.2.2 - (τ₀ + 3 / 2)| ≤ 3 / 2
      rw [abs_le]
      constructor <;> linarith
    linarith
  calc ((∑ z ∈ K, N(χ, α, s, z) : ℕ) : ℝ) = ∑ z ∈ K, ((N(χ, α, s, z) : ℕ) : ℝ) := by
        push_cast
        rfl
    _ ≤ ∑ z ∈ K, ((mult(χ ω, pt z) : ℕ) : ℝ) := Finset.sum_le_sum hle
    _ = ∑ w ∈ K.image pt, ((mult(χ ω, w) : ℕ) : ℝ) :=
        (Finset.sum_image (f := fun w ↦ ((mult(χ ω, w) : ℕ) : ℝ)) hinj).symm
    _ ≤ C := hC _ fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        exact hball z hz

/-- The auxiliary cluster proof in Sec3_TraceClass uses a weighted boundary series on wider symmetric contours for arbitrary Sobolev order. -/
theorem spectralStripConvolution_exists_clusterBoundaryData_prev
    {α s : ℝ} (hα : 0 ≤ α) (φ : BruhatCompactSupport C𝔽) :
    ∃ (τ : ℝ≥0ˣ →ₜ* C𝔽) (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (β X : ℝ)
      (A : PontryaginDual C₁ → ℕ) (ϑ : PontryaginDual C₁ → ℂ → ℂ)
      (T : PontryaginDual C₁ → ℤ → ℝ) (φb ℓ : PontryaginDual C₁ → ℤ → ℝ)
      (hfin : ∀ ω (k : ℤ),
        {z : Z(χ, α) | z.val.1 = ω ∧ T ω k ≤ z.val.2.2 ∧ z.val.2.2 < T ω (k + 1)}.Finite),
      IsSpectralBasepointChoice τ χ ∧
      α < β ∧ β < X ∧ (∀ ω, Differentiable ℂ (ϑ ω)) ∧
      (∀ ω (u : ℂ), |u.re| ≤ X + 2 → ‖ϑ ω u‖ ≤ (1 + |u.im|) ^ A ω) ∧
      (∀ z : Z(χ, α), ((N(χ, α, s, z) : ℕ) : ℕ∞) ≤
        analyticOrderAt (ϑ z.val.1) (shift(z.val.2.1, z.val.2.2))) ∧
      (∀ ω (k : ℤ), T ω k ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) ∧
      (∀ ω k, 0 < ℓ ω k) ∧
      (∀ ω k, ∀ w ∈ rectBoundary (-X) X (T ω k) (T ω (k + 1)), ℓ ω k ≤ ‖ϑ ω w‖) ∧
      (∀ ω k, ∀ w ∈ rectBoundary (-X) X (T ω k) (T ω (k + 1)),
        ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ ω) w g ∂μ𝔽‖ ≤ φb ω k) ∧
      Summable (fun p : PontryaginDual C₁ × ℤ ↦
        ((∑ z ∈ (hfin p.1 p.2).toFinset, N(χ, α, s, z) : ℕ) : ℝ) *
          (rectInterpolantGaussianConstant X β (A p.1) *
            (φb p.1 p.2 / ℓ p.1 p.2 * (1 + |T p.1 p.2|) ^ (A p.1 + 2)))) := by
  classical
  -- A norm section and a basepoint choice trivial on its image.
  let q : IdeleGroup (𝓞 F) F →ₜ* C𝔽 := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  let τ : ℝ≥0ˣ →ₜ* C𝔽 := q.comp
    ⟨canonicalIdeleNormSection F, canonicalIdeleNormSection_continuous F⟩
  have hτ : RightInverse τ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  obtain ⟨χ, ⟨_, hχ, hχτ⟩, hχ1⟩ :
      ∃ χ : PontryaginDual C₁ → PontryaginDual C𝔽, IsSpectralBasepointChoice τ χ ∧ χ 1 = 1 :=
    ⟨spectralSectionLift τ hτ, spectralSectionLift_spec τ hτ, map_one _⟩
  -- The uniform constants.
  obtain ⟨β, X, hαβ, hβX, hdata⟩ := exists_uniform_heckeMultiplier_rectBoundary_prev F a α
  obtain ⟨A₀, hA₀⟩ := bruhatCompactSupport_mellin_logConductor_le φ
  obtain ⟨c, n, hc, huni⟩ := hdata A₀
  obtain ⟨κ, hκ0, hκblock, ⟨Cc, d, hκcount⟩, hκdecay⟩ := exists_spectralLevel τ hτ φ
  have hX0 : 0 < X := (hα.trans_lt hαβ).trans hβX
  let M (ω : PontryaginDual C₁) (w : ℂ) : ℂ :=
    ∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ ω) w g ∂μ𝔽
  let S : Set (PontryaginDual C₁) := {ω | ∃ w : ℂ, M ω w ≠ 0}
  let Y (ω : PontryaginDual C₁) : ℝ := 1 + κ (χ ω)
  have hY1 (ω : PontryaginDual C₁) : 1 ≤ Y ω := by
    dsimp only [Y]
    linarith [hκ0 (χ ω)]
  have hnontriv (ω : PontryaginDual C₁) (hω : ω ≠ 1) :
      (χ ω).toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 := by
    intro h
    apply hω
    rw [← hχ ω]
    ext x : 1
    exact DFunLike.congr_fun h x
  have hψ (ω : PontryaginDual C₁) (B : ℝ) (hB : ω ≠ 1 → heckeLogDiscriminantConductor (χ ω) ≤ B) :
      χ ω = 1 ∨ ((χ ω).toMonoidHom.comp (ideleClassNorm F).ker.subtype ≠ 1 ∧
        heckeLogDiscriminantConductor (χ ω) ≤ B) := by
    by_cases h1 : ω = 1
    · left
      rw [h1]
      exact hχ1
    · exact Or.inr ⟨hnontriv ω h1, hB h1⟩
  -- The data of each component; the constants are uniform on the components that see the test.
  have hcomp : ∀ ω : PontryaginDual C₁, ∃ (cω : ℝ) (nω : ℕ) (ϑ : ℂ → ℂ) (T : ℤ → ℝ),
      0 < cω ∧ (ω ∈ S → cω = c ∧ nω = n) ∧ Differentiable ℂ ϑ ∧
      (∀ u : ℂ, ((mult(χ ω, (a : ℂ) + u) : ℕ) : ℕ∞) ≤ analyticOrderAt ϑ u) ∧
      (∀ u : ℂ, |u.re| ≤ X + 2 → ‖ϑ u‖ ≤ 1) ∧
      (∀ k : ℤ, T k ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) ∧
      ∀ k : ℤ, ∀ w ∈ rectBoundary (-X) X (T k) (T (k + 1)),
        cω / (Y ω + |(k : ℝ)| + 1) ^ nω ≤ ‖ϑ w‖ := by
    intro ω
    have hblock := hκblock (χ ω) (hχτ ω)
    by_cases hS : ω ∈ S
    · obtain ⟨w, hw⟩ := hS
      obtain ⟨ϑ, T, h1, h2, h3, h4, h5⟩ :=
        huni (χ ω) (hψ ω A₀ fun _ ↦ hA₀ (χ ω) w hw) (Y ω) (hY1 ω) hblock
      exact ⟨c, n, ϑ, T, hc, fun _ ↦ ⟨rfl, rfl⟩, h1, h2, h3, h4, h5⟩
    · obtain ⟨c₂, n₂, hc₂, h₂⟩ := hdata (heckeLogDiscriminantConductor (χ ω))
      obtain ⟨ϑ, T, h1, h2, h3, h4, h5⟩ :=
        h₂ (χ ω) (hψ ω _ fun _ ↦ le_rfl) (Y ω) (hY1 ω) hblock
      exact ⟨c₂, n₂, ϑ, T, hc₂, fun h ↦ absurd h hS, h1, h2, h3, h4, h5⟩
  choose cc nn ϑ T hcc hSc hϑd hϑord hϑup hT hlow using hcomp
  have hT1 (ω : PontryaginDual C₁) (k : ℤ) : T ω k ≤ T ω (k + 1) := by
    have h1 := (hT ω k).2
    have h2 := (hT ω (k + 1)).1
    push_cast at h2
    linarith
  have hT3 (ω : PontryaginDual C₁) (k : ℤ) : T ω (k + 1) ≤ T ω k + 3 := by
    have h1 := (hT ω k).1
    have h2 := (hT ω (k + 1)).2
    push_cast at h2
    linarith
  have hTabs (ω : PontryaginDual C₁) (k : ℤ) : |T ω k| ≤ 2 * |(k : ℝ)| + 1 := by
    have h1 := (hT ω k).1
    have h2 := (hT ω k).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k : ℝ)]
    · linarith [le_abs_self (k : ℝ)]
  -- The constants of the zero count and of the decay.
  have hρ₀ : 0 < |a - 2| + α + 2 := by positivity
  obtain ⟨CJ, hCJ0, hCJ⟩ := continuedCompletedHeckeL_closedBall_zeros_le_log_uniform_prev F hρ₀ A₀
  obtain ⟨CJ1, hCJ10, hCJ1⟩ := continuedCompletedHeckeL_one_closedBall_zeros_le_log_prev F hρ₀
  let CJ' : ℝ := max CJ CJ1
  have hCJ' : 0 ≤ CJ' := hCJ0.trans (le_max_left _ _)
  let Nd : ℕ := n + 3 + (d + 3)
  obtain ⟨Kd, hKd⟩ := hκdecay X Nd
  have hKd0 : 0 ≤ Kd :=
    (mul_nonneg (pow_nonneg (by positivity [hκ0 (χ 1)]) Nd) (norm_nonneg _)).trans
      (hKd (χ 1) (hχτ 1) 0 (by simpa using hX0.le))
  let L (ω : PontryaginDual C₁) (k : ℤ) : ℝ := 1 + κ (χ ω) + |(k : ℝ)|
  have hL1 (ω : PontryaginDual C₁) (k : ℤ) : 1 ≤ L ω k := by
    dsimp only [L]
    linarith [hκ0 (χ ω), abs_nonneg (k : ℝ)]
  let φb (ω : PontryaginDual C₁) (k : ℤ) : ℝ :=
    if ω ∈ S then Kd * 3 ^ Nd / L ω k ^ Nd else 0
  let ℓ (ω : PontryaginDual C₁) (k : ℤ) : ℝ := cc ω / (Y ω + |(k : ℝ)| + 1) ^ nn ω
  have hfin (ω : PontryaginDual C₁) (k : ℤ) :
      {z : Z(χ, α) | z.val.1 = ω ∧ T ω k ≤ z.val.2.2 ∧ z.val.2.2 < T ω (k + 1)}.Finite :=
    spectralStripComponent_finite_window a χ ω (T ω k) (T ω (k + 1))
  -- The number of jets of a cluster of a component that sees the test.
  have hJ (ω : PontryaginDual C₁) (hS : ω ∈ S) (k : ℤ) :
      ((∑ z ∈ (hfin ω k).toFinset, N(χ, α, s, z) : ℕ) : ℝ) ≤ 6 * CJ' * L ω k := by
    obtain ⟨w₀, hw₀⟩ := hS
    have hpos : 0 < Y ω + |T ω k + 3 / 2| + 2 := by linarith [hY1 ω, abs_nonneg (T ω k + 3 / 2)]
    have hlog0 : 0 ≤ Real.log (Y ω + |T ω k + 3 / 2| + 2) :=
      Real.log_nonneg (by linarith [hY1 ω, abs_nonneg (T ω k + 3 / 2)])
    have hcount : ∀ S' : Finset ℂ,
        (∀ z ∈ S', z ∈ Metric.closedBall (⟨2, T ω k + 3 / 2⟩ : ℂ) (|a - 2| + α + 2)) →
        ∑ z ∈ S', ((mult(χ ω, z) : ℕ) : ℝ) ≤
          CJ' * Real.log (Y ω + |T ω k + 3 / 2| + 2) := by
      intro S' hS'
      by_cases h1 : ω = 1
      · have hχω : χ ω = 1 := by rw [h1]; exact hχ1
        rw [hχω]
        refine (hCJ1 (T ω k + 3 / 2) S' hS').trans ?_
        have hpos1 : 0 < 1 + |T ω k + 3 / 2| + 2 := by linarith [abs_nonneg (T ω k + 3 / 2)]
        exact mul_le_mul (le_max_right _ _)
          (Real.log_le_log hpos1 (by linarith [hY1 ω]))
          (Real.log_nonneg (by linarith [abs_nonneg (T ω k + 3 / 2)])) hCJ'
      · exact (hCJ (χ ω) (hnontriv ω h1) (hA₀ (χ ω) w₀ hw₀) (Y ω) (hY1 ω)
          (hκblock (χ ω) (hχτ ω)) (T ω k + 3 / 2) S' hS').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0)
    have h1 := uniform_jetCount_le_of_closedBall a χ (s := s) ω hcount (hfin ω k).toFinset
      (fun z hz ↦ by
        obtain ⟨hω, h1, h2⟩ := (hfin ω k).mem_toFinset.mp hz
        exact ⟨hω, h1, h2.le.trans (hT3 ω k)⟩)
    refine h1.trans ?_
    have hlog := Real.log_le_sub_one_of_pos hpos
    have habs : |T ω k + 3 / 2| ≤ 2 * |(k : ℝ)| + 5 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith [hTabs ω k]
    have hbound : Real.log (Y ω + |T ω k + 3 / 2| + 2) ≤ 6 * L ω k := by
      dsimp only [L, Y] at hlog ⊢
      linarith [hκ0 (χ ω), abs_nonneg (k : ℝ)]
    calc CJ' * Real.log (Y ω + |T ω k + 3 / 2| + 2) ≤ CJ' * (6 * L ω k) :=
          mul_le_mul_of_nonneg_left hbound hCJ'
      _ = 6 * CJ' * L ω k := by ring
  let G₀ : ℝ := rectInterpolantGaussianConstant X β 0
  have hG₀ : 0 ≤ G₀ := rectInterpolantGaussianConstant_nonneg hX0.le _
  refine ⟨τ, χ, β, X, fun _ ↦ 0, ϑ, T, φb, ℓ, hfin, ⟨hτ, hχ, hχτ⟩, hαβ, hβX, hϑd, fun ω u hu ↦ ?_,
    fun z ↦ spectralStripMultiplicity_le_analyticOrderAt a χ z (hϑord z.val.1), hT,
    fun ω k ↦ ?_, hlow, fun ω k w hw ↦ ?_, ?_⟩
  · rw [pow_zero]
    exact hϑup ω u hu
  · have := hcc ω
    have hbase : 0 < Y ω + |(k : ℝ)| + 1 := by linarith [hY1 ω, abs_nonneg (k : ℝ)]
    exact div_pos this (pow_pos hbase _)
  · -- The Mellin transform on the boundary of a rectangle.
    change ‖M ω w‖ ≤ if ω ∈ S then Kd * 3 ^ Nd / L ω k ^ Nd else 0
    by_cases hS : ω ∈ S
    · have hbd : |w.re| ≤ X ∧ T ω k ≤ w.im ∧ w.im ≤ T ω (k + 1) := by
        rcases mem_rectBoundary_iff.mp hw with ⟨h1, h | h⟩ | ⟨h1, h | h⟩
        · exact ⟨abs_le.mpr h1, h.ge, h.le.trans (hT1 ω k)⟩
        · exact ⟨abs_le.mpr h1, (hT1 ω k).trans h.ge, h.le⟩
        · exact ⟨by rw [h, abs_neg, abs_of_pos hX0], h1.1, h1.2⟩
        · exact ⟨by rw [h, abs_of_pos hX0], h1.1, h1.2⟩
      have hdec := hKd (χ ω) (hχτ ω) w hbd.1
      have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
      have hkw : |(k : ℝ)| ≤ ‖w‖ + 2 := by
        have h1 := (hT ω k).1
        have h2 := (hT ω (k + 1)).2
        push_cast at h2
        rcases le_or_gt 0 k with hk | hk
        · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
          rw [abs_of_nonneg hk']
          linarith [le_abs_self w.im]
        · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
          rw [abs_of_nonpos (by linarith)]
          linarith [neg_abs_le w.im]
      have hLle : L ω k ≤ 3 * (1 + ‖w‖ + κ (χ ω)) := by
        dsimp only [L]
        linarith [hκ0 (χ ω), norm_nonneg w]
      have hL0 : 0 < L ω k := by linarith [hL1 ω k]
      rw [ite_eq_left hS, le_div_iff₀ (pow_pos hL0 Nd)]
      calc ‖M ω w‖ * L ω k ^ Nd ≤ ‖M ω w‖ * (3 * (1 + ‖w‖ + κ (χ ω))) ^ Nd :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hLle Nd) (norm_nonneg _)
        _ = 3 ^ Nd * ((1 + ‖w‖ + κ (χ ω)) ^ Nd * ‖M ω w‖) := by
            rw [mul_pow]
            ring
        _ ≤ 3 ^ Nd * Kd := mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = Kd * 3 ^ Nd := mul_comm _ _
    · have h0 : M ω w = 0 := by
        by_contra h
        exact hS ⟨w, h⟩
      rw [ite_eq_right hS, h0, norm_zero]
  · -- The sum over the components and the heights.
    have hinjχ : Function.Injective χ := fun ω ω' h ↦ by rw [← hχ ω, ← hχ ω', h]
    refine summable_prod_int_of_encard_le_of_norm_le (E := ℝ) S (fun ω ↦ κ (χ ω))
      (fun ω _ ↦ hκ0 _) Cc d (6 * CJ' * (G₀ * (Kd * 3 ^ Nd * (2 ^ n / c) * 4))) (fun T' ↦ ?_) _
      (fun ω hS k ↦ ?_) (fun ω hS k ↦ ?_)
    · refine le_trans ?_ (hκcount T')
      rw [← hinjχ.injOn.encard_image]
      refine Set.encard_mono ?_
      rintro _ ⟨ω, ⟨hS, hk⟩, rfl⟩
      exact ⟨hχτ ω, hS, hk⟩
    · -- The decay of one term.
      have hLk1 := hL1 ω k
      have hLk0 : 0 < L ω k := by linarith
      have hJk := hJ ω hS k
      obtain ⟨hcω, hnω⟩ := hSc ω hS
      have hbase : 0 < Y ω + |(k : ℝ)| + 1 := by linarith [hY1 ω, abs_nonneg (k : ℝ)]
      have hbase2 : Y ω + |(k : ℝ)| + 1 ≤ 2 * L ω k := by
        dsimp only [L, Y]
        linarith [hκ0 (χ ω), abs_nonneg (k : ℝ)]
      have hT2 : 1 + |T ω k| ≤ 2 * L ω k := by
        dsimp only [L]
        linarith [hTabs ω k, hκ0 (χ ω)]
      have hJ0 : (0 : ℝ) ≤ ((∑ z ∈ (hfin ω k).toFinset, N(χ, α, s, z) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      change ‖((∑ z ∈ (hfin ω k).toFinset, N(χ, α, s, z) : ℕ) : ℝ) *
        (G₀ * ((if ω ∈ S then Kd * 3 ^ Nd / L ω k ^ Nd else 0) /
          (cc ω / (Y ω + |(k : ℝ)| + 1) ^ nn ω) * (1 + |T ω k|) ^ (0 + 2)))‖ ≤ _
      rw [ite_eq_left hS, hcω, hnω, Real.norm_of_nonneg (by positivity)]
      have hquot : Kd * 3 ^ Nd / L ω k ^ Nd / (c / (Y ω + |(k : ℝ)| + 1) ^ n) ≤
          Kd * 3 ^ Nd / L ω k ^ Nd * ((2 * L ω k) ^ n / c) := by
        rw [div_div_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hbase.le hbase2 n) hc.le) (by positivity)
      have hsq : (1 + |T ω k|) ^ (0 + 2) ≤ (2 * L ω k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hT2 2
      calc ((∑ z ∈ (hfin ω k).toFinset, N(χ, α, s, z) : ℕ) : ℝ) *
            (G₀ * (Kd * 3 ^ Nd / L ω k ^ Nd / (c / (Y ω + |(k : ℝ)| + 1) ^ n) *
              (1 + |T ω k|) ^ (0 + 2)))
          ≤ (6 * CJ' * L ω k) * (G₀ * (Kd * 3 ^ Nd / L ω k ^ Nd * ((2 * L ω k) ^ n / c) *
              (2 * L ω k) ^ 2)) :=
            mul_le_mul hJk (mul_le_mul_of_nonneg_left
              (mul_le_mul hquot hsq (by positivity) (by positivity)) hG₀) (by positivity)
              (by positivity)
        _ = 6 * CJ' * (G₀ * (Kd * 3 ^ Nd * (2 ^ n / c) * 4)) /
              (1 + κ (χ ω) + |(k : ℝ)|) ^ (d + 3) := by
            have hpow : L ω k ^ Nd = L ω k ^ (d + 3) * L ω k ^ n * L ω k ^ 3 := by
              rw [← pow_add, ← pow_add]
              congr 1
              dsimp only [Nd]
              omega
            change _ = _ / L ω k ^ (d + 3)
            rw [hpow]
            field_simp
            ring_nf
    · change ((∑ z ∈ (hfin ω k).toFinset, N(χ, α, s, z) : ℕ) : ℝ) *
        (G₀ * ((if ω ∈ S then Kd * 3 ^ Nd / L ω k ^ Nd else 0) /
          (cc ω / (Y ω + |(k : ℝ)| + 1) ^ nn ω) * (1 + |T ω k|) ^ (0 + 2))) = 0
      rw [ite_eq_right hS]
      simp

-- Select the norm topology directly when using the locally convex nuclear ideal, as in `Sec3`.
attribute [local instance] instSpectralQuotientPolynormableSec3

/-- The all-orders nuclearity lemma in Sec3_TraceClass uses this partition for nonnegative width and order and arbitrary jet realizations. -/
theorem spectralStripConvolution_summable_clusterTraceNorms_prev
    {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽) :
    ∃ (τ : ℝ≥0ˣ →ₜ* C𝔽) (χ : PontryaginDual C₁ → PontryaginDual C𝔽),
      IsSpectralBasepointChoice τ χ ∧
      ∀ (x : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → Q(a, hStrip(hα), hs))
        (Λ : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s →
          StrongDual ℂ Q(a, hStrip(hα), hs)),
        IsSpectralMarkushevichBasis x Λ →
        (∀ j, spectralSobolevDualEmbedding F a hStrip(hα) hs (Λ j) =
          (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs j).toLp
            (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2)) →
        ∃ (P : Set (Finset Z(χ, α))) (R : P → nuclearEndomorphisms Q(a, hStrip(hα), hs)),
          P.PairwiseDisjoint id ∧ (∀ z : Z(χ, α), ∃ K ∈ P, z ∈ K) ∧
          (∀ K : P, (R K).val = spectralConvolutionFiniteSum
            (spectralConvolution (F := F) a hStrip(hα) hs φ) x Λ K.val
            (fun z ↦ N(χ, α, s, z))
            (fun z m ↦ ⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩)) ∧
          Summable (fun K : P ↦ traceNorm (R K)) :=
  (spectralStripConvolution_exists_clusterBoundaryData_prev (s := s) a hα φ).elim
    fun τ h ↦ h.elim fun χ h ↦ h.elim fun _β h ↦ h.elim fun _X h ↦ h.elim fun A h ↦ h.elim fun ϑ h ↦
    h.elim fun T h ↦ h.elim fun φb h ↦ h.elim fun ℓ h ↦ h.elim fun hfin h ↦
      ⟨τ, χ, h.1, fun x Λ hb hj ↦
        spectralStripConvolution_summable_clusterTraceNorms_of_boundaryData a χ h.1 hα hs h.2.1
          h.2.2.1 φ x Λ hb hj A ϑ h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 T h.2.2.2.2.2.2.1 φb ℓ
          h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 hfin
          h.2.2.2.2.2.2.2.2.2.2⟩

/-- The all-orders nuclearity input for Sec4a_Isolated and Sec4b_ProjectedKernels.
The auxiliary wider-strip estimates cover nonnegative width and Sobolev order. -/
theorem spectralStripConvolution_nuclear_of_summable_clusterTraceNorms {α s : ℝ} (hα : 0 ≤ α)
    (hs : 0 ≤ s) (φ : BruhatCompactSupport C𝔽) :
    let H := Q(a, hStrip(hα), hs)
    IsNuclearOperator (E := H) (F := H) (spectralConvolution (F := F) a hStrip(hα) hs φ) := by
  obtain ⟨τ, χ, hχ, hclusters⟩ := spectralStripConvolution_summable_clusterTraceNorms_prev a hα hs φ
  obtain ⟨_, x, Λ, hb, hj⟩ := spectralStripMarkushevichBasis_prev (a := a) χ hχ hα hs
  obtain ⟨P, R, hdisj, hcover, hR, hsum⟩ := hclusters x Λ hb hj
  exact spectralStripConvolution_nuclear_of_clusters a χ hα hs φ x Λ hb P R hdisj hcover hR hsum

end Assembly

section EditionContours

variable (τ : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 F) F) (hτ : RightInverse τ (ideleClassNorm F))
    (a : ℝ) (L : SpectralLevelLattice F)

/-- Polynomial strip bounds give a common lower bound along a horizontal side in
each half-unit window. The Gaussian makes the rescaled factor bounded on the strip
used for interpolation. -/
private theorem exists_halfWindow_of_polynomial_growth {C : ℝ} (hC : 1 ≤ C) (m : ℕ) :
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

private theorem height_two_le (L : SpectralLevelLattice F) (ω : lcaAnnihilator L.period) (u : ℝ) :
    2 ≤ L.height ω u := by
  dsimp only [SpectralLevelLattice.height]
  linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
    abs_nonneg ((L.coord ω).toAdd i : ℝ)), abs_nonneg u]

private theorem height_one_le (L : SpectralLevelLattice F) (ω : lcaAnnihilator L.period) (u : ℝ) :
    1 ≤ L.height ω u :=
  (by norm_num : (1 : ℝ) ≤ 2).trans (height_two_le L ω u)

private theorem height_le_add_abs_sub (L : SpectralLevelLattice F) (ω : lcaAnnihilator L.period)
    (u v : ℝ) : L.height ω u ≤ L.height ω v + |u - v| := by
  have h := abs_add_le v (u - v)
  rw [show v + (u - v) = u by ring] at h
  dsimp only [SpectralLevelLattice.height]
  linarith

/-- Paper: Theorem 11.3.2.1, p. 599. At fixed level there is a polynomial lower
bound for the finite Hecke factor on every side of the consecutive rectangles. -/
theorem exists_uniform_heckeMultiplier_rectBoundary :
    let D (ω : lcaAnnihilator L.period) := spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a
    ∃ (t : lcaAnnihilator L.period → ℤ → ℝ) (c : ℝ) (b : ℕ), 0 < c ∧
      (∀ (ω : lcaAnnihilator L.period) (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) ∧
      ∀ (ω : lcaAnnihilator L.period) (n : ℤ),
        ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
          c ≤ L.height ω n ^ b * ‖D ω v‖ := by
  intro D
  let x : ℝ := 2 - a
  obtain ⟨C, m, hC, hD⟩ := exists_uniform_heckeMultiplier_strip_of_line τ hτ L a (x - 6) (x + 6)
  let A := max C 1
  have hA : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hQ (ω : lcaAnnihilator L.period) (n : ℤ) : 1 ≤ L.height ω n := height_one_le L ω _
  have hvertical (ω : lcaAnnihilator L.period) (v : ℂ)
      (hv : v.re = -1 / 4 - a ∨ v.re = 2 - a) :
      1 ≤ A * L.height ω v.im ^ m * ‖D ω v‖ :=
    ((hD ω).2.2.2 v hv).trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C (1 : ℝ))
        (pow_nonneg (le_trans zero_le_one (height_one_le L ω _)) m)) (norm_nonneg _))
  obtain ⟨c, b, hc, hchoose⟩ := exists_halfWindow_of_polynomial_growth hA m
  have hex (ω : lcaAnnihilator L.period) (n : ℤ) :
      ∃ t ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2), ∀ σ ∈ Icc (x - 9 / 4) x,
        c / L.height ω n ^ b ≤ ‖D ω ⟨σ, t⟩‖ := by
    apply hchoose (D ω) x n (L.height ω n) (hQ ω n) (hD ω).1
    · intro v hv
      refine ((hD ω).2.2.1 v hv).trans ?_
      exact mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (le_trans zero_le_one (height_one_le L ω _))
          (height_le_add_abs_sub L ω _ _) m) (pow_nonneg (le_trans zero_le_one (height_one_le L ω _)) m) hA0.le
    · exact hvertical ω ⟨x, n⟩ (Or.inr rfl)
  choose t ht hhorizontal using hex
  let c' := min (c / 2 ^ b) (1 / (A * 2 ^ m))
  have hc' : 0 < c' := lt_min (by positivity) (by positivity)
  refine ⟨t, c', b + m, hc', ht, fun ω n v hv ↦ ?_⟩
  let Q := L.height ω n
  have hQ0 : 0 < Q := zero_lt_one.trans_le (hQ ω n)
  change c' ≤ Q ^ (b + m) * ‖D ω v‖
  rw [mul_comm]
  apply (div_le_iff₀ (pow_pos hQ0 (b + m))).mp
  have hhor (j : ℤ) (hj : |(j : ℝ) - (n : ℝ)| ≤ 1)
      (hr : v.re ∈ Icc (-1 / 4 - a) (2 - a)) (hi : v.im = t ω j) :
      c' / Q ^ (b + m) ≤ ‖D ω v‖ := by
    have hre : v.re ∈ Icc (x - 9 / 4) x := ⟨by dsimp [x]; linarith [hr.1], hr.2⟩
    have hv' : v = ⟨v.re, t ω j⟩ := Complex.ext rfl hi
    have hbase : L.height ω j ≤ 2 * Q := by
      have hh := height_le_add_abs_sub L ω (j : ℝ) (n : ℝ)
      linarith [hQ ω n]
    calc
      _ ≤ (c / 2 ^ b) / Q ^ b :=
        uniform_div_pow_le_div_pow hc'.le (min_le_left _ _) (hQ ω n) (Nat.le_add_right _ _)
      _ = c / (2 * Q) ^ b := by rw [div_div, mul_pow]
      _ ≤ c / L.height ω j ^ b :=
        div_le_div_of_nonneg_left hc.le (pow_pos (zero_lt_one.trans_le (hQ ω j)) _)
          (pow_le_pow_left₀ (le_trans zero_le_one (hQ ω j)) hbase b)
      _ ≤ ‖D ω v‖ := by simpa only [← hv'] using hhorizontal ω j v.re hre
  rcases mem_rectBoundary_iff.mp hv with ⟨hr, hi | hi⟩ | ⟨hi, hr⟩
  · exact hhor n (by simp) hr hi
  · exact hhor (n + 1) (by push_cast; simp) hr hi
  have hi' : |v.im - (n : ℝ)| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [(ht ω n).1, hi.1],
    by have h := (ht ω (n + 1)).2; push_cast at h; linarith [hi.2]⟩
  have hbase : L.height ω v.im ≤ 2 * Q := by
    have hh := height_le_add_abs_sub L ω v.im (n : ℝ)
    linarith [height_two_le L ω (n : ℝ)]
  have hpos : 0 < L.height ω v.im := zero_lt_one.trans_le (height_one_le L ω _)
  calc
    _ ≤ (1 / (A * 2 ^ m)) / Q ^ m :=
      uniform_div_pow_le_div_pow hc'.le (min_le_right _ _) (hQ ω n) (Nat.le_add_left _ _)
    _ = 1 / (A * (2 * Q) ^ m) := by rw [div_div, mul_pow, mul_assoc]
    _ ≤ 1 / (A * L.height ω v.im ^ m) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hbase m) hA0.le)
    _ ≤ ‖D ω v‖ := by rw [div_le_iff₀ (by positivity), mul_comm]; exact hvertical ω v hr

/-- Each free coordinate of the fixed level is a frequency of a norm-one flow.
Real-valued homomorphisms on the level's dual subgroup extend to the full
discrete dual, and dualizing the extension gives the flow. -/
private theorem exists_spectralLevel_coordinate_flow (i : Fin L.rank) :
    ∃ b : Multiplicative ℝ →ₜ* C𝔽,
      (∀ t, b t ∈ (ideleClassNorm F).ker) ∧
      ∀ ω : lcaAnnihilator L.period,
        ‖bruhatDirectionalDeriv b (fun g : C𝔽 ↦ (spectralSectionLift τ hτ ω.val g : ℂ)) 1‖ =
          |((L.coord ω).toAdd i : ℝ)| := by
  have : CompactSpace C₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_ideleClassNorm F).isCompact_preimage (isCompact_singleton (x := (1 : ℝ≥0ˣ))))
  have : LocallyCompactSpace C₁ := inferInstance
  let J := lcaAnnihilator L.period
  let g : J →* Multiplicative ℝ :=
    { toFun := fun ω ↦ Multiplicative.ofAdd (((L.coord ω).toAdd i : ℝ) / (2 * Real.pi))
      map_one' := by
        rw [map_one]
        change Multiplicative.ofAdd (((0 : ℤ) : ℝ) / (2 * Real.pi)) = 1
        simp
      map_mul' := fun ω η ↦ by
        simp only [map_mul, toAdd_mul, Pi.add_apply, Int.cast_add, add_div, ofAdd_add] }
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (MonoidHom.toAdditive J.subtype) Subtype.val_injective (MonoidHom.toAdditive g)
  let f : PontryaginDual C₁ →ₜ* Multiplicative ℝ :=
    ⟨AddMonoidHom.toMultiplicative v, continuous_of_discreteTopology⟩
  have hf (ω : J) : f ω.val = g ω := DFunLike.congr_fun hv (Additive.ofMul ω)
  let := oneParameterModule C₁
  obtain ⟨_, _, _, _, _, e, he⟩ := lcaTopologicalLie_dual (G := C₁)
  let b := e.symm (Additive.ofMul f)
  let b₁ : Multiplicative ℝ →ₜ* C₁ := b.toMul
  have hb₁ : e b = Additive.ofMul f := e.apply_symm_apply _
  let inc : C₁ →ₜ* C𝔽 := ⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩
  refine ⟨inc.comp b₁, fun t ↦ (b₁ t).property, fun ω ↦ ?_⟩
  let x : ℝ := (L.coord ω).toAdd i
  have hval (t : ℝ) :
      spectralSectionLift τ hτ ω.val (inc (b₁ (Multiplicative.ofAdd t))) = Circle.exp (x * t) := by
    have h := he b ω.val t
    rw [hb₁] at h
    change Real.fourierChar ((f ω.val).toAdd * t) = ω.val (b₁ (Multiplicative.ofAdd t)) at h
    rw [hf, Real.fourierChar_apply'] at h
    have hx : 2 * Real.pi * ((g ω).toAdd * t) = x * t := by
      change 2 * Real.pi * (x / (2 * Real.pi) * t) = x * t
      field_simp [Real.pi_ne_zero]
    rw [hx] at h
    exact (DFunLike.congr_fun ((spectralSectionLift_spec τ hτ).2.1 ω.val) _).trans h.symm
  have hfun : (fun t : ℝ ↦
      (spectralSectionLift τ hτ ω.val (1 * (inc.comp b₁) (Multiplicative.ofAdd t)) : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((x : ℂ) * Complex.I)) := by
    funext t
    rw [one_mul]
    change (spectralSectionLift τ hτ ω.val (inc (b₁ (Multiplicative.ofAdd t))) : ℂ) = _
    rw [hval, Circle.coe_exp]
    push_cast
    congr 1
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((x : ℂ) * Complex.I)))
      ((x : ℂ) * Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const ((x : ℂ) * Complex.I)).cexp
  rw [bruhatDirectionalDeriv, hfun, hd.deriv, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Integration by parts along the norm section and the coordinate flows gives joint
decay on every fixed strip. -/
private theorem spectralLevel_mellin_decay (φ : BruhatCompactSupport C𝔽) (W : ℝ) (m : ℕ) :
    ∃ K : ℝ, ∀ (ω : lcaAnnihilator L.period) (v : ℂ), |v.re| ≤ W →
      (1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)|) ^ m *
        ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (spectralSectionLift τ hτ ω.val) v g ∂μ𝔽‖ ≤ K := by
  classical
  choose b hb hbder using exists_spectralLevel_coordinate_flow τ hτ L
  let rad := τ.comp (positiveRealLogEquiv.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  obtain ⟨K₀, hK₀⟩ := bruhatCompactSupport_mellin_frequency_pow_le φ rad W 0
  obtain ⟨Kr, hKr⟩ := bruhatCompactSupport_mellin_frequency_pow_le φ rad W m
  choose Ka hKa using fun i ↦ bruhatCompactSupport_mellin_frequency_pow_le φ (b i) W m
  let K : Option (Fin L.rank) → ℝ := fun o ↦ o.elim Kr Ka
  refine ⟨((Fintype.card (Option (Fin L.rank)) : ℝ) + 1) ^ m * (K₀ + ∑ o, K o),
    fun ω v hv ↦ ?_⟩
  let ψ := spectralSectionLift τ hτ ω.val
  let x : Option (Fin L.rank) → ℝ := fun o ↦ o.elim ‖v‖ (fun i ↦ |((L.coord ω).toAdd i : ℝ)|)
  rw [show 1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)| = 1 + ∑ o, x o by
    simp only [x, Fintype.sum_option, Option.elim_none, Option.elim_some, add_assoc]]
  refine uniform_one_add_sum_pow_mul_le x (fun o ↦ ?_) m K (norm_nonneg _)
    (by simpa only [pow_zero, one_mul] using hK₀ ψ v hv) (fun o ↦ ?_)
  · cases o
    · exact norm_nonneg _
    · exact abs_nonneg _
  · cases o with
    | none =>
      have h := hKr ψ v hv
      rwa [bruhatDirectionalDeriv_ideleClassNormTwist_normSection τ hτ ψ
        ((spectralSectionLift_spec τ hτ).2.2 ω.val) v] at h
    | some i =>
      have h := hKa i ψ v hv
      rwa [bruhatDirectionalDeriv_ideleClassNormTwist_of_mem_ker (b i) (hb i) ψ v, hbder i ω] at h

/-- Points on the rectangle boundary lie in both closed coordinate intervals. -/
private theorem rectBoundary_mem_intervals {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    {v : ℂ} (hv : v ∈ rectBoundary x₁ x₂ y₁ y₂) :
    v.re ∈ Icc x₁ x₂ ∧ v.im ∈ Icc y₁ y₂ := by
  rcases mem_rectBoundary_iff.mp hv with ⟨hr, hi | hi⟩ | ⟨hi, hr | hr⟩
  · exact ⟨hr, by rw [hi]; exact left_mem_Icc.mpr hy⟩
  · exact ⟨hr, by rw [hi]; exact right_mem_Icc.mpr hy⟩
  · exact ⟨by rw [hr]; exact left_mem_Icc.mpr hx, hi⟩
  · exact ⟨by rw [hr]; exact right_mem_Icc.mpr hx, hi⟩

private theorem spectralWindow_bounds {t : ℤ → ℝ}
    (ht : ∀ n : ℤ, t n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) (n : ℤ) :
    (n : ℝ) ≤ t n ∧ t n < t (n + 1) ∧ t (n + 1) ≤ (n : ℝ) + 3 / 2 := by
  have hlo := (ht (n + 1)).1
  have hhi := (ht (n + 1)).2
  push_cast at hlo hhi
  exact ⟨(ht n).1, by linarith [(ht n).2], by linarith⟩

/-- Paper: Theorem 11.3.2.1, p. 599. On the same rectangles the full finite-factor
zero count is logarithmic, the reciprocal grows polynomially, and the test transform
decreases faster than every inverse power of the joint character and height parameter. -/
theorem spectralStripConvolution_exists_clusterBoundaryData (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g) :
    let D (ω : lcaAnnihilator L.period) := spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a
    ∃ (t : lcaAnnihilator L.period → ℤ → ℝ) (C : ℝ) (b : ℕ), 0 < C ∧
      (∀ (ω : lcaAnnihilator L.period) (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) ∧
      (∀ (ω : lcaAnnihilator L.period) (n : ℤ),
        ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
          1 ≤ C * L.height ω n ^ b * ‖D ω v‖) ∧
      (∀ (ω : lcaAnnihilator L.period) (n : ℤ) (S : Finset ℂ), (∀ z ∈ S,
        z.re ∈ Icc (-1 / 4 - a) (2 - a) ∧ z.im ∈ Icc (t ω n) (t ω (n + 1))) →
        ∑ z ∈ S, ((analyticOrderAt (D ω) z).toNat : ℝ) ≤ C * Real.log (L.height ω n)) ∧
      ∀ m : ℕ, ∃ K : ℝ, ∀ (ω : lcaAnnihilator L.period) (n : ℤ),
        ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
        L.height ω n ^ m * ‖∫ g : C𝔽, φ.val g *
          ideleClassNormTwist (spectralSectionLift τ hτ ω.val) v g ∂μ𝔽‖ ≤ K := by
  -- The integration-by-parts estimates apply to every Bruhat test on these modes.
  clear hφ
  intro D
  obtain ⟨t, c, b, hc, ht, hlow⟩ := exists_uniform_heckeMultiplier_rectBoundary τ hτ a L
  obtain ⟨C₀, hC₀, hcount⟩ := continuedCompletedHeckeL_closedBall_zeros_le_log_uniform τ hτ L
  let C := max c⁻¹ C₀
  have hC : 0 < C := hC₀.trans_le (le_max_right _ _)
  refine ⟨t, C, b, hC, ht, ?_, ?_, ?_⟩
  · intro ω n v hv
    calc
      1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ c⁻¹ * (L.height ω n ^ b * ‖D ω v‖) :=
        mul_le_mul_of_nonneg_left (hlow ω n v hv) (inv_nonneg.mpr hc.le)
      _ ≤ C * L.height ω n ^ b * ‖D ω v‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (pow_nonneg (zero_le_one.trans (height_one_le L ω _)) _) (norm_nonneg _))
  · classical
    intro ω n S hS
    let p : ℂ → ℂ := fun z ↦ (a : ℂ) + z
    have ha : Differentiable ℂ p := differentiable_id.const_add _
    have hp : Injective p := fun _ _ h ↦ add_left_cancel h
    have horder (z : ℂ) :
        analyticOrderAt (D ω) z =
        analyticOrderAt (spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) 0) (p z) := by
      have hg : HasDerivAt p 1 z := (hasDerivAt_id z).const_add (a : ℂ)
      have heq : D ω = spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) 0 ∘ p := by
        funext w
        simp [D, spectralFiniteHeckeFactor, p]
      rw [heq]
      exact analyticOrderAt_comp_of_deriv_ne_zero (ha.analyticAt z)
        (by rw [hg.deriv]; exact one_ne_zero)
    have hball : ∀ z ∈ S.image p, z ∈ Metric.closedBall (⟨2, (n : ℝ) + 1 / 4⟩ : ℂ) 6 := by
      intro _ hz
      obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hre, him⟩ := hS z hzS
      have hb := spectralWindow_bounds (ht ω) n
      rw [Metric.mem_closedBall, dist_eq_norm]
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simp only [p, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add]
      have h₁ : |a + z.re - 2| ≤ 9 / 4 :=
        abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
      have h₂ : |z.im - ((n : ℝ) + 1 / 4)| ≤ 5 / 4 :=
        abs_le.mpr ⟨by linarith [hb.1, him.1], by linarith [hb.2.2, him.2]⟩
      linarith
    simp_rw [horder]
    refine (Finset.sum_image (f := fun w : ℂ ↦
      ((analyticOrderAt (spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) 0) w).toNat :
        ℝ)) hp.injOn).symm.le.trans ?_
    exact (hcount ω n _ hball).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.log_nonneg (height_one_le L ω _)))
  · intro m
    let W : ℝ := |a| + 2
    obtain ⟨K, hK⟩ := spectralLevel_mellin_decay τ hτ L φ W m
    refine ⟨4 ^ m * K, fun ω n v hv ↦ ?_⟩
    have hb := spectralWindow_bounds (ht ω) n
    obtain ⟨hre, him⟩ := rectBoundary_mem_intervals (by linarith) hb.2.1.le hv
    have hW : |v.re| ≤ W :=
      abs_le.mpr ⟨by dsimp [W]; linarith [hre.1, le_abs_self a],
        by dsimp [W]; linarith [hre.2, neg_abs_le a]⟩
    have hi : |(n : ℝ) - v.im| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith [him.2, hb.2.2], by linarith [him.1, hb.1]⟩
    have hq : L.height ω n ≤ 4 * (1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)|) := by
      have hh := height_le_add_abs_sub L ω (n : ℝ) v.im
      dsimp only [SpectralLevelLattice.height] at hh ⊢
      linarith [Complex.abs_im_le_norm v, norm_nonneg v,
        Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg ((L.coord ω).toAdd i : ℝ))]
    calc
      _ ≤ (4 * (1 + ‖v‖ + ∑ i, |((L.coord ω).toAdd i : ℝ)|)) ^ m * _ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (height_one_le L ω _)) hq m)
          (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK ω v hW) (by positivity)

/-- A fixed-strip polynomial bound gives a divided-difference bound with one
additional polynomial in the vertical separation from the contour. -/
private theorem spectralFiniteFactor_dslope_bound {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {C Q W : ℝ} (hC : 0 ≤ C) (hQ : 1 ≤ Q) (p : ℕ) {v z : ℂ}
    (hv : |v.re| ≤ W) (hz : |z.re| ≤ W)
    (hup : ∀ w : ℂ, |w.re| ≤ W + 1 → ‖D w‖ ≤ C * (2 * Q + |w.im - v.im|) ^ p) :
    ‖dslope D v z‖ ≤ (2 * C * 3 ^ p) * Q ^ p * (1 + |z.im - v.im|) ^ p := by
  let R := 2 * C * (3 * Q) ^ p
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hvD : ‖D v‖ ≤ C * (2 * Q) ^ p := by simpa using hup v (by linarith)
  have hbound (y : ℂ) (habs : |y.re| ≤ W + 1) :
      ‖D y - D v‖ ≤ R * (1 + |y.im - v.im|) ^ p := by
    have hbase : 2 * Q + |y.im - v.im| ≤ (3 * Q) * (1 + |y.im - v.im|) := by
      nlinarith [abs_nonneg (y.im - v.im), mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg (y.im - v.im))]
    have h₁ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase p) hC
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Q)
        (by linarith [abs_nonneg (y.im - v.im), mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg (y.im - v.im))] :
          2 * Q ≤ 3 * Q * (1 + |y.im - v.im|)) p) hC
    dsimp only [R]
    calc
      _ ≤ C * (3 * Q * (1 + |y.im - v.im|)) ^ p + C * (3 * Q * (1 + |y.im - v.im|)) ^ p :=
        (norm_sub_le _ _).trans (add_le_add ((hup y habs).trans h₁) (hvD.trans h₂))
      _ = _ := by rw [mul_pow]; ring
  have hmain : ‖dslope D v z‖ ≤ R * (1 + |z.im - v.im|) ^ p := by
    by_cases h : z ∈ Metric.ball v 1
    · have hmap : MapsTo D (Metric.ball v 1) (Metric.closedBall (D v) R) := by
        intro y hy
        have hd : ‖y - v‖ < 1 := by simpa [dist_eq_norm] using hy
        have hre := (Complex.abs_re_le_norm (y - v)).trans_lt hd
        have him := (Complex.abs_im_le_norm (y - v)).trans_lt hd
        rw [Complex.sub_re] at hre
        rw [Complex.sub_im] at him
        have hW : |y.re| ≤ W + 1 := by
          have := (abs_sub_abs_le_abs_sub y.re v.re).trans hre.le
          linarith
        have hyD := hup y hW
        have h₁ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Q + |y.im - v.im|)
            (show 2 * Q + |y.im - v.im| ≤ 3 * Q by linarith) p) hC
        have h₂ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * Q) (show 2 * Q ≤ 3 * Q by linarith) p) hC
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (hyD.trans h₁) (hvD.trans h₂)).trans_eq (by
          dsimp only [R]; ring))
      have h₁ := Complex.norm_dslope_le_div_of_mapsTo_ball hD.differentiableOn hmap h
      exact (by simpa only [div_one] using h₁ : ‖dslope D v z‖ ≤ R).trans
        (le_mul_of_one_le_right hR (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))
    · have hdist : 1 ≤ ‖z - v‖ := by simpa [Metric.mem_ball, dist_eq_norm] using h
      have hne : z ≠ v := fun h₀ ↦ by rw [h₀, sub_self, norm_zero] at hdist; norm_num at hdist
      rw [dslope_of_ne D hne, slope_def_field, norm_div]
      exact (div_le_self (norm_nonneg _) hdist).trans (hbound z (by linarith))
  simpa only [R, mul_pow, mul_assoc] using hmain

/-- On every vertical strip the edition's multiplier has a bound by an inverse
quadratic in the Mellin variable, with arbitrarily rapid decay in the joint height. -/
private theorem spectralRectangleMultiplier_strip_bound (φ : BruhatCompactSupport C𝔽)
    (t : lcaAnnihilator L.period → ℤ → ℝ)
    (ht : ∀ (ω : lcaAnnihilator L.period) (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2))
    {B : ℝ} (hB : 0 < B) (b : ℕ)
    (hlow : ∀ ω (n : ℤ), ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
      1 ≤ B * L.height ω n ^ b * ‖spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a v‖)
    (hdec : ∀ m : ℕ, ∃ K : ℝ, ∀ ω (n : ℤ),
      ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
        L.height ω n ^ m * ‖nuclearityTestMellin (spectralSectionLift τ hτ ω.val) φ v‖ ≤ K)
    (β : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : lcaAnnihilator L.period) (n : ℤ) (z : ℂ), |z.re| ≤ β →
      ‖spectralStripRectangleMultiplier a (spectralSectionLift τ hτ ω.val) φ
        (t ω n) (t ω (n + 1)) z‖ ≤ C / (L.height ω n ^ m * (1 + z.im ^ 2)) := by
  let W := max (|a| + 2) β
  obtain ⟨A, p, hA, hD⟩ := exists_uniform_heckeMultiplier_strip_of_line τ hτ L a (-(W + 1)) (W + 1)
  obtain ⟨K, hK⟩ := hdec (m + b + p + 2)
  let G : ℝ := Real.exp ((2 * W) ^ 2) * (Real.exp 2 * ((p + 2).factorial : ℝ))
  let E : ℝ := G * (max K 1) * (2 * A * 3 ^ p) * B * 4
  have hE : 0 < E := by dsimp only [E, G]; positivity [le_max_right K (1 : ℝ)]
  refine ⟨((9 / 4 + 3 / 2) / Real.pi) * E, by positivity, fun ω n z hz ↦ ?_⟩
  let Q := L.height ω n
  have hQ := height_one_le L ω (n : ℝ)
  have hQ0 := zero_lt_one.trans_le hQ
  let ψ := spectralSectionLift τ hτ ω.val
  let D := spectralFiniteHeckeFactor ψ a
  let Φ := nuclearityTestMellin ψ φ
  let U : ℂ → ℂ := fun v ↦ Complex.exp ((z - v) ^ 2) * Φ v
  let x₁ := (-1 / 4 : ℝ) - a
  let x₂ := (2 : ℝ) - a
  have hx : x₁ ≤ x₂ := by dsimp only [x₁, x₂]; linarith
  have ht' := spectralWindow_bounds (ht ω) n
  have hBw : ∀ v ∈ rectBoundary x₁ x₂ (t ω n) (t ω (n + 1)),
      ‖U v * dslope D v z / D v‖ ≤ E / (Q ^ m * (1 + z.im ^ 2)) := by
    intro v hv
    obtain ⟨hr, hi⟩ := rectBoundary_mem_intervals hx ht'.2.1.le hv
    have hvW : |v.re| ≤ W := (abs_le.mpr ⟨by dsimp only [x₁] at hr; linarith [hr.1, le_abs_self a],
      by dsimp only [x₂] at hr; linarith [hr.2, neg_abs_le a]⟩ : |v.re| ≤ |a| + 2).trans (le_max_left _ _)
    have hzW : |z.re| ≤ W := hz.trans (le_max_right _ _)
    have hvin : |v.im - (n : ℝ)| ≤ 3 / 2 :=
      abs_le.mpr ⟨by linarith [hi.1, ht'.1], by linarith [hi.2, ht'.2.2]⟩
    have hvQ : L.height ω v.im ≤ 2 * Q := by
      have hh := height_le_add_abs_sub L ω v.im (n : ℝ)
      change L.height ω v.im ≤ 2 * L.height ω n
      linarith [height_two_le L ω (n : ℝ)]
    have hds := spectralFiniteFactor_dslope_bound (hD ω).1 hA.le hQ p hvW hzW fun w hw ↦ by
      have hwQ := (height_le_add_abs_sub L ω w.im v.im).trans (add_le_add_left hvQ _)
      exact ((hD ω).2.2.1 w (abs_le.mp hw)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((height_one_le L ω _).trans' zero_le_one) hwQ p) hA.le)
    have hPhi : ‖Φ v‖ ≤ max K 1 / Q ^ (m + b + p + 2) := by
      apply (le_div_iff₀ (pow_pos hQ0 _)).mpr
      rw [mul_comm]
      exact (hK ω n v hv).trans (le_max_left _ _)
    have hlow' := hlow ω n v hv
    have hDv : 0 < ‖D v‖ := by
      change 1 ≤ B * Q ^ b * ‖D v‖ at hlow'
      by_contra! h
      rw [le_antisymm h (norm_nonneg _), mul_zero] at hlow'
      norm_num at hlow'
    have hinv : ‖D v‖⁻¹ ≤ B * Q ^ b := by
      rw [inv_eq_one_div, div_le_iff₀ hDv]
      exact hlow'
    let r := |z.im - v.im|
    have hgauss :
        ‖Complex.exp ((z - v) ^ 2)‖ * (1 + r) ^ (p + 2) ≤ G := by
      have hxv : |z.re - v.re| ≤ 2 * W := by
        exact (abs_sub z.re v.re).trans ((add_le_add hzW hvW).trans_eq (two_mul W).symm)
      have hrsq := pow_le_pow_left₀ (abs_nonneg _) hxv 2
      have hexp : ‖Complex.exp ((z - v) ^ 2)‖ ≤ Real.exp ((2 * W) ^ 2) * Real.exp (-(z.im - v.im) ^ 2) := by
        rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
        simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im]
        have hsq : (z.re - v.re) ^ 2 ≤ (2 * W) ^ 2 := by simpa only [sq_abs] using hrsq
        nlinarith only [hsq]
      have hg := one_add_abs_pow_mul_exp_neg_sq_le (p + 2) (z.im - v.im) 0
      simp only [sub_zero, abs_zero, add_zero, one_pow, mul_one] at hg
      calc
        _ ≤ (Real.exp ((2 * W) ^ 2) * Real.exp (-(z.im - v.im) ^ 2)) * (1 + r) ^ (p + 2) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
        _ ≤ G := by
          dsimp only [G, r]
          rw [mul_assoc, mul_comm (Real.exp (-(z.im - v.im) ^ 2))]
          exact mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)
    have himv : 1 + |v.im| ≤ 2 * Q := by
      have h2 : 2 + |v.im| ≤ L.height ω v.im := by
        dsimp only [SpectralLevelLattice.height]
        linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
          abs_nonneg ((L.coord ω).toAdd i : ℝ))]
      linarith
    have hz2 : 1 + z.im ^ 2 ≤ (2 * Q) ^ 2 * (1 + r) ^ 2 := by
      have ht1 : 1 + |z.im| ≤ (2 * Q) * (1 + r) := by
        have ha := abs_add_le v.im (z.im - v.im)
        rw [show v.im + (z.im - v.im) = z.im by ring] at ha
        nlinarith [abs_nonneg (z.im - v.im), mul_nonneg (sub_nonneg.mpr hQ) (abs_nonneg (z.im - v.im))]
      rw [← mul_pow]
      refine (show 1 + z.im ^ 2 ≤ (1 + |z.im|) ^ 2 by nlinarith [sq_abs z.im, abs_nonneg z.im]).trans
        (pow_le_pow_left₀ (by positivity) ht1 2)
    rw [le_div_iff₀ (mul_pos (pow_pos hQ0 _) (by positivity)), show U v = _ from rfl, norm_div, norm_mul, norm_mul,
      div_eq_mul_inv, mul_left_comm _ (Q ^ m)]
    calc
      _ ≤ (‖Complex.exp ((z - v) ^ 2)‖ * (max K 1 / Q ^ (m + b + p + 2)) *
          ((2 * A * 3 ^ p) * Q ^ p * (1 + r) ^ p) * (B * Q ^ b)) *
            (Q ^ m * ((2 * Q) ^ 2 * (1 + r) ^ 2)) := by
        rw [mul_left_comm]
        gcongr
      _ = (‖Complex.exp ((z - v) ^ 2)‖ * (1 + r) ^ (p + 2)) *
          (max K 1 * (2 * A * 3 ^ p) * B * 4) := by
        have hpow : Q ^ (m + b + p + 2) = Q ^ m * Q ^ b * Q ^ p * Q ^ 2 := by
          simp only [pow_add]
        have hcancel : max K 1 / Q ^ (m + b + p + 2) *
            (Q ^ m * Q ^ b * Q ^ p * Q ^ 2) = max K 1 := by
          rw [← hpow, div_mul_cancel₀ _ (pow_ne_zero _ hQ0.ne')]
        calc
          _ = ‖Complex.exp ((z - v) ^ 2)‖ * (1 + r) ^ (p + 2) *
              (2 * A * 3 ^ p * B * 4) *
              (max K 1 / Q ^ (m + b + p + 2) * (Q ^ m * Q ^ b * Q ^ p * Q ^ 2)) := by
            rw [pow_add (1 + r), mul_pow 2 Q]
            ring
          _ = _ := by rw [hcancel]; ring
      _ ≤ G * (max K 1 * (2 * A * 3 ^ p) * B * 4) := by
        refine mul_le_mul_of_nonneg_right hgauss ?_
        have : 0 ≤ max K (1 : ℝ) := zero_le_one.trans (le_max_right _ _)
        positivity
      _ = E := by dsimp only [E]; ring
  have h := norm_rectInterpolant_le (u := z) hx ht'.2.1.le hBw
  change ‖rectInterpolant U D x₁ x₂ (t ω n) (t ω (n + 1)) z‖ ≤ _
  refine h.trans ?_
  have hlen : (x₂ - x₁ + (t ω (n + 1) - t ω n)) / Real.pi ≤ (9 / 4 + 3 / 2) / Real.pi :=
    div_le_div_of_nonneg_right (by dsimp only [x₂, x₁]; linarith [ht'.1, ht'.2.2]) Real.pi_pos.le
  have hden : 0 ≤ Q ^ m * (1 + z.im ^ 2) :=
    mul_nonneg (pow_nonneg hQ0.le _) (by positivity)
  calc
    _ ≤ ((9 / 4 + 3 / 2) / Real.pi) * (E / (Q ^ m * (1 + z.im ^ 2))) :=
      mul_le_mul_of_nonneg_right hlen (div_nonneg hE.le hden)
    _ = _ := (mul_div_assoc ..).symm

open scoped FourierTransform in
/-- Strip inversion yields one kernel for all strips. Fourier inversion on the
imaginary axis identifies the continuous kernels obtained at different widths. -/
private theorem exists_laplaceKernel_of_all_strip_bounds {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ β > (0 : ℝ), ∃ B : ℝ, ∀ z : ℂ, |z.re| ≤ β → ‖f z‖ ≤ B / (1 + z.im ^ 2)) :
    ∃ k : ℝ → ℂ, Continuous k ∧
      (∀ β > (0 : ℝ), ∀ B : ℝ, (∀ z : ℂ, |z.re| ≤ β → ‖f z‖ ≤ B / (1 + z.im ^ 2)) →
        ∀ y, ‖k y‖ ≤ B / 2 * Real.exp (-β * |y|)) ∧
      ∀ (z : ℂ) (q : ℕ),
        Integrable (fun y : ℝ ↦ k y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)) ∧
        (∫ y : ℝ, k y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)) = iteratedDeriv q f z := by
  obtain ⟨B₀, hB₀⟩ := hb 1 one_pos
  obtain ⟨k, hkc, hkb, hkm⟩ := exists_laplaceKernel_of_strip_bound hf one_pos hB₀
  have hline : Integrable (fun t : ℝ ↦ f ((t : ℂ) * Complex.I)) := by
    refine (integrable_inv_one_add_sq.const_mul B₀).mono'
      (hf.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    simpa [div_eq_mul_inv, Complex.mul_re, Complex.mul_im] using
      hB₀ ((t : ℂ) * Complex.I) (by simp [Complex.mul_re])
  have hscale : -2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hcommon : Integrable (fun t : ℝ ↦ f (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) :=
    (integrable_comp_mul_left_iff (fun t : ℝ ↦ f ((t : ℂ) * Complex.I)) hscale).2 hline
  have hUnique (k₁ k₂ : ℝ → ℂ)
      (hc₁ : Continuous k₁) (hc₂ : Continuous k₂)
      (hi₁ : Integrable k₁) (hi₂ : Integrable k₂)
      (h₁ : ∀ t : ℝ, (∫ y : ℝ, k₁ y * Complex.exp (((t : ℂ) * Complex.I) * y)) = f ((t : ℂ) * Complex.I))
      (h₂ : ∀ t : ℝ, (∫ y : ℝ, k₂ y * Complex.exp (((t : ℂ) * Complex.I) * y)) = f ((t : ℂ) * Complex.I)) :
      k₁ = k₂ := by
    have hFT (u : ℝ → ℂ)
        (h : ∀ t : ℝ, (∫ y : ℝ, u y * Complex.exp (((t : ℂ) * Complex.I) * y)) =
          f ((t : ℂ) * Complex.I)) :
        𝓕 u = fun t : ℝ ↦ f (((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      funext t
      rw [Real.fourier_real_eq_integral_exp_smul, ← h]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
      congr 2
      push_cast
      ring
    have e₁ := hFT k₁ h₁
    have e₂ := hFT k₂ h₂
    exact (hc₁.fourierInv_fourier_eq hi₁ (e₁ ▸ hcommon)).symm.trans
      ((congrArg _ (e₁.trans e₂.symm)).trans (hc₂.fourierInv_fourier_eq hi₂ (e₂ ▸ hcommon)))
  have hint (u : ℝ → ℂ) (huc : Continuous u) {β B : ℝ}
      (hβ : 0 < β) (hbound : ∀ y, ‖u y‖ ≤ B / 2 * Real.exp (-β * |y|)) :
      Integrable u := by
    have h := (integrable_abs_pow_mul_exp_neg_mul_abs hβ 0).const_mul (B / 2)
    refine h.mono' huc.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    simpa only [pow_zero, one_mul] using hbound y
  have hsame (β : ℝ) (hβ : 0 < β) (B : ℝ)
      (hB : ∀ z : ℂ, |z.re| ≤ β → ‖f z‖ ≤ B / (1 + z.im ^ 2)) :
      (∀ y, ‖k y‖ ≤ B / 2 * Real.exp (-β * |y|)) ∧ ∀ z : ℂ, |z.re| < β → ∀ q : ℕ,
        (∫ y : ℝ, k y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)) = iteratedDeriv q f z := by
    obtain ⟨j, hjc, hjb, hjm⟩ := exists_laplaceKernel_of_strip_bound hf hβ hB
    have he : k = j := hUnique k j hkc hjc (hint k hkc one_pos hkb) (hint j hjc hβ hjb)
      (fun t ↦ by
        have h := hkm ((t : ℂ) * Complex.I) (by simp [Complex.mul_re]) 0
        simpa only [pow_zero, mul_one, iteratedDeriv_zero] using h)
      (fun t ↦ by
        have h := hjm ((t : ℂ) * Complex.I) (by simpa [Complex.mul_re] using hβ) 0
        simpa only [pow_zero, mul_one, iteratedDeriv_zero] using h)
    exact he.symm ▸ ⟨hjb, hjm⟩
  refine ⟨k, hkc, fun β hβ B hB ↦ (hsame β hβ B hB).1, fun z q ↦ ?_⟩
  let β := |z.re| + 1
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨B, hB⟩ := hb β hβ
  obtain ⟨hkb', hkm'⟩ := hsame β hβ B hB
  have hmargin : 0 < β - |z.re| := by dsimp only [β]; linarith
  have hBnn : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hB 0 (by simpa using hβ.le))
    simpa using h
  refine ⟨((integrable_abs_pow_mul_exp_neg_mul_abs hmargin q).const_mul (B / 2)).mono'
    (by fun_prop) (.of_forall fun y ↦ ?_), hkm' z (by dsimp only [β]; linarith) q⟩
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have he : Real.exp (z.re * y) ≤ Real.exp (|z.re| * |y|) := by
    apply Real.exp_le_exp.mpr
    rw [← abs_mul]
    exact le_abs_self _
  calc
    _ ≤ (B / 2 * Real.exp (-β * |y|)) * (Real.exp (|z.re| * |y|) * |y| ^ q) :=
      mul_le_mul (hkb' y) (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [show -(β - |z.re|) * |y| = -β * |y| + |z.re| * |y| by ring, Real.exp_add]
      ring

/-- The class measure pushes forward under the log norm to a positive constant
times Lebesgue measure. -/
private theorem spectral_logNorm_map :
    ∃ c : ℝ≥0, c ≠ 0 ∧ Measure.map (logIdeleClassNorm F) μ𝔽 = c • (volume : Measure ℝ) := by
  let μ := μ𝔽
  let ν : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let : ν.IsHaarMeasure := by
    have : IsFiniteMeasureOnCompacts ν :=
      inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
    have : Measure.IsOpenPosMeasure ν :=
      inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure ℝ))
    have : ν.IsMulLeftInvariant :=
      ⟨fun t ↦ (measurePreserving_add_left (volume : Measure ℝ) t.toAdd).map_eq⟩
    constructor
  let e : ℝ≥0ˣ →ₜ* Multiplicative ℝ := positiveRealLogEquiv
  let m := e.comp (continuousIdeleClassNorm F)
  have hm : IsProperMap m := positiveRealLogEquiv.toHomeomorph.isProperMap.comp
    (isProperMap_ideleClassNorm F)
  obtain ⟨_, _, _, _, _, _, _, _, _, hsurj, _⟩ := ideleGroup_quotient.{_, 0} F
  have hsurj' : Surjective m := positiveRealLogEquiv.surjective.comp hsurj
  let : (μ.map m).IsHaarMeasure :=
    Measure.isHaarMeasure_map μ m.toMonoidHom hm.continuous hsurj' (isProperMap_iff_tendsto_cocompact.mp hm).2
  have he : (m : C𝔽 → ℝ) = logIdeleClassNorm F := funext fun g ↦ positiveRealLogEquiv_apply (ideleClassNorm F g)
  refine ⟨Measure.haarScalarFactor (μ.map m) ν,
    (Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map m) ν).ne', ?_⟩
  rw [← he]
  exact Measure.isMulLeftInvariant_eq_smul (μ.map m) ν

private theorem spectral_logNorm_continuous : Continuous (logIdeleClassNorm F) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (isProperMap_ideleClassNorm F).continuous)).log
    fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F g))).ne'

open Classical in
/-- Multiplying a radial kernel by the inverse angular character selects its
single Fourier–Mellin component. -/
private theorem spectral_lift_kernel_moments
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice_prev χ)
    (ω : PontryaginDual C₁) (r : ℝ → ℂ) (hr : Continuous r) {c : ℝ≥0} (hc : c ≠ 0)
    (hmap : Measure.map (logIdeleClassNorm F) μ𝔽 = c • (volume : Measure ℝ))
    (z : ℂ) (q : ℕ)
    (hint : Integrable (fun y : ℝ ↦ r y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q))) :
    let k := fun g : C𝔽 ↦ ((((χ ω)⁻¹ g : Circle) : ℂ)) * (((c : ℝ) : ℂ)⁻¹ * r (logIdeleClassNorm F g))
    ∀ η : PontryaginDual C₁,
      let f := fun g : C𝔽 ↦ k g * ideleClassNormTwist (χ η) z g * (logIdeleClassNorm F g : ℂ) ^ q
      Integrable f μ𝔽 ∧ (∫ g, f g ∂μ𝔽) = if η = ω then
        ∫ y : ℝ, r y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q) else 0 := by
  classical
  intro k η f
  let ψ := (χ ω)⁻¹ * χ η
  let f₀ : ℝ → ℂ := fun y ↦ r y * (Complex.exp (z * (y : ℂ)) * (y : ℂ) ^ q)
  let h := fun y : ℝ ↦ (((c : ℝ) : ℂ)⁻¹) * f₀ y
  let log := logIdeleClassNorm F
  have hhc : Continuous h := by dsimp only [h, f₀]; fun_prop
  have hint' : Integrable h (Measure.map log μ𝔽) := by
    rw [hmap]
    exact Integrable.smul_measure_nnreal (hint.const_mul _)
  have he (g : C𝔽) : f g = (ψ g : ℂ) * h (log g) := by
    have htw : ideleClassNormTwist (χ η) z g = (χ η g : ℂ) * Complex.exp (z * (log g : ℂ)) := by
      have hp : 0 < ((ideleClassNorm F g).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
      change (χ η g : ℂ) * ((((ideleClassNorm F g).val : ℝ) : ℂ) ^ z) = _
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
        ← Complex.ofReal_log hp.le, mul_comm _ z]
    change k g * ideleClassNormTwist (χ η) z g * (log g : ℂ) ^ q = _
    rw [htw]
    change ((((χ ω)⁻¹ g : Circle) : ℂ)) * (((c : ℝ) : ℂ)⁻¹ * r (log g)) * _ * _ =
      (((χ ω)⁻¹ g * χ η g : Circle) : ℂ) * h (log g)
    rw [Circle.coe_mul]
    dsimp only [h, f₀]
    ring
  have hlog := spectral_logNorm_continuous (F := F)
  have hfun : Integrable (h ∘ log) μ𝔽 :=
    (integrable_map_measure hhc.aestronglyMeasurable hlog.aemeasurable).mp hint'
  refine ⟨hfun.norm.mono' ?_ (.of_forall fun g ↦ ?_), ?_⟩
  · rw [show f = _ from funext he]
    exact ((continuous_subtype_val.comp ψ.continuous).mul (hhc.comp hlog)).aestronglyMeasurable
  · simp only [he, norm_mul, Circle.norm_coe, one_mul, Function.comp_apply, le_refl]
  · by_cases hη : η = ω
    · subst η
      rw [ite_eq_left rfl]
      have hψ : ψ = 1 := inv_mul_cancel _
      rw [show f = h ∘ log from funext fun g ↦ by simp [he, hψ]]
      change (∫ g : C𝔽, h (logIdeleClassNorm F g) ∂μ𝔽) = _
      rw [← integral_map hlog.aemeasurable hhc.aestronglyMeasurable, hmap,
        integral_smul_nnreal_measure, integral_const_mul]
      have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc)
      change (c : ℝ) • (((c : ℝ) : ℂ)⁻¹ * ∫ y, f₀ y) = _
      rw [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hc', one_mul]
    · rw [ite_eq_right hη]
      obtain ⟨u, hu⟩ : ∃ u : C₁, ψ u.val ≠ 1 := by
        by_contra! hn
        apply hη
        ext u : 1
        have h₁ := DFunLike.congr_fun (hχ ω) u
        have h₂ := DFunLike.congr_fun (hχ η) u
        change χ ω u.val = ω u at h₁
        change χ η u.val = η u at h₂
        have h := hn u
        change (χ ω u.val)⁻¹ * χ η u.val = 1 at h
        rw [h₁, h₂] at h
        exact (inv_mul_eq_one.mp h).symm
      have hlogu (g : C𝔽) : log (u.val * g) = log g := by
        change Real.log ((ideleClassNorm F (u.val * g)).val : ℝ) = _
        rw [map_mul, u.property, one_mul]
      have hfg (g : C𝔽) : f (u.val * g) = (ψ u.val : ℂ) * f g := by
        rw [he, he, hlogu, map_mul, Circle.coe_mul, mul_assoc]
      have h := integral_mul_left_eq_self (μ := μ𝔽) f u.val
      simp_rw [hfg, integral_const_mul] at h
      by_contra hn
      exact hu (Circle.ext ((mul_eq_right₀ hn).mp h))

/-- Exponential radial decay bounds the weighted integral that controls the
quotient operator norm. -/
private theorem spectral_lift_kernel_weight {α s : ℝ} (hα : 0 ≤ α)
    (ψ : PontryaginDual C𝔽) (r : ℝ → ℂ) (hr : Continuous r) {c : ℝ≥0} (hc : c ≠ 0)
    (hmap : Measure.map (logIdeleClassNorm F) μ𝔽 = c • (volume : Measure ℝ))
    {B : ℝ} (hb : ∀ y, ‖r y‖ ≤ B * Real.exp (-(α + 1) * |y|)) :
    let log := logIdeleClassNorm F
    let k := fun g : C𝔽 ↦ ((ψ⁻¹ g : Circle) : ℂ) * (((c : ℝ) : ℂ)⁻¹ * r (log g))
    let w := fun g : C𝔽 ↦ max (Real.exp (-α * log g)) (Real.exp (α * log g)) * (1 + |log g|) ^ (s / 2)
    Integrable (fun g ↦ ‖k g‖ * w g) μ𝔽 ∧
      (∫ g, ‖k g‖ * w g ∂μ𝔽) ≤ B * ∫ y : ℝ, (1 + |y|) ^ (s / 2) * Real.exp (-1 * |y|) := by
  intro log k w
  have hlog := spectral_logNorm_continuous (F := F)
  have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  let R : ℝ → ℝ := fun y ↦ ‖r y‖ *
    (max (Real.exp (-α * y)) (Real.exp (α * y)) * (1 + |y|) ^ (s / 2))
  let E : ℝ → ℝ := fun y ↦ (1 + |y|) ^ (s / 2) * Real.exp (-1 * |y|)
  have hRc : Continuous R := by
    dsimp only [R]
    exact (hr.norm.mul ((Continuous.max (by fun_prop) (by fun_prop)).mul
      ((continuous_const.add continuous_abs).rpow_const fun y ↦ Or.inl (by positivity : (0 : ℝ) < 1 + |y|).ne')))
  have hR0 (y : ℝ) : 0 ≤ R y := by dsimp only [R]; positivity
  have hE : Integrable E := integrable_one_add_abs_rpow_mul_exp_neg_mul_abs zero_lt_one _
  have hdom (y : ℝ) : R y ≤ B * E y := by
    have ha : max (Real.exp (-α * y)) (Real.exp (α * y)) = Real.exp (α * |y|) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy, max_eq_right (Real.exp_le_exp.mpr (by nlinarith))]
      · rw [abs_of_nonpos hy, max_eq_left (Real.exp_le_exp.mpr (by nlinarith))]
        congr 1
        ring
    dsimp only [R, E]
    rw [ha]
    calc
      _ ≤ (B * Real.exp (-(α + 1) * |y|)) * (Real.exp (α * |y|) * (1 + |y|) ^ (s / 2)) :=
        mul_le_mul_of_nonneg_right (hb y) (by positivity)
      _ = B * ((1 + |y|) ^ (s / 2) *
          (Real.exp (-(α + 1) * |y|) * Real.exp (α * |y|))) := by ring
      _ = _ := by
        rw [← Real.exp_add, show -(α + 1) * |y| + α * |y| = -1 * |y| by ring]
  have hRi : Integrable R := (hE.const_mul B).mono' hRc.aestronglyMeasurable (.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (hR0 y)]
    exact hdom y)
  have hv : (fun g : C𝔽 ↦ ‖k g‖ * w g) = fun g ↦ (c : ℝ)⁻¹ * R (log g) := by
    funext g
    dsimp only [k, w, R]
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hcpos.le, mul_assoc]
  rw [hv]
  have hmeas : AEStronglyMeasurable (fun y ↦ (c : ℝ)⁻¹ * R y) (Measure.map log μ𝔽) :=
    (continuous_const.mul hRc).aestronglyMeasurable
  refine ⟨(integrable_map_measure hmeas hlog.aemeasurable).mp ?_, ?_⟩
  · rw [hmap]
    exact Integrable.smul_measure_nnreal (hRi.const_mul _)
  · rw [← integral_map hlog.aemeasurable hmeas, hmap, integral_smul_nnreal_measure, integral_const_mul,
      NNReal.smul_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul, ← integral_const_mul]
    exact integral_mono hRi (hE.const_mul B) hdom

/-- Bochner integration of a strongly continuous action descends through a closed
invariant subspace and has the same norm bound on the quotient. -/
private theorem exists_quotient_convolution_of_integrable {G E : Type*}
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (μ : Measure G) (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    (ρ : G → E →L[ℂ] E) (hρ : ∀ v, Continuous (fun g ↦ ρ g v))
    (hpres : ∀ g v, v ∈ S → ρ g v ∈ S)
    (κ : G → ℂ) (hκ : AEStronglyMeasurable κ μ)
    (w : G → ℝ) (hw : ∀ g, ‖ρ g‖ ≤ w g)
    (hi : Integrable (fun g ↦ ‖κ g‖ * w g) μ) :
    ∃ A : (E ⧸ S) →L[ℂ] (E ⧸ S), ‖A‖ ≤ ∫ g, ‖κ g‖ * w g ∂μ ∧
      ∀ v, Integrable (fun g ↦ κ g • ρ g v) μ ∧
        A (S.mkQ v) = S.mkQ (∫ g, κ g • ρ g v ∂μ) := by
  let K := ∫ g, ‖κ g‖ * w g ∂μ
  have hK : 0 ≤ K := integral_nonneg fun g ↦ mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hw g))
  have hle (v : E) (g : G) : ‖κ g • ρ g v‖ ≤ ‖κ g‖ * w g * ‖v‖ := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((ρ g).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hw g) (norm_nonneg v))) (norm_nonneg _)
  have hI (v : E) : Integrable (fun g ↦ κ g • ρ g v) μ :=
    (hi.mul_const ‖v‖).mono' (hκ.smul (hρ v).aestronglyMeasurable) (.of_forall (hle v))
  have hlin : IsLinearMap ℂ (fun v : E ↦ ∫ g, κ g • ρ g v ∂μ) := by
    constructor
    · intro u v
      simp only [map_add, smul_add]
      exact integral_add (hI u) (hI v)
    · intro b u
      simp only [map_smul]
      rw [← integral_smul]
      exact integral_congr_ae (.of_forall fun g ↦ smul_comm _ _ _)
  let L : E →ₗ[ℂ] E := hlin.mk' _
  have hbound (v : E) : ‖L v‖ ≤ K * ‖v‖ := by
    change ‖L v‖ ≤ (∫ g, ‖κ g‖ * w g ∂μ) * ‖v‖
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hi.mul_const ‖v‖) (.of_forall (hle v))
  let B := L.mkContinuous K hbound
  have hker : S ≤ (S.mkQL.comp B).ker := by
    intro v hv
    apply (Submodule.Quotient.mk_eq_zero S).2
    have : CompleteSpace S := hS.completeSpace_coe
    change (∫ g, κ g • ρ g v ∂μ) ∈ S
    rw [← S.orthogonal_orthogonal]
    intro z hz
    change innerSL ℂ z (∫ g, κ g • ρ g v ∂μ) = 0
    rw [← (innerSL ℂ z).integral_comp_comm (hI v)]
    apply integral_eq_zero_of_ae
    exact .of_forall fun g ↦ (S.mem_orthogonal' z).mp hz _ (S.smul_mem _ (hpres g v hv))
  let A := S.liftQL (S.mkQL.comp B) hker
  have hA (v : E) : A (S.mkQ v) = S.mkQ (∫ g, κ g • ρ g v ∂μ) := by
    change S.liftQL (S.mkQL.comp B) hker (S.mkQ v) = _
    rw [Submodule.liftQL_apply]
    rfl
  refine ⟨A, A.opNorm_le_bound hK (fun v ↦ ?_), fun v ↦ ⟨hI v, hA v⟩⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hnorm⟩ := Submodule.Quotient.norm_mk_lt (S := S) v
    (div_pos hε (show 0 < K + 1 by positivity))
  calc
    ‖A v‖ = ‖S.mkQ (L u)‖ := by rw [← hu]; exact congrArg norm (hA u)
    _ ≤ ‖L u‖ := Submodule.Quotient.norm_mk_le S _
    _ ≤ K * (‖v‖ + ε / (K + 1)) :=
      (hbound u).trans (mul_le_mul_of_nonneg_left hnorm.le hK)
    _ = K * ‖v‖ + ε * (K / (K + 1)) := by ring
    _ ≤ _ := by
      have hscale : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith [mul_le_of_le_one_right hε.le hscale]

/-- A family of total functionals supported on a finite set of indices on the range
of an operator bounds its rank by the size of that set. -/
private theorem finite_rank_of_supported_coordinates {E J I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype I] (A : E →L[ℂ] E) (Λ : J → StrongDual ℂ E)
    (hΛ : Dense (Submodule.span ℂ (range Λ) : Set (StrongDual ℂ E))) (i : I → J)
    (hout : ∀ j ∉ range i, ∀ v, Λ j (A v) = 0) :
    FiniteDimensional ℂ A.toLinearMap.range ∧ Module.finrank ℂ A.toLinearMap.range ≤ Fintype.card I := by
  let P : A.toLinearMap.range →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi fun k ↦ (Λ (i k)).toLinearMap.comp (Submodule.subtype _)
  have hP : Injective P := by
    intro u v huv
    apply Subtype.ext
    have he : ContinuousLinearMap.apply ℂ ℂ (u : E) = ContinuousLinearMap.apply ℂ ℂ (v : E) := by
      apply ContinuousLinearMap.ext_on hΛ
      rintro _ ⟨j, rfl⟩
      change Λ j u.val = Λ j v.val
      by_cases h : j ∈ range i
      · obtain ⟨k, rfl⟩ := h
        exact congrFun huv k
      · obtain ⟨x, hx⟩ := u.property
        obtain ⟨y, hy⟩ := v.property
        rw [← hx, ← hy]
        exact (hout j h x).trans (hout j h y).symm
    exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun f ↦ DFunLike.congr_fun he f
  exact ⟨FiniteDimensional.of_injective P hP, (LinearMap.finrank_le_finrank_of_injective hP).trans_eq
    (Module.finrank_fintype_fun_eq_card ℂ)⟩

/-- The trace norm of a finite-rank operator is bounded by its rank times its
operator norm. The approximation numbers vanish from the rank onward. -/
private theorem traceNorm_le_finrank_mul_opNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : nuclearEndomorphisms E)
    (hd : FiniteDimensional ℂ T.val.toLinearMap.range) :
    0 ≤ traceNorm T ∧ traceNorm T ≤ (Module.finrank ℂ T.val.toLinearMap.range : ℝ) * ‖T.val‖ := by
  have ht := schattenNorm_one_eq_traceNorm T
  simp only [schattenNorm, Real.rpow_one, div_one] at ht
  have hlow (k : ℕ) : ∀ r ∈ {r | ∃ S : E →L[ℂ] E,
      Module.rank ℂ S.toLinearMap.range ≤ (k : Cardinal) ∧ r = ‖S - T.val‖}, 0 ≤ r :=
    fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hpos (k : ℕ) : 0 ≤ approximationNumber T.val k := by
    exact le_csInf ⟨‖T.val‖, 0, by simp⟩ (hlow k)
  have hle (k : ℕ) : approximationNumber T.val k ≤ ‖T.val‖ :=
    (csInf_le ⟨0, hlow k⟩ ⟨0, by simp, rfl⟩).trans_eq (by simp)
  let n := Module.finrank ℂ T.val.toLinearMap.range
  have hz (k : ℕ) (hk : k ∉ Finset.range n) : approximationNumber T.val k = 0 := by
    have hnk : n ≤ k := Nat.le_of_not_gt (Finset.mem_range.not.mp hk)
    have hr : Module.rank ℂ T.val.toLinearMap.range ≤ (k : Cardinal) := by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast hnk
    exact le_antisymm ((csInf_le ⟨0, hlow k⟩ ⟨T.val, hr, rfl⟩).trans_eq (by simp)) (hpos k)
  rw [← ht, tsum_eq_sum hz]
  exact ⟨Finset.sum_nonneg (fun k _ ↦ hpos k), (Finset.sum_le_sum fun k _ ↦ hle k).trans_eq (by simp [n])⟩

section KernelJets

variable {α s : ℝ}

local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "W" =>
  CompactIntervalSobolev μ𝔽 (fun g : C𝔽 ↦ Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s
local notation "Θ(" a ", " hI ", " hs ")" => globalThetaSobolev_prev F a hI hs
local notation "Q(" a ", " hI ", " hs ")" => spectralSobolevQuotient F a hI hs
local notation "stripI(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "logNorm" => logIdeleClassNorm F
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2

-- Translation gives the binomial formula for logarithmic Mellin moments.
private theorem spectral_kernel_translated_moments (η : PontryaginDual C𝔽) (b t : ℝ)
    (m : ℕ) (v : W)
    (hint : ∀ i ≤ m, Integrable (fun x ↦ v x * spectralZeroJet (F := F) η b t i x) μ𝔽)
    (g : C𝔽) :
    ∫ y : C𝔽, (v : C𝔽 → ℂ) (g⁻¹ * y) * spectralZeroJet (F := F) η b t m y ∂μ𝔽 =
      ∑ i : Fin (m + 1), (ideleClassNormTwist (F := F) η (shift(b, t)) g *
        (logNorm g : ℂ) ^ (m - i.val) * (m.choose i.val : ℂ)) *
        ∫ y, v y * spectralZeroJet (F := F) η b t i.val y ∂μ𝔽 := by
  let T := ideleClassNormTwist (F := F) η ((b : ℂ) + (t : ℂ) * Complex.I)
  let L (y : C𝔽) : ℂ := logNorm y
  let c (i : ℕ) := T g * L g ^ (m - i) * (m.choose i : ℂ)
  have hlog (y : C𝔽) : L (g * y) = L y + L g := by
    dsimp only [L, logIdeleClassNorm]
    rw [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul
      (NNReal.coe_ne_zero.2 (ideleClassNorm F g).ne_zero)
      (NNReal.coe_ne_zero.2 (ideleClassNorm F y).ne_zero), Complex.ofReal_add, add_comm]
  have hsum (y : C𝔽) : v y * spectralZeroJet (F := F) η b t m (g * y) =
      ∑ i ∈ Finset.range (m + 1), c i * (v y * spectralZeroJet (F := F) η b t i y) := by
    change v y * (T (g * y) * L (g * y) ^ m) = _
    rw [map_mul, hlog, add_pow]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change v y * (T g * T y * (L y ^ i * L g ^ (m - i) * (m.choose i : ℂ))) =
      (T g * L g ^ (m - i) * (m.choose i : ℂ)) * (v y * (T y * L y ^ i))
    ring
  let J := spectralZeroJet (F := F) η b t m
  let H (y : C𝔽) := v (g⁻¹ * y) * J y
  calc
    _ = ∫ y, H y ∂μ𝔽 := rfl
    _ = ∫ y, H (g * y) ∂μ𝔽 := (integral_mul_left_eq_self H g).symm
    _ = ∫ y, v y * J (g * y) ∂μ𝔽 := by simp only [H, inv_mul_cancel_left]
    _ = _ := by
      simp_rw [show ∀ y, v y * J (g * y) = _ from hsum]
      rw [integral_finsetSum _ fun i hi ↦ (hint i (Finset.mem_range_succ_iff.mp hi)).const_mul (c i)]
      simp_rw [integral_const_mul]
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ c i * ∫ y, v y * spectralZeroJet (F := F) η b t i y ∂μ𝔽) _).symm

-- A retained quotient jet evaluates by the corresponding unweighted Mellin moment.
private theorem spectral_kernel_jet_eval (a : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (j : SpectralStripJetIndex χ a α s) (f : StrongDual ℂ Q(a, stripI(hα), hs))
    (hf : spectralSobolevDualEmbedding F a (stripI(hα)) hs f = (spectralStripJet_memLp χ hα hs j).toLp (raw(χ, j))) (v : W) :
    Integrable (fun y ↦ v y * raw(χ, j) y) μ𝔽 ∧
      f ((Θ(a, stripI(hα), hs)).mkQL v) = ∫ y, v y * raw(χ, j) y ∂μ𝔽 := by
  let w (g : C𝔽) := intervalSobolevDensity (-α) α s (logNorm g)
  have hw : Measurable w := by
    have hD : Continuous (intervalSobolevDensity (-α) α s) := by
      unfold intervalSobolevDensity
      fun_prop
    exact hD.measurable.comp (spectral_logNorm_continuous (F := F)).measurable
  have habs : μ𝔽 ≪ (μ𝔽).withDensity (fun g ↦ ENNReal.ofReal (w g)⁻¹) := by
    refine withDensity_absolutelyContinuous' hw.inv.ennreal_ofReal.aemeasurable
      (.of_forall fun g ↦ ?_)
    refine ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ?_)
    exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hae : (spectralSobolevDualEmbedding F a (stripI(hα)) hs f : C𝔽 → ℂ) =ᵐ[μ𝔽] raw(χ, j) := by
    rw [hf]
    exact habs.ae_le (MemLp.coeFn_toLp _)
  let D := spectralSobolevDualEmbedding F a (stripI(hα)) hs f
  have he := spectralSobolevPairing_dual (stripI(hα)) hs (f.comp ((Θ(a, stripI(hα), hs)).mkQL)) v
  change Integrable (fun y ↦ v y * D y) μ𝔽 ∧
      f ((Θ(a, stripI(hα), hs)).mkQL v) = ∫ y, v y * spectralSobolevDualEmbedding F a (stripI(hα)) hs f y ∂μ𝔽 at he
  have hEq := hae.mono fun y hy ↦ congrArg (v y * ·) hy
  exact ⟨he.1.congr hEq, he.2.trans (integral_congr_ae hEq)⟩

/-- Vanishing of the multiplier's lower moments forces the corresponding
quotient coordinate of the kernel action to vanish. -/
private theorem spectral_kernel_kills_jet (a : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (Λ : SpectralStripJetIndex χ a α s → StrongDual ℂ Q(a, stripI(hα), hs))
    (hΛ : ∀ j, spectralSobolevDualEmbedding F a (stripI(hα)) hs (Λ j) =
      (spectralStripJet_memLp χ hα hs j).toLp (raw(χ, j)))
    (κ : C𝔽 → ℂ) (A : Q(a, stripI(hα), hs) →L[ℂ] Q(a, stripI(hα), hs))
    (hA : ∀ v : W,
      let S := Θ(a, stripI(hα), hs)
      let f := fun g : C𝔽 ↦ κ g • hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs g v
      Integrable f μ𝔽 ∧ A (S.mkQ v) = S.mkQ (∫ g, f g ∂μ𝔽))
    (j : SpectralStripJetIndex χ a α s)
    (hm : ∀ q ≤ j.val.2.2.2,
      let f := fun g : C𝔽 ↦ κ g * ideleClassNormTwist (χ j.val.1) (shift(j.val.2.1, j.val.2.2.1)) g *
        (logNorm g : ℂ) ^ q
      Integrable f μ𝔽 ∧ (∫ g, f g ∂μ𝔽) = 0) :
    ∀ u, Λ j (A u) = 0 := by
  let S := Θ(a, stripI(hα), hs)
  let ρ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs
  intro u
  obtain ⟨v, rfl⟩ := S.mkQ_surjective u
  let m := j.val.2.2.2
  let J (i : ℕ) := spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 i
  let η := ideleClassNormTwist (χ j.val.1) (shift(j.val.2.1, j.val.2.2.1))
  let ℓ := (Λ j).comp S.mkQL
  have heval (k : SpectralStripJetIndex χ a α s) (v' : W) :=
    spectral_kernel_jet_eval a hα hs χ k (Λ k) (hΛ k) v'
  have hint (i : ℕ) (hi : i ≤ m) : Integrable (fun y ↦ v y * J i y) μ𝔽 := by
    let k : SpectralStripJetIndex χ a α s :=
      ⟨(j.val.1, j.val.2.1, j.val.2.2.1, i), hi.trans_lt j.property⟩
    exact (heval k v).1
  let Y (i : Fin (m + 1)) : ℂ := (m.choose i.val : ℂ) * ∫ y : C𝔽, v y * J i.val y ∂μ𝔽
  let M (i : Fin (m + 1)) (g : C𝔽) := κ g * η g * (logNorm g : ℂ) ^ (m - i.val)
  have hpoint (g : C𝔽) : ℓ (κ g • ρ g v) = ∑ i : Fin (m + 1), M i g * Y i := by
    have hρ := hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs g v
    have heq := integral_congr_ae (hρ.mono fun y hy ↦ congrArg (· * J m y) hy)
    have htrans := spectral_kernel_translated_moments (α := α) (s := s)
      (χ j.val.1) j.val.2.1 j.val.2.2.1 m v hint g
    rw [map_smul, smul_eq_mul]
    change κ g * Λ j (S.mkQL (ρ g v)) = _
    have he := (heval j (ρ g v)).2
    rw [he, heq, htrans, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [M, Y, η, J]
    ring
  rw [(hA v).2]
  change ℓ (∫ g, κ g • ρ g v ∂μ𝔽) = 0
  rw [← ℓ.integral_comp_comm (hA v).1, integral_congr_ae (.of_forall hpoint),
    integral_finsetSum _ (fun i _ ↦ ((hm (m - i.val) (Nat.sub_le _ _)).1).mul_const _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_mul_const, show (∫ g, M i g ∂μ𝔽) = 0 from (hm _ (Nat.sub_le _ _)).2, zero_mul]

end KernelJets


/-- The completed Hecke zeros lie strictly between the real parts of the two
contour sides in the original Mellin coordinate. -/
private theorem completedHeckeL_zero_re_mem (ψ : PontryaginDual C𝔽) {w : ℂ}
    (hw : 0 < meromorphicOrderAt (continuedCompletedHeckeL ψ) w) :
    w.re ∈ Ioo (-1 / 4) 2 := by
  obtain ⟨hψ, heψ⟩ := continuedCompletedHeckeL_spec ψ
  have hr : w.re < 2 := by
    by_contra! h
    have h' := completedHeckeL_continuation_zeros ψ _ hψ heψ (by linarith) hw
    linarith
  refine ⟨?_, hr⟩
  by_contra! h
  obtain ⟨hψ', heψ'⟩ := continuedCompletedHeckeL_spec ψ⁻¹
  obtain ⟨ε, hε, hε₀, heq⟩ := completedHeckeL_continuation_functionalEquation ψ _ _
    hψ heψ hψ' heψ'
  let reff : ℂ → ℂ := fun z ↦ 1 - z
  have hd : HasDerivAt reff (-1) w := by
    exact (hasDerivAt_id w).const_sub (1 : ℂ)
  have ha : Differentiable ℂ reff := (differentiable_const (1 : ℂ)).sub differentiable_id
  have hreflect : meromorphicOrderAt (continuedCompletedHeckeL ψ⁻¹) (1 - w) =
      meromorphicOrderAt (continuedCompletedHeckeL ψ) w := by
    change meromorphicOrderAt (continuedCompletedHeckeL ψ⁻¹) (reff w) = _
    rw [← meromorphicOrderAt_comp_of_deriv_ne_zero (g := reff) (ha.analyticAt w)
      (by rw [hd.deriv]; exact neg_ne_zero.mpr one_ne_zero)]
    rw [show continuedCompletedHeckeL ψ⁻¹ ∘ reff = ε * continuedCompletedHeckeL ψ from funext heq]
    exact meromorphicOrderAt_mul_of_ne_zero (hε.analyticAt w) (hε₀ w)
  have hh : 1 < (1 - w).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h' := completedHeckeL_continuation_zeros ψ⁻¹ _ hψ' heψ'
    ((zero_lt_one : (0 : ℝ) < 1).trans hh) (hreflect.symm ▸ hw)
  exact hh.not_gt h'

private theorem finite_spectralWindow_zeros (a : ℝ) (α : ℝ)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (ω : PontryaginDual C₁) (lo hi : ℝ) :
    {z : ℂ | z.re ∈ Icc (-α) α ∧ z.im ∈ Ioo lo hi ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) ((a : ℂ) + z)}.Finite := by
  let Z := {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-α) α ∧
    0 < meromorphicOrderAt (continuedCompletedHeckeL (χ z.1))
      (((a + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)}
  have hfin : {z : Z | z.val.1 = ω ∧ lo ≤ z.val.2.2 ∧ z.val.2.2 < hi}.Finite :=
    spectralStripComponent_finite_window a χ ω lo hi
  refine (hfin.image (fun z : Z ↦ (⟨z.val.2.1, z.val.2.2⟩ : ℂ))).subset ?_
  intro z hz
  have hshift : (((a + z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) = (a : ℂ) + z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  refine ⟨⟨(ω, z.re, z.im), hz.1, ?_⟩, ⟨rfl, hz.2.1.1.le, hz.2.1.2⟩, Complex.ext rfl rfl⟩
  rw [hshift]
  exact hz.2.2

private theorem spectralStripMultiplicity_le_order (α s x : ℝ) (r : ℕ) :
    spectralStripMultiplicity α s x r ≤ r := by
  unfold spectralStripMultiplicity spectralBoundaryMultiplicity
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
  · exact Nat.zero_le _

/-- At a fixed level there are polynomially many characters of bounded lattice
norm. Each coordinate lies in an integer interval and each fiber has the size
of the finite kernel. -/
private theorem spectralLevel_coord_count (L : SpectralLevelLattice F) :
    ∃ C : ℕ, ∀ T : ℕ, {ω ∈ (univ : Set (lcaAnnihilator L.period)) |
      1 + ∑ i, |((L.coord ω).toAdd i : ℝ)| ≤ (T : ℝ)}.encard ≤
        ((C * (T + 1) ^ L.rank : ℕ) : ℕ∞) := by
  classical
  let := L.finiteKer
  let : Fintype L.coord.ker := Fintype.ofFinite _
  refine ⟨Fintype.card L.coord.ker * 2 ^ L.rank, fun T ↦ ?_⟩
  let S := {ω ∈ (univ : Set (lcaAnnihilator L.period)) |
      1 + ∑ i, |((L.coord ω).toAdd i : ℝ)| ≤ (T : ℝ)}
  let V := Finset.Icc (-(T : ℤ)) T
  let pick := Function.surjInv L.onto
  have hp (x) : L.coord (pick x) = x := Function.rightInverse_surjInv L.onto x
  let coordBox : S → L.coord.ker × (Fin L.rank → V) := fun ω ↦
    ⟨⟨ω.val / pick (L.coord ω.val), by rw [MonoidHom.mem_ker, map_div, hp, div_self']⟩,
      fun i ↦ ⟨(L.coord ω.val).toAdd i, by
        have h1 := Finset.single_le_sum (f := fun i ↦ |((L.coord ω.val).toAdd i : ℝ)|)
          (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h2 : 1 + ∑ i, |((L.coord ω.val).toAdd i : ℝ)| ≤ T := ω.property.2
        have h3 : |((L.coord ω.val).toAdd i : ℝ)| ≤ T := by linarith
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast (abs_le.mp h3).1, by exact_mod_cast (abs_le.mp h3).2⟩⟩⟩
  have hinj : Injective coordBox := by
    intro u v h
    have hco : L.coord u.val = L.coord v.val := by
      exact congrArg Multiplicative.ofAdd (funext fun i ↦
        congrArg (fun e : L.coord.ker × (Fin L.rank → V) ↦ (e.2 i).val) h)
    have hker := congrArg (fun e : L.coord.ker × (Fin L.rank → V) ↦ e.1.val) h
    change u.val / pick (L.coord u.val) = v.val / pick (L.coord v.val) at hker
    rw [hco] at hker
    exact Subtype.ext (div_left_injective hker)
  have hV : V.card = 2 * T + 1 := by dsimp [V]; rw [Int.card_Icc]; omega
  have h := ENat.card_le_card_of_injective hinj
  have hcard : ENat.card (L.coord.ker × (Fin L.rank → V)) =
      (Fintype.card (L.coord.ker × (Fin L.rank → V)) : ℕ∞) := ENat.card_eq_coe_fintype_card
  rw [hcard, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, hV] at h
  apply h.trans
  apply Nat.cast_le.mpr
  calc
    _ ≤ Fintype.card L.coord.ker * (2 * (T + 1)) ^ L.rank := by gcongr; omega
    _ = _ := by rw [mul_pow, mul_assoc]

section RectangleBlocks

variable {α s : ℝ}

local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "W" =>
  CompactIntervalSobolev μ𝔽 (fun g : C𝔽 ↦ Real.log ((ideleClassNorm F g).val : ℝ)) (-α) α s
local notation "Θ(" a ", " hI ", " hs ")" => globalThetaSobolev_prev F a hI hs
local notation "Q(" a ", " hI ", " hs ")" => spectralSobolevQuotient F a hI hs
local notation "stripI(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "logNorm" => logIdeleClassNorm F

private theorem exists_spectral_rectangle_operator (a : ℝ) (hα : 0 ≤ α) (hs : 0 ≤ s) (κ : C𝔽 → ℂ)
    (hκ : AEStronglyMeasurable κ μ𝔽)
    (hi : Integrable (fun g : C𝔽 ↦ ‖κ g‖ *
      (max (Real.exp (-α * logNorm g)) (Real.exp (α * logNorm g)) * (1 + |logNorm g|) ^ (s / 2))) μ𝔽) :
    ∃ A : Q(a, stripI(hα), hs) →L[ℂ] Q(a, stripI(hα), hs),
      ‖A‖ ≤ (∫ g : C𝔽, ‖κ g‖ *
        (max (Real.exp (-α * logNorm g)) (Real.exp (α * logNorm g)) * (1 + |logNorm g|) ^ (s / 2)) ∂μ𝔽) ∧
      ∀ v : W,
        let S := Θ(a, stripI(hα), hs)
        let f := fun g : C𝔽 ↦ κ g • hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs g v
        Integrable f μ𝔽 ∧ A (S.mkQ v) = S.mkQ (∫ g, f g ∂μ𝔽) := by
  let S := Θ(a, stripI(hα), hs)
  let ρ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs
  have hρ (v : W) : Continuous (fun g ↦ ρ g v) :=
    (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs).choose_spec.2.comp
      (Continuous.prodMk_left v)
  exact exists_quotient_convolution_of_integrable μ𝔽 S (Submodule.isClosed_topologicalClosure _)
    (fun g ↦ ρ g) hρ (globalThetaSobolev_prev_translation_mem a (stripI(hα)) hs) κ hκ _
    (norm_hardySobolevTranslation_le μ𝔽 m𝔽 (-α) α s (stripI(hα)) hs) hi

open Classical in
/-- All retained jets outside the selected character and window annihilate
the block, giving a finite-dimensional range with the multiplicity bound. -/
private theorem spectral_rectangle_operator_rank (a : ℝ) (hα : 0 < α) (hs : 0 ≤ s)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice τ χ)
    (ω : PontryaginDual C₁) (lo hi : ℝ) (φ : BruhatCompactSupport C𝔽)
    (Z : Finset ℂ)
    (hZ : ∀ z : ℂ, z ∈ Z ↔ z.re ∈ Icc (-α) α ∧ z.im ∈ Ioo lo hi ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) ((a : ℂ) + z))
    (κ : C𝔽 → ℂ) (A : Q(a, stripI(hα.le), hs) →L[ℂ] Q(a, stripI(hα.le), hs))
    (hA : ∀ v : W,
      let S := Θ(a, stripI(hα.le), hs)
      let f := fun g : C𝔽 ↦ κ g • hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (stripI(hα.le)) hs g v
      Integrable f μ𝔽 ∧ A (S.mkQ v) = S.mkQ (∫ g, f g ∂μ𝔽))
    (hjet : ∀ (z : ℂ) (q : ℕ), q <
        (meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) ((a : ℂ) + z)).untop₀.toNat →
      ¬ (z.re ∈ Ioo (-1 / 4 - a) (2 - a) ∧ z.im ∈ Ioo lo hi) →
      iteratedDeriv q (spectralStripRectangleMultiplier a (χ ω) φ lo hi) z = 0)
    (hκ : ∀ (η : PontryaginDual C₁) (z : ℂ) (q : ℕ),
      let f := fun g : C𝔽 ↦ κ g * ideleClassNormTwist (χ η) z g * (logNorm g : ℂ) ^ q
      Integrable f μ𝔽 ∧ (∫ g, f g ∂μ𝔽) = if η = ω then
        iteratedDeriv q (spectralStripRectangleMultiplier a (χ ω) φ lo hi) z else 0) :
    FiniteDimensional ℂ A.toLinearMap.range ∧ Module.finrank ℂ A.toLinearMap.range ≤
      ∑ z ∈ Z, spectralStripMultiplicity α s z.re
        (meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) ((a : ℂ) + z)).untop₀.toNat := by
  obtain ⟨_, x, Λ, hB, hΛ⟩ := spectralStripMarkushevichBasis_prev (a := a) χ hχ hα.le hs
  let N (z : ℂ) := spectralStripMultiplicity α s z.re
    (meromorphicOrderAt (continuedCompletedHeckeL (χ ω)) ((a : ℂ) + z)).untop₀.toNat
  let I := (z : ↥Z) × Fin (N z.val)
  have hshift (z : ℂ) : shift(a + z.re, z.im) = (a : ℂ) + z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  let ii (p : I) : SpectralStripJetIndex χ a α s :=
    ⟨(ω, p.1.val.re, p.1.val.im, p.2.val), by
      have h := p.2.isLt
      dsimp only [N] at h
      simpa only [hshift] using h⟩
  have hout (j : SpectralStripJetIndex χ a α s) (hj : j ∉ range ii) :
      ∀ u, Λ j (A u) = 0 := by
    apply spectral_kernel_kills_jet a hα.le hs χ Λ hΛ κ A hA j
    intro q hq
    let z := shift(j.val.2.1, j.val.2.2.1)
    have hre : z.re = j.val.2.1 := by simp [z, Complex.mul_re]
    have him : z.im = j.val.2.2.1 := by simp [z, Complex.mul_im]
    have hsz : shift(a + j.val.2.1, j.val.2.2.1) = (a : ℂ) + z := by
      rw [← hshift z, hre, him]
    obtain ⟨hi, he⟩ := hκ j.val.1 z q
    refine ⟨hi, he.trans ?_⟩
    by_cases hω : j.val.1 = ω
    · rw [ite_eq_left hω]
      have hm := j.property
      change j.val.2.2.2 < spectralStripMultiplicity α s j.val.2.1
        (meromorphicOrderAt (continuedCompletedHeckeL (χ j.val.1))
          (shift(a + j.val.2.1, j.val.2.2.1))).untop₀.toNat at hm
      rw [hω, hsz] at hm
      exact hjet z q ((hq.trans_lt hm).trans_le (spectralStripMultiplicity_le_order ..)) (fun hz ↦ by
        obtain ⟨hstrip, hzero⟩ := j.mem_strip_order_pos hα.le
        rw [hω, hsz] at hzero
        have hzZ : z ∈ Z := (hZ z).2 ⟨hre ▸ hstrip, hz.2, hzero⟩
        have hi' : j.val.2.2.2 < N z := by simpa only [N, hre] using hm
        apply hj
        refine ⟨⟨⟨z, hzZ⟩, ⟨j.val.2.2.2, hi'⟩⟩, Subtype.ext ?_⟩
        change (ω, z.re, z.im, j.val.2.2.2) = j.val
        rw [hre, him, ← hω])
    · exact ite_eq_right hω
  obtain ⟨hfin, hcard⟩ := finite_rank_of_supported_coordinates A Λ hB.2.2.2 ii hout
  refine ⟨hfin, hcard.trans_eq ?_⟩
  change Fintype.card ((z : ↥Z) × Fin (N z.val)) = ∑ z ∈ Z, N z
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.sum_attach Z N

end RectangleBlocks


/-- The retained multiplicities in one rectangle are bounded by its full
finite-factor zero count. -/
private theorem spectral_retained_count_bound (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) (a : ℝ) (L : SpectralLevelLattice F)
    (t : lcaAnnihilator L.period → ℤ → ℝ)
    (hne : ∀ ω (n : ℤ), ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
      spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a v ≠ 0)
    (ω : lcaAnnihilator L.period) (n : ℤ) {α s : ℝ} (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z.im ∈ Ioo (t ω n) (t ω (n + 1)) ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL (spectralSectionLift τ hτ ω.val)) ((a : ℂ) + z))
    {K : ℝ}
    (hcount : ∀ S : Finset ℂ,
      (∀ z ∈ S, z.re ∈ Icc (-1 / 4 - a) (2 - a) ∧ z.im ∈ Icc (t ω n) (t ω (n + 1))) →
        ∑ z ∈ S, ((analyticOrderAt (spectralFiniteHeckeFactor (spectralSectionLift τ hτ ω.val) a) z).toNat :
          ℝ) ≤ K) :
    (↑(∑ z ∈ Z, spectralStripMultiplicity α s z.re
      (meromorphicOrderAt (continuedCompletedHeckeL (spectralSectionLift τ hτ ω.val)) ((a : ℂ) + z)).untop₀.toNat) :
      ℝ) ≤ K := by
  let χ := spectralSectionLift τ hτ ω.val
  let D := spectralFiniteHeckeFactor χ a
  obtain ⟨_, _, _, hD⟩ := exists_uniform_heckeMultiplier_strip_of_line τ hτ L a 0 0
  let v : ℂ := ⟨2 - a, t ω n⟩
  have hv : v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)) :=
    mem_rectBoundary_iff.mpr (Or.inl ⟨⟨by dsimp [v]; linarith, le_rfl⟩, Or.inl rfl⟩)
  have htop (z : ℂ) : analyticOrderAt D z ≠ ⊤ := fun h ↦ by
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z ((hD ω).1.analyticAt)).mp h
    exact hne ω n v hv (congrFun hz v)
  push_cast
  refine (Finset.sum_le_sum (g := fun z : ℂ ↦ ((analyticOrderAt D z).toNat : ℝ)) ?_).trans (hcount Z ?_)
  · intro z _
    have h := ENat.toNat_le_toNat ((hD ω).2.1 z) (htop z)
    exact Nat.cast_le.mpr ((spectralStripMultiplicity_le_order ..).trans (by simpa using h))
  · intro z hz
    obtain ⟨hi, hzero⟩ := hZ z hz
    have hr := completedHeckeL_zero_re_mem χ hzero
    change ((a : ℂ) + z).re ∈ Ioo (-1 / 4) 2 at hr
    simp only [Complex.add_re, Complex.ofReal_re] at hr
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, hi.1.le, hi.2.le⟩

/-- At fixed level, a logarithmic factor times an inverse power of the joint
height is summable once the power exceeds the lattice counting exponent. -/
private theorem spectralLevel_summable_of_log_decay (L : SpectralLevelLattice F)
    (g : lcaAnnihilator L.period × ℤ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (hdec : ∃ K : ℝ, 0 ≤ K ∧ ∀ j, L.height j.1 j.2 ^ (L.rank + 4) * g j ≤
      K * Real.log (L.height j.1 j.2)) : Summable g := by
  obtain ⟨D, hD⟩ := spectralLevel_coord_count L
  obtain ⟨K, hK, hd⟩ := hdec
  let h (ω : lcaAnnihilator L.period) := 1 + ∑ i, |((L.coord ω).toAdd i : ℝ)|
  refine summable_prod_int_of_encard_le_of_norm_le univ h
    (fun ω _ ↦ by dsimp [h]; positivity) D L.rank K hD g (fun ω _ n ↦ ?_)
    (fun ω hn ↦ (hn (mem_univ ω)).elim)
  let q := L.height ω (n : ℝ)
  have hq : 0 < q := zero_lt_one.trans_le (height_one_le L ω (n : ℝ))
  have hQ : 1 + h ω + |(n : ℝ)| = q := by dsimp only [h, q, SpectralLevelLattice.height]; ring
  rw [hQ, Real.norm_of_nonneg (hg (ω, n))]
  apply (le_div_iff₀ (pow_pos hq _)).2
  apply (mul_le_mul_iff_of_pos_right hq).1
  rw [mul_assoc, ← pow_succ, mul_comm]
  exact (hd (ω, n)).trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hq).trans (sub_le_self _ zero_le_one)) hK)

open Classical in
/-- Strip estimates for an indexed family of multipliers give single-character
kernels with the corresponding moments and rapid decay in the weighted norm. -/
private theorem exists_spectral_kernels_of_strip_bounds {I : Type*} {α s : ℝ} (hα : 0 ≤ α)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice_prev χ)
    (ω : I → PontryaginDual C₁) (Q : I → ℝ) (hQ : ∀ i, 1 ≤ Q i)
    (f : I → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (hstrip : ∀ (β : ℝ) (m : ℕ), ∃ K : ℝ, 0 < K ∧ ∀ (j : I) (z : ℂ),
      |z.re| ≤ β → ‖f j z‖ ≤ K / (Q j ^ m * (1 + z.im ^ 2))) :
    let log := logIdeleClassNorm F
    let w := fun g : C𝔽 ↦ max (Real.exp (-α * log g)) (Real.exp (α * log g)) *
      (1 + |log g|) ^ (s / 2)
    ∃ k : I → C𝔽 → ℂ, (∀ j, Continuous (k j)) ∧
      (∀ (j : I) (η : PontryaginDual C₁) (z : ℂ) (p : ℕ),
        let u := fun g : C𝔽 ↦ k j g * ideleClassNormTwist (χ η) z g * (log g : ℂ) ^ p
        Integrable u μ𝔽 ∧ (∫ g, u g ∂μ𝔽) = if η = ω j then iteratedDeriv p (f j) z else 0) ∧
      ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j : I,
        Integrable (fun g : C𝔽 ↦ ‖k j g‖ * w g) μ𝔽 ∧
          Q j ^ m * (∫ g : C𝔽, ‖k j g‖ * w g ∂μ𝔽) ≤ K := by
  intro log w
  choose r hrc hrb hrmom using fun j : I ↦ exists_laplaceKernel_of_all_strip_bounds (hf j)
    (fun β _ ↦ by
      obtain ⟨K, _, hK⟩ := hstrip β 0
      exact ⟨K, by simpa only [pow_zero, one_mul] using hK j⟩)
  obtain ⟨c, hc, hmap⟩ := spectral_logNorm_map (F := F)
  let k (j : I) (g : C𝔽) := (((χ (ω j))⁻¹ g : Circle) : ℂ) *
    (((c : ℝ) : ℂ)⁻¹ * r j (log g))
  refine ⟨k, fun j ↦ ?_, fun j η z p ↦ ?_, fun m ↦ ?_⟩
  · exact (continuous_subtype_val.comp ((χ (ω j))⁻¹).continuous).mul
      (continuous_const.mul ((hrc j).comp spectral_logNorm_continuous))
  · have h := spectral_lift_kernel_moments χ hχ (ω j) (r j) (hrc j) hc hmap z p
        (hrmom j z p).1 η
    exact ⟨h.1, (by simpa only [(hrmom j z p).2] using h.2)⟩
  · have hβ : 0 < α + 1 := by linarith
    obtain ⟨K, hK, hbound⟩ := hstrip (α + 1) m
    let E := ∫ y : ℝ, (1 + |y|) ^ (s / 2) * Real.exp (-1 * |y|)
    have hE : 0 ≤ E := integral_nonneg fun y ↦ by positivity
    refine ⟨K / 2 * E, by positivity, fun j ↦ ?_⟩
    have hq : 0 < Q j := zero_lt_one.trans_le (hQ j)
    have hb' : ∀ y, ‖r j y‖ ≤ (K / (2 * Q j ^ m)) * Real.exp (-(α + 1) * |y|) := by
      have hh := hrb j (α + 1) hβ (K / Q j ^ m) (fun z hz ↦ by
        rw [div_div]
        exact hbound j z hz)
      simpa only [div_div, mul_comm (Q j ^ m) 2] using hh
    have hw := spectral_lift_kernel_weight (s := s) hα (χ (ω j)) (r j) (hrc j) hc hmap hb'
    refine ⟨hw.1, (mul_le_mul_of_nonneg_left hw.2 (pow_nonneg hq.le _)).trans_eq ?_⟩
    change Q j ^ m * (K / (2 * Q j ^ m) * E) = _
    rw [← div_div, ← mul_assoc, mul_comm (Q j ^ m), div_mul_cancel₀ _ (pow_ne_zero _ hq.ne')]

open Classical in
/-- Paper: Theorem 11.3.2.1, p. 600. On the positive-width quotient the retained
spectral zeros in one character and one rectangle form a finite cluster. The associated
convolution blocks have summable trace norms, with the logarithmic rank factor. -/
theorem spectralStripConvolution_summable_clusterTraceNorms {α s : ℝ} (hα : 0 < α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ u ∈ L.period, ∀ g : C𝔽, φ.val (u.val * g) = φ.val g) :
    let χ := spectralSectionLift τ hτ
    let H := spectralSobolevQuotient F a (neg_nonpos.mpr hα.le |>.trans hα.le) (zero_lt_one.trans hs).le
    let J := lcaAnnihilator L.period × ℤ
    ∃ (t : lcaAnnihilator L.period → ℤ → ℝ) (Z : J → Finset ℂ)
        (k : J → C𝔽 → ℂ) (B : J → nuclearEndomorphisms H),
      (∀ ω (n : ℤ), t ω n ∈ Icc (n : ℝ) ((n : ℝ) + 1 / 2)) ∧
      (∀ ω (n : ℤ),
        ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
          spectralFiniteHeckeFactor (χ ω.val) a v ≠ 0) ∧
      (∀ (j : J) (z : ℂ), z ∈ Z j ↔ z.re ∈ Icc (-α) α ∧ z.im ∈ Ioo (t j.1 j.2) (t j.1 (j.2 + 1)) ∧
        0 < meromorphicOrderAt (continuedCompletedHeckeL (χ j.1.val)) ((a : ℂ) + z)) ∧
      (∀ j : J, IsSpectralKernelBlock a (neg_nonpos.mpr hα.le |>.trans hα.le) (zero_lt_one.trans hs).le
        (k j) (B j)) ∧
      (∀ j : J, FiniteDimensional ℂ (LinearMap.range (B j).val.toLinearMap)) ∧
      (∀ j : J, Module.finrank ℂ (LinearMap.range (B j).val.toLinearMap) ≤
        ∑ z ∈ Z j, spectralStripMultiplicity α s z.re
          (meromorphicOrderAt (continuedCompletedHeckeL (χ j.1.val)) ((a : ℂ) + z)).untop₀.toNat) ∧
      (∀ (j : J) (η : PontryaginDual C₁) (z : ℂ),
        let f := fun g : C𝔽 ↦ k j g * ideleClassNormTwist (χ η) z g
        Integrable f μ𝔽 ∧ ∫ g, f g ∂μ𝔽 = if η = j.1.val then
          spectralStripRectangleMultiplier a (χ η) φ (t j.1 j.2) (t j.1 (j.2 + 1)) z else 0) ∧
      (∀ m : ℕ, ∃ C : ℝ, ∀ j : J,
        let q := L.height j.1 j.2
        q ^ m * traceNorm (B j) ≤ C * Real.log q) ∧
      Summable (fun j ↦ traceNorm (B j)) := by
  intro χ H J
  let hs₀ : 0 ≤ s := (zero_lt_one.trans hs).le
  let hI : -α ≤ α := neg_nonpos.mpr hα.le |>.trans hα.le
  obtain ⟨t, C, b, hC, ht, hlow, hcount, hdec⟩ :=
    spectralStripConvolution_exists_clusterBoundaryData τ hτ a L φ hφ
  have hne (ω : lcaAnnihilator L.period) (n : ℤ) :
      ∀ v ∈ rectBoundary (-1 / 4 - a) (2 - a) (t ω n) (t ω (n + 1)),
        spectralFiniteHeckeFactor (χ ω.val) a v ≠ 0 := fun v hv h ↦ by
    have hh := hlow ω n v hv
    change 1 ≤ C * L.height ω n ^ b * ‖spectralFiniteHeckeFactor (χ ω.val) a v‖ at hh
    rw [h, norm_zero, mul_zero] at hh
    norm_num at hh
  have hχ : IsSpectralBasepointChoice τ (fun ω ↦ χ ω) := spectralSectionLift_spec τ hτ
  let f (j : J) := spectralStripRectangleMultiplier a (χ j.1.val) φ (t j.1 j.2) (t j.1 (j.2 + 1))
  let Q (j : J) := L.height j.1 j.2
  have hjets (j : J) := spectralStripRectangleMultiplier_jets a τ hτ j.1.val φ
    (spectralWindow_bounds (ht j.1) j.2).2.1 (hne j.1 j.2)
  have hstrip (β : ℝ) (m : ℕ) :
      ∃ K : ℝ, 0 < K ∧ ∀ (j : J) (z : ℂ), |z.re| ≤ β → ‖f j z‖ ≤ K / (Q j ^ m * (1 + z.im ^ 2)) := by
    obtain ⟨K, hK, hb⟩ := spectralRectangleMultiplier_strip_bound τ hτ a L φ t ht hC b hlow hdec β m
    exact ⟨K, hK, fun j ↦ hb j.1 j.2⟩
  obtain ⟨k, hkc, hmoment, hweight⟩ := exists_spectral_kernels_of_strip_bounds (s := s) hα.le
    (fun η ↦ χ η) hχ.2.1 (fun j : J ↦ j.1.val) Q (fun j ↦ height_one_le L j.1 j.2)
    f (fun j ↦ (hjets j).1) hstrip
  obtain ⟨_, _, hweight₀⟩ := hweight 0
  have hactor (j : J) := exists_spectral_rectangle_operator a hα.le hs₀ (k j)
    (hkc j).aestronglyMeasurable (hweight₀ j).1
  choose A hA_norm hA using hactor
  let Z (j : J) := (finite_spectralWindow_zeros a α (fun η ↦ χ η) j.1.val (t j.1 j.2)
    (t j.1 (j.2 + 1))).toFinset
  have hZ (j : J) (z : ℂ) : z ∈ Z j ↔ z.re ∈ Icc (-α) α ∧ z.im ∈ Ioo (t j.1 j.2) (t j.1 (j.2 + 1)) ∧
      0 < meromorphicOrderAt (continuedCompletedHeckeL (χ j.1.val)) ((a : ℂ) + z) :=
    Set.Finite.mem_toFinset _
  have hR (j : J) := spectral_rectangle_operator_rank τ a hα hs₀ (fun η ↦ χ η) hχ j.1.val
    (t j.1 j.2) (t j.1 (j.2 + 1)) φ (Z j) (hZ j) (k j) (A j) (hA j)
    (fun z p hp hout ↦ ((hjets j).2 z p hp).trans (ite_eq_right hout)) (hmoment j)
  have hnuc (j : J) : A j ∈ nuclearEndomorphisms H := by
    obtain ⟨r', u, v, he⟩ := finiteRank_exists_nuclearSum (A j) (hR j).1
    rw [he]
    exact (nuclearEndomorphisms H).sum_mem fun i _ ↦ smulRight_mem_nuclearEndomorphisms (u i) (v i)
  let B (j : J) : nuclearEndomorphisms H := ⟨A j, hnuc j⟩
  have htrace (j : J) := traceNorm_le_finrank_mul_opNorm (B j) (hR j).1
  have hRcount (j : J) : (Module.finrank ℂ (A j).toLinearMap.range : ℝ) ≤ C * Real.log (Q j) := by
    refine (Nat.cast_le.mpr (hR j).2).trans ?_
    exact spectral_retained_count_bound τ hτ a L t hne j.1 j.2 (Z j)
      (fun z hz ↦ (hZ j z).mp hz |>.2) (hcount j.1 j.2)
  have hdecay (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : J, Q j ^ m * traceNorm (B j) ≤ K * Real.log (Q j) := by
    obtain ⟨K, hK, hw⟩ := hweight m
    refine ⟨C * K, by positivity, fun j ↦ ?_⟩
    have hq := height_one_le L j.1 (j.2 : ℝ)
    have hA' : Q j ^ m * ‖A j‖ ≤ K :=
      (mul_le_mul_of_nonneg_left (hA_norm j) (pow_nonneg (zero_le_one.trans hq) m)).trans (hw j).2
    calc
      _ ≤ Q j ^ m * ((Module.finrank ℂ (A j).toLinearMap.range : ℝ) * ‖A j‖) :=
        mul_le_mul_of_nonneg_left (htrace j).2 (pow_nonneg (zero_le_one.trans hq) m)
      _ = (Module.finrank ℂ (A j).toLinearMap.range : ℝ) * (Q j ^ m * ‖A j‖) := by ring
      _ ≤ (C * Real.log (Q j)) * K := mul_le_mul (hRcount j) hA' (by positivity [show 0 ≤ Q j from zero_le_one.trans hq]) (by
        exact mul_nonneg hC.le (Real.log_nonneg hq))
      _ = _ := by ring
  refine ⟨t, Z, k, B, ht, hne, hZ, hA, fun j ↦ (hR j).1, fun j ↦ (hR j).2, ?_, ?_, ?_⟩
  · intro j η z
    by_cases he : η = j.1.val
    · subst η
      simpa only [pow_zero, mul_one, iteratedDeriv_zero, f, ite_eq_left rfl] using hmoment j j.1.val z 0
    · simpa only [pow_zero, mul_one, iteratedDeriv_zero, f, ite_eq_right he] using hmoment j η z 0
  · intro m
    obtain ⟨K, _, hK⟩ := hdecay m
    exact ⟨K, hK⟩
  · exact spectralLevel_summable_of_log_decay L (fun j : J ↦ traceNorm (B j))
      (fun j ↦ (htrace j).1) (hdecay (L.rank + 4))

end EditionContours

end RiemannMasullo
