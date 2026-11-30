module

public import RiemannMasullo.Ch11_ShellStructure.Sec3
public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Bridge
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Tests

/-! # Lifts of the orbital basis in one Fourier box

Masullo, (11.3.1.3)–(11.3.1.4), p. 494 ("we are going to omit all of this").

`primaryDivisorialAbsolutePW_orbitalLifts`: under trivial S-class group, with `χ|C¹` unramified
outside `S` and `χ` unramified above the rational prime `p`, one Fourier box carries polar tests
biorthogonal to every admitted orbital jet of the prime packet of `p` (all ordinates, all orders).
On every half-twisted strip their images grow at most polynomially in the ordinate. It is derived
from `primaryDivisorialAbsolutePW_orbitalLiftsFourier`, which gives the Fourier-side tests
themselves, with every continuous seminorm polynomially bounded in the ordinate.

The route. Augment the reciprocal Euler product of the places above `p` by one factor
`1 - e^{ℓ p⋆} e^{-ℓ z}` for each pole `p⋆` of the arithmetic factor, and take the Hermite basis
of this exponential polynomial (`exists_hermiteBasis`). For each mode `(t, k)`, invert the jet
of `κ(· - it) G` (or of `κ(· - it) g_pole` at a pole, with the basis shifted by one) and form
the profile. Insert it with `exists_orbitalLiftTests`. When the bridge has no pole, add a
multiple of its corrector to make the Fourier transform at zero vanish. Biorthogonality follows
from the factorization of the Z-function (`OrbitalLiftBridge.zeta_eq`) and the jet identity
`homogeneousTheta_orbitalJet_eq_iteratedDeriv`. The estimates come from `orbitalLift_stripBound`,
the seminorm bounds of `exists_orbitalLiftTests` and the polynomial bounds of the bridge. The
finitely many ordinates near a pole are handled by finiteness.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

set_option quotPrecheck false

namespace RiemannMasullo

open RiemannMasullo.ExpPolyInterpolation

section OrbitalLifts

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "ℬ𝔸" => SchwartzBruhat (Multiplicative (AdeleRing (𝓞 F) F))
local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "zeroₛ" => Multiplicative.ofAdd (0 : SAdeleRing F _)
local notation "classOf" => QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 F) F)

section OrbitalLiftsAnalysis

open scoped ContDiff

/-- Paper: (11.3.1.3), p. 494. A finite sum of analytic functions vanishing to a common order
vanishes to that order.
Reconstruction: induction on the sum with the minimum bound for the order of a sum. -/
private theorem orbitalLifts_le_analyticOrderAt_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {z : ℂ} {N : ℕ∞} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z)
    (hN : ∀ i ∈ s, N ≤ analyticOrderAt (f i) z) :
    N ≤ analyticOrderAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_top.trans_eq (analyticOrderAt_zero (z₀ := z)).symm
  | insert i s hi IH =>
    have h1 := hN i (Finset.mem_insert_self i s)
    have h2 := IH (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hN j (Finset.mem_insert_of_mem hj))
    have h3 := le_analyticOrderAt_add (f := f i) (g := fun w ↦ ∑ j ∈ s, f j w) (z₀ := z)
    simp only [Finset.sum_insert hi]
    exact (le_min h1 h2).trans h3

/-- Paper: (11.3.1.3), p. 494. A constant multiple vanishes at least to the same order.
Reconstruction: the order is unchanged by a nonzero constant and infinite for zero. -/
private theorem orbitalLifts_le_analyticOrderAt_const_mul {f : ℂ → ℂ} {z : ℂ} {N : ℕ∞}
    (hf : AnalyticAt ℂ f z) (c : ℂ) (hN : N ≤ analyticOrderAt f z) :
    N ≤ analyticOrderAt (fun w ↦ c * f w) z := by
  classical
  rw [analyticOrderAt_fun_const_mul hf c]
  split_ifs
  · exact le_top
  · exact hN

/-- Paper: (11.3.1.3), p. 494. Multiplying by an analytic function does not lower the order.
Reconstruction: the order of a product is the sum of the orders. -/
private theorem orbitalLifts_le_analyticOrderAt_mul {f g : ℂ → ℂ} {z : ℂ} {N : ℕ∞}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hN : N ≤ analyticOrderAt g z) :
    N ≤ analyticOrderAt (fun w ↦ f w * g w) z := by
  rw [analyticOrderAt_fun_mul hf hg]
  exact hN.trans le_add_self

/-- Paper: Example 1.8.1.1, p. 40, and (11.3.1.3), p. 494. Combining the Hermite basis of the
toy model with Leibniz inversion of a nonvanishing jet `g` gives a smooth profile in `[0, R]`
whose transform vanishes to the full order at every other zero and satisfies
`g Φ ≡ a (z - z₀)^{k+e}` to order `n + e` at `z₀`. Its derivatives are controlled by those of
the basis and the inversion constant.
Reconstruction: take `Σ_{i<n} a q_i φ_{z₀, i+e}` with `q` from `exists_jetInverse`; the shift
`e` absorbs a simple pole of the arithmetic factor. -/
private theorem orbitalLifts_exists_modeProfile {E : ℂ → ℂ} {R : ℝ} {φ : ℂ → ℕ → ℝ → ℂ}
    (hφ : ∀ z m, ContDiff ℝ ∞ (φ z m) ∧ tsupport (φ z m) ⊆ Icc 0 R)
    (hoff : ∀ z₀ m, m < analyticOrderNatAt E z₀ → ∀ z₁, z₁ ≠ z₀ →
      (analyticOrderNatAt E z₁ : ℕ∞) ≤ analyticOrderAt (expTransform (φ z₀ m)) z₁)
    (hon : ∀ z₀ m, m < analyticOrderNatAt E z₀ →
      (analyticOrderNatAt E z₀ : ℕ∞) ≤
        analyticOrderAt (fun z ↦ expTransform (φ z₀ m) z - (z - z₀) ^ m) z₀)
    {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) (hg₀ : g z₀ ≠ 0) {n e k : ℕ} (hk : k < n)
    (hne : n + e ≤ analyticOrderNatAt E z₀) (a : ℂ) :
    ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ Icc 0 R ∧
      (∀ z₁, z₁ ≠ z₀ → (analyticOrderNatAt E z₁ : ℕ∞) ≤ analyticOrderAt (expTransform ψ) z₁) ∧
      ((n + e : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z ↦ g z * expTransform ψ z - a * (z - z₀) ^ (k + e)) z₀ ∧
      ∀ (j : ℕ) (u D : ℝ), (∀ m < analyticOrderNatAt E z₀, ‖iteratedDeriv j (φ z₀ m) u‖ ≤ D) →
        ‖iteratedDeriv j ψ u‖ ≤ ‖a‖ * (n * ((2 * (1 + ∑ l ∈ Finset.range n,
          ‖iteratedDeriv l g z₀‖) * (1 + ‖(g z₀)⁻¹‖)) ^ n * D)) := by
  obtain ⟨q, hq, hqb⟩ := exists_jetInverse hg hg₀ hk
  set Bq := (2 * (1 + ∑ l ∈ Finset.range n, ‖iteratedDeriv l g z₀‖) *
    (1 + ‖(g z₀)⁻¹‖)) ^ n with hBq
  have hcs (m : ℕ) : Continuous (φ z₀ m) ∧ HasCompactSupport (φ z₀ m) :=
    ⟨(hφ z₀ m).1.continuous,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hφ z₀ m).2⟩
  have hm (i : ℕ) (hi : i ∈ Finset.range n) : i + e < analyticOrderNatAt E z₀ := by
    have := Finset.mem_range.mp hi
    omega
  let ψ : ℝ → ℂ := fun u ↦ ∑ i ∈ Finset.range n, (a * q i) * φ z₀ (i + e) u
  have hΦ (z : ℂ) : expTransform ψ z =
      ∑ i ∈ Finset.range n, (a * q i) * expTransform (φ z₀ (i + e)) z :=
    expTransform_sum _ _ _ (fun i _ ↦ (hcs (i + e)).1) (fun i _ ↦ (hcs (i + e)).2) z
  have hΦan (m : ℕ) (z : ℂ) : AnalyticAt ℂ (expTransform (φ z₀ m)) z :=
    (expTransform_differentiable (hcs m).1 (hcs m).2).analyticAt z
  have hΦfun : expTransform ψ =
      fun z ↦ ∑ i ∈ Finset.range n, (a * q i) * expTransform (φ z₀ (i + e)) z := funext hΦ
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ z₀ (i + e)).1
  · refine closure_minimal ?_ isClosed_Icc
    intro u hu
    obtain ⟨i, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact (hφ z₀ (i + e)).2 (subset_tsupport _ (right_ne_zero_of_mul hne))
  · intro z₁ hz₁
    rw [hΦfun]
    exact orbitalLifts_le_analyticOrderAt_sum _ (fun i _ ↦ analyticAt_const.mul (hΦan _ _))
      (fun i hi ↦ orbitalLifts_le_analyticOrderAt_const_mul (hΦan _ _) _
        (hoff z₀ (i + e) (hm i hi) z₁ hz₁))
  · have hid : (fun z ↦ g z * expTransform ψ z - a * (z - z₀) ^ (k + e)) =
        fun z ↦ g z * ∑ i ∈ Finset.range n,
            (a * q i) * (expTransform (φ z₀ (i + e)) z - (z - z₀) ^ (i + e)) +
          a * (z - z₀) ^ e * (g z * ∑ i ∈ Finset.range n, q i * (z - z₀) ^ i - (z - z₀) ^ k) := by
      funext z
      rw [hΦ z]
      have h1 : ∑ i ∈ Finset.range n,
            (a * q i) * (expTransform (φ z₀ (i + e)) z - (z - z₀) ^ (i + e)) =
          ∑ i ∈ Finset.range n, (a * q i) * expTransform (φ z₀ (i + e)) z -
            a * (z - z₀) ^ e * ∑ i ∈ Finset.range n, q i * (z - z₀) ^ i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]
      ring
    rw [hid]
    have hne' : ((n + e : ℕ) : ℕ∞) ≤ analyticOrderNatAt E z₀ := by exact_mod_cast hne
    have hpoly : AnalyticAt ℂ (fun z ↦ (z - z₀) ^ e) z₀ := by fun_prop
    have hsumq : AnalyticAt ℂ (fun z ↦ g z * ∑ i ∈ Finset.range n, q i * (z - z₀) ^ i -
        (z - z₀) ^ k) z₀ := by
      refine (hg.mul ?_).sub (by fun_prop)
      exact Finset.analyticAt_fun_sum _ fun i _ ↦ by fun_prop
    have hA : ((n + e : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ g z * ∑ i ∈ Finset.range n,
        (a * q i) * (expTransform (φ z₀ (i + e)) z - (z - z₀) ^ (i + e))) z₀ := by
      refine orbitalLifts_le_analyticOrderAt_mul hg
        (Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul ((hΦan _ _).sub (by fun_prop)))
        (orbitalLifts_le_analyticOrderAt_sum _
          (fun i _ ↦ analyticAt_const.mul ((hΦan _ _).sub (by fun_prop))) fun i hi ↦ ?_)
      exact orbitalLifts_le_analyticOrderAt_const_mul ((hΦan _ _).sub (by fun_prop)) _
        (hne'.trans (hon z₀ (i + e) (hm i hi)))
    have hB : ((n + e : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ a * (z - z₀) ^ e *
        (g z * ∑ i ∈ Finset.range n, q i * (z - z₀) ^ i - (z - z₀) ^ k)) z₀ := by
      have hpa : AnalyticAt ℂ (fun z ↦ a * (z - z₀) ^ e) z₀ := by fun_prop
      rw [analyticOrderAt_fun_mul hpa hsumq]
      have he : (e : ℕ∞) ≤ analyticOrderAt (fun z ↦ a * (z - z₀) ^ e) z₀ := by
        refine orbitalLifts_le_analyticOrderAt_const_mul hpoly a ?_
        have := analyticOrderAt_centeredMonomial (z₀ := z₀) (n := e)
        exact this.symm.le
      calc ((n + e : ℕ) : ℕ∞) = (e : ℕ∞) + (n : ℕ∞) := by push_cast; ring
        _ ≤ _ := add_le_add he hq
    exact (le_min hA hB).trans le_analyticOrderAt_add
  · intro j u D hD
    have hcd (m : ℕ) : ContDiffAt ℝ j (φ z₀ m) u :=
      (contDiff_infty.mp (hφ z₀ m).1 j).contDiffAt
    have hsum : iteratedDeriv j ψ u =
        ∑ i ∈ Finset.range n, (a * q i) * iteratedDeriv j (φ z₀ (i + e)) u := by
      rw [iteratedDeriv_fun_sum (fun i _ ↦ contDiffAt_const.mul (hcd (i + e)))]
      exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_const_mul _ (hcd (i + e))
    have hBq0 : 0 ≤ Bq := by positivity
    rw [hsum]
    calc ‖∑ i ∈ Finset.range n, (a * q i) * iteratedDeriv j (φ z₀ (i + e)) u‖
        ≤ ∑ i ∈ Finset.range n, ‖(a * q i) * iteratedDeriv j (φ z₀ (i + e)) u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, ‖a‖ * (Bq * D) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hqb i) (hD _ (hm i hi)) (norm_nonneg _) hBq0) (norm_nonneg _)
      _ = ‖a‖ * (n * (Bq * D)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

end OrbitalLiftsAnalysis

/-- Paper: (11.3.1.4), p. 494. A real function of the ordinate is polynomially bounded on a set
of ordinates.
Reconstruction: the growth class of the estimates (11.3.1.4). -/
private def OrbitalPolyBound (A : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ t ∈ A, f t ≤ C * (1 + |t|) ^ N

/-- Paper: (11.3.1.4), p. 494. A power of `1 + |t|` grows with its exponent.
Reconstruction: `1 ≤ 1 + |t|`. -/
private theorem orbitalPolyBound_le_pow (t : ℝ) (C : ℝ) {N M : ℕ} (h : N ≤ M) :
    C * (1 + |t|) ^ N ≤ |C| * (1 + |t|) ^ M := by
  have h1 : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have h2 : (1 + |t|) ^ N ≤ (1 + |t|) ^ M := pow_le_pow_right₀ h1 h
  have h3 : (0 : ℝ) ≤ (1 + |t|) ^ N := by positivity
  calc C * (1 + |t|) ^ N ≤ |C| * (1 + |t|) ^ N :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h3
    _ ≤ |C| * (1 + |t|) ^ M := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)

namespace OrbitalPolyBound

variable {A : Set ℝ} {f g : ℝ → ℝ}

/-- Paper: (11.3.1.4), p. 494. Domination preserves polynomial bounds.
Reconstruction: immediate. -/
private theorem mono (hf : OrbitalPolyBound A f) (h : ∀ t ∈ A, g t ≤ f t) :
    OrbitalPolyBound A g := by
  obtain ⟨C, N, hC⟩ := hf
  exact ⟨C, N, fun t ht ↦ (h t ht).trans (hC t ht)⟩

/-- Paper: (11.3.1.4), p. 494. Constants are polynomially bounded.
Reconstruction: exponent zero. -/
private theorem const (c : ℝ) : OrbitalPolyBound A fun _ ↦ c :=
  ⟨c, 0, fun _ _ ↦ by simp⟩

/-- Paper: (11.3.1.4), p. 494. Powers of `1 + |t|` are polynomially bounded.
Reconstruction: immediate. -/
private theorem monomial (N : ℕ) : OrbitalPolyBound A fun t ↦ (1 + |t|) ^ N :=
  ⟨1, N, fun _ _ ↦ by simp⟩

/-- Paper: (11.3.1.4), p. 494. Sums of polynomially bounded functions are polynomially bounded.
Reconstruction: add the constants and the exponents. -/
private theorem add (hf : OrbitalPolyBound A f) (hg : OrbitalPolyBound A g) :
    OrbitalPolyBound A fun t ↦ f t + g t := by
  obtain ⟨K₁, N₁, h₁⟩ := hf
  obtain ⟨K₂, N₂, h₂⟩ := hg
  refine ⟨abs K₁ + abs K₂, N₁ + N₂, fun t ht ↦ ?_⟩
  have a := (h₁ t ht).trans (orbitalPolyBound_le_pow t K₁ (Nat.le_add_right N₁ N₂))
  have b := (h₂ t ht).trans (orbitalPolyBound_le_pow t K₂ (Nat.le_add_left N₂ N₁))
  linarith

/-- Paper: (11.3.1.4), p. 494. Products of nonnegative polynomially bounded functions are
polynomially bounded.
Reconstruction: multiply the bounds. -/
private theorem mul (hf : OrbitalPolyBound A f) (hg : OrbitalPolyBound A g) (hf0 : ∀ t ∈ A, 0 ≤ f t)
    (hg0 : ∀ t ∈ A, 0 ≤ g t) : OrbitalPolyBound A fun t ↦ f t * g t := by
  obtain ⟨K₁, N₁, h₁⟩ := hf
  obtain ⟨K₂, N₂, h₂⟩ := hg
  refine ⟨abs K₁ * abs K₂, N₁ + N₂, fun t ht ↦ ?_⟩
  have a := (h₁ t ht).trans (orbitalPolyBound_le_pow t K₁ le_rfl)
  have b := (h₂ t ht).trans (orbitalPolyBound_le_pow t K₂ le_rfl)
  calc f t * g t ≤ (|K₁| * (1 + |t|) ^ N₁) * (|K₂| * (1 + |t|) ^ N₂) :=
        mul_le_mul a b (hg0 t ht) ((hf0 t ht).trans a)
    _ = |K₁| * |K₂| * (1 + |t|) ^ (N₁ + N₂) := by ring

/-- Paper: (11.3.1.4), p. 494. Powers of nonnegative polynomially bounded functions are
polynomially bounded.
Reconstruction: induction with `mul`. -/
private theorem pow (hf : OrbitalPolyBound A f) (hf0 : ∀ t ∈ A, 0 ≤ f t) (m : ℕ) :
    OrbitalPolyBound A fun t ↦ f t ^ m := by
  induction m with
  | zero => simpa using const (A := A) 1
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul hf (fun t ht ↦ pow_nonneg (hf0 t ht) m) hf0

/-- Paper: (11.3.1.4), p. 494. Finite sums of polynomially bounded functions are polynomially
bounded.
Reconstruction: induction with `add`. -/
private theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ s, OrbitalPolyBound A (F i)) :
    OrbitalPolyBound A fun t ↦ ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (A := A) 0
  | insert i s hi IH =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (IH fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

end OrbitalPolyBound

local notation "ℓₚ(" p ")" => Real.log ((Ideal.absNorm (HeightOneSpectrum.asIdeal p) : ℕ) : ℝ)
local notation "nₚ(" p ", " P ")" => Sum.elim (fun v : {v // v ∈ above(p)} ↦
  -(((HeightOneSpectrum.asIdeal v.val).inertiaDeg (𝓞 ℚ) : ℕ) : ℤ))
  (fun _ : {z : ℂ // z ∈ P} ↦ (-1 : ℤ))
local notation "cₚ(" χ ", " p ", " P ")" => Sum.elim (fun v : {v // v ∈ above(p)} ↦
  (ideleClassNormTwist χ 0).localValue v.val)
  (fun z : {z : ℂ // z ∈ P} ↦ Complex.exp ((ℓₚ(p) : ℂ) * z.val))
local notation "Ẽ(" χ ", " p ", " P ")" => unimodularExpPoly ℓₚ(p) nₚ(p, P) cₚ(χ, p, P)

/-- Paper: (11.3.1.3), p. 494, and Equation (7.4.0.2), p. 366. The residue cardinality of a
place above `p` is the power of `p` given by the inertia degree, which is positive.
Reconstruction: `N(𝔭) = p^{f(𝔭 | p)}`. -/
private theorem orbitalLifts_log_absNorm (p : HeightOneSpectrum (𝓞 ℚ)) {v : V}
    (hv : v ∈ above(p)) :
    Real.log (v.asIdeal.absNorm : ℝ) = (v.asIdeal.inertiaDeg (𝓞 ℚ) : ℝ) * ℓₚ(p) ∧
      0 < v.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have hvp : v.under (𝓞 ℚ) = p := (finite_nuclearityPlacesAbove p).mem_toFinset.mp hv
  let : v.asIdeal.IsPrime := v.isPrime
  let : v.asIdeal.LiesOver p.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hvp).symm⟩
  have hlog : Real.log (v.asIdeal.absNorm : ℝ) = (v.asIdeal.inertiaDeg (𝓞 ℚ) : ℝ) * ℓₚ(p) := by
    rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal v.asIdeal, Nat.cast_pow, Real.log_pow]
  refine ⟨hlog, Nat.pos_of_ne_zero fun h ↦ ?_⟩
  have hz := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v :
    1 < (v.asIdeal.absNorm : ℝ))
  simp [hlog, h] at hz

/-- Paper: Equation (3.2.1.1), p. 122, and (11.3.1.3), p. 494. The reciprocal Euler factor at an
unramified place above `p` is a unimodular exponential factor in the coordinate `log p`.
Reconstruction: `N(𝔭)^{-z} = e^{-f ℓ z}`. -/
private theorem orbitalLifts_eulerFactor_inv (χ : PontryaginDual C𝔽)
    (p : HeightOneSpectrum (𝓞 ℚ)) {v : V} (hv : v ∈ above(p))
    (hχ : (ideleClassNormTwist χ 0).IsUnramifiedAt v) (z : ℂ) :
    (finiteHeckeEulerFactor χ v z)⁻¹ = 1 - (ideleClassNormTwist χ 0).localValue v *
      Complex.exp (((-((v.asIdeal.inertiaDeg (𝓞 ℚ) : ℕ) : ℤ) : ℤ) : ℂ) * (ℓₚ(p) : ℂ) * z) := by
  classical
  rw [finiteHeckeEulerFactor, ite_eq_left hχ, inv_inv]
  congr 2
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)).ne'
  rw [Complex.cpow_def_of_ne_zero hq]
  congr 1
  have hlog : Complex.log (v.asIdeal.absNorm : ℂ) =
      ((v.asIdeal.inertiaDeg (𝓞 ℚ) : ℝ) * ℓₚ(p) : ℝ) := by
    rw [← (orbitalLifts_log_absNorm p hv).1, Complex.ofReal_log (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [hlog]
  push_cast
  ring

/-- Paper: (11.3.1.3), p. 494, and Example 1.8.1.1, p. 40. The reciprocal Euler product of the
places above `p`, augmented by one factor `1 - e^{ℓ p⋆} e^{-ℓ z}` for each pole `p⋆ ∈ P` on the
zero line, is a unimodular exponential polynomial in `ℓ = log p`. It vanishes at every point to
at least the orbital multiplicity, plus one at the points of `P`, and has finitely many zeros
on every bounded piece of the zero line.
Reconstruction: `N(𝔭) = p^{f}` writes the Euler factors as `1 - χ(π) e^{-f ℓ z}`; the product
is entire and nonzero at `1`, so its orders are finite and its zeros are discrete. -/
private theorem orbitalLifts_augmented (χ : PontryaginDual C𝔽) (p : HeightOneSpectrum (𝓞 ℚ))
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v) (P : Finset ℂ)
    (hP : ∀ z ∈ P, z.re = 0) :
    0 < ℓₚ(p) ∧ (∀ i, nₚ(p, P) i ≠ 0) ∧ (∀ i, ‖cₚ(χ, p, P) i‖ = 1) ∧
      (∀ z : ℂ, orbitalEulerMultiplicity χ above(p) z + (if z ∈ P then 1 else 0) ≤
        analyticOrderNatAt Ẽ(χ, p, P) z) ∧
      ∀ T : ℝ, {t : ℝ | |t| ≤ T ∧ Ẽ(χ, p, P) ((t : ℂ) * Complex.I) = 0}.Finite := by
  classical
  have hℓ : 0 < ℓₚ(p) := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm p)
  have hneg : ∀ i, nₚ(p, P) i < 0 := by
    rintro (v | z)
    · simp only [Sum.elim_inl]
      have := (orbitalLifts_log_absNorm p v.property).2
      omega
    · simp
  have hnorm : ∀ i, ‖cₚ(χ, p, P) i‖ = 1 := by
    rintro (v | z)
    · exact norm_ideleClassNormTwist_zero_localValue χ v.val
    · simp only [Sum.elim_inr]
      rw [Complex.norm_exp, Complex.re_ofReal_mul, hP z.val z.property, mul_zero, Real.exp_zero]
  set Ep := reciprocalPartialHeckeEulerProduct χ above(p) with hEp
  let Q : ℂ → ℂ := fun w ↦ ∏ x : {z : ℂ // z ∈ P}, (1 - Complex.exp ((ℓₚ(p) : ℂ) * x.val) *
    Complex.exp (((-1 : ℤ) : ℂ) * (ℓₚ(p) : ℂ) * w))
  have hEpfun : Ep = fun w ↦ ∏ v : {v // v ∈ above(p)}, (1 -
      (ideleClassNormTwist χ 0).localValue v.val *
        Complex.exp (((-(((HeightOneSpectrum.asIdeal v.val).inertiaDeg (𝓞 ℚ) : ℕ) : ℤ) : ℤ) : ℂ) *
          (ℓₚ(p) : ℂ) * w)) := by
    funext w
    rw [hEp, reciprocalPartialHeckeEulerProduct, ← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun v _ ↦
      orbitalLifts_eulerFactor_inv χ p v.property (hχ v.val v.property) w
  have hfac : Ẽ(χ, p, P) = fun w ↦ Ep w * Q w := by
    funext w
    rw [hEpfun]
    simp only [unimodularExpPoly, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Q]
  have hEpan (z : ℂ) : AnalyticAt ℂ Ep z := by
    rw [hEpfun]
    exact Finset.analyticAt_fun_prod _ fun i _ ↦ by fun_prop
  have hQan (z : ℂ) : AnalyticAt ℂ Q z :=
    Finset.analyticAt_fun_prod _ fun i _ ↦ by fun_prop
  have hEan (z : ℂ) : AnalyticAt ℂ Ẽ(χ, p, P) z := by
    rw [hfac]
    exact (hEpan z).mul (hQan z)
  have hmult (z : ℂ) : (orbitalEulerMultiplicity χ above(p) z : ℕ∞) ≤ analyticOrderAt Ep z := by
    unfold orbitalEulerMultiplicity
    rw [← hEp, (hEpan z).meromorphicOrderAt_eq]
    cases h : analyticOrderAt Ep z with
    | top => simp
    | coe m => simp
  have hQ1 (z : ℂ) (hz : z ∈ P) : 1 ≤ analyticOrderAt Q z := by
    have h0 : Q z = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨z, hz⟩) ?_
      have : (ℓₚ(p) : ℂ) * z + ((-1 : ℤ) : ℂ) * (ℓₚ(p) : ℂ) * z = 0 := by push_cast; ring
      rw [← Complex.exp_add, this, Complex.exp_zero, sub_self]
    exact Order.one_le_iff_ne_zero.mpr ((hQan z).analyticOrderAt_ne_zero.mpr h0)
  have hE1 : Ẽ(χ, p, P) 1 ≠ 0 := by
    unfold unimodularExpPoly
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [sub_ne_zero]
    intro h
    have h' := congrArg norm h
    rw [norm_one, norm_mul, hnorm i, one_mul, Complex.norm_exp] at h'
    have hre : ((nₚ(p, P) i : ℂ) * (ℓₚ(p) : ℂ) * 1).re = (nₚ(p, P) i : ℝ) * ℓₚ(p) := by
      rw [mul_one, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre] at h'
    have hlt : (nₚ(p, P) i : ℝ) * ℓₚ(p) < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast hneg i) hℓ
    have := Real.exp_lt_one_iff.mpr hlt
    linarith
  have hEU : AnalyticOnNhd ℂ Ẽ(χ, p, P) univ := fun w _ ↦ hEan w
  have hfin (z : ℂ) : analyticOrderAt Ẽ(χ, p, P) z ≠ ⊤ :=
    hEU.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1) (mem_univ z)
      (by rw [(hEan 1).analyticOrderAt_eq_zero.mpr hE1]; exact ENat.zero_ne_top)
  refine ⟨hℓ, fun i ↦ (hneg i).ne, hnorm, fun z ↦ ?_, fun T ↦ ?_⟩
  · have key : ((orbitalEulerMultiplicity χ above(p) z + (if z ∈ P then 1 else 0) : ℕ) : ℕ∞) ≤
        analyticOrderAt Ẽ(χ, p, P) z := by
      rw [hfac, analyticOrderAt_fun_mul (hEpan z) (hQan z)]
      push_cast
      refine add_le_add (hmult z) ?_
      split_ifs with hz
      · exact hQ1 z hz
      · exact zero_le
    rw [← Nat.cast_analyticOrderNatAt (hfin z)] at key
    exact_mod_cast key
  · have hcod := AnalyticOnNhd.preimage_zero_mem_codiscrete hEU hE1
    have hK : IsCompact (Metric.closedBall (0 : ℂ) T) := isCompact_closedBall _ _
    have hfinK := hK.finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (subset_univ _) hcod)
    refine (hfinK.preimage (f := fun t : ℝ ↦ (t : ℂ) * Complex.I) ?_).subset ?_
    · intro a _ b _ hab
      simpa using hab
    · rintro t ⟨ht, h0⟩
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_closedBall] using ht
      · simpa using h0

/-- Paper: Definition 3.2.2.5, p. 128. The global Z-function is linear in the test function on a
punctured neighbourhood of every point of a norm-twist chart.
Reconstruction: both sides are meromorphic on the chart and agree to the right of one, where
the zeta integrals converge absolutely; the identity theorem propagates the agreement. -/
private theorem orbitalLifts_globalZ_add_smul (f g : ℬ𝔸) (β : ℂ) (χ : PontryaginDual C𝔽)
    (z : ℂ) :
    (fun w ↦ globalIdelicZFunction (f + β • g) (ideleClassNormTwist χ w)) =ᶠ[𝓝[≠] z]
      fun w ↦ globalIdelicZFunction f (ideleClassNormTwist χ w) +
        β * globalIdelicZFunction g (ideleClassNormTwist χ w) := by
  let D : ℂ → ℂ := fun w ↦ globalIdelicZFunction (f + β • g) (ideleClassNormTwist χ w) -
    (globalIdelicZFunction f (ideleClassNormTwist χ w) +
      β * globalIdelicZFunction g (ideleClassNormTwist χ w))
  have hM (f' : ℬ𝔸) (x : ℂ) :
      MeromorphicAt (fun w ↦ globalIdelicZFunction f' (ideleClassNormTwist χ w)) x :=
    (globalIdelicZFunction_meromorphic f' χ (mem_univ x)).meromorphicAt
  have hD : MeromorphicOn D univ := fun x _ ↦
    (hM _ x).sub ((hM f x).add (analyticAt_const.meromorphicAt.mul (hM g x)))
  have h2 : meromorphicOrderAt D 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hn : ∀ᶠ w : ℂ in 𝓝 (2 : ℂ), 1 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with w hw
    have hc : ideleClassNormTwist χ w ∈ (relativeRightHalfPlane (G := C𝔽) (ideleClassNorm F)
        (isProperMap_ideleClassNorm F) (ideleClassNorm_ne_one (F := F)) 1 : Set _) := by
      change 1 < quasiCharacterAbscissa (ideleClassNorm F) (isProperMap_ideleClassNorm F)
        (ideleClassNorm_ne_one (F := F)) _
      rw [quasiCharacterAbscissa_ideleClassNormTwist]
      exact hw
    simp only [D, globalIdelicZFunction_eq_integral _ hc]
    unfold globalIdelicZetaIntegral
    rw [← integral_const_mul, ← integral_add (globalIdelicZetaIntegral_integrable f _ hc)
      ((globalIdelicZetaIntegral_integrable g _ hc).const_mul β), sub_eq_zero]
    congr 1
    funext x
    simp only [SchwartzBruhat.coe_add, SchwartzBruhat.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have := hD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
    (mem_univ z) h2
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp this] with w hw
  exact sub_eq_zero.mp hw

/-- Paper: Definition 2.2.4.4, p. 91. The Fourier transform at zero is a continuous linear
functional on the S-adelic tests.
Reconstruction: the S-adelic Fourier transform is a continuous linear map. -/
private theorem orbitalLifts_fourierZero_linear (S : Finset V) :
    ∃ ℓ₀ : B(S) →ₗ[ℂ] ℂ, Continuous ℓ₀ ∧ ∀ h, ℓ₀ h = sAdeleSchwartzFourier h zeroₛ := by
  obtain ⟨T, hT⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  have hlin : IsLinearMap ℂ fun h : B(S) ↦ sAdeleSchwartzFourier h zeroₛ := by
    refine ⟨fun h h' ↦ ?_, fun c h ↦ ?_⟩
    · simp only [← hT, map_add]
      rfl
    · simp only [← hT, map_smul]
      rfl
  exact ⟨IsLinearMap.mk' _ hlin, continuous_sAdeleSchwartzFourier_apply_zero S, fun h ↦ rfl⟩

/-- Paper: (11.3.1.3), p. 494. The Fourier-side box test depends linearly on its Fourier
transform.
Reconstruction: the Fourier transform and the insertion are linear. -/
private theorem orbitalLifts_boxTestOfFourier_add_smul (S : Finset V) (h h₁ : B(S)) (β : ℂ) :
    boxTestOfFourier S (h + β • h₁) = boxTestOfFourier S h + β • boxTestOfFourier S h₁ := by
  obtain ⟨T, hT⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  simp only [boxTestOfFourier, ← hT, map_add, map_smul]

/-- Paper: (11.3.1.3), p. 494. Near a point of the zero line every other point lies in the strip
`|Re w| < 1/2` and outside the finite pole set.
Reconstruction: the strip is open and a finite set is closed. -/
private theorem orbitalLifts_eventually_strip (P : Finset ℂ) {z : ℂ} (hz : z.re = 0) :
    ∀ᶠ w in 𝓝[≠] z, |w.re| < 1 / 2 ∧ w ∉ P := by
  have h1 : ∀ᶠ w in 𝓝 z, |w.re| < 1 / 2 :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).mem_nhds
      (by simp [hz])
  have h2 : ∀ᶠ w in 𝓝[≠] z, ∀ q ∈ P, w ≠ q := by
    rw [Filter.eventually_all_finset]
    intro q _
    by_cases hq : q = z
    · subst hq
      exact eventually_mem_nhdsWithin.mono fun w hw ↦ hw
    · exact (eventually_ne_nhds (Ne.symm hq)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2] with w hw1 hw2
  exact ⟨hw1, fun hw ↦ hw2 w hw rfl⟩

/-- Paper: Definition 7.3.2.1(1), p. 351. A compactly supported S-adelic test lies in some
Fourier box.
Reconstruction: the box coordinates are continuous, hence bounded on the support. -/
private theorem orbitalLifts_exists_box (S : Finset V) {h : B(S)} (hh : HasCompactSupport h) :
    ∃ X₁ : ℝ, tsupport h ⊆ Multiplicative.toAdd ⁻¹' sLocalPWBox S X₁ := by
  let Φ : Multiplicative (SAdeleRing F S) → ℝ := fun x ↦
    ∑ w : InfinitePlace F, ‖(Multiplicative.toAdd x).1 w‖ ^ w.mult +
      ∑ v : S, ‖(Multiplicative.toAdd x).2 v‖
  have hΦ : Continuous Φ := by
    refine (continuous_finsetSum _ fun w _ ↦ ?_).add (continuous_finsetSum _ fun v _ ↦ ?_)
    · exact ((continuous_apply w).comp (continuous_fst.comp continuous_toAdd)).norm.pow _
    · exact ((continuous_apply v).comp (continuous_snd.comp continuous_toAdd)).norm
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hh hΦ.continuousOn
  have hle (x : Multiplicative (SAdeleRing F S)) (hx : x ∈ tsupport h) : Φ x ≤ C :=
    (Real.le_norm_self _).trans (hC x hx)
  refine ⟨C, fun x hx ↦ ⟨fun w ↦ ?_, fun v ↦ ?_⟩⟩
  · refine le_trans ?_ (hle x hx)
    refine (Finset.single_le_sum (f := fun w : InfinitePlace F ↦
      ‖(Multiplicative.toAdd x).1 w‖ ^ w.mult) (fun w _ ↦ by positivity)
      (Finset.mem_univ w)).trans ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ norm_nonneg _)
  · refine le_trans ?_ (hle x hx)
    refine (Finset.single_le_sum (f := fun v : S ↦ ‖(Multiplicative.toAdd x).2 v‖)
      (fun v _ ↦ norm_nonneg _) (Finset.mem_univ v)).trans ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun w _ ↦ by positivity)

/-- Paper: (11.3.1.3), p. 494. Unit-supported tests form a linear space.
Reconstruction: compact supports and supports in the units are preserved by sums. -/
private theorem orbitalLifts_isUnitSupported_add_smul {S : Finset V} {h h₁ : B(S)}
    (hh : IsUnitSupported S h) (hh₁ : IsUnitSupported S h₁) (β : ℂ) :
    IsUnitSupported S (h + β • h₁) := by
  have hc : HasCompactSupport (β • ⇑h₁) :=
    hh₁.1.smul_left (f := fun _ : Multiplicative (SAdeleRing F S) ↦ β)
  have hs : tsupport (β • ⇑h₁) ⊆ tsupport h₁ :=
    tsupport_smul_subset_right (fun _ : Multiplicative (SAdeleRing F S) ↦ β) h₁
  refine ⟨?_, ?_⟩
  · rw [SchwartzBruhat.coe_add, SchwartzBruhat.coe_smul]
    exact hh.1.add hc
  · rw [SchwartzBruhat.coe_add, SchwartzBruhat.coe_smul]
    exact (tsupport_add _ _).trans (union_subset hh.2 (hs.trans hh₁.2))

/-- Paper: (11.3.1.3), p. 494. If `(w - z)^e F` agrees near `z` with an analytic function
vanishing to order `n + e`, then `F` vanishes to order `n`.
Reconstruction: analytic functions that agree on a punctured neighbourhood agree near the
point; the order of a product is the sum of the orders. -/
private theorem orbitalLifts_le_analyticOrderAt_of_eventuallyEq {F A : ℂ → ℂ} {z : ℂ}
    {n e : ℕ} (hF : AnalyticAt ℂ F z) (hA : AnalyticAt ℂ A z)
    (hFA : ∀ᶠ w in 𝓝[≠] z, (w - z) ^ e * F w = A w)
    (hn : ((n + e : ℕ) : ℕ∞) ≤ analyticOrderAt A z) : (n : ℕ∞) ≤ analyticOrderAt F z := by
  have hpe : AnalyticAt ℂ (fun w ↦ (w - z) ^ e) z := by fun_prop
  have hL : AnalyticAt ℂ (fun w ↦ (w - z) ^ e * F w) z := hpe.mul hF
  have heq : (fun w ↦ (w - z) ^ e * F w) =ᶠ[𝓝 z] A :=
    (hL.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hA.meromorphicNFAt).mp hFA
  rw [← analyticOrderAt_congr heq, analyticOrderAt_fun_mul hpe hF] at hn
  have he : analyticOrderAt (fun w ↦ (w - z) ^ e) z = e := analyticOrderAt_centeredMonomial
  rw [he] at hn
  cases hFo : analyticOrderAt F z with
  | top => exact le_top
  | coe r =>
    rw [hFo] at hn
    have : n + e ≤ e + r := by exact_mod_cast hn
    exact_mod_cast (by omega : n ≤ r)

/-! ### The closing theorem -/

-- The proof is one long assembly of the bridge, the tests, the Hermite basis and the strip
-- bound; its elaboration needs more than the default heartbeat budget.
set_option maxHeartbeats 400000 in
open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. The lifts of `primaryDivisorialAbsolutePW_orbitalLifts`
on the Fourier side: S-adelic tests `h j` supported in one box, whose inserted tests are polar and
biorthogonal to the orbital jets, and such that every continuous seminorm of `h j` grows at most
polynomially in the ordinate.
Reconstruction: the paper omits this ("we are going to omit all of this"). At a fixed box the
jets of a Fourier-side test are its S-idelic Mellin transform times a fixed arithmetic factor
whose reciprocal grows polynomially on the zero line; the Mellin transforms realize the
exponential system of the toy model, Example 1.8.1.1, p. 40, with polynomial cost. `h j` is the
test `H ψ_j t_j` of `exists_orbitalLiftTests` for the Hermite profile `ψ_j` of the mode, plus a
multiple `β_j h₁` of the corrector of the bridge that makes its Fourier transform vanish at
zero; the seminorm bound of `exists_orbitalLiftTests` holds for every continuous seminorm. -/
theorem primaryDivisorialAbsolutePW_orbitalLiftsFourier (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hd : 0 ≤ d) (hcard : 2 * ((above(p)).card : ℝ) ≤ d) :
    let ω := χ.comp res
    ∃ X > (0 : ℝ), ∃ h : OrbitalJetIndex χ above(p) d → B(S),
      (∀ j, HasCompactSupport (h j) ∧
        tsupport (h j) ⊆ Multiplicative.toAdd ⁻¹' sLocalPWBox S X ∧
        boxTestOfFourier S (h j) ∈ adelePolarSubspace F) ∧
      (∀ i j : OrbitalJetIndex χ above(p) d,
        (∫ g, homogeneousAdelicTheta ω (boxTestOfFourier S (h j)) g *
          spectralZeroJet χ 0 i.val.1 i.val.2 g ∂μ𝔽) = if i = j then 1 else 0) ∧
      ∀ q : Seminorm ℂ B(S), Continuous q →
        ∃ (C : ℝ) (N : ℕ), ∀ j : OrbitalJetIndex χ above(p) d,
          q (h j) ≤ C * (1 + |j.val.1|) ^ N := by
  intro ω
  -- The ingredients: the bridge, the jet identity, the tests and the Hermite basis.
  obtain ⟨B⟩ := exists_orbitalLiftBridge S hPic χ hω
  obtain ⟨cD, hcD, hjet⟩ := homogeneousTheta_orbitalJet_eq_iteratedDeriv χ
  obtain ⟨κ, hκ, hκ0, hC⟩ := exists_orbitalLiftTests S χ
  obtain ⟨hℓ, hn, hc, hord, hzeros⟩ := orbitalLifts_augmented χ p hχ B.P B.re_eq_zero
  obtain ⟨R, hR, φ, hφ, hoff, hon, hder⟩ := exists_hermiteBasis hℓ _ hn _ hc
  obtain ⟨X, hX, H, hH, hHb⟩ := hC R hR
  obtain ⟨ℓ₀, hℓ₀c, hℓ₀⟩ := orbitalLifts_fourierZero_linear S
  have hre0 (t : ℝ) : ((t : ℂ) * Complex.I).re = 0 := by simp
  have hnz (t : ℝ) : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
  -- The corrector: without poles, a unit-supported test with vanishing Mellin transform and
  -- nonzero Fourier transform at zero; with poles, the zero test.
  obtain ⟨h₁, hh₁u, hh₁M, hh₁P⟩ : ∃ h₁ : B(S), IsUnitSupported S h₁ ∧
      (∀ w, sIdeleFourierMellin S χ h₁ w = 0) ∧
      (B.P = ∅ → sAdeleSchwartzFourier h₁ zeroₛ ≠ 0) := by
    by_cases hP : B.P = ∅
    · obtain ⟨h₁, h1, h2, h3⟩ := B.corrector hP
      exact ⟨h₁, h1, h2, fun _ ↦ h3⟩
    · refine ⟨0, ⟨?_, ?_⟩, fun w ↦ ?_, fun h ↦ absurd h hP⟩
      · rw [SchwartzBruhat.coe_zero]
        exact HasCompactSupport.zero
      · rw [SchwartzBruhat.coe_zero, tsupport_zero]
        exact empty_subset _
      · simp [sIdeleFourierMellin, SchwartzBruhat.coe_zero]
  obtain ⟨X₁, hX₁⟩ := orbitalLifts_exists_box S hh₁u.1
  have hboxX : ∀ Y : ℝ, X ≤ Y → sLocalPWBox S X ⊆ sLocalPWBox S Y := fun Y hY x hx ↦
    ⟨fun w ↦ (hx.1 w).trans hY, fun v ↦ (hx.2 v).trans hY⟩
  have hboxX₁ : sLocalPWBox S X₁ ⊆ sLocalPWBox S (max X X₁) := fun x hx ↦
    ⟨fun w ↦ (hx.1 w).trans (le_max_right _ _), fun v ↦ (hx.2 v).trans (le_max_right _ _)⟩
  -- The local shape of the arithmetic factor at a point of the zero line.
  obtain ⟨ez, hez⟩ : ∃ ez : ℂ → ℕ, ∀ z, ez z = if z ∈ B.P then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
  choose! gp hgpa hgp0 hgpe using B.simplePole
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℂ → ℂ → ℂ, ∀ t : ℝ,
      AnalyticAt ℂ (G₀ ((t : ℂ) * Complex.I)) ((t : ℂ) * Complex.I) ∧
      G₀ ((t : ℂ) * Complex.I) ((t : ℂ) * Complex.I) ≠ 0 ∧
      (∀ᶠ w in 𝓝[≠] ((t : ℂ) * Complex.I), B.G w =
        G₀ ((t : ℂ) * Complex.I) w * ((w - (t : ℂ) * Complex.I) ^ ez ((t : ℂ) * Complex.I))⁻¹) ∧
      ((t : ℂ) * Complex.I ∉ B.P → G₀ ((t : ℂ) * Complex.I) = B.G) := by
    refine ⟨fun z ↦ if z ∈ B.P then gp z else B.G, fun t ↦ ?_⟩
    by_cases ht : (t : ℂ) * Complex.I ∈ B.P
    · have e1 : ez ((t : ℂ) * Complex.I) = 1 := by rw [hez, ite_eq_left ht]
      simp only [ite_eq_left ht, e1]
      refine ⟨hgpa _ ht, hgp0 _ ht, (hgpe _ ht).mono fun w hw ↦ ?_, fun h ↦ absurd ht h⟩
      rw [hw, pow_one, div_eq_mul_inv]
    · have e0 : ez ((t : ℂ) * Complex.I) = 0 := by rw [hez, ite_eq_right ht]
      simp only [ite_eq_right ht, e0, pow_zero, inv_one, mul_one]
      exact ⟨B.analyticAt _ (by rw [hre0]; norm_num) ht, B.ne_zero t ht,
        Filter.Eventually.of_forall fun _ ↦ trivial, fun _ ↦ trivial⟩
  have hκs (c : ℂ) : Differentiable ℂ (fun w ↦ κ (w - c)) :=
    hκ.comp (differentiable_id.sub_const c)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℂ → ℂ, ∀ t w,
      g t w = κ (w - (t : ℂ) * Complex.I) * G₀ ((t : ℂ) * Complex.I) w := ⟨_, fun _ _ ↦ rfl⟩
  have hgfun (t : ℝ) : g t = fun w ↦ κ (w - (t : ℂ) * Complex.I) * G₀ ((t : ℂ) * Complex.I) w :=
    funext (hgdef t)
  have hg (t : ℝ) : AnalyticAt ℂ (g t) ((t : ℂ) * Complex.I) := by
    rw [hgfun]
    exact ((hκs _).analyticAt _).mul (hG₀ t).1
  have hg0 (t : ℝ) : g t ((t : ℂ) * Complex.I) ≠ 0 := by
    rw [hgdef, sub_self]
    exact mul_ne_zero hκ0 (hG₀ t).2.1
  -- The profiles of the modes.
  have hk (j : OrbitalJetIndex χ above(p) d) :
      j.val.2 < orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) :=
    ((lt_spectralBoundaryMultiplicity _ _ _).mp j.property).1
  have hne (j : OrbitalJetIndex χ above(p) d) :
      orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) +
        ez ((j.val.1 : ℂ) * Complex.I) ≤
          analyticOrderNatAt Ẽ(χ, p, B.P) ((j.val.1 : ℂ) * Complex.I) := by
    rw [hez]
    exact hord _
  have key := fun j : OrbitalJetIndex χ above(p) d ↦
    orbitalLifts_exists_modeProfile hφ hoff hon (hg j.val.1) (hg0 j.val.1) (hk j) (hne j)
      (cD * (j.val.2.factorial : ℂ))⁻¹
  choose ψ hψc hψs hψoff hψon hψder using key
  have hψcs (j : OrbitalJetIndex χ above(p) d) : HasCompactSupport (ψ j) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hψs j)
  have hΦan (j : OrbitalJetIndex χ above(p) d) (z : ℂ) : AnalyticAt ℂ (expTransform (ψ j)) z :=
    (expTransform_differentiable (hψc j).continuous (hψcs j)).analyticAt z
  -- The Fourier-side tests.
  have hHj (j : OrbitalJetIndex χ above(p) d) := hH (ψ j) j.val.1 (hψc j) (hψs j)
  obtain ⟨β, hβ⟩ : ∃ β : OrbitalJetIndex χ above(p) d → ℂ, ∀ j, β j =
      -sAdeleSchwartzFourier (H (ψ j) j.val.1) zeroₛ / sAdeleSchwartzFourier h₁ zeroₛ :=
    ⟨_, fun _ ↦ rfl⟩
  have hunit (j : OrbitalJetIndex χ above(p) d) :
      IsUnitSupported S (H (ψ j) j.val.1 + β j • h₁) :=
    orbitalLifts_isUnitSupported_add_smul (hHj j).1 hh₁u (β j)
  -- The transform vanishes at the poles of the arithmetic factor.
  have hΦP (j : OrbitalJetIndex χ above(p) d) (q : ℂ) (hq : q ∈ B.P) :
      expTransform (ψ j) q = 0 := by
    by_cases hqj : q = (j.val.1 : ℂ) * Complex.I
    · subst hqj
      have he1 : ez ((j.val.1 : ℂ) * Complex.I) = 1 := by rw [hez, ite_eq_left hq]
      have h0 := apply_eq_zero_of_analyticOrderAt_ne_zero
        (ne_of_gt (lt_of_lt_of_le (by rw [he1]; exact_mod_cast Nat.succ_pos _) (hψon j)))
      rw [he1, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hg0 _)
    · have h1 := hord q
      rw [ite_eq_left hq] at h1
      have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt (expTransform (ψ j)) q :=
        (Nat.cast_le.mpr (le_trans (Nat.le_add_left _ _) h1)).trans (hψoff j q hqj)
      exact apply_eq_zero_of_analyticOrderAt_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one h2))
  have hpol (j : OrbitalJetIndex χ above(p) d) :
      boxTestOfFourier S (H (ψ j) j.val.1 + β j • h₁) ∈ P₀ := by
    refine (boxTestOfFourier_mem_polar_iff S _).mpr ⟨(hunit j).apply_zero, ?_⟩
    rw [← hℓ₀, map_add, map_smul, hℓ₀, hℓ₀, smul_eq_mul, hβ]
    by_cases hP : B.P = ∅
    · rw [div_mul_cancel₀ _ (hh₁P hP)]
      ring
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hP
      obtain ⟨c, -, hcomp⟩ := B.polar_compat q hq
      have h0 : sAdeleSchwartzFourier (H (ψ j) j.val.1) zeroₛ = 0 := by
        rw [hcomp _ (hHj j).1, (hHj j).2.2 q, hΦP j q hq, mul_zero, mul_zero]
      rw [h0]
      ring
  have hbox (j : OrbitalJetIndex χ above(p) d) :
      tsupport (H (ψ j) j.val.1 + β j • h₁) ⊆
        Multiplicative.toAdd ⁻¹' sLocalPWBox S (max X X₁) := by
    rw [SchwartzBruhat.coe_add, SchwartzBruhat.coe_smul]
    refine (tsupport_add _ _).trans (union_subset ?_ ?_)
    · exact (hHj j).2.1.trans (preimage_mono (hboxX _ (le_max_left _ _)))
    · exact (tsupport_smul_subset_right (fun _ : Multiplicative (SAdeleRing F S) ↦ β j) h₁).trans
        (hX₁.trans (preimage_mono hboxX₁))
  -- The global Z-function of a lift near the zero line.
  have hZeq (j : OrbitalJetIndex χ above(p) d) (t : ℝ) :
      (fun w ↦ globalIdelicZFunction (boxTestOfFourier S (H (ψ j) j.val.1 + β j • h₁))
        (ideleClassNormTwist χ w)) =ᶠ[𝓝[≠] ((t : ℂ) * Complex.I)]
      fun w ↦ κ (w - (j.val.1 : ℂ) * Complex.I) * expTransform (ψ j) w * B.G w := by
    rw [orbitalLifts_boxTestOfFourier_add_smul]
    refine (orbitalLifts_globalZ_add_smul _ _ (β j) χ _).trans ?_
    filter_upwards [orbitalLifts_eventually_strip B.P (hre0 t)] with w hw
    rw [B.zeta_eq _ (hHj j).1 w hw.1 hw.2, B.zeta_eq _ hh₁u w hw.1 hw.2, hh₁M w, (hHj j).2.2 w]
    ring
  have hZan (j : OrbitalJetIndex χ above(p) d) (z : ℂ) :
      AnalyticAt ℂ (fun w ↦ globalIdelicZFunction
        (boxTestOfFourier S (H (ψ j) j.val.1 + β j • h₁)) (ideleClassNormTwist χ w)) z :=
    (globalIdelicZFunction_entire_of_vanishing _ (hpol j) χ).analyticAt z
  refine ⟨max X X₁, lt_of_lt_of_le hX (le_max_left _ _), fun j ↦ H (ψ j) j.val.1 + β j • h₁,
    fun j ↦ ⟨(hunit j).1, hbox j, hpol j⟩, fun i j ↦ ?_, ?_⟩
  · -- Biorthogonality.
    refine (hjet ⟨_, hpol j⟩ i.val.1 i.val.2).trans ?_
    change cD * iteratedDeriv i.val.2 (fun w ↦ globalIdelicZFunction
      (boxTestOfFourier S (H (ψ j) j.val.1 + β j • h₁)) (ideleClassNormTwist χ w))
        ((i.val.1 : ℂ) * Complex.I) = _
    set Z := fun w ↦ globalIdelicZFunction
      (boxTestOfFourier S (H (ψ j) j.val.1 + β j • h₁)) (ideleClassNormTwist χ w) with hZ
    by_cases ht : i.val.1 = j.val.1
    · -- The same ordinate: the jet of the lift is the target monomial.
      rw [ht]
      have hT : AnalyticAt ℂ (fun w ↦ (cD * (j.val.2.factorial : ℂ))⁻¹ *
          (w - (j.val.1 : ℂ) * Complex.I) ^ j.val.2) ((j.val.1 : ℂ) * Complex.I) := by fun_prop
      have hA : AnalyticAt ℂ (fun w ↦ g j.val.1 w * expTransform (ψ j) w -
          (cD * (j.val.2.factorial : ℂ))⁻¹ * (w - (j.val.1 : ℂ) * Complex.I) ^
            (j.val.2 + ez ((j.val.1 : ℂ) * Complex.I))) ((j.val.1 : ℂ) * Complex.I) :=
        ((hg _).mul (hΦan j _)).sub (by fun_prop)
      have hord' : (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) : ℕ∞) ≤
          analyticOrderAt (fun w ↦ Z w - (cD * (j.val.2.factorial : ℂ))⁻¹ *
            (w - (j.val.1 : ℂ) * Complex.I) ^ j.val.2) ((j.val.1 : ℂ) * Complex.I) := by
        refine orbitalLifts_le_analyticOrderAt_of_eventuallyEq ((hZan j _).sub hT) hA ?_
          (hψon j)
        filter_upwards [hZeq j j.val.1, (hG₀ j.val.1).2.2.1, self_mem_nhdsWithin]
          with w hw1 hw2 hw3
        have hinv : (w - (j.val.1 : ℂ) * Complex.I) ^ ez ((j.val.1 : ℂ) * Complex.I) *
            ((w - (j.val.1 : ℂ) * Complex.I) ^ ez ((j.val.1 : ℂ) * Complex.I))⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hw3))
        simp only [hZ] at hw1 ⊢
        rw [hw1, hw2, hgdef]
        linear_combination (κ (w - (j.val.1 : ℂ) * Complex.I) * expTransform (ψ j) w *
          G₀ ((j.val.1 : ℂ) * Complex.I) w) * hinv
      have hvan := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
        ((hZan j _).sub hT)).mp hord' i.val.2 (by rw [← ht]; exact hk i)
      rw [iteratedDeriv_sub (hZan j _).contDiffAt hT.contDiffAt, sub_eq_zero] at hvan
      change iteratedDeriv i.val.2 Z _ = _ at hvan
      have hpowd : iteratedDeriv i.val.2 (fun w ↦ (w - (j.val.1 : ℂ) * Complex.I) ^ j.val.2)
          ((j.val.1 : ℂ) * Complex.I) =
          if i.val.2 = j.val.2 then (j.val.2.factorial : ℂ) else 0 := by
        have := congrFun (iteratedDeriv_comp_sub_const i.val.2 (fun x : ℂ ↦ x ^ j.val.2)
          ((j.val.1 : ℂ) * Complex.I)) ((j.val.1 : ℂ) * Complex.I)
        simp only [sub_self] at this
        rw [this, iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero]
      rw [hvan, iteratedDeriv_const_mul_field, hpowd]
      by_cases hkk : i.val.2 = j.val.2
      · have hij : i = j := Subtype.ext (Prod.ext ht hkk)
        rw [ite_eq_left hkk, ite_eq_left hij]
        have : (j.val.2.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        field_simp
      · have hij : i ≠ j := fun h ↦ hkk (by rw [h])
        rw [ite_eq_right hkk, ite_eq_right hij, mul_zero, mul_zero]
    · -- A different ordinate: the lift vanishes to the full order there.
      have hij : i ≠ j := fun h ↦ ht (by rw [h])
      have hz₁₀ : (i.val.1 : ℂ) * Complex.I ≠ (j.val.1 : ℂ) * Complex.I := by
        intro h
        apply ht
        have := congrArg Complex.im h
        simpa using this
      have hA : AnalyticAt ℂ (fun w ↦ κ (w - (j.val.1 : ℂ) * Complex.I) *
          (G₀ ((i.val.1 : ℂ) * Complex.I) w * expTransform (ψ j) w)) ((i.val.1 : ℂ) * Complex.I) :=
        ((hκs _).analyticAt _).mul ((hG₀ i.val.1).1.mul (hΦan j _))
      have hAo : ((orbitalEulerMultiplicity χ above(p) ((i.val.1 : ℂ) * Complex.I) +
          ez ((i.val.1 : ℂ) * Complex.I) : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun w ↦ κ (w - (j.val.1 : ℂ) * Complex.I) *
            (G₀ ((i.val.1 : ℂ) * Complex.I) w * expTransform (ψ j) w))
            ((i.val.1 : ℂ) * Complex.I) := by
        refine orbitalLifts_le_analyticOrderAt_mul ((hκs _).analyticAt _)
          ((hG₀ i.val.1).1.mul (hΦan j _))
          (orbitalLifts_le_analyticOrderAt_mul (hG₀ i.val.1).1 (hΦan j _) ?_)
        have h1 := hord ((i.val.1 : ℂ) * Complex.I)
        rw [← hez] at h1
        exact (Nat.cast_le.mpr h1).trans (hψoff j _ hz₁₀)
      have hord' : (orbitalEulerMultiplicity χ above(p) ((i.val.1 : ℂ) * Complex.I) : ℕ∞) ≤
          analyticOrderAt Z ((i.val.1 : ℂ) * Complex.I) := by
        refine orbitalLifts_le_analyticOrderAt_of_eventuallyEq (hZan j _) hA ?_ hAo
        filter_upwards [hZeq j i.val.1, (hG₀ i.val.1).2.2.1, self_mem_nhdsWithin]
          with w hw1 hw2 hw3
        have hinv : (w - (i.val.1 : ℂ) * Complex.I) ^ ez ((i.val.1 : ℂ) * Complex.I) *
            ((w - (i.val.1 : ℂ) * Complex.I) ^ ez ((i.val.1 : ℂ) * Complex.I))⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hw3))
        simp only [hZ] at hw1 ⊢
        rw [hw1, hw2]
        linear_combination (κ (w - (j.val.1 : ℂ) * Complex.I) * expTransform (ψ j) w *
          G₀ ((i.val.1 : ℂ) * Complex.I) w) * hinv
      have hvan := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hZan j _)).mp hord'
        i.val.2 (hk i)
      change iteratedDeriv i.val.2 Z _ = 0 at hvan
      rw [hvan, mul_zero, ite_eq_right hij]
  · -- The estimates.
    intro p₁ hp₁c
    -- One continuous seminorm of the uncorrected tests controls the corrected tests.
    obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = p₁ h₁ / ‖sAdeleSchwartzFourier h₁ zeroₛ‖ :=
      ⟨⟨_, div_nonneg (apply_nonneg _ _) (norm_nonneg _)⟩, rfl⟩
    let p₂ : Seminorm ℂ B(S) := p₁ + K • (normSeminorm ℂ ℂ).comp ℓ₀
    have hp₂app (x : B(S)) : p₂ x = p₁ x + (K : ℝ) * ‖sAdeleSchwartzFourier x zeroₛ‖ := by
      simp [p₂, hℓ₀, NNReal.smul_def]
    have hp₂c : Continuous p₂ := by
      have : (p₂ : B(S) → ℝ) = fun x ↦ p₁ x + (K : ℝ) * ‖ℓ₀ x‖ := by
        funext x
        rw [hp₂app, hℓ₀]
      rw [this]
      exact hp₁c.add (continuous_const.mul (continuous_norm.comp hℓ₀c))
    have hp₂ (j : OrbitalJetIndex χ above(p) d) :
        p₁ (H (ψ j) j.val.1 + β j • h₁) ≤ p₂ (H (ψ j) j.val.1) := by
      rw [hp₂app]
      refine (map_add_le_add p₁ _ _).trans_eq ?_
      rw [map_smul_eq_mul, hβ, norm_div, norm_neg, hK]
      ring
    obtain ⟨CC, J, hCC⟩ := hHb p₂ hp₂c
    -- Uniform constants for the derivatives of the toy basis up to order `J`.
    choose CA NA hCA using hder
    obtain ⟨CAt, hCAt_def⟩ : ∃ CAt : ℝ, CAt = ∑ j' ∈ Finset.range (J + 1), |CA j'| := ⟨_, rfl⟩
    obtain ⟨NAt, hNAt_def⟩ : ∃ NAt : ℕ, NAt = ∑ j' ∈ Finset.range (J + 1), NA j' := ⟨_, rfl⟩
    have hCAt0 : 0 ≤ CAt := hCAt_def ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hCAt (j' : ℕ) (hj' : j' ≤ J) (z₀ : ℂ) (m : ℕ)
        (hm : m < analyticOrderNatAt Ẽ(χ, p, B.P) z₀) (x : ℝ) :
        ‖iteratedDeriv j' (φ z₀ m) x‖ ≤ CAt * (1 + ‖z₀‖) ^ NAt := by
      have hmem : j' ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj')
      have h1 : (1 : ℝ) ≤ 1 + ‖z₀‖ := le_add_of_nonneg_right (norm_nonneg _)
      have h2 : (1 + ‖z₀‖) ^ NA j' ≤ (1 + ‖z₀‖) ^ NAt := pow_le_pow_right₀ h1
        (hNAt_def ▸ Finset.single_le_sum (f := NA) (fun _ _ ↦ Nat.zero_le _) hmem)
      have h3 : |CA j'| ≤ CAt := hCAt_def ▸
        Finset.single_le_sum (f := fun j ↦ |CA j|) (fun _ _ ↦ abs_nonneg _) hmem
      calc ‖iteratedDeriv j' (φ z₀ m) x‖ ≤ CA j' * (1 + ‖z₀‖) ^ NA j' := hCA j' z₀ m hm x
        _ ≤ |CA j'| * (1 + ‖z₀‖) ^ NA j' :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ CAt * (1 + ‖z₀‖) ^ NAt := mul_le_mul h3 h2 (by positivity) hCAt0
    have hbj (j : OrbitalJetIndex χ above(p) d) := (hp₂ j).trans (hCC (ψ j) j.val.1 _ (hψc j)
      (hψs j) (fun j' hj' x ↦ hψder j j' x _ (fun m hm ↦ hCAt j' hj' _ m hm x)))
    -- The ordinates away from the poles, where the bridge bounds apply.
    let A : Set ℝ := {t | ∀ q ∈ B.P, 1 ≤ ‖(t : ℂ) * Complex.I - q‖}
    have htP (t : ℝ) (ht : t ∈ A) : (t : ℂ) * Complex.I ∉ B.P := fun h ↦ by
      have := ht _ h
      norm_num at this
    have hGan (t : ℝ) (ht : t ∈ A) : AnalyticAt ℂ B.G ((t : ℂ) * Complex.I) :=
      B.analyticAt _ (by rw [hre0]; norm_num) (htP t ht)
    have hgA (t : ℝ) (ht : t ∈ A) : g t = fun w ↦ κ (w - (t : ℂ) * Complex.I) * B.G w := by
      rw [hgfun, (hG₀ t).2.2.2 (htP t ht)]
    set Nc := (above(p)).card with hNc
    have hnNc (z : ℂ) : orbitalEulerMultiplicity χ above(p) z ≤ Nc := by
      rw [orbitalEulerMultiplicity_eq_card]
      exact Finset.card_filter_le _ _
    obtain ⟨base, hbase⟩ : ∃ base : ℝ → ℝ, ∀ t, base t =
        2 * (1 + ∑ l ∈ Finset.range Nc, ‖iteratedDeriv l (g t) ((t : ℂ) * Complex.I)‖) *
          (1 + ‖(g t ((t : ℂ) * Complex.I))⁻¹‖) := ⟨_, fun _ ↦ rfl⟩
    have hbase1 (t : ℝ) : 1 ≤ base t := by
      rw [hbase]
      have h1 : 0 ≤ ∑ l ∈ Finset.range Nc, ‖iteratedDeriv l (g t) ((t : ℂ) * Complex.I)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have h2 : 0 ≤ ‖(g t ((t : ℂ) * Complex.I))⁻¹‖ := norm_nonneg _
      nlinarith
    have hBq (t : ℝ) (n : ℕ) (hn : n ≤ Nc) :
        (2 * (1 + ∑ l ∈ Finset.range n, ‖iteratedDeriv l (g t) ((t : ℂ) * Complex.I)‖) *
          (1 + ‖(g t ((t : ℂ) * Complex.I))⁻¹‖)) ^ n ≤ base t ^ Nc := by
      have h1 : 2 * (1 + ∑ l ∈ Finset.range n, ‖iteratedDeriv l (g t) ((t : ℂ) * Complex.I)‖) *
          (1 + ‖(g t ((t : ℂ) * Complex.I))⁻¹‖) ≤ base t := by
        rw [hbase]
        gcongr
      exact (pow_le_pow_left₀ (by positivity) h1 n).trans (pow_le_pow_right₀ (hbase1 t) hn)
    obtain ⟨Fb, hFb⟩ : ∃ Fb : ℝ → ℝ, ∀ t, Fb t = max CC 0 * (1 + |t|) ^ J *
        (‖cD‖⁻¹ * (Nc * (base t ^ Nc * (CAt * (1 + |t|) ^ NAt)))) := ⟨_, fun _ ↦ rfl⟩
    have hFj (j : OrbitalJetIndex χ above(p) d) (hj : j.val.1 ∈ A) :
        p₁ (H (ψ j) j.val.1 + β j • h₁) ≤ Fb j.val.1 := by
      refine (hbj j).trans ?_
      rw [hFb, hnz]
      have hD0 : 0 ≤ CAt * (1 + |j.val.1|) ^ NAt := by positivity
      have ha : ‖(cD * (j.val.2.factorial : ℂ))⁻¹‖ ≤ ‖cD‖⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_natCast]
        have h1 : (1 : ℝ) ≤ j.val.2.factorial := by exact_mod_cast Nat.factorial_pos _
        have h2 : 0 < ‖cD‖ := norm_pos_iff.mpr hcD
        exact inv_anti₀ h2 (le_mul_of_one_le_right h2.le h1)
      have hn' : (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) : ℝ) ≤ Nc := by
        exact_mod_cast hnNc _
      have hb : ‖(cD * (j.val.2.factorial : ℂ))⁻¹‖ *
          (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) *
            ((2 * (1 + ∑ l ∈ Finset.range (orbitalEulerMultiplicity χ above(p)
              ((j.val.1 : ℂ) * Complex.I)), ‖iteratedDeriv l (g j.val.1)
                ((j.val.1 : ℂ) * Complex.I)‖) *
              (1 + ‖(g j.val.1 ((j.val.1 : ℂ) * Complex.I))⁻¹‖)) ^
                orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) *
              (CAt * (1 + |j.val.1|) ^ NAt))) ≤
          ‖cD‖⁻¹ * (Nc * (base j.val.1 ^ Nc * (CAt * (1 + |j.val.1|) ^ NAt))) := by
        refine mul_le_mul ha (mul_le_mul hn' (mul_le_mul_of_nonneg_right
          (hBq _ _ (hnNc _)) hD0) (by positivity) (by positivity)) (by positivity)
          (by positivity)
      have hb0 : 0 ≤ ‖(cD * (j.val.2.factorial : ℂ))⁻¹‖ *
          (orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) *
            ((2 * (1 + ∑ l ∈ Finset.range (orbitalEulerMultiplicity χ above(p)
              ((j.val.1 : ℂ) * Complex.I)), ‖iteratedDeriv l (g j.val.1)
                ((j.val.1 : ℂ) * Complex.I)‖) *
              (1 + ‖(g j.val.1 ((j.val.1 : ℂ) * Complex.I))⁻¹‖)) ^
                orbitalEulerMultiplicity χ above(p) ((j.val.1 : ℂ) * Complex.I) *
              (CAt * (1 + |j.val.1|) ^ NAt))) := by positivity
      calc _ ≤ max CC 0 * (1 + |j.val.1|) ^ J * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (by positivity)) hb0
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    -- Polynomial growth on the ordinates away from the poles.
    have hPBG (m : ℕ) : OrbitalPolyBound A fun t ↦ ‖iteratedDeriv m B.G ((t : ℂ) * Complex.I)‖ := by
      obtain ⟨C, N, hCN⟩ := B.jet_bound m
      exact ⟨C, N, fun t ht ↦ hCN t ht⟩
    have hPBinv : OrbitalPolyBound A fun t ↦ ‖(B.G ((t : ℂ) * Complex.I))⁻¹‖ := by
      obtain ⟨C, N, hCN⟩ := B.inv_bound
      exact ⟨C, N, fun t ht ↦ hCN t ht⟩
    have hPBder (l : ℕ) :
        OrbitalPolyBound A fun t ↦ ‖iteratedDeriv l (g t) ((t : ℂ) * Complex.I)‖ := by
      refine (OrbitalPolyBound.sum (Finset.range (l + 1))
        (F := fun i t ↦ (l.choose i : ℝ) * ‖iteratedDeriv i κ 0‖ *
          ‖iteratedDeriv (l - i) B.G ((t : ℂ) * Complex.I)‖) fun i _ ↦ ?_).mono fun t ht ↦ ?_
      · exact (OrbitalPolyBound.const _).mul (hPBG _) (fun _ _ ↦ by positivity)
          (fun _ _ ↦ norm_nonneg _)
      · rw [hgA t ht, iteratedDeriv_fun_mul ((hκs _).analyticAt _).contDiffAt
          (hGan t ht).contDiffAt]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hκd : iteratedDeriv i (fun w ↦ κ (w - (t : ℂ) * Complex.I)) ((t : ℂ) * Complex.I) =
            iteratedDeriv i κ 0 := by
          have := congrFun (iteratedDeriv_comp_sub_const i κ ((t : ℂ) * Complex.I))
            ((t : ℂ) * Complex.I)
          simpa only [sub_self] using this
        rw [hκd, norm_mul, norm_mul, Complex.norm_natCast]
    have hPBginv : OrbitalPolyBound A fun t ↦ ‖(g t ((t : ℂ) * Complex.I))⁻¹‖ := by
      refine ((OrbitalPolyBound.const ‖(κ 0)⁻¹‖).mul hPBinv (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ norm_nonneg _)).mono fun t ht ↦ ?_
      rw [hgdef, sub_self, (hG₀ t).2.2.2 (htP t ht), mul_inv, norm_mul]
    have hPBbase : OrbitalPolyBound A base := by
      have h1 := (OrbitalPolyBound.const (A := A) 1).add
        (OrbitalPolyBound.sum (Finset.range Nc) fun l _ ↦ hPBder l)
      have h2 := (OrbitalPolyBound.const (A := A) 1).add hPBginv
      have h3 := ((OrbitalPolyBound.const (A := A) 2).mul h1 (fun _ _ ↦ by norm_num)
        (fun _ _ ↦ by positivity)).mul h2 (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
      rw [show base = _ from funext hbase]
      exact h3
    have hPBF : OrbitalPolyBound A Fb := by
      have hb0 : ∀ t ∈ A, 0 ≤ base t := fun t _ ↦ zero_le_one.trans (hbase1 t)
      have h1 := ((OrbitalPolyBound.const (A := A) (max CC 0)).mul
        (OrbitalPolyBound.monomial J) (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ by positivity))
      have h2 := (OrbitalPolyBound.const (A := A) CAt).mul (OrbitalPolyBound.monomial NAt)
        (fun _ _ ↦ hCAt0) (fun _ _ ↦ by positivity)
      have h3 := (hPBbase.pow hb0 Nc).mul h2 (fun t ht ↦ pow_nonneg (hb0 t ht) _)
        (fun _ _ ↦ by positivity)
      have h4 := (OrbitalPolyBound.const (A := A) (Nc : ℝ)).mul h3 (fun _ _ ↦ by positivity)
        (fun t ht ↦ mul_nonneg (pow_nonneg (hb0 t ht) _) (by positivity))
      have h5 := (OrbitalPolyBound.const (A := A) ‖cD‖⁻¹).mul h4 (fun _ _ ↦ by positivity)
        (fun t ht ↦ mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg (hb0 t ht) _) (by positivity)))
      have h6 := h1.mul h5 (fun _ _ ↦ by positivity) (fun t ht ↦ mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (hb0 t ht) _) (by positivity))))
      rw [show Fb = _ from funext hFb]
      exact h6
    -- Finitely many indices have their ordinate near a pole.
    have hExfin : {j : OrbitalJetIndex χ above(p) d | j.val.1 ∉ A}.Finite := by
      refine (((hzeros (1 + ∑ q ∈ B.P, ‖q‖)).prod (Set.finite_lt_nat Nc)).preimage
        Subtype.val_injective.injOn).subset ?_
      intro j hj
      simp only [A, Set.mem_ofPred_eq, not_forall, not_le] at hj
      obtain ⟨q, hq, hlt⟩ := hj
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h1 := norm_sub_norm_le ((j.val.1 : ℂ) * Complex.I) q
        have h2 : ‖q‖ ≤ ∑ q ∈ B.P, ‖q‖ :=
          Finset.single_le_sum (f := fun q : ℂ ↦ ‖q‖) (fun _ _ ↦ norm_nonneg _) hq
        rw [hnz] at h1
        linarith
      · apply apply_eq_zero_of_analyticOrderNatAt_ne_zero
        have h1 := hord ((j.val.1 : ℂ) * Complex.I)
        have h2 := hk j
        omega
      · exact lt_of_lt_of_le (hk j) (hnNc _)
    obtain ⟨M, hM⟩ := (hExfin.image fun j ↦ p₁ (H (ψ j) j.val.1 + β j • h₁)).bddAbove
    obtain ⟨CF, NF, hCF⟩ := hPBF
    refine ⟨max (max CF 0) (max M 0), NF, fun j ↦ ?_⟩
    change p₁ (H (ψ j) j.val.1 + β j • h₁) ≤ _
    have hX1 : (1 : ℝ) ≤ (1 + |j.val.1|) ^ NF :=
      one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    have hmax0 : 0 ≤ max (max CF 0) (max M 0) := le_max_of_le_left (le_max_right _ _)
    by_cases hjA : j.val.1 ∈ A
    · calc p₁ (H (ψ j) j.val.1 + β j • h₁) ≤ Fb j.val.1 := hFj j hjA
        _ ≤ CF * (1 + |j.val.1|) ^ NF := hCF _ hjA
        _ ≤ max CF 0 * (1 + |j.val.1|) ^ NF :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have h1 : p₁ (H (ψ j) j.val.1 + β j • h₁) ≤ M := hM ⟨j, hjA, rfl⟩
      calc p₁ (H (ψ j) j.val.1 + β j • h₁) ≤ max (max CF 0) (max M 0) :=
            (h1.trans (le_max_left _ _)).trans (le_max_right _ _)
        _ = max (max CF 0) (max M 0) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hX1 hmax0

open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. One Fourier box carries genuine polar tests that are
biorthogonal to every admitted orbital jet of one rational prime packet (all ordinates, all
orders), and on every half-twisted strip their images grow at most polynomially in the
ordinate.
Reconstruction: the paper omits this ("we are going to omit all of this"). At a fixed box the
jets of a Fourier-side test are its S-idelic Mellin transform times a fixed arithmetic factor
whose reciprocal grows polynomially on the zero line; the Mellin transforms realize the
exponential system of the toy model, Example 1.8.1.1, p. 40, with polynomial cost. The tests are
inserted from `primaryDivisorialAbsolutePW_orbitalLiftsFourier`; on a strip their images are
bounded by one continuous seminorm (`orbitalLift_stripBound`). -/
theorem primaryDivisorialAbsolutePW_orbitalLifts (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hpS : ∀ v ∈ S, v.under (𝓞 ℚ) ≠ p)
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hd : 0 ≤ d) (hcard : 2 * ((above(p)).card : ℝ) ≤ d) :
    let ω := χ.comp res
    ∃ X > (0 : ℝ),
      ∃ f : OrbitalJetIndex χ above(p) d → primaryDivisorialAbsolutePWTests (F := F) S X,
      (∀ i j : OrbitalJetIndex χ above(p) d,
        (∫ g, homogeneousAdelicTheta ω (f j).val.val g *
          spectralZeroJet χ 0 i.val.1 i.val.2 g ∂μ𝔽) = if i = j then 1 else 0) ∧
      ∀ {α s : ℝ}, 0 ≤ α → 0 ≤ s →
        ∃ (u : P₀ →ₗ[ℂ] CompactIntervalSobolev μ𝔽 L (-α) α s) (C : ℝ) (N : ℕ),
          (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
            modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) ∧
          ∀ j : OrbitalJetIndex χ above(p) d, ‖u (f j).val‖ ≤ C * (1 + |j.val.1|) ^ N := by
  intro ω
  obtain ⟨X, hX, h, hh, hbi, hgrow⟩ :=
    primaryDivisorialAbsolutePW_orbitalLiftsFourier S hPic χ hω p hpS hχ hd hcard
  let f : OrbitalJetIndex χ above(p) d → primaryDivisorialAbsolutePWTests (F := F) S X :=
    fun j ↦ ⟨⟨boxTestOfFourier S (h j), (hh j).2.2⟩,
      boxTestOfFourier_mem_absolutePWTests S _ (hh j).1 (hh j).2.1 (hh j).2.2⟩
  refine ⟨X, hX, f, hbi, fun {α s} hα hs ↦ ?_⟩
  obtain ⟨u, hu, p₁, hp₁c, hp₁⟩ := orbitalLift_stripBound S χ hα hs
  obtain ⟨C, N, hCN⟩ := hgrow p₁ hp₁c
  exact ⟨u, C, N, hu, fun j ↦ (hp₁ _ (hh j).2.2).trans (hCN j)⟩

end OrbitalLifts

end RiemannMasullo
