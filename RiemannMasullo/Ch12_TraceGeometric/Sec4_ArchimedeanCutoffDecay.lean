module

public import RiemannMasullo.Ch02_AdelicTheta.Sec2a
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ArchimedeanTamagawaChart
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import RiemannMasullo.Ch02_AdelicTheta.Sec2b
import RiemannMasullo.Ch03_IdelicZeta.Sec2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Archimedean decay of the weighted product cutoff

Dyadic coordinate shells reduce the uniform Fourier bound to derivative
estimates on a fixed product of annuli. The additive Tamagawa chart then gives
the archimedean Fourier estimate for a finite-cell coefficient.
-/

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace Set WithLp
open NumberField.InfinitePlace.Completion
open scoped Classical ContDiff ENNReal FourierTransform SchwartzMap Topology NumberField.AdeleRing

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false

/-- Uniform derivative bounds for the sections of a smooth family on compact sets. -/
private theorem exists_bound_iteratedFDeriv_sections_on_compact
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set P} {K : Set E} (hT : IsCompact T) (hK : IsCompact K)
    {k : ℕ} {G : P × E → F} (hG : ContDiff ℝ k G) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (fun y => G (t, y)) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((hT.prod hK).image hG.continuous_iteratedFDeriv'.norm).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun t ht x hx => ?_⟩
  let L : E →L[ℝ] P × E := (0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)
  let Gt (p : P × E) := G ((t, 0) + p)
  have hGt : ContDiff ℝ k Gt := hG.comp (contDiff_const.add contDiff_id)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp [L, Prod.norm_def]
  have hsec : Gt ∘ L = (fun y : E => G (t, y)) := by
    funext y
    simp [Gt, L]
  rw [← hsec, L.iteratedFDeriv_comp_right hGt x (le_rfl : (k : ℕ∞ω) ≤ k)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin k, ‖L‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => hL)
  refine (mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_
  change ‖iteratedFDeriv ℝ k (fun p : P × E => G ((t, 0) + p)) (L x)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left]
  have hxL : (t, 0) + L x = (t, x) := by simp [L]
  rw [hxL]
  exact (hB ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_right _ _)

private theorem exists_bound_iteratedFDeriv_smoothTransition_mul_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {f : E → ℝ} {k : ℕ} (hf : Continuous f)
    (hG : ContDiff ℝ k (fun p : ℝ × E => Real.smoothTransition (p.1 * f p.2 - 1)))
    (hfpos : ∀ x ∈ K, 0 < f x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (x : E), 0 ≤ c → x ∈ K →
      ‖iteratedFDeriv ℝ k (fun y : E => Real.smoothTransition (c * f y - 1)) x‖ ≤ B := by
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hf.continuousOn
  let a := f x₀
  have ha : 0 < a := hfpos _ hx₀
  have hax (x : E) (hx : x ∈ K) : a ≤ f x := hmin hx
  obtain ⟨B, _, hB⟩ := exists_bound_iteratedFDeriv_sections_on_compact
    (T := Icc (0 : ℝ) (2 / a)) isCompact_Icc hK hG
  refine ⟨max 1 B, zero_le_one.trans (le_max_left _ _), fun c x hc hx => ?_⟩
  by_cases hsmall : c ≤ 2 / a
  · exact (hB c ⟨hc, hsmall⟩ x hx).trans (le_max_right _ _)
  · have hlarge : 2 < c * f x := by
      have hca : 2 < c * a := (div_lt_iff₀ ha).mp (lt_of_not_ge hsmall)
      exact hca.trans_le (mul_le_mul_of_nonneg_left (hax x hx) hc)
    have hev : ∀ᶠ y in 𝓝 x, 2 < c * f y := by
      exact (isOpen_lt continuous_const (continuous_const.mul hf)).mem_nhds hlarge
    have heq : (fun y : E => Real.smoothTransition (c * f y - 1)) =ᶠ[𝓝 x]
        (fun _ : E => (1 : ℝ)) := by
      filter_upwards [hev] with y hy
      exact Real.smoothTransition.one_of_one_le (by linarith)
    rw [(heq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans (le_max_left _ _)

private theorem contDiff_smoothTransition_mul_prod_norm_pow_joint
    {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (p : ∀ i, E →L[ℝ] V i) (d : ι → ℕ) (k : ℕ) :
    ContDiff ℝ k (fun z : ℝ × E =>
      Real.smoothTransition (z.1 * (∏ i, ‖p i z.2‖ ^ d i) - 1)) := by
  classical
  let f (z : ℝ × E) := ∏ i, ‖p i z.2‖ ^ d i
  have hf : Continuous f :=
    continuous_finsetProd _ fun i _ => ((p i).continuous.comp continuous_snd).norm.pow _
  change ContDiff ℝ k (fun z : ℝ × E => Real.smoothTransition (z.1 * f z - 1))
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : f z = 0
  · have hsmall : z.1 * f z < 1 := by simp [hz]
    have hnear : ∀ᶠ y in 𝓝 z, y.1 * f y < 1 :=
      (isOpen_lt (continuous_fst.mul hf) continuous_const).mem_nhds hsmall
    refine (contDiffAt_const : ContDiffAt ℝ k (fun _ : ℝ × E => (0 : ℝ)) z)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with y hy
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · have hs : ContDiffAt ℝ k f z := by
      apply contDiffAt_prod
      intro i _
      by_cases hd : d i = 0
      · simp [hd, contDiffAt_const]
      · have hpz : p i z.2 ≠ 0 := by
          intro hzero
          have hfactor : ‖p i z.2‖ ^ d i = 0 := by simp [hzero, zero_pow hd]
          exact hz (Finset.prod_eq_zero (Finset.mem_univ i) hfactor)
        exact ((contDiffAt_norm ℝ hpz).comp z ((p i).contDiff.comp
          contDiff_snd).contDiffAt).pow (d i)
    exact Real.smoothTransition.contDiffAt.comp z ((contDiff_fst.contDiffAt.mul hs).sub
      contDiffAt_const)

/-- Joint smoothness of the product cutoff on the Euclidean coordinate product. -/
private theorem contDiff_coupled_annular_norm_cutoff_joint
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (d : ι → ℕ) (k : ℕ) :
    ContDiff ℝ k (fun z : ℝ × PiLp 2 V =>
      Real.smoothTransition (z.1 * (∏ i, ‖z.2 i‖ ^ d i) - 1)) :=
  contDiff_smoothTransition_mul_prod_norm_pow_joint (fun i => PiLp.proj (𝕜 := ℝ) 2 V i) d k

private theorem exists_bound_iteratedFDeriv_smoothTransition_prod_norm_pow_on_compact
    {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (p : ∀ i, E →L[ℝ] V i) (d : ι → ℕ) (k : ℕ)
    {K : Set E} (hK : IsCompact K) (hann : ∀ x ∈ K, ∀ i, (1 / 2 : ℝ) ≤ ‖p i x‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (x : E), 0 ≤ c → x ∈ K →
      ‖iteratedFDeriv ℝ k (fun y : E =>
        Real.smoothTransition (c * (∏ i, ‖p i y‖ ^ d i) - 1)) x‖ ≤ B := by
  classical
  by_cases hKne : K.Nonempty
  · let f (x : E) := ∏ i, ‖p i x‖ ^ d i
    have hf : Continuous f := continuous_finsetProd _ fun i _ => (p i).continuous.norm.pow _
    have hfp (x : E) (hx : x ∈ K) : 0 < f x :=
      Finset.prod_pos fun i _ => pow_pos ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
        (hann x hx i)) _
    exact exists_bound_iteratedFDeriv_smoothTransition_mul_compact hK hKne hf
      (contDiff_smoothTransition_mul_prod_norm_pow_joint p d k) hfp
  · exact ⟨0, le_rfl, fun c x hc hx => (hKne ⟨x, hx⟩).elim⟩

private theorem isCompact_piLp_fixed_annuli
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, ProperSpace (V i)] :
    IsCompact {x : PiLp 2 V | ∀ i, ‖x i‖ ∈ Icc (1 / 2 : ℝ) 2} := by
  let A (i : ι) : Set (V i) := {y | ‖y‖ ∈ Icc (1 / 2 : ℝ) 2}
  have hA (i : ι) : IsCompact (A i) := by
    refine (isCompact_closedBall (0 : V i) 2).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) ?_
    intro y hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
  change IsCompact ((PiLp.homeomorph 2 V) ⁻¹' {x : ∀ i, V i | ∀ i, x i ∈ A i})
  exact (PiLp.homeomorph 2 V).isCompact_preimage.2 (isCompact_pi_infinite hA)

/-- Uniform derivatives of the coupled norm cutoff on the Euclidean product annulus. -/
private theorem exists_bound_iteratedFDeriv_coupled_annular_norm_cutoff
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, ProperSpace (V i)] (d : ι → ℕ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (x : PiLp 2 V), 0 ≤ c →
      (∀ i, ‖x i‖ ∈ Icc (1 / 2 : ℝ) 2) →
      ‖iteratedFDeriv ℝ k (fun y : PiLp 2 V =>
        Real.smoothTransition (c * (∏ i, ‖y i‖ ^ d i) - 1)) x‖ ≤ B := by
  exact exists_bound_iteratedFDeriv_smoothTransition_prod_norm_pow_on_compact
    (fun i => PiLp.proj (𝕜 := ℝ) 2 V i) d k isCompact_piLp_fixed_annuli (fun x hx i => (hx i).1)

/-- A coordinate dilation has operator norm bounded by any common upper bound for
the nonnegative coordinate scales. -/
private theorem coordDilation_norm_le
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (A : PiLp 2 V →L[ℝ] PiLp 2 V) (r : ι → ℝ)
    (hA : ∀ x i, A x i = r i • x i) (hr : ∀ i, 0 ≤ r i)
    {B : ℝ} (hB : 0 ≤ B) (hrB : ∀ i, r i ≤ B) : ‖A‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro y
  have hs : ‖A y‖ ^ 2 ≤ (B * ‖y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 V (A y), mul_pow, PiLp.norm_sq_eq_of_L2 V y, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [hA, norm_smul, Real.norm_of_nonneg (hr i), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr i) (hrB i) 2) (sq_nonneg _)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hs (mul_nonneg hB (norm_nonneg _)))

/-- The product gain for a Schwartz function after a coordinate dilation is uniform
on the product of the exterior half-annuli. -/
private theorem exists_prod_one_add_pow_mul_norm_iteratedFDeriv_schwartz_comp_coordDilation_le
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : 𝓢(PiLp 2 V, E)) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ι → ℝ) (A : PiLp 2 V →L[ℝ] PiLp 2 V)
      (z : PiLp 2 V), (∀ i, 0 ≤ r i) → (∀ x i, A x i = r i • x i) →
      (∀ i, (1 / 2 : ℝ) ≤ ‖z i‖) →
      (∏ i, (1 + r i ^ n)) * ‖iteratedFDeriv ℝ k (η ∘ A) z‖ ≤ C := by
  classical
  let m := n * Fintype.card ι + k
  let S : ℝ := 2 ^ m * (Finset.Iic (m, k)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) η
  have hS (x : PiLp 2 V) : (1 + ‖x‖) ^ m * ‖iteratedFDeriv ℝ k η x‖ ≤ S :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, k)) le_rfl le_rfl η x
  have hS₀ : 0 ≤ S := le_trans (by positivity) (hS (0 : PiLp 2 V))
  refine ⟨2 ^ Fintype.card ι * 2 ^ m * S, by positivity, fun r A z hr hA hz => ?_⟩
  let B := 1 + 2 * ‖A z‖
  have hB : 0 ≤ B := by positivity [B]
  have hB₁ : 1 ≤ B := by simp [B, norm_nonneg]
  have hrB (i : ι) : r i ≤ B := by
    have hri : r i ≤ 2 * ‖A z i‖ := by
      rw [hA, norm_smul, Real.norm_of_nonneg (hr i)]
      nlinarith [mul_nonneg (hr i) (sub_nonneg.mpr (hz i))]
    have hcomp := PiLp.norm_apply_le (A z) i
    linarith [show B = 1 + 2 * ‖A z‖ from rfl]
  have hAop : ‖A‖ ≤ B := coordDilation_norm_le A r hA hr hB hrB
  have hη : ContDiff ℝ k (η : PiLp 2 V → E) := η.smooth _
  have hderiv : ‖iteratedFDeriv ℝ k (η ∘ A) z‖ ≤ ‖iteratedFDeriv ℝ k η (A z)‖ * B ^ k := by
    rw [A.iteratedFDeriv_comp_right hη z (le_rfl : (k : ℕ∞ω) ≤ k)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAop _) (norm_nonneg _)
  have hprod : (∏ i, (1 + r i ^ n)) ≤ (2 : ℝ) ^ Fintype.card ι * B ^ (n * Fintype.card ι) := by
    calc
      _ ≤ ∏ _i : ι, (2 * B ^ n) := by
        apply Finset.prod_le_prod₀ (fun i _ => by positivity [hr i])
        intro i _
        have h1 := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hB₁ n
        have h2 := pow_le_pow_left₀ (hr i) (hrB i) n
        simp only [one_pow] at h1
        linarith
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, mul_pow, pow_mul]
  have hB' : B ≤ 2 * (1 + ‖A z‖) := by simp [B]; linarith
  calc
    _ ≤ ((2 : ℝ) ^ Fintype.card ι * B ^ (n * Fintype.card ι)) *
        (‖iteratedFDeriv ℝ k η (A z)‖ * B ^ k) :=
      mul_le_mul hprod hderiv (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ Fintype.card ι * (B ^ m * ‖iteratedFDeriv ℝ k η (A z)‖) := by
      simp only [m, pow_add]
      ring
    _ ≤ _ := by
      have hBpow := pow_le_pow_left₀ hB hB' m
      rw [mul_pow] at hBpow
      calc
        _ ≤ (2 : ℝ) ^ Fintype.card ι * (2 ^ m * (1 + ‖A z‖) ^ m *
            ‖iteratedFDeriv ℝ k η (A z)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBpow (norm_nonneg _))
            (by positivity)
        _ = (2 : ℝ) ^ Fintype.card ι * 2 ^ m *
            ((1 + ‖A z‖) ^ m * ‖iteratedFDeriv ℝ k η (A z)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hS _) (by positivity)

/-- The coordinate bumps have uniformly bounded derivatives on a compact set away
from the coordinate hyperplanes, for arbitrary nonnegative coordinate scales. -/
private theorem exists_bound_iteratedFDeriv_coordinate_bump_prod_on_compact
    {ι : Type*} [Fintype ι] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing F] [NormedAlgebra ℝ F]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (p : ∀ i, E →L[ℝ] V i) (b : ∀ i, V i → F) (k : ℕ)
    (hb : ∀ i, ContDiff ℝ k (b i)) {R : ℝ}
    (hbzero : ∀ i y, R < ‖y‖ → b i y = 0)
    {K : Set E} (hK : IsCompact K) (hann : ∀ x ∈ K, ∀ i, (1 / 2 : ℝ) ≤ ‖p i x‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : ι → ℝ) (x : E), (∀ i, 0 ≤ τ i) → x ∈ K →
      ‖iteratedFDeriv ℝ k (fun y => ∏ i, b i (τ i • p i y)) x‖ ≤ B := by
  classical
  let T : Set (ι → ℝ) := {τ | ∀ i, τ i ∈ Icc (0 : ℝ) (2 * R)}
  have hT : IsCompact T := isCompact_pi_infinite fun _ => isCompact_Icc
  let G (q : (ι → ℝ) × E) := ∏ i, b i (q.1 i • p i q.2)
  have hG : ContDiff ℝ k G := by
    apply contDiff_prod
    intro i _
    have hτ : ContDiff ℝ k (fun q : (ι → ℝ) × E => q.1 i) :=
      ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst)
    exact (hb i).comp (hτ.smul ((p i).contDiff.comp contDiff_snd))
  obtain ⟨B, hB₀, hB⟩ := exists_bound_iteratedFDeriv_sections_on_compact hT hK hG
  refine ⟨B, hB₀, fun τ x hτ hx => ?_⟩
  by_cases hsmall : ∀ i, τ i ≤ 2 * R
  · exact hB τ (fun i => ⟨hτ i, hsmall i⟩) x hx
  · obtain ⟨i, hi⟩ := not_forall.mp hsmall
    have hbig : R < ‖τ i • p i x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hτ i)]
      nlinarith [lt_of_not_ge hi, mul_nonneg (hτ i) (sub_nonneg.mpr (hann x hx i))]
    have hnear : ∀ᶠ y in 𝓝 x, R < ‖τ i • p i y‖ :=
      (isOpen_lt continuous_const (continuous_const.smul (p i).continuous).norm).mem_nhds hbig
    have heq : (fun y : E => ∏ j, b j (τ j • p j y)) =ᶠ[𝓝 x] (fun _ : E => (0 : F)) := by
      filter_upwards [hnear] with y hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hbzero i _ hy)
    rw [(heq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [norm_iteratedFDeriv_zero] using hB₀
    · simpa [iteratedFDeriv_const_of_ne hk] using hB₀

/-- Uniform derivative bounds for coordinate bumps on the fixed Euclidean annuli. -/
private theorem exists_bound_iteratedFDeriv_coordinate_bump_prod
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, ProperSpace (V i)]
    {F : Type*} [NormedCommRing F] [NormedAlgebra ℝ F]
    (b : ∀ i, V i → F) (k : ℕ) (hb : ∀ i, ContDiff ℝ k (b i))
    {R : ℝ} (hbzero : ∀ i y, R < ‖y‖ → b i y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : ι → ℝ) (x : PiLp 2 V), (∀ i, 0 ≤ τ i) →
      (∀ i, ‖x i‖ ∈ Icc (1 / 2 : ℝ) 2) →
      ‖iteratedFDeriv ℝ k (fun y : PiLp 2 V => ∏ i, b i (τ i • y i)) x‖ ≤ B := by
  exact exists_bound_iteratedFDeriv_coordinate_bump_prod_on_compact
    (fun i => PiLp.proj (𝕜 := ℝ) 2 V i) b k hb hbzero
    isCompact_piLp_fixed_annuli (fun x hx i => (hx i).1)

private theorem contDiffAt_coordinate_norm_cpow_prod
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (s : ι → ℂ) (k : ℕ) (x : PiLp 2 V) (hx : ∀ i, x i ≠ 0) :
    ContDiffAt ℝ k (fun y : PiLp 2 V => ∏ i, (‖y i‖ : ℂ) ^ s i) x := by
  apply contDiffAt_prod
  intro i _
  let p : PiLp 2 V →L[ℝ] V i := PiLp.proj (𝕜 := ℝ) 2 V i
  have hpos : 0 < ‖p x‖ := norm_pos_iff.mpr (hx i)
  have hnorm : ContDiffAt ℝ k (fun y => ‖p y‖) x :=
    (contDiffAt_norm ℝ (hx i)).comp x p.contDiff.contDiffAt
  have hlog : ContDiffAt ℝ k (fun y => (Real.log ‖p y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hnorm.log hpos.ne')
  refine (hlog.mul (contDiffAt_const (c := s i))).cexp.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ y in 𝓝 x, 0 < ‖p y‖ :=
    (isOpen_lt continuous_const p.continuous.norm).mem_nhds hpos
  filter_upwards [hnear] with y hy
  change (‖p y‖ : ℂ) ^ s i = Complex.exp ((Real.log ‖p y‖ : ℂ) * s i)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.ofReal_log hy.le]

/-- For fixed complex exponents, the product of coordinate norm powers is smooth
away from the coordinate hyperplanes and has bounded derivatives on the annuli. -/
private theorem exists_bound_iteratedFDeriv_coordinate_norm_cpow_prod
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, ProperSpace (V i)] (s : ι → ℂ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : PiLp 2 V), (∀ i, ‖x i‖ ∈ Icc (1 / 2 : ℝ) 2) →
      ‖iteratedFDeriv ℝ k (fun y : PiLp 2 V => ∏ i, (‖y i‖ : ℂ) ^ s i) x‖ ≤ B := by
  let K : Set (PiLp 2 V) := {x | ∀ i, ‖x i‖ ∈ Icc (1 / 2 : ℝ) 2}
  let f (y : PiLp 2 V) := ∏ i, (‖y i‖ : ℂ) ^ s i
  have hsmooth (x : PiLp 2 V) (hx : x ∈ K) : ContDiffAt ℝ k f x :=
    contDiffAt_coordinate_norm_cpow_prod s k x (fun i => norm_pos_iff.mp
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hx i).1))
  have hcontinuous : ContinuousOn (fun x => ‖iteratedFDeriv ℝ k f x‖) K := fun x hx =>
    ((hsmooth x hx).continuousAt_iteratedFDeriv (le_rfl : (k : ℕ∞ω) ≤ k)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_piLp_fixed_annuli.image_of_continuousOn hcontinuous).bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun x hx => (hB ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩

private def productDerivativeBound (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j * b (k - j)

private theorem productDerivativeBound_nonneg {a b : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (k : ℕ) :
    0 ≤ productDerivativeBound a b k :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha j)) (hb (k - j))

private theorem weighted_norm_iteratedFDeriv_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {f g : E → ℂ}
    {k : ℕ} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    {w : ℝ} (hw : 0 ≤ w) {a b : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hfa : ∀ j, ‖iteratedFDeriv ℝ j f x‖ ≤ a j)
    (hgb : ∀ j, w * ‖iteratedFDeriv ℝ j g x‖ ≤ b j) :
    w * ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ productDerivativeBound a b k := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx
    (le_rfl : (k : ℕ∞ω) ≤ k)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  refine (mul_le_mul_of_nonneg_left h hw).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [show w * ((k.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
      ‖iteratedFDeriv ℝ (k - j) g x‖) = (k.choose j : ℝ) *
      (‖iteratedFDeriv ℝ j f x‖ * (w * ‖iteratedFDeriv ℝ (k - j) g x‖)) by ring]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul (hfa j) (hgb (k - j)) (by positivity) (ha j)) (Nat.cast_nonneg (k.choose j))

private theorem integral_norm_le_of_fixed_support
    {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    (μ : Measure E) {K : Set E} (hK : MeasurableSet K) (hKfin : μ K < ⊤)
    {f : E → F} (hs : Function.support f ⊆ K) {B : ℝ}
    (hB : ∀ x ∈ K, ‖f x‖ ≤ B) :
    (∫ x, ‖f x‖ ∂μ) ≤ B * μ.real K := by
  have hInd : K.indicator (fun x => ‖f x‖) = fun x => ‖f x‖ := by
    funext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · have hfx : f x = 0 := Function.notMem_support.1 (fun h => hx (hs h))
      rw [indicator_of_notMem hx, hfx, norm_zero]
  rw [← hInd, integral_indicator hK]
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x => ‖f x‖) hKfin
    (fun x hx => by simpa only [Real.norm_of_nonneg (norm_nonneg (f x))] using hB x hx)
  exact (le_abs_self _).trans h

section NormalizedShell

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

/-- The factors of a shell after normalization to the fixed product annulus. -/
private def archProductNormalizedCutoffShell
    (η : 𝓢(PiLp 2 V, ℂ)) (b : ∀ i, V i → ℂ) (d : ι → ℕ) (s : ι → ℂ)
    (c : ℝ) (τ : ι → ℝ) (A : PiLp 2 V →L[ℝ] PiLp 2 V) (z : PiLp 2 V) : ℂ :=
  (∏ i, (dyadicAnnulusProfile ‖z i‖ : ℂ)) *
    ((Real.smoothTransition (c * (∏ i, ‖z i‖ ^ d i) - 1) : ℂ) *
      ((∏ i, b i (τ i • z i)) * ((∏ i, (‖z i‖ : ℂ) ^ s i) * η (A z))))

set_option maxHeartbeats 650000 in
/-- The normalized product shell is smooth and compactly supported. Its zeroth and
fixed-order derivative masses have simultaneous Schwartz decay in the radial scales. -/
private theorem exists_bound_archProductNormalizedCutoffShell_mass
    [∀ i, ProperSpace (V i)] [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)]
    (μ : Measure (PiLp 2 V)) [IsFiniteMeasureOnCompacts μ]
    (η : 𝓢(PiLp 2 V, ℂ)) (b : ∀ i, V i → ℂ) (d : ι → ℕ) (s : ι → ℂ)
    (hb : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (b i)) {R : ℝ}
    (hbzero : ∀ i y, R < ‖y‖ → b i y = 0) (n k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r τ : ι → ℝ) (c : ℝ) (A : PiLp 2 V →L[ℝ] PiLp 2 V),
      (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ τ i) → 0 ≤ c → (∀ x i, A x i = r i • x i) →
      let g := archProductNormalizedCutoffShell η b d s c τ A
      ContDiff ℝ k g ∧ HasCompactSupport g ∧
      ((∫ x, ‖g x‖ ∂μ) + ∫ x, ‖iteratedFDeriv ℝ k g x‖ ∂μ) ≤
        B * ∏ i, (1 + r i ^ n)⁻¹ := by
  classical
  let K : Set (PiLp 2 V) := {x | ∀ i, ‖x i‖ ∈ Icc (1 / 2 : ℝ) 2}
  have hK : IsCompact K := isCompact_piLp_fixed_annuli
  let U : Set (PiLp 2 V) := {x | ∀ i, x i ≠ 0}
  have hU : IsOpen U := by
    have hEq : U = (⋂ i, (PiLp.proj (𝕜 := ℝ) 2 V i) ⁻¹' ({0} : Set (V i))ᶜ) := by
      ext x
      simp [U]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isClosed_singleton.isOpen_compl.preimage
      (PiLp.proj (𝕜 := ℝ) 2 V i).continuous
  have hKU : K ⊆ U := fun x hx i => norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hx i).1)
  let part (x : PiLp 2 V) : ℂ := ∏ i, (dyadicAnnulusProfile ‖x i‖ : ℂ)
  have hpart (m : ℕ) : ContDiff ℝ m part := by
    apply contDiff_prod
    intro i _
    have hprofile : ContDiff ℝ m (fun x : V i => dyadicAnnulusProfile ‖x‖) :=
      contDiff_dyadicAnnulusProfile_norm.of_le (by simp)
    exact Complex.ofRealCLM.contDiff.comp
      (hprofile.comp (PiLp.proj (𝕜 := ℝ) 2 V i).contDiff)
  have hpartSupp : Function.support part ⊆ K := by
    intro x hx i
    refine ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [dyadicAnnulusProfile_eq_zero_of_le_half h.le]))
    · exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [dyadicAnnulusProfile_eq_zero_of_two_le h.le]))
  have hpartBound (m : ℕ) :
      ∃ P : ℝ, 0 ≤ P ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ m part x‖ ≤ P := by
    obtain ⟨P, hP⟩ := (hK.image (hpart m).continuous_iteratedFDeriv'.norm).bddAbove
    exact ⟨max 0 P, le_max_left _ _, fun x hx => (hP ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩
  choose P hP₀ hP using hpartBound
  choose C hC₀ hC using fun m => exists_bound_iteratedFDeriv_coupled_annular_norm_cutoff
    (V := V) d m
  choose Q hQ₀ hQ using fun m => exists_bound_iteratedFDeriv_coordinate_bump_prod
    b m (fun i => (hb i).of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))) hbzero
  choose S hS₀ hS using fun m => exists_bound_iteratedFDeriv_coordinate_norm_cpow_prod
    (V := V) s m
  choose D hD₀ hD using fun m => exists_prod_one_add_pow_mul_norm_iteratedFDeriv_schwartz_comp_coordDilation_le
    η n m
  let F := productDerivativeBound P
    (productDerivativeBound C (productDerivativeBound Q (productDerivativeBound S D)))
  have hF (m : ℕ) : 0 ≤ F m := productDerivativeBound_nonneg hP₀
    (productDerivativeBound_nonneg hC₀ (productDerivativeBound_nonneg hQ₀
      (productDerivativeBound_nonneg hS₀ hD₀))) m
  refine ⟨(F 0 + F k) * μ.real K, by positivity [hF 0, hF k], fun r τ c A hr hτ hc hA => ?_⟩
  let g := archProductNormalizedCutoffShell η b d s c τ A
  let cf (x : PiLp 2 V) : ℝ := Real.smoothTransition (c * (∏ i, ‖x i‖ ^ d i) - 1)
  let cg (x : PiLp 2 V) : ℂ := cf x
  let qp (x : PiLp 2 V) : ℂ := ∏ i, b i (τ i • x i)
  let sp (x : PiLp 2 V) : ℂ := ∏ i, (‖x i‖ : ℂ) ^ s i
  let f : PiLp 2 V → ℂ := η ∘ A
  have hcf (m : ℕ) : ContDiff ℝ m cf := by
    let G (q : ℝ × PiLp 2 V) := Real.smoothTransition (q.1 * (∏ i, ‖q.2 i‖ ^ d i) - 1)
    let incl (x : PiLp 2 V) := (c, x)
    change ContDiff ℝ m (G ∘ incl)
    have hG : ContDiff ℝ m G := contDiff_coupled_annular_norm_cutoff_joint (V := V) d m
    have hincl : ContDiff ℝ m incl := contDiff_prodMk_right c
    exact hG.comp hincl
  have hcg (m : ℕ) : ContDiff ℝ m cg := by
    change ContDiff ℝ m (Complex.ofRealCLM ∘ cf)
    exact Complex.ofRealCLM.contDiff.comp (hcf m)
  have hqp (m : ℕ) : ContDiff ℝ m qp := by
    apply contDiff_prod
    intro i _
    exact ((hb i).of_le (by simp : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp
      (ContDiff.const_smul (τ i) (PiLp.proj (𝕜 := ℝ) 2 V i).contDiff)
  have hsp (m : ℕ) : ContDiffOn ℝ m sp U := fun x hx =>
    (contDiffAt_coordinate_norm_cpow_prod s m x hx).contDiffWithinAt
  have hf (m : ℕ) : ContDiff ℝ m f := (η.smooth _).comp A.contDiff
  have hsg (m : ℕ) : ContDiffOn ℝ m (fun y => sp y * f y) U :=
    (hsp m).mul (hf m).contDiffOn
  have hqg (m : ℕ) : ContDiffOn ℝ m (fun y => qp y * (sp y * f y)) U :=
    (hqp m).contDiffOn.mul (hsg m)
  have hcg' (m : ℕ) : ContDiffOn ℝ m (fun y => cg y * (qp y * (sp y * f y))) U :=
    (hcg m).contDiffOn.mul (hqg m)
  have hgOn (m : ℕ) : ContDiffOn ℝ m g U := (hpart m).contDiffOn.mul (hcg' m)
  have hgsupp : Function.support g ⊆ K := by
    intro x hx
    apply hpartSupp
    intro hp
    exact hx (mul_eq_zero_of_left hp _)
  have hgcompact : HasCompactSupport g :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hgsupp hK.isClosed)
  have hg (m : ℕ) : ContDiff ℝ m g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hgOn m).contDiffAt (hU.mem_nhds hx)
    · have hxK : x ∈ Kᶜ := fun h => hx (hKU h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact Function.notMem_support.1 (fun h => hy (hgsupp h))
  let W := ∏ i, (1 + r i ^ n)
  have hW : 0 < W := Finset.prod_pos fun i _ => by positivity [hr i]
  have hCg (m : ℕ) (x : PiLp 2 V) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ m cg x‖ ≤ C m := by
    change ‖iteratedFDeriv ℝ m (Complex.ofRealLI ∘ cf) x‖ ≤ C m
    simpa only [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hcf m).contDiffAt
      (le_rfl : (m : ℕ∞ω) ≤ m)] using hC m c x hc hx
  have hWeighted (m : ℕ) (x : PiLp 2 V) (hx : x ∈ K) :
      W * ‖iteratedFDeriv ℝ m g x‖ ≤ F m := by
    have hxu := hKU hx
    have h₁ (j : ℕ) : W * ‖iteratedFDeriv ℝ j (fun y => sp y * f y) x‖ ≤
        productDerivativeBound S D j :=
      weighted_norm_iteratedFDeriv_mul_le hU hxu (hsp j) (hf j).contDiffOn hW.le
        hS₀ (fun m => hS m x hx) (fun m => hD m r A x hr hA (fun i => (hx i).1))
    have h₂ (j : ℕ) : W * ‖iteratedFDeriv ℝ j (fun y => qp y * (sp y * f y)) x‖ ≤
        productDerivativeBound Q (productDerivativeBound S D) j :=
      weighted_norm_iteratedFDeriv_mul_le hU hxu (hqp j).contDiffOn (hsg j) hW.le
        hQ₀ (fun m => hQ m τ x hτ hx) h₁
    have h₃ (j : ℕ) : W * ‖iteratedFDeriv ℝ j (fun y => cg y * (qp y * (sp y * f y))) x‖ ≤
        productDerivativeBound C (productDerivativeBound Q (productDerivativeBound S D)) j :=
      weighted_norm_iteratedFDeriv_mul_le hU hxu (hcg j).contDiffOn (hqg j) hW.le
        hC₀ (fun m => hCg m x hx) h₂
    exact weighted_norm_iteratedFDeriv_mul_le hU hxu (hpart m).contDiffOn (hcg' m) hW.le
      hP₀ (fun j => hP j x hx) h₃
  have hInt (m : ℕ) : (∫ x, ‖iteratedFDeriv ℝ m g x‖ ∂μ) ≤ F m * W⁻¹ * μ.real K := by
    refine integral_norm_le_of_fixed_support μ hK.isClosed.measurableSet hK.measure_lt_top
      ((support_iteratedFDeriv_subset m).trans (closure_minimal hgsupp hK.isClosed)) ?_
    intro x hx
    rw [← div_eq_mul_inv, le_div_iff₀ hW, mul_comm]
    exact hWeighted m x hx
  refine ⟨hg k, hgcompact, ?_⟩
  have hZero : (∫ x, ‖g x‖ ∂μ) ≤ F 0 * W⁻¹ * μ.real K := by
    simpa only [norm_iteratedFDeriv_zero] using hInt 0
  calc
    _ ≤ F 0 * W⁻¹ * μ.real K + F k * W⁻¹ * μ.real K := add_le_add hZero (hInt k)
    _ = _ := by
      rw [Finset.prod_inv_distrib]
      change _ = _ * W⁻¹
      ring

/-- The source symbol with the two smooth cutoffs before dyadic normalization. -/
private def archProductCutoffSymbol
    (η : 𝓢(PiLp 2 V, ℂ)) (b : ∀ i, V i → ℂ) (d : ι → ℕ) (s : ι → ℂ)
    (c : ℝ) (δ : ι → ℝ) (x : PiLp 2 V) : ℂ :=
  (Real.smoothTransition (c * (∏ i, ‖x i‖ ^ d i) - 1) : ℂ) *
    ((∏ i, b i (δ i • x i)) * ((∏ i, (‖x i‖ : ℂ) ^ s i) * η x))

private theorem archProductCutoffSymbol_eq_zero_on_coordinate_hyperplanes
    (η : 𝓢(PiLp 2 V, ℂ)) (b : ∀ i, V i → ℂ) (d : ι → ℕ) (s : ι → ℂ)
    (c : ℝ) (δ : ι → ℝ) (x : PiLp 2 V) (hd : ∀ i, 0 < d i) :
    (∃ i : ι, x i = 0) → archProductCutoffSymbol η b d s c δ x = 0 := by
  intro ⟨i, hi⟩
  have hprod : ∏ i, ‖x i‖ ^ d i = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hi, norm_zero, zero_pow (hd i).ne'])
  simp [archProductCutoffSymbol, hprod, Real.smoothTransition.zero_of_nonpos]

/-- A normalized dyadic shell pulls out only a constant complex power of the
coordinate scales. That constant has norm one for purely imaginary exponents. -/
private theorem archProductDyadicShell_cutoffSymbol_eq_const_mul
    (η : 𝓢(PiLp 2 V, ℂ)) (b : ∀ i, V i → ℂ) (d : ι → ℕ) (s : ι → ℂ)
    (c : ℝ) (δ : ι → ℝ) (j : ι → ℤ) (A : PiLp 2 V →L[ℝ] PiLp 2 V)
    (hA : ∀ z i, A z i = ((2 : ℝ) ^ j i) • z i) :
    let r (i : ι) := (2 : ℝ) ^ j i
    let u : ℂ := ∏ i, (r i : ℂ) ^ s i
    archProductDyadicShell (archProductCutoffSymbol η b d s c δ) j =
      fun z => u * archProductNormalizedCutoffShell η b d s (c * ∏ i, r i ^ d i)
        (fun i => δ i * r i) A z := by
  intro r u
  have hr (i : ι) : 0 < r i := by dsimp [r]; positivity
  funext z
  have hAz : (toLp 2 fun i => r i • z i) = A z := by
    ext i
    exact (hA z i).symm
  have hNorm (i : ι) : ‖A z i‖ = r i * ‖z i‖ := by
    rw [hA, norm_smul, Real.norm_of_nonneg (hr i).le]
  have hPow (i : ι) : (‖A z i‖ : ℂ) ^ s i =
      (r i : ℂ) ^ s i * (‖z i‖ : ℂ) ^ s i := by
    rw [hNorm, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (hr i).le (norm_nonneg _) _
  have hMod : (∏ i, ‖A z i‖ ^ d i) = (∏ i, r i ^ d i) * (∏ i, ‖z i‖ ^ d i) := by
    simp_rw [hNorm, mul_pow, Finset.prod_mul_distrib]
  have hBumps : (∏ i, b i (δ i • A z i)) = ∏ i, b i ((δ i * r i) • z i) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [hA, smul_smul]
  have hPhase : (∏ i, (‖A z i‖ : ℂ) ^ s i) = u * (∏ i, (‖z i‖ : ℂ) ^ s i) := by
    simp_rw [hPow, Finset.prod_mul_distrib]
    rfl
  rw [archProductDyadicShell_apply]
  change (∏ i, dyadicAnnulusProfile ‖z i‖) •
      archProductCutoffSymbol η b d s c δ (toLp 2 fun i => r i • z i) = _
  rw [hAz]
  simp only [archProductCutoffSymbol, archProductNormalizedCutoffShell]
  rw [hMod, hBumps, hPhase, ← mul_assoc c, Complex.real_smul, Complex.ofReal_prod]
  ring

/-- Uniform mass bounds for the dyadic shells of the unnormalized cutoff symbol. -/
private theorem exists_bound_archProductCutoffSymbol_dyadicShell_mass
    [∀ i, ProperSpace (V i)] [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)]
    (μ : Measure (PiLp 2 V)) [IsFiniteMeasureOnCompacts μ]
    (η : 𝓢(PiLp 2 V, ℂ)) (b : ∀ i, V i → ℂ) (d : ι → ℕ) (s : ι → ℂ)
    (hb : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (b i)) {R : ℝ} (hbzero : ∀ i y, R < ‖y‖ → b i y = 0)
    (hs : ∀ i, (s i).re = 0) (n k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (δ : ι → ℝ) (j : ι → ℤ)
      (A : PiLp 2 V →L[ℝ] PiLp 2 V),
      0 ≤ c → (∀ i, 0 ≤ δ i) → (∀ z i, A z i = ((2 : ℝ) ^ j i) • z i) →
      let g := archProductDyadicShell (archProductCutoffSymbol η b d s c δ) j
      ContDiff ℝ k g ∧ HasCompactSupport g ∧
      ((∫ x, ‖g x‖ ∂μ) + ∫ x, ‖iteratedFDeriv ℝ k g x‖ ∂μ) ≤
        B * ∏ i, (1 + ((2 : ℝ) ^ j i) ^ n)⁻¹ := by
  obtain ⟨B, hB, hmass⟩ :=
    exists_bound_archProductNormalizedCutoffShell_mass μ η b d s hb hbzero n k
  refine ⟨B, hB, fun c δ j A hc hδ hA => ?_⟩
  let r (i : ι) := (2 : ℝ) ^ j i
  let u : ℂ := ∏ i, (r i : ℂ) ^ s i
  let c' := c * ∏ i, r i ^ d i
  let τ (i : ι) := δ i * r i
  let f := archProductNormalizedCutoffShell η b d s c' τ A
  have hr (i : ι) : 0 < r i := by dsimp [r]; positivity
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hr i), hs i, Real.rpow_zero]
  obtain ⟨hf, hfcompact, hfbound⟩ := hmass r τ c' A (fun i => (hr i).le)
    (fun i => mul_nonneg (hδ i) (hr i).le)
    (mul_nonneg hc (Finset.prod_nonneg fun i _ => pow_nonneg (hr i).le _)) hA
  simp only [archProductDyadicShell_cutoffSymbol_eq_const_mul η b d s c δ j A hA]
  change ContDiff ℝ k (fun z => u * f z) ∧ HasCompactSupport (fun z => u * f z) ∧
    ((∫ x, ‖u * f x‖ ∂μ) + ∫ x, ‖iteratedFDeriv ℝ k (fun z => u * f z) x‖ ∂μ) ≤
      B * ∏ i, (1 + r i ^ n)⁻¹
  refine ⟨contDiff_const.mul hf, hfcompact.mul_left, ?_⟩
  have hDeriv (x : PiLp 2 V) :
      ‖iteratedFDeriv ℝ k (fun z => u * f z) x‖ = ‖iteratedFDeriv ℝ k f x‖ := by
    change ‖iteratedFDeriv ℝ k (fun z => u • f z) x‖ = _
    rw [iteratedFDeriv_const_smul_apply' hf.contDiffAt, norm_smul, hu, one_mul]
  simp_rw [norm_mul, hu, one_mul, hDeriv]
  exact hfbound

end NormalizedShell

section NormalizedShellFourier

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)]
  [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)]

local instance instArchCutoffDecayGenericFiniteDimensional : FiniteDimensional ℝ (PiLp 2 V) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ (∀ i, V i)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (∀ i, V i)).injective

private def normalizedShellDilation (r : ι → ℝ) : PiLp 2 V →L[ℝ] PiLp 2 V :=
  (PiLp.continuousLinearEquiv 2 ℝ V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => r i • PiLp.proj (𝕜 := ℝ) 2 V i)

/-- Inverse volume decay in each frequency coordinate, uniformly in both cutoff scales. -/
private theorem exists_bound_norm_fourier_archProductCutoffSymbol
    (η : 𝓢(PiLp 2 V, ℂ)) (b : ∀ i, V i → ℂ) (d : ι → ℕ) (s : ι → ℂ)
    (hb : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (b i)) {R : ℝ} (hbzero : ∀ i y, R < ‖y‖ → b i y = 0)
    (hs : ∀ i, (s i).re = 0) (hd : ∀ i, 0 < d i)
    {n : ℕ} (hDimPos : ∀ i, 0 < Module.finrank ℝ (V i))
    (hDimLt : ∀ i, Module.finrank ℝ (V i) < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (δ : ι → ℝ), 0 ≤ c → (∀ i, 0 ≤ δ i) →
      ∀ w : PiLp 2 V, ‖𝓕 (archProductCutoffSymbol η b d s c δ) w‖ ≤
        B * ∏ i, (1 + (2 * Real.pi * ‖w i‖) ^ Module.finrank ℝ (V i))⁻¹ := by
  let : ∀ i, ProperSpace (V i) := fun i => FiniteDimensional.proper ℝ (V i)
  let k := n * Fintype.card ι
  obtain ⟨B, hB, hFourier⟩ :=
    exists_bound_norm_fourier_of_coordinate_dyadicShells (V := V) hDimPos hDimLt
  obtain ⟨C, hC, hMass⟩ :=
    exists_bound_archProductCutoffSymbol_dyadicShell_mass (volume : Measure (PiLp 2 V))
      η b d s hb hbzero hs n k
  refine ⟨C * B, mul_nonneg hC hB, fun c δ hc hδ w => ?_⟩
  let f := archProductCutoffSymbol η b d s c δ
  let g := archProductDyadicShell f
  let r (j : ι → ℤ) (i : ι) := (2 : ℝ) ^ j i
  let A (j : ι → ℤ) := normalizedShellDilation (V := V) (r j)
  have hA (j : ι → ℤ) (z : PiLp 2 V) (i : ι) : A j z i = r j i • z i := rfl
  have hg (j : ι → ℤ) := hMass c δ j (A j) hc hδ (hA j)
  have hsum : ∀ᵐ x ∂(volume : Measure (PiLp 2 V)),
      HasSum (fun j => g j (toLp 2 fun i => (r j i)⁻¹ • x i)) (f x) :=
    Eventually.of_forall fun x => hasSum_archProductDyadicShell
      (fun x => archProductCutoffSymbol_eq_zero_on_coordinate_hyperplanes η b d s c δ x hd) x
  exact hFourier f g (fun j => (hg j).1) (fun j => (hg j).2.1) hsum C hC
    (fun j => (hg j).2.2) w

end NormalizedShellFourier

section UnitBump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A smooth radial bump equal to one on the unit ball and zero at radius two. -/
@[expose]
def archEuclideanUnitBump (x : V) : ℝ := Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

theorem contDiff_archEuclideanUnitBump : ContDiff ℝ (∞ : ℕ∞ω) (archEuclideanUnitBump : V → ℝ) := by
  apply Real.smoothTransition.contDiff.comp
  exact (contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _

omit [InnerProductSpace ℝ V] in
theorem archEuclideanUnitBump_eq_one {x : V} (hx : ‖x‖ ≤ 1) : archEuclideanUnitBump x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ V] in
theorem archEuclideanUnitBump_eq_zero {x : V} (hx : 2 ≤ ‖x‖) : archEuclideanUnitBump x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

omit [InnerProductSpace ℝ V] in
theorem archEuclideanUnitBump_mem_Icc (x : V) : archEuclideanUnitBump x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, ProperSpace (E i)]

/-- A coordinatewise product of positive dilates of the unit bump is smooth and compactly supported. -/
theorem hasCompactSupport_archEuclideanUnitBump_prod (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (fun x : PiLp 2 E ↦ ∏ i, archEuclideanUnitBump (δ • x i)) := by
  let S : Set (PiLp 2 E) := (PiLp.homeomorph 2 E) ⁻¹' (univ.pi fun i ↦ Metric.closedBall (0 : E i) (2 / δ))
  have hS : IsCompact S := (PiLp.homeomorph 2 E).isCompact_preimage.mpr
    (isCompact_univ_pi (fun i ↦ isCompact_closedBall (0 : E i) (2 / δ)))
  apply HasCompactSupport.of_support_subset_isCompact hS
  intro x hx
  change ∀ i ∈ (univ : Set ι), x i ∈ Metric.closedBall 0 (2 / δ)
  intro i _
  by_contra h
  have hgt : 2 / δ < ‖x i‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using h
  have hzero : archEuclideanUnitBump (δ • x i) = 0 := by
    apply archEuclideanUnitBump_eq_zero
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact ((div_lt_iff₀ hδ).mp hgt).le.trans_eq (mul_comm _ _)
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hzero)

end UnitBump

section Archimedean

variable (F : Type*) [Field F] [NumberField F]

local notation "A∞" => InfiniteAdeleRing F
local notation "R" => {w : InfinitePlace F // w.IsReal}
local notation "C" => {w : InfinitePlace F // w.IsComplex}
local notation "I" => R ⊕ C
local notation "V" => ArchEuclideanBlock F
local notation "P" => PiLp 2 V
local notation "S₀" => (∅ : Finset (HeightOneSpectrum (𝓞 F)))
local notation "A₀" => SAdeleRing F S₀
local notation "B∞" => SchwartzBruhat (Multiplicative A∞)
local notation "B₀" => SchwartzBruhat (Multiplicative A₀)
local notation "ν∞" => Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)
local notation "χ∞" => sAdeleStandardCharacter F S₀

local instance instArchCutoffDecayCompletionMeasurable (w : InfinitePlace F) :
    MeasurableSpace w.Completion := borel _
local instance instArchCutoffDecayCompletionBorel (w : InfinitePlace F) :
    BorelSpace w.Completion := ⟨rfl⟩
local instance instArchCutoffDecayCompletionSecondCountable (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
local instance instArchCutoffDecayAdelesMeasurable : MeasurableSpace A∞ :=
  inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
local instance instArchCutoffDecayAdelesBorel : BorelSpace A∞ :=
  inferInstanceAs (BorelSpace ((w : InfinitePlace F) → w.Completion))
local instance instArchCutoffDecayEmptyMeasurable : MeasurableSpace A₀ :=
  instMeasurableSpaceSAdeleRing F S₀

/-- The product Euclidean Schwartz maps give the archimedean Schwartz–Bruhat
functions with the same coordinates used for the Fourier bound. -/
theorem archEuclideanSchwartzBruhat_equiv :
    ∃ J : SchwartzMap P ℂ ≃L[ℂ] SchwartzBruhat (Multiplicative (InfiniteAdeleRing F)),
      ∀ f x, J f (Multiplicative.ofAdd x) = f (archTamagawaEuclideanChart F x) := by
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  let D : P ≃L[ℝ] mixedEmbedding.mixedSpace F :=
    (PiLp.continuousLinearEquiv 2 ℝ V).trans (ContinuousLinearEquiv.sumPiEquivProdPi ℝ R C V)
  let L := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D.symm (F := ℂ)
  let Q := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D (F := ℂ)
  let E := ContinuousLinearEquiv.equivOfInverse L Q
    (fun f ↦ SchwartzMap.ext fun x ↦ congrArg f (D.symm_apply_apply x))
    (fun f ↦ SchwartzMap.ext fun x ↦ congrArg f (D.apply_symm_apply x))
  refine ⟨E.trans J, fun f x ↦ ?_⟩
  change J (L f) (Multiplicative.ofAdd x) = _
  rw [hJ]
  change f (D.symm (InfiniteAdeleRing.ringEquiv_mixedSpace F x)) = _
  rfl

/-- The slots in the mixed real-complex product index all the infinite places. -/
private def archEuclideanSlotEquiv : I ≃ InfinitePlace F :=
  (Equiv.sumCongr (Equiv.refl R)
    (Equiv.subtypeEquivRight fun _ : InfinitePlace F => InfinitePlace.not_isReal_iff_isComplex).symm).trans
      (Equiv.sumCompl fun w : InfinitePlace F => w.IsReal)

omit [NumberField F] in
private theorem archEuclideanBlock_finrank_eq_mult (i : I) :
    Module.finrank ℝ (V i) = (archEuclideanSlotEquiv F i).mult := by
  cases i with
  | inl r =>
    change Module.finrank ℝ ℝ = r.val.mult
    rw [Module.finrank_self, r.property.mult_eq_one]
  | inr c =>
    change Module.finrank ℝ ℂ = c.val.mult
    rw [Complex.finrank_real_complex, c.property.mult_eq_two]

private theorem norm_archTamagawaEuclideanChart_apply (x : InfiniteAdeleRing F) (i : I) :
    ‖(archTamagawaEuclideanChart F x) i‖ = ‖x (archEuclideanSlotEquiv F i)‖ := by
  cases i with
  | inl r =>
    change ‖extensionEmbeddingOfIsReal r.property (x r.val)‖ = ‖x r.val‖
    exact (isometry_extensionEmbeddingOfIsReal r.property).norm_map_of_map_zero (map_zero _) _
  | inr c =>
    change ‖extensionEmbedding c.val (x c.val)‖ = ‖x c.val‖
    exact (isometry_extensionEmbedding c.val).norm_map_of_map_zero (map_zero _) _

omit [NumberField F] in
private theorem norm_le_norm_archTamagawaEuclideanFrequency_apply (y : InfiniteAdeleRing F) (i : I) :
    ‖y (archEuclideanSlotEquiv F i)‖ ≤ ‖(archTamagawaEuclideanFrequency F y) i‖ := by
  cases i with
  | inl r =>
    change ‖y r.val‖ ≤ ‖extensionEmbeddingOfIsReal r.property (y r.val)‖
    rw [(isometry_extensionEmbeddingOfIsReal r.property).norm_map_of_map_zero (map_zero _) _]
  | inr c =>
    change ‖y c.val‖ ≤ ‖(2 : ℝ) • star (extensionEmbedding c.val (y c.val))‖
    rw [norm_smul, norm_star, (isometry_extensionEmbedding c.val).norm_map_of_map_zero (map_zero _) _]
    norm_num
    linarith [norm_nonneg (y c.val)]

/-- Compare the Euclidean inverse-frequency weight with the product of the
inverse normalized volume weights of the completions. -/
private theorem archTamagawaEuclidean_frequency_weight_le (y : InfiniteAdeleRing F) :
    (∏ i : I, (1 + (2 * Real.pi * ‖(archTamagawaEuclideanFrequency F y) i‖) ^
      Module.finrank ℝ (V i))⁻¹) ≤
      ∏ w : InfinitePlace F, (1 + ‖y w‖ ^ w.mult)⁻¹ := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  calc
    _ ≤ ∏ i : I, (1 + ‖y (archEuclideanSlotEquiv F i)‖ ^
        (archEuclideanSlotEquiv F i).mult)⁻¹ := by
      apply Finset.prod_le_prod₀ (fun i _ => by positivity)
      intro i _
      rw [archEuclideanBlock_finrank_eq_mult]
      apply inv_anti₀ (by positivity)
      apply add_le_add le_rfl
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_le_norm_archTamagawaEuclideanFrequency_apply F y i).trans
        (le_mul_of_one_le_left (norm_nonneg _) hpi)
    _ = _ := Fintype.prod_equiv (archEuclideanSlotEquiv F) _ _ (fun _ => rfl)

private def archCutoffDecayEmptyStageEquiv : Multiplicative A₀ ≃ₜ* Multiplicative A∞ :=
  { toMulEquiv := (AddEquiv.prodUnique (M := A∞)
      (N := (v : S₀) → v.val.adicCompletion F)).toMultiplicative
    continuous_toFun := continuous_fst
    continuous_invFun := continuous_id.prodMk continuous_const }

/-- Every Schwartz–Bruhat test at the empty finite stage has its usual Euclidean
Schwartz representative in the additive Tamagawa chart. -/
private theorem exists_archEuclideanSchwartzMap_of_empty (η : B₀) :
    ∃ ηe : 𝓢(P, ℂ), ∀ x : InfiniteAdeleRing F,
      η (Multiplicative.ofAdd (x, 0)) = ηe (archTamagawaEuclideanChart F x) := by
  let G := Multiplicative (InfiniteAdeleRing F)
  let : T2Space G := inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
  let : LocallyCompactSpace G := InfiniteAdeleRing.locallyCompactSpace F
  let : T2Space (Multiplicative A₀) := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S₀) → v.val.adicCompletion F)))
  let : LocallyCompactSpace (Multiplicative A₀) := inferInstanceAs (LocallyCompactSpace A₀)
  let e := archCutoffDecayEmptyStageEquiv F
  let ηa : SchwartzBruhat G := ⟨_, schwartzBruhat_mem_comp_equiv e.symm η.property⟩
  obtain ⟨J, hJ⟩ := archEuclideanSchwartzBruhat_equiv F
  obtain ⟨ηe, hηe⟩ := J.surjective ηa
  refine ⟨ηe, fun x => ?_⟩
  rw [← hJ ηe x, hηe]
  change η (Multiplicative.ofAdd (x, 0)) =
    η (Multiplicative.ofAdd (x, default))
  rw [show (default : (v : S₀) → v.val.adicCompletion F) = 0 from Subsingleton.elim _ _]

private theorem product_coordinate_cpow_eq_exp_log_product
    {J : Type*} [Fintype J] (a : J → ℝ) (ha : ∀ i, 0 < a i) (d : J → ℕ) (s : ℂ) :
    (∏ i, (a i : ℂ) ^ ((d i : ℂ) * s)) =
      Complex.exp ((Real.log (∏ i, a i ^ d i) : ℂ) * s) := by
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (ha i).ne'), Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ha i).ne'),
    ← Complex.ofReal_log (ha i).le, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

/-- The product of normalized absolute values at all infinite places. -/
@[expose]
def archCompletionNormProduct (x : InfiniteAdeleRing F) : ℝ :=
  ∏ w : InfinitePlace F, ‖x w‖ ^ w.mult

private theorem archCompletionNormProduct_eq_chart (x : InfiniteAdeleRing F) :
    archCompletionNormProduct F x =
      ∏ i : I, ‖(archTamagawaEuclideanChart F x) i‖ ^ (archEuclideanSlotEquiv F i).mult := by
  simp_rw [norm_archTamagawaEuclideanChart_apply]
  exact (Fintype.prod_equiv (archEuclideanSlotEquiv F) _ _ (fun _ => rfl)).symm

/-- The product of the reciprocal-norm cutoff, the coordinate upper bumps,
and the product-norm phase, applied to the Schwartz–Bruhat source. -/
private def archTamagawaProductCutoffSymbol (η : B₀) (b : ∀ i : I, V i → ℂ)
    (s : ℂ) (c : ℝ) (δ : I → ℝ) (x : A₀) : ℂ :=
  (Real.smoothTransition (c * archCompletionNormProduct F x.1 - 1) : ℂ) *
    ((∏ i, b i (δ i • (archTamagawaEuclideanChart F x.1) i)) *
      (Complex.exp ((Real.log (archCompletionNormProduct F x.1) : ℂ) * s) *
        η (Multiplicative.ofAdd x)))

set_option maxHeartbeats 650000 in
/-- The actual Tamagawa transform at the empty finite stage has uniform
product inverse-volume decay for the product-norm cutoff symbol. -/
private theorem exists_bound_tamagawaFourier_empty_archProductCutoffSymbol
    (η : B₀) (b : ∀ i : I, V i → ℂ) (hb : ∀ i, ContDiff ℝ (∞ : ℕ∞ω) (b i)) {L : ℝ}
    (hbzero : ∀ i p, L < ‖p‖ → b i p = 0) (s : ℂ) (hs : s.re = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (δ : I → ℝ), 0 ≤ c → (∀ i, 0 ≤ δ i) →
      ∀ y : A₀, ‖tamagawaFourier (sAdditiveTamagawaMeasure F S₀)
        (sAdeleStandardCharacter F S₀) (archTamagawaProductCutoffSymbol F η b s c δ) y‖ ≤
      B * ∏ w : InfinitePlace F, (1 + ‖y.1 w‖ ^ w.mult)⁻¹ := by
  obtain ⟨ηe, hηe⟩ := exists_archEuclideanSchwartzMap_of_empty F η
  let d (i : I) := (archEuclideanSlotEquiv F i).mult
  let t (i : I) := (d i : ℂ) * s
  have ht (i : I) : (t i).re = 0 := by simp [t, Complex.mul_re, hs]
  have hdim (i : I) : 0 < Module.finrank ℝ (V i) ∧ Module.finrank ℝ (V i) < 3 := by
    cases i with
    | inl i => change 0 < Module.finrank ℝ ℝ ∧ Module.finrank ℝ ℝ < 3; simp
    | inr i => change 0 < Module.finrank ℝ ℂ ∧ Module.finrank ℝ ℂ < 3
               rw [Complex.finrank_real_complex]; decide
  have hdpos (i : I) : 0 < d i := by
    rw [show d i = Module.finrank ℝ (V i) from (archEuclideanBlock_finrank_eq_mult F i).symm]
    exact (hdim i).1
  obtain ⟨B, hB, hbound⟩ :=
    exists_bound_norm_fourier_archProductCutoffSymbol ηe b d t hb hbzero ht hdpos
      (fun i => (hdim i).1) (fun i => (hdim i).2)
  refine ⟨(2 : ℝ) ^ Fintype.card C * B, by positivity, fun c δ hc hδ y => ?_⟩
  let e := archTamagawaEuclideanChart F
  let f := archProductCutoffSymbol ηe b d t c δ
  have hsource : archTamagawaProductCutoffSymbol F η b s c δ =
      (fun x : A₀ => (f ∘ e) x.1) := by
    funext x
    have hη : η (Multiplicative.ofAdd x) = ηe (e x.1) := by
      have hx : x = (x.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
      rw [hx]
      exact hηe x.1
    let a (i : I) := ‖e x.1 i‖
    have hp : archCompletionNormProduct F x.1 = ∏ i, a i ^ d i :=
      archCompletionNormProduct_eq_chart F x.1
    change (Real.smoothTransition (c * archCompletionNormProduct F x.1 - 1) : ℂ) *
      ((∏ i, b i (δ i • e x.1 i)) *
        (Complex.exp ((Real.log (archCompletionNormProduct F x.1) : ℂ) * s) *
          η (Multiplicative.ofAdd x))) = archProductCutoffSymbol ηe b d t c δ (e x.1)
    rw [hp, hη]
    simp only [archProductCutoffSymbol]
    by_cases ha : ∀ i, 0 < a i
    · rw [product_coordinate_cpow_eq_exp_log_product a ha d s]
    · obtain ⟨i, hi⟩ := not_forall.mp ha
      have hzero : a i = 0 := le_antisymm (le_of_not_gt hi) (norm_nonneg _)
      have hz : (∏ i, a i ^ d i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hzero, zero_pow (hdpos i).ne'])
      have hz' : (∏ i, ‖e x.1 i‖ ^ d i) = 0 := hz
      simp [hz, hz', Real.smoothTransition.zero_of_nonpos]
  rw [hsource]
  have hy : y = (y.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
  nth_rw 1 [hy]
  rw [tamagawaFourier_empty_eq_archEuclidean F (f ∘ e) y.1]
  have he : (f ∘ e) ∘ e.symm = f := by
    funext x
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ Fintype.card C)]
  have hpos : 0 ≤ (2 : ℝ) ^ Fintype.card C := by positivity
  calc
    _ ≤ (2 : ℝ) ^ Fintype.card C * (B * ∏ i : I,
        (1 + (2 * Real.pi * ‖(archTamagawaEuclideanFrequency F y.1) i‖) ^
          Module.finrank ℝ (V i))⁻¹) :=
      mul_le_mul_of_nonneg_left (hbound c δ hc hδ _) hpos
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (archTamagawaEuclidean_frequency_weight_le F y.1)
        (mul_nonneg hpos hB)

private theorem integrable_archSchwartzBruhat_tamagawa (f : B∞) :
    Integrable (fun x : A∞ => f (Multiplicative.ofAdd x)) ν∞ := by
  obtain ⟨J, hJ⟩ := archEuclideanSchwartzBruhat_equiv F
  obtain ⟨φ, hφ⟩ := J.surjective f
  let e := archTamagawaEuclideanChart F
  have he : (fun x : A∞ => f (Multiplicative.ofAdd x)) = φ ∘ e := by
    funext x
    exact hφ ▸ hJ φ x
  rw [he]
  apply (integrable_map_equiv e φ).mp
  rw [map_archTamagawaEuclideanChart F]
  exact φ.integrable.smul_measure (by simp)

private theorem exists_emptyStageSchwartzBruhat_of_arch (f : B∞) :
    ∃ f₀ : B₀, ∀ x : A₀, f₀ (Multiplicative.ofAdd x) =
      f (Multiplicative.ofAdd x.1) := by
  let G := Multiplicative A∞
  let : T2Space G := inferInstanceAs (T2Space ((w : InfinitePlace F) → w.Completion))
  let : LocallyCompactSpace G := InfiniteAdeleRing.locallyCompactSpace F
  let : T2Space (Multiplicative A₀) := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S₀) → v.val.adicCompletion F)))
  let : LocallyCompactSpace (Multiplicative A₀) := inferInstanceAs (LocallyCompactSpace A₀)
  let e := archCutoffDecayEmptyStageEquiv F
  exact ⟨⟨_, schwartzBruhat_mem_comp_equiv e f.property⟩, fun _ => rfl⟩

/-- The archimedean coefficient on a finite cell with constant amplitude
`κ` and positive product norm `q`. -/
@[expose]
def archFiniteCellCutoffCoefficient (f : B∞) (s κ : ℂ) (q : ℝ) (n : ℕ) (x : A∞) : ℂ :=
  let r := archCompletionNormProduct F x * q
  let δ := ((n : ℝ) + 1)⁻¹
  κ * ((Real.smoothTransition (((n : ℝ) + 1) * r - 1) : ℂ) *
    ((∏ i : I, (archEuclideanUnitBump (δ • (archTamagawaEuclideanChart F x) i) : ℂ)) *
      (Complex.exp ((Real.log r : ℂ) * s) * f (Multiplicative.ofAdd x))))

set_option maxHeartbeats 650000 in
/-- The archimedean coefficient is integrable and its exact block Fourier
integral is bounded uniformly in the finite cell norm and cutoff index. -/
theorem exists_bound_archFiniteCellCutoffCoefficient
    (f : B∞) (s : ℂ) (hs : s.re = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (κ : ℂ) (q : ℝ) (n : ℕ), 0 < q →
      let a := archFiniteCellCutoffCoefficient F f s κ q n
      Integrable a ν∞ ∧ ∀ y : A∞,
        ‖∫ x : A∞, a x * star (χ∞ (x * y, 0) : ℂ) ∂ν∞‖ ≤
          (‖κ‖ * B) * ∏ w : InfinitePlace F, (1 + ‖y w‖ ^ w.mult)⁻¹ := by
  obtain ⟨f₀, hf₀⟩ := exists_emptyStageSchwartzBruhat_of_arch F f
  let b (i : I) (z : V i) : ℂ := archEuclideanUnitBump z
  have hb (i : I) : ContDiff ℝ (∞ : ℕ∞ω) (b i) :=
    Complex.ofRealCLM.contDiff.comp contDiff_archEuclideanUnitBump
  have hbzero (i : I) (z : V i) (hz : 2 < ‖z‖) : b i z = 0 := by
    simp [b, archEuclideanUnitBump_eq_zero hz.le]
  obtain ⟨B, hB, hBound⟩ :=
    exists_bound_tamagawaFourier_empty_archProductCutoffSymbol F f₀ b hb hbzero s hs
  refine ⟨B, hB, fun κ q n hq => ?_⟩
  let a := archFiniteCellCutoffCoefficient F f s κ q n
  let δ : I → ℝ := fun _ => ((n : ℝ) + 1)⁻¹
  let c : ℝ := ((n : ℝ) + 1) * q
  let g (x : A∞) := archTamagawaProductCutoffSymbol F f₀ b s c δ (x, 0)
  let u := κ * Complex.exp ((Real.log q : ℂ) * s)
  have hPhase (r : ℝ) : ‖Complex.exp ((Real.log r : ℂ) * s)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, hs]
  have hu : ‖u‖ = ‖κ‖ := by rw [show u = κ * _ from rfl, norm_mul, hPhase, mul_one]
  have hmain (x : A∞) : a x = u * g x := by
    let r := archCompletionNormProduct F x
    change (κ * ((Real.smoothTransition (((n : ℝ) + 1) * (r * q) - 1) : ℂ) *
      ((∏ i, b i (δ i • (archTamagawaEuclideanChart F x) i)) *
      (Complex.exp ((Real.log (r * q) : ℂ) * s) * f (Multiplicative.ofAdd x))))) =
      u * g x
    simp only [g, archTamagawaProductCutoffSymbol, hf₀]
    change _ = u * ((Real.smoothTransition (c * r - 1) : ℂ) *
      ((∏ i, b i (δ i • (archTamagawaEuclideanChart F x) i)) *
      (Complex.exp ((Real.log r : ℂ) * s) * f (Multiplicative.ofAdd x))))
    have hScale : ((n : ℝ) + 1) * (r * q) = c * r := by dsimp [c]; ring
    rw [hScale]
    by_cases hr : r = 0
    · simp [hr, Real.smoothTransition.zero_of_nonpos]
    · rw [Real.log_mul hr hq.ne', Complex.ofReal_add, add_mul, Complex.exp_add]
      dsimp [u]
      ring
  have hPoint (x : A∞) : ‖g x‖ ≤ ‖f (Multiplicative.ofAdd x)‖ := by
    simp only [g, archTamagawaProductCutoffSymbol, hf₀, norm_mul, hPhase, one_mul]
    have hLow (r : ℝ) : ‖(Real.smoothTransition r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hHigh : ‖∏ i, b i (δ i • (archTamagawaEuclideanChart F x) i)‖ ≤ 1 := by
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
      have h := archEuclideanUnitBump_mem_Icc (δ i • (archTamagawaEuclideanChart F x) i)
      simpa only [b, Complex.norm_real, Real.norm_of_nonneg h.1] using h.2
    rw [← mul_assoc]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simpa only [one_mul] using mul_le_mul (hLow _) hHigh (norm_nonneg _) zero_le_one
  have hMeas : Measurable g := by
    let e := archTamagawaEuclideanChart F
    have hnorm : Measurable (archCompletionNormProduct F) := by
      apply Continuous.measurable
      exact continuous_finsetProd _ fun w _ => (continuous_apply w).norm.pow _
    have hcut : Measurable (fun x => (Real.smoothTransition (c * archCompletionNormProduct F x - 1) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.smoothTransition.continuous.measurable.comp ((hnorm.const_mul c).sub_const 1))
    have hBumps : Measurable (fun x : A∞ => ∏ i, b i (δ i • e x i)) := by
      apply Finset.measurable_prod
      intro i _
      exact ((hb i).continuous.measurable.comp
        ((continuous_const.smul (PiLp.proj (𝕜 := ℝ) 2 V i).continuous).measurable.comp e.measurable))
    have hphase : Measurable (fun x => Complex.exp ((Real.log (archCompletionNormProduct F x) : ℂ) * s)) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hnorm)).mul_const s)
    have hf : Measurable (fun x : A∞ => f (Multiplicative.ofAdd x)) :=
      ((schwartzBruhat_continuous f).comp continuous_ofAdd).measurable
    have he : g = fun x : A∞ =>
        (Real.smoothTransition (c * archCompletionNormProduct F x - 1) : ℂ) *
          ((∏ i, b i (δ i • e x i)) *
            (Complex.exp ((Real.log (archCompletionNormProduct F x) : ℂ) * s) *
              f (Multiplicative.ofAdd x))) := by
      funext x
      simp only [g, archTamagawaProductCutoffSymbol, hf₀]
      rfl
    rw [he]
    exact hcut.mul (hBumps.mul (hphase.mul hf))
  have hgInt : Integrable g ν∞ :=
    (integrable_archSchwartzBruhat_tamagawa F f).mono hMeas.aestronglyMeasurable (ae_of_all _ hPoint)
  refine ⟨(hgInt.const_mul u).congr (ae_of_all _ fun x => (hmain x).symm), fun y => ?_⟩
  let G := archTamagawaProductCutoffSymbol F f₀ b s c δ
  have hLift : (fun x : A₀ => g x.1) = G := by
    funext x
    have hx : x = (x.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
    exact (congrArg G hx).symm
  let k (x : A∞) : ℂ := star (χ∞ (x * y, 0) : ℂ)
  have hFT : (∫ x : A∞, g x * k x ∂ν∞) =
      tamagawaFourier (sAdditiveTamagawaMeasure F S₀) χ∞ G (y, 0) := by
    rw [← hLift, tamagawaFourier_empty_eq_archEuclidean F g y]
    exact archTamagawaFourier_eq_euclidean F g y
  have hG := hBound c δ (by dsimp [c]; positivity) (fun _ => by dsimp [δ]; positivity) (y, 0)
  have hInt : (∫ x : A∞, a x * k x ∂ν∞) = u * (∫ x : A∞, g x * k x ∂ν∞) := by
    calc
      _ = ∫ x : A∞, u * (g x * k x) ∂ν∞ := integral_congr_ae (ae_of_all _ fun x =>
        (congrArg (· * k x) (hmain x)).trans (mul_assoc _ _ _))
      _ = _ := integral_const_mul u (fun x : A∞ => g x * k x)
  change ‖∫ x : A∞, a x * k x ∂ν∞‖ ≤ _
  rw [hInt, hFT, norm_mul, hu]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hG (norm_nonneg κ)

end Archimedean

end RiemannMasullo
