module

public import RiemannMasullo.ForMathlib.Analysis.ExpPolyInterpolation
public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import RiemannMasullo.ForMathlib.Topology.Algebra.OpenSubgroup

/-! # Explicit tests for the orbital lifts

Masullo, (11.3.1.3), p. 494, and Example 1.8.1.1, p. 40.

`exists_orbitalLiftTests` builds, for every smooth profile `φ` supported in `[0, R]` and every
ordinate `t₀`, a unit-supported Fourier-side test in one fixed box whose S-idelic Mellin
transform is `κ(w - i t₀)` times the transform `expTransform φ` of the toy model, with `κ` entire,
fixed and nonzero at `0`. Its continuous seminorms grow at most polynomially in `t₀`.

The test is a product. At a distinguished archimedean place it is `φ(log |x|) |x|⁻¹ χ(x)`, at the
other archimedean places the fixed bump modulated by `t₀` in the same form, and at the finite
places of `S` the character on the integer units. The Mellin transform factors into local
integrals. The seminorm bound goes through the continuous map from the Schwartz space of the
mixed coordinates (`archimedeanSchwartzBruhat_equiv`, `sAdeleSchwartz_inductiveTensor_equiv`)
and explicit bounds on the derivatives of the product.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

set_option quotPrecheck false

namespace RiemannMasullo

open RiemannMasullo.ExpPolyInterpolation

open scoped ContDiff

section RadialProfile

/-- The closed annulus `1 ≤ ‖z‖ᵈ ≤ eᴿ` of the complex plane. -/
private def profileAnnulus (d : ℕ) (R : ℝ) : Set ℂ :=
  {z | 1 ≤ ‖z‖ ^ d ∧ ‖z‖ ^ d ≤ Real.exp R}

/-- The radial profile `Φ(log ‖z‖ᵈ) ‖z‖⁻ᵈ K(z)` on the complex plane. -/
private def radialProfile (d : ℕ) (K : ℂ → ℂ) (Φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  Φ (Real.log (‖z‖ ^ d)) * ((((‖z‖ ^ d)⁻¹ : ℝ) : ℂ) * K z)

/-- The annulus is closed. -/
private theorem isClosed_profileAnnulus (d : ℕ) (R : ℝ) : IsClosed (profileAnnulus d R) :=
  (isClosed_le continuous_const (continuous_norm.pow d)).inter
    (isClosed_le (continuous_norm.pow d) continuous_const)

/-- The annulus avoids zero. -/
private theorem ne_zero_of_mem_profileAnnulus {d : ℕ} (hd : d ≠ 0) {R : ℝ} {z : ℂ}
    (hz : z ∈ profileAnnulus d R) : z ≠ 0 := by
  rintro rfl
  have := hz.1
  rw [norm_zero, zero_pow hd] at this
  exact absurd this (by norm_num)

/-- Points of the annulus have norm at most `eᴿ`. -/
private theorem norm_le_of_mem_profileAnnulus {d : ℕ} (hd : d ≠ 0) {R : ℝ} {z : ℂ}
    (hz : z ∈ profileAnnulus d R) : ‖z‖ ≤ Real.exp R := by
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (hz.1.trans hz.2)
  · exact (le_self_pow₀ (le_of_not_ge h) hd).trans hz.2

/-- The annulus is compact. -/
private theorem isCompact_profileAnnulus {d : ℕ} (hd : d ≠ 0) (R : ℝ) :
    IsCompact (profileAnnulus d R) :=
  (isCompact_closedBall (0 : ℂ) (Real.exp R)).of_isClosed_subset (isClosed_profileAnnulus d R)
    fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_profileAnnulus hd hz

/-- A function with topological support in `[0, R]` vanishes outside `[0, R]`. -/
private theorem eq_zero_of_notMem_Icc {Φ : ℝ → ℂ} {R : ℝ} (hs : tsupport Φ ⊆ Icc 0 R) {u : ℝ}
    (hu : u ∉ Icc 0 R) : Φ u = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hu (hs h)

/-- The radial profile is supported in the annulus. -/
private theorem support_radialProfile_subset {d : ℕ} (hd : d ≠ 0) (K : ℂ → ℂ) {Φ : ℝ → ℂ}
    {R : ℝ} (hs : tsupport Φ ⊆ Icc 0 R) :
    support (radialProfile d K Φ) ⊆ profileAnnulus d R := by
  intro z hz
  have hz' : radialProfile d K Φ z ≠ 0 := hz
  simp only [radialProfile, ne_eq, mul_eq_zero, not_or] at hz'
  obtain ⟨h1, h2, -⟩ := hz'
  have hpos : 0 < ‖z‖ ^ d := by
    rcases eq_or_ne z 0 with rfl | hz0
    · exfalso; apply h2; simp [zero_pow hd]
    · exact pow_pos (norm_pos_iff.mpr hz0) d
  have hmem : Real.log (‖z‖ ^ d) ∈ Icc 0 R := by
    by_contra hc
    exact h1 (eq_zero_of_notMem_Icc hs hc)
  exact ⟨(Real.log_nonneg_iff hpos).mp hmem.1, (Real.log_le_iff_le_exp hpos).mp hmem.2⟩

/-- The topological support of the radial profile lies in the annulus. -/
private theorem tsupport_radialProfile_subset {d : ℕ} (hd : d ≠ 0) (K : ℂ → ℂ) {Φ : ℝ → ℂ}
    {R : ℝ} (hs : tsupport Φ ⊆ Icc 0 R) :
    tsupport (radialProfile d K Φ) ⊆ profileAnnulus d R :=
  closure_minimal (support_radialProfile_subset hd K hs) (isClosed_profileAnnulus d R)

/-- The punctured plane is open. -/
private theorem isOpen_punctured : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne

/-- The logarithm of `‖z‖ᵈ` is smooth on the punctured plane. -/
private theorem contDiffOn_logNormPow (d : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ Real.log (‖z‖ ^ d)) {z | z ≠ 0} := by
  intro z hz
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖) z := contDiffAt_norm ℝ hz
  have hp : ‖z‖ ^ d ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  exact ((Real.contDiffAt_log.mpr hp).comp z (hn.pow d)).contDiffWithinAt

/-- The weight `‖z‖⁻ᵈ K(z)` is smooth on the punctured plane. -/
private theorem contDiffOn_profileWeight (d : ℕ) {K : ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0}) :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ (((‖z‖ ^ d)⁻¹ : ℝ) : ℂ) * K z) {z | z ≠ 0} := by
  intro z hz
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖) z := contDiffAt_norm ℝ hz
  have hp : ‖z‖ ^ d ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hinv : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (((‖z‖ ^ d)⁻¹ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hn.pow d).inv hp)
  exact (hinv.mul (hK.contDiffAt (isOpen_punctured.mem_nhds hz))).contDiffWithinAt

/-- The radial profile is smooth on the punctured plane. -/
private theorem contDiffOn_radialProfile (d : ℕ) {K : ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0}) {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiffOn ℝ ∞ (radialProfile d K Φ) {z | z ≠ 0} :=
  (hΦ.comp_contDiffOn (contDiffOn_logNormPow d)).mul (contDiffOn_profileWeight d hK)

/-- The radial profile of a profile supported in `[0, R]` is smooth on the plane. -/
private theorem contDiff_radialProfile {d : ℕ} (hd : d ≠ 0) {K : ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0}) {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) {R : ℝ}
    (hs : tsupport Φ ⊆ Icc 0 R) : ContDiff ℝ ∞ (radialProfile d K Φ) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ tsupport (radialProfile d K Φ)
  · have hz0 := ne_zero_of_mem_profileAnnulus hd (tsupport_radialProfile_subset hd K hs hz)
    exact (contDiffOn_radialProfile d hK hΦ).contDiffAt (isOpen_punctured.mem_nhds hz0)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)

/-- Every derivative of the radial profile is bounded by a fixed multiple of a common bound
for the first derivatives of the profile. -/
private theorem radialProfile_iteratedFDeriv_bound {d : ℕ} (hd : d ≠ 0) {K : ℂ → ℂ}
    (hK : ContDiffOn ℝ ∞ K {z | z ≠ 0}) (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ → tsupport Φ ⊆ Icc 0 R → ∀ B : ℝ,
      (∀ j ≤ n, ∀ u, ‖iteratedDeriv j Φ u‖ ≤ B) →
        ∀ z, ‖iteratedFDeriv ℝ n (radialProfile d K Φ) z‖ ≤ C * B := by
  set U : Set ℂ := {z | z ≠ 0}
  set A := profileAnnulus d R
  have hU : IsOpen U := isOpen_punctured
  have hAU : A ⊆ U := fun z hz ↦ ne_zero_of_mem_profileAnnulus hd hz
  have hAc : IsCompact A := isCompact_profileAnnulus hd R
  set L : ℂ → ℝ := fun z ↦ Real.log (‖z‖ ^ d)
  set W : ℂ → ℂ := fun z ↦ (((‖z‖ ^ d)⁻¹ : ℝ) : ℂ) * K z
  have hL : ContDiffOn ℝ ∞ L U := contDiffOn_logNormPow d
  have hW : ContDiffOn ℝ ∞ W U := contDiffOn_profileWeight d hK
  have hbd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℂ → G}
      (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
      ∃ c, ∀ z ∈ A, ‖iteratedFDerivWithin ℝ j f U z‖ ≤ c :=
    hAc.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hAU)
  choose cL hcL using hbd hL
  choose cW hcW using hbd hW
  set D : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), |cL j|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hDL {j : ℕ} (hj : j ≤ n) : cL j ≤ D := by
    have : |cL j| ≤ ∑ j ∈ Finset.range (n + 1), |cL j| :=
      Finset.single_le_sum (f := fun j ↦ |cL j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    linarith [le_abs_self (cL j)]
  set C : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * ((i.factorial : ℝ) * D ^ i) * |cW (n - i)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨C, hC, fun Φ hΦ hs B hB z ↦ ?_⟩
  have hB0 : 0 ≤ B := by
    have := hB 0 (Nat.zero_le _) 0
    exact (norm_nonneg _).trans this
  by_cases hz : z ∈ tsupport (radialProfile d K Φ)
  · have hzA : z ∈ A := tsupport_radialProfile_subset hd K hs hz
    have hzU : z ∈ U := hAU hzA
    rw [← iteratedFDerivWithin_of_isOpen n hU hzU]
    have hΦL : ContDiffOn ℝ ∞ (Φ ∘ L) U := hΦ.comp_contDiffOn hL
    have hmul := norm_iteratedFDerivWithin_mul_le hΦL hW hU.uniqueDiffOn hzU
      (n := n) (by exact_mod_cast le_top)
    refine (show radialProfile d K Φ = fun y ↦ (Φ ∘ L) y * W y from rfl) ▸ hmul.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcomp : ‖iteratedFDerivWithin ℝ i (Φ ∘ L) U z‖ ≤ (i.factorial : ℝ) * B * D ^ i := by
      refine norm_iteratedFDerivWithin_comp_le (t := univ) hΦ.contDiffOn hL
        (by exact_mod_cast le_top) uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hzU
        (fun j hj ↦ ?_) (fun j hj1 hjn ↦ ?_)
      · rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hB j (hj.trans hin) _
      · exact (hcL j z hzA).trans ((hDL (hjn.trans hin)).trans (le_self_pow₀ hD1 (by omega)))
    have hw : ‖iteratedFDerivWithin ℝ (n - i) W U z‖ ≤ |cW (n - i)| :=
      (hcW (n - i) z hzA).trans (le_abs_self _)
    calc (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (Φ ∘ L) U z‖ *
          ‖iteratedFDerivWithin ℝ (n - i) W U z‖
        ≤ (n.choose i : ℝ) * ((i.factorial : ℝ) * B * D ^ i) * |cW (n - i)| := by
          gcongr
      _ = (n.choose i : ℝ) * ((i.factorial : ℝ) * D ^ i) * |cW (n - i)| * B := by ring
  · have hz' : z ∉ tsupport (iteratedFDeriv ℝ n (radialProfile d K Φ)) :=
      fun h ↦ hz (tsupport_iteratedFDeriv_subset n h)
    rw [image_eq_zero_of_notMem_tsupport hz', norm_zero]
    positivity

end RadialProfile

section Modulation

/-- The modulation `u ↦ ψ(u) e^{itu}` of a profile. -/
private def modulate (t : ℝ) (ψ : ℝ → ℂ) (u : ℝ) : ℂ :=
  ψ u * Complex.exp ((t : ℂ) * Complex.I * u)

/-- The iterated derivatives of a unimodular exponential have norm `|t|ᵏ`. -/
private theorem norm_iteratedFDeriv_cexp_mul_I (t : ℝ) (k : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ k (fun u : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I * u)) u‖ = |t| ^ k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_mul_ofReal]
  have he : (t : ℂ) * Complex.I * u = ((t * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, norm_pow, he, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, mul_one, mul_one]

/-- A modulated smooth function is smooth. -/
private theorem contDiff_modulate (t : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (modulate t ψ) :=
  hψ.mul (contDiff_cexp_mul_ofReal _)

/-- A modulated function has no larger support. -/
private theorem tsupport_modulate_subset (t : ℝ) (ψ : ℝ → ℂ) :
    tsupport (modulate t ψ) ⊆ tsupport ψ :=
  tsupport_mul_subset_left

/-- The derivatives of a modulated compactly supported smooth function grow polynomially in the
modulation frequency. -/
private theorem modulate_iteratedDeriv_bound {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (j : ℕ), j ≤ n → ∀ u,
      ‖iteratedDeriv j (modulate t ψ) u‖ ≤ C * (1 + |t|) ^ n := by
  have hb (i : ℕ) : ∃ c, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ c :=
    (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose c hc' using hb
  set C : ℝ := ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, hC, fun t j hj u ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hmul := norm_iteratedFDeriv_mul_le hψ (contDiff_cexp_mul_ofReal ((t : ℂ) * Complex.I)) u
    (n := j) (by exact_mod_cast le_top)
  refine (show modulate t ψ = fun u ↦ ψ u * Complex.exp ((t : ℂ) * Complex.I * u) from rfl) ▸
    hmul.trans ?_
  have h1 : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ u‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun u : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I * u)) u‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c i| * (1 + |t|) ^ n := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [norm_iteratedFDeriv_cexp_mul_I]
        have hp : |t| ^ (j - i) ≤ (1 + |t|) ^ n :=
          (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans
            (pow_le_pow_right₀ h1 (by omega))
        gcongr
        exact (hc' i u).trans (le_abs_self _)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c i|) * (1 + |t|) ^ n := by
        rw [Finset.sum_mul]
    _ ≤ C * (1 + |t|) ^ n := by
        gcongr
        exact Finset.single_le_sum
          (f := fun j ↦ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |c i|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end Modulation

section ProductTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The tensor product `y ↦ ∏ᵢ Pᵢ(πᵢ y)` of functions of one complex variable. -/
private def productTest (π : ι → E →L[ℝ] ℂ) (P : ι → ℂ → ℂ) (y : E) : ℂ :=
  ∏ i, P i (π i y)

/-- The tensor product of smooth functions is smooth. -/
private theorem contDiff_productTest (π : ι → E →L[ℝ] ℂ) {P : ι → ℂ → ℂ}
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) : ContDiff ℝ ∞ (productTest π P) :=
  contDiff_prod fun i _ ↦ (hP i).comp (π i).contDiff

/-- The derivatives of the tensor product are bounded by the product of bounds of the factors. -/
private theorem productTest_iteratedFDeriv_le [DecidableEq ι] (π : ι → E →L[ℝ] ℂ)
    (hπ : ∀ i, ‖π i‖ ≤ 1) {P : ι → ℂ → ℂ} (hP : ∀ i, ContDiff ℝ ∞ (P i)) (n : ℕ)
    (M : ι → ℝ) (hM : ∀ i, ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k (P i) z‖ ≤ M i) (y : E) :
    ‖iteratedFDeriv ℝ n (productTest π P) y‖ ≤
      (∑ p ∈ (Finset.univ : Finset ι).sym n, ((p : Multiset ι).countPerms : ℝ)) * ∏ i, M i := by
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ (norm_nonneg _).trans (hM i 0 (Nat.zero_le _) 0)
  have h := norm_iteratedFDeriv_prod_le (u := Finset.univ) (f := fun i y ↦ P i (π i y))
    (fun i _ ↦ (hP i).comp (π i).contDiff) (x := y) (n := n) (by exact_mod_cast le_top)
  refine h.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  gcongr with i hi
  have hcount : Multiset.count i (p : Multiset ι) ≤ n :=
    (Multiset.count_le_card _ _).trans_eq p.2
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right (π i) (hP i) y
    (i := Multiset.count i (p : Multiset ι)) (by exact_mod_cast le_top)
  change ‖iteratedFDeriv ℝ _ (P i ∘ π i) y‖ ≤ M i
  rw [hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  calc ‖iteratedFDeriv ℝ (Multiset.count i (p : Multiset ι)) (P i) ((π i) y)‖ *
        ∏ _ : Fin (Multiset.count i (p : Multiset ι)), ‖π i‖
      ≤ M i * 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul (hM i _ hcount _) (pow_le_one₀ (norm_nonneg _) (hπ i))
          (pow_nonneg (norm_nonneg _) _) (hM0 i)
    _ = M i := mul_one _

/-- A Schwartz seminorm of a compactly supported tensor product is bounded by the product of
bounds of the factors. -/
private theorem productTest_seminorm_le [DecidableEq ι] (π : ι → E →L[ℝ] ℂ)
    (hπ : ∀ i, ‖π i‖ ≤ 1) {P : ι → ℂ → ℂ} (hP : ∀ i, ContDiff ℝ ∞ (P i))
    (hc : HasCompactSupport (productTest π P)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : tsupport (productTest π P) ⊆ Metric.closedBall 0 ρ) (k n : ℕ)
    (M : ι → ℝ) (hM : ∀ i, ∀ k ≤ n, ∀ z, ‖iteratedFDeriv ℝ k (P i) z‖ ≤ M i) :
    SchwartzMap.seminorm ℂ k n (hc.toSchwartzMap (contDiff_productTest π hP)) ≤
      ρ ^ k * ((∑ p ∈ (Finset.univ : Finset ι).sym n, ((p : Multiset ι).countPerms : ℝ)) *
        ∏ i, M i) := by
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ (norm_nonneg _).trans (hM i 0 (Nat.zero_le _) 0)
  have hN : 0 ≤ (∑ p ∈ (Finset.univ : Finset ι).sym n, ((p : Multiset ι).countPerms : ℝ)) *
      ∏ i, M i :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ hM0 i)
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (mul_nonneg (pow_nonneg hρ k) hN) fun y ↦ ?_
  change ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (productTest π P) y‖ ≤ _
  by_cases hy : y ∈ tsupport (productTest π P)
  · have hyρ : ‖y‖ ≤ ρ := by simpa using hsupp hy
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hyρ k)
      (productTest_iteratedFDeriv_le π hπ hP n M hM y) (norm_nonneg _) (pow_nonneg hρ k)
  · have hy' : y ∉ tsupport (iteratedFDeriv ℝ n (productTest π P)) :=
      fun h ↦ hy (tsupport_iteratedFDeriv_subset n h)
    rw [image_eq_zero_of_notMem_tsupport hy', norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg hρ k) hN

end ProductTest

/-- Modulation shifts the transform. -/
private theorem expTransform_modulate (t : ℝ) (ψ : ℝ → ℂ) (s : ℂ) :
    expTransform (modulate t ψ) s = expTransform ψ (s - (t : ℂ) * Complex.I) := by
  simp only [expTransform, modulate]
  congr 1
  funext u
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- A positive power of a real exponential. -/
private theorem ofReal_exp_cpow (y : ℝ) (z : ℂ) :
    ((Real.exp y : ℝ) : ℂ) ^ z = Complex.exp (y * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y).ne'),
    ← Complex.ofReal_log (Real.exp_pos y).le, Real.log_exp]

/-- The logarithmic substitution: `∫₀^∞ r⁻¹ Φ(log rᵈ) (rᵈ)^{-s} dr` is `d⁻¹` times the
transform of `Φ`. -/
private theorem integral_Ioi_radial_eq_expTransform {d : ℕ} (hd : d ≠ 0) (Φ : ℝ → ℂ) (s : ℂ) :
    (∫ r in Ioi (0 : ℝ), r⁻¹ • (Φ (Real.log (r ^ d)) * (((r ^ d : ℝ) : ℂ) ^ (-s)))) =
      ((d : ℝ)⁻¹ : ℝ) • expTransform Φ s := by
  rw [← integral_comp_exp]
  have h (x : ℝ) : Real.exp x • ((Real.exp x)⁻¹ • (Φ (Real.log (Real.exp x ^ d)) *
      (((Real.exp x ^ d : ℝ) : ℂ) ^ (-s)))) =
      (fun v : ℝ ↦ Φ v * Complex.exp (-(s * v))) ((d : ℝ) * x) := by
    rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos x).ne', one_smul, ← Real.exp_nat_mul,
      Real.log_exp, ofReal_exp_cpow]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [Measure.integral_comp_mul_left (fun v : ℝ ↦ Φ v * Complex.exp (-(s * v))) (d : ℝ),
    abs_of_pos (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hd))]
  rfl

/-- The character factor `z ↦ e^{c log ‖z‖ᵈ} (z/‖z‖)^m`, written without integer powers. -/
private def charProfile (d : ℕ) (c : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (c * (Real.log (‖z‖ ^ d) : ℂ)) *
    ((z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ m.toNat * (starRingEnd ℂ z * ((‖z‖⁻¹ : ℝ) : ℂ)) ^ (-m).toNat)

/-- The character factor is smooth on the punctured plane. -/
private theorem contDiffOn_charProfile (d : ℕ) (c : ℂ) (m : ℤ) :
    ContDiffOn ℝ ∞ (charProfile d c m) {z | z ≠ 0} := by
  intro z hz
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖) z := contDiffAt_norm ℝ hz
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hinv : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ((‖z‖⁻¹ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hn.inv hn0)
  have hlog₀ : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Real.log (‖z‖ ^ d)) z :=
    (contDiffOn_logNormPow d).contDiffAt (isOpen_punctured.mem_nhds hz)
  have hlog : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ((Real.log (‖z‖ ^ d) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hlog₀
  have hexp : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.exp (c * (Real.log (‖z‖ ^ d) : ℂ))) z :=
    Complex.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hlog)
  have hid : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z) z := contDiffAt_id
  have hconj : ContDiffAt ℝ ∞ (fun z : ℂ ↦ starRingEnd ℂ z) z :=
    Complex.conjCLE.contDiff.contDiffAt
  exact (hexp.mul (((hid.mul hinv).pow _).mul ((hconj.mul hinv).pow _))).contDiffWithinAt

/-- Away from zero the character factor is `(‖z‖ᵈ)^c (z/‖z‖)^m`. -/
private theorem charProfile_eq {d : ℕ} {c : ℂ} {m : ℤ} {z : ℂ} (hz : z ≠ 0) :
    charProfile d c m z = ((‖z‖ ^ d : ℝ) : ℂ) ^ c * (z / (‖z‖ : ℂ)) ^ m := by
  have hn0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hpos : 0 < ‖z‖ ^ d := pow_pos (norm_pos_iff.mpr hz) d
  have hu : z * ((‖z‖⁻¹ : ℝ) : ℂ) = z / ‖z‖ := by
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  have hv : starRingEnd ℂ z * ((‖z‖⁻¹ : ℝ) : ℂ) = (z / ‖z‖)⁻¹ := by
    have hc : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := Complex.conj_mul' z
    rw [inv_div, eq_div_iff hz, Complex.ofReal_inv, mul_right_comm, hc]
    field_simp
  unfold charProfile
  congr 1
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le, mul_comm]
  · rw [hu, hv]
    rcases m with n | n
    · simp
    · simp only [Int.toNat_negSucc, pow_zero, one_mul, Int.neg_negSucc, Int.toNat_natCast,
        zpow_negSucc, inv_pow]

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

section LocalFactors

open InfinitePlace.Completion

/-- The Borel σ-algebra on an archimedean completion. -/
private local instance (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
/-- An archimedean completion is a Borel space. -/
private local instance (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
/-- An archimedean completion is second countable. -/
private local instance (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
  (isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
/-- The units of an archimedean completion form a Borel space. -/
private local instance (w : InfinitePlace F) : BorelSpace w.Completionˣ :=
  borelSpace_units_of_continuousInv₀ _

/-- The character evaluated at an archimedean unit is a smooth function of the embedded
coordinate away from zero. -/
private theorem exists_placeCharacterProfile (χ : PontryaginDual C𝔽) (w : InfinitePlace F) :
    ∃ K : ℂ → ℂ, ContDiffOn ℝ ∞ K {z | z ≠ 0} ∧ ∀ u : w.Completionˣ,
      K (extensionEmbedding w u.val) = (χ (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : ℂ) := by
  have hlhs (u : w.Completionˣ) : infinitePlaceRestriction F w (ideleClassNormTwist χ 0) u =
      (χ (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : ℂ) := by
    change (χ _ : ℂ) * _ ^ (0 : ℂ) = _
    rw [Complex.cpow_zero, mul_one]
  by_cases hw : w.IsReal
  · obtain ⟨a, -, ha⟩ := (realHeckeCharacter_parameters χ w hw).exists
    refine ⟨charProfile 1 a.1 a.2.val, contDiffOn_charProfile _ _ _, fun u ↦ ?_⟩
    let e := ringEquivRealOfIsReal hw
    let x : ℝˣ := Units.map e.toMonoidHom u
    have hx := ha x
    have he : Units.map e.symm.toMonoidHom x = u := by
      ext
      exact e.symm_apply_apply _
    rw [he] at hx
    have hemb : extensionEmbedding w u.val = ((x : ℝ) : ℂ) := by
      rw [← extensionEmbeddingOfIsReal_apply hw]
      rfl
    have hx0 : (x : ℝ) ≠ 0 := x.ne_zero
    rw [← hlhs, hx, hemb, charProfile_eq (Complex.ofReal_ne_zero.mpr hx0), Complex.norm_real,
      pow_one, zpow_natCast]
    congr 2
    rcases lt_or_gt_of_ne hx0 with h | h
    · rw [ite_eq_right (not_lt.mpr h.le), Real.norm_of_nonpos h.le, Complex.ofReal_neg,
        div_neg, div_self (Complex.ofReal_ne_zero.mpr hx0)]
    · rw [ite_eq_left h, Real.norm_of_nonneg h.le, div_self (Complex.ofReal_ne_zero.mpr hx0)]
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    obtain ⟨a, -, ha⟩ := (complexHeckeCharacter_parameters χ w hw').exists
    refine ⟨charProfile 2 a.1 a.2, contDiffOn_charProfile _ _ _, fun u ↦ ?_⟩
    let e := ringEquivComplexOfIsComplex hw'
    let x : ℂˣ := Units.map e.toMonoidHom u
    have hx := ha x
    have he : Units.map e.symm.toMonoidHom x = u := by
      ext
      exact e.symm_apply_apply _
    rw [he] at hx
    have hemb : extensionEmbedding w u.val = (x : ℂ) := rfl
    rw [← hlhs, hx, hemb, charProfile_eq x.ne_zero]

/-- The units of an archimedean completion are second countable. -/
private local instance (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
/-- The units of an archimedean completion are locally compact. -/
private local instance (w : InfinitePlace F) : LocallyCompactSpace w.Completionˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace
/-- The archimedean multiplicative Tamagawa measure is a Haar measure. -/
private local instance (w : InfinitePlace F) :
    (infiniteLocalMultiplicativeTamagawaMeasure F w).IsHaarMeasure :=
  infiniteLocalMultiplicative_isHaar F w
/-- The Borel σ-algebra on a finite completion. -/
private local instance (v : V) : MeasurableSpace (v.adicCompletion F) := borel _
/-- A finite completion is a Borel space. -/
private local instance (v : V) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
/-- A finite completion is a proper metric space. -/
private local instance (v : V) : ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
/-- The Borel σ-algebra on the units of a finite completion. -/
private local instance (v : V) : MeasurableSpace (v.adicCompletion F)ˣ := borel _
/-- The units of a finite completion form a Borel space. -/
private local instance (v : V) : BorelSpace (v.adicCompletion F)ˣ := ⟨rfl⟩
/-- The units of a finite completion are second countable. -/
private local instance (v : V) : SecondCountableTopology (v.adicCompletion F)ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
/-- The units of a finite completion are locally compact. -/
private local instance (v : V) : LocallyCompactSpace (v.adicCompletion F)ˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := v.adicCompletion F)).locallyCompactSpace
/-- The units of a finite completion are totally disconnected. -/
private local instance (v : V) : TotallyDisconnectedSpace (v.adicCompletion F)ˣ :=
  ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
/-- The finite multiplicative Tamagawa measure is a Haar measure. -/
private local instance (v : V) : (finiteLocalMultiplicativeTamagawaMeasure F v).IsHaarMeasure :=
  finiteLocalMultiplicative_isHaar F v
/-- The σ-algebra of the S-adeles. -/
private local instance (S : Finset V) : MeasurableSpace (SAdeleRing F S) :=
  instMeasurableSpaceSAdeleRing F S
/-- The S-ideles form a Borel space. -/
private local instance (S : Finset V) : BorelSpace (SAdeleRing F S)ˣ := sIdele_borelSpace F S

open scoped ENNReal in

omit [NumberField F] in
open Classical in
/-- Integrating a radial function on the local units gives a constant multiple of dr/r.
The constants are two at a real place and four pi at a complex place. -/
private theorem localUnit_radial_integral (w : InfinitePlace F) (φ : ℝ → ℂ) :
    (∫ u : w.Completionˣ, φ ‖u.val‖ ∂infiniteLocalMultiplicativeTamagawaMeasure F w) =
      (if w.IsReal then 2 else 4 * Real.pi : ℝ) • ∫ r in Ioi (0 : ℝ), r⁻¹ • φ r := by
  let d := w.mult
  let ν := infiniteLocalAdditiveTamagawaMeasure F w
  let D (x : w.Completion) := (↑(‖x‖₊ ^ d) : ℝ≥0∞)⁻¹
  let U : Set w.Completion := {0}ᶜ
  have hU : U = range (Units.val : w.Completionˣ → w.Completion) := by
    ext x
    simpa [U] using (Units.exists_iff_ne_zero (p := (· = x))).symm
  let : BorelSpace w.Completion := ⟨rfl⟩
  let : BorelSpace w.Completionˣ := borelSpace_units_of_continuousInv₀ _
  have hmU : MeasurableSet U := (measurableSet_singleton (0 : w.Completion)).compl
  have he := (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).measurableEmbedding
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hDf : ∀ᵐ x ∂ν.restrict U, D x < ⊤ := by
    apply (ae_restrict_iff' hmU).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hp : 0 < ‖x‖₊ := NNReal.coe_pos.mp (norm_pos_iff.mpr hx)
    exact ENNReal.inv_lt_top.mpr (by positivity)
  have hmap : Measure.map Units.val (infiniteLocalMultiplicativeTamagawaMeasure F w) =
      (ν.restrict U).withDensity D := by
    rw [infiniteLocalMultiplicativeTamagawaMeasure, he.map_comap, ← hU, restrict_withDensity hmU]
  rw [← he.integral_map (fun x : w.Completion ↦ φ ‖x‖), hmap,
    integral_withDensity_eq_integral_toReal_smul hD hDf]
  simp only [D, ENNReal.toReal_inv, ENNReal.coe_toReal, NNReal.coe_pow, coe_nnNorm]
  have hRad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
      [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = d) :
      (∫ x : E, (‖x‖ ^ d)⁻¹ • φ ‖x‖ ∂μ) =
        (d : ℝ) • μ.real (Metric.ball 0 1) • ∫ r in Ioi (0 : ℝ), r⁻¹ • φ r := by
    rw [integral_fun_norm_addHaar μ (fun r : ℝ ↦ (r ^ d)⁻¹ • φ r), hd, ← Nat.cast_smul_eq_nsmul ℝ]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hd' : d - 1 + 1 = d := Nat.sub_add_cancel w.mult_pos
    rw [smul_smul]
    congr 1
    have hn : r ≠ 0 := ne_of_gt hr
    rw [← hd', pow_succ]
    field_simp [hn, hd']
    simp
  have htransport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
      [μ.IsAddHaarMeasure] (e : E ≃ᵢ w.Completion) (he0 : e 0 = 0) (hmeas : ν = μ.map e)
      (hd : Module.finrank ℝ E = d) :
      (∫ x in U, (‖x‖ ^ d)⁻¹ • φ ‖x‖ ∂ν) =
        (d : ℝ) • μ.real (Metric.ball 0 1) • ∫ r in Ioi (0 : ℝ), r⁻¹ • φ r := by
    let h := e.toHomeomorph.toMeasurableEquiv
    change ν = μ.map h at hmeas
    rw [hmeas, h.restrict_map, h.measurableEmbedding.integral_map]
    have hU' : h ⁻¹' U = {0}ᶜ := by
      ext x
      change (e x ≠ 0) ↔ x ≠ 0
      rw [← he0, e.injective.ne_iff]
    rw [hU', restrict_compl_singleton]
    exact (integral_congr_ae (ae_of_all _ fun x ↦ congrArg (fun r : ℝ ↦ (r ^ d)⁻¹ • φ r)
      (e.isometry.norm_map_of_map_zero he0 x))).trans (hRad μ hd)
  by_cases hw : w.IsReal
  · let e := isometryEquivRealOfIsReal hw
    have h := htransport volume e.symm (map_zero (ringEquivRealOfIsReal hw).symm)
      (by simp [ν, infiniteLocalAdditiveTamagawaMeasure, hw]; rfl) (by simp [d, hw.mult_eq_one])
    simpa [hw, d, hw.mult_eq_one, Real.volume_real_ball] using h
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let e := isometryEquivComplexOfIsComplex hw'
    let μ : Measure ℂ := (2 : ℕ) • volume
    let : μ.IsAddHaarMeasure := by
      have hμ : μ = (2 : ℝ≥0∞) • volume := by simp [μ, two_smul]
      rw [hμ]
      exact Measure.IsAddHaarMeasure.smul volume (by norm_num) (by norm_num)
    have h := htransport μ e.symm (map_zero (ringEquivComplexOfIsComplex hw').symm)
      (by simp [ν, infiniteLocalAdditiveTamagawaMeasure, hw]; rfl) (by simp [d, hw'.mult_eq_two])
    simp [hw, d, hw'.mult_eq_two, μ, Measure.real, two_smul, ENNReal.toReal_add] at h ⊢
    rw [h]
    ring

open Classical in
/-- The archimedean local constant: the radial mass divided by the local degree. -/
private def archConst (w : InfinitePlace F) : ℝ :=
  (if w.IsReal then 2 else 4 * Real.pi : ℝ) * ((w.mult : ℝ))⁻¹

omit [NumberField F] in
/-- The archimedean local constant is nonzero. -/
private theorem archConst_ne_zero (w : InfinitePlace F) : archConst w ≠ 0 := by
  classical
  have hm : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_ne_zero
  refine mul_ne_zero ?_ (inv_ne_zero hm)
  split_ifs
  · norm_num
  · positivity

/-- The local Mellin transform of a radial profile at an archimedean place is the transform of
the profile, up to the local constant. -/
private theorem archLocalMellin (χ : PontryaginDual C𝔽) (w : InfinitePlace F) {K : ℂ → ℂ}
    (hK : ∀ u : w.Completionˣ,
      K (extensionEmbedding w u.val) = (χ (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : ℂ))
    (Φ : ℝ → ℂ) (s : ℂ) :
    (∫ u : w.Completionˣ, radialProfile w.mult K Φ (extensionEmbedding w u.val) *
      ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofCompletion (𝓞 F) F w u)
      ∂infiniteLocalMultiplicativeTamagawaMeasure F w) = (archConst w : ℂ) * expTransform Φ s := by
  classical
  have hpt (u : w.Completionˣ) : radialProfile w.mult K Φ (extensionEmbedding w u.val) *
      ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofCompletion (𝓞 F) F w u) =
      (fun r : ℝ ↦ Φ (Real.log (r ^ w.mult)) * (((r ^ w.mult : ℝ) : ℂ) ^ (-s))) ‖u.val‖ := by
    have hn : ‖extensionEmbedding w u.val‖ = ‖u.val‖ :=
      (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) _
    have htw : ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofCompletion (𝓞 F) F w u) =
        (χ (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : ℂ)⁻¹ *
          (((‖u.val‖ ^ w.mult : ℝ) : ℂ) ^ (1 - s)) := by
      change ((χ⁻¹ (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : Circle) : ℂ) *
        (((ideleClassNorm F (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : ℝ≥0) : ℝ) : ℂ) ^ (1 - s)
          = _
      rw [ideleClassNorm_ofCompletion]
      rfl
    have hr : 0 < ‖u.val‖ ^ w.mult := pow_pos (norm_pos_iff.mpr u.ne_zero) _
    have hχ : (χ (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hrc : ((‖u.val‖ ^ w.mult : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [radialProfile, hn, hK u, htw]
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hrc, Complex.cpow_one, Complex.ofReal_inv]
    field_simp
  simp_rw [hpt]
  rw [localUnit_radial_integral w
      (fun r : ℝ ↦ Φ (Real.log (r ^ w.mult)) * (((r ^ w.mult : ℝ) : ℂ) ^ (-s))),
    integral_Ioi_radial_eq_expTransform w.mult_ne_zero, smul_smul,
    Complex.real_smul]
  rfl

/-- Integer units in a finite completion have normalized absolute value one. -/
private theorem finiteUnit_norm' (v : V) (u : (v.adicCompletion F)ˣ) :
    u ∈ (v.adicCompletionIntegers F).units ↔ ‖u.val‖ = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.trans
    Valued.toNormedField.norm_eq_one_iff.symm

/-- A circle character is locally constant on the units of a nonarchimedean local field. -/
private theorem unitCharacter_isLocallyConstant (v : V)
    (ψ : PontryaginDual (v.adicCompletion F)ˣ) : IsLocallyConstant ψ := by
  have hArc : Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (1 : Circle) := by
    simpa using Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial
  have hU := ψ.continuous.continuousAt.preimage_mem_nhds (x := (1 : (v.adicCompletion F)ˣ))
    (by simpa using hArc)
  obtain ⟨H, _, hH⟩ := exists_compact_openSubgroup_sub_mem_nhds hU
  have hk {g : (v.adicCompletion F)ˣ} (hg : g ∈ H) : ψ g = 1 := by
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro k _
    rw [← map_pow]
    exact hH (H.pow_mem hg k)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht : Tendsto (fun y : (v.adicCompletion F)ˣ ↦ y / x) (𝓝 x) (𝓝 1) := by
    simpa only [id_eq, div_self'] using (continuous_id.div_const x).tendsto x
  filter_upwards [ht (H.isOpen.mem_nhds H.one_mem)] with y hy
  exact div_eq_one.mp ((map_div ψ y x).symm.trans (hk hy))

open Classical in
/-- The character on the integer units of a finite completion, extended by zero. -/
private def finiteUnitWeight (χ : PontryaginDual C𝔽) (v : V) (x : v.adicCompletion F) : ℂ :=
  if h : ‖x‖ = 1 then
    (χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
      (Units.mk0 x (by rintro rfl; simp at h))) : ℂ)
  else 0

/-- The finite unit weight on a unit. -/
private theorem finiteUnitWeight_unit (χ : PontryaginDual C𝔽) (v : V)
    (u : (v.adicCompletion F)ˣ) :
    finiteUnitWeight χ v u.val =
      if ‖u.val‖ = 1 then (χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) : ℂ) else 0 := by
  by_cases h : ‖u.val‖ = 1 <;> simp [finiteUnitWeight, h]

/-- The finite unit weight is locally constant with compact support. -/
private theorem finiteUnitWeight_regularity (χ : PontryaginDual C𝔽) (v : V) :
    IsLocallyConstant (finiteUnitWeight χ v) ∧ HasCompactSupport (finiteUnitWeight χ v) := by
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  let ψ : PontryaginDual Kˣ :=
    χ.comp ⟨IdeleClassGroup.ofAdicCompletion (𝓞 F) F v, continuous_ideleClass_ofAdicCompletion F v⟩
  let A := {x : K | ‖x‖ = 1}
  have hA : (Units.val : Kˣ → K) '' ((O).units : Set Kˣ) = A := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (finiteUnit_norm' v u).mp hu
    · intro hx
      have hx' : x ≠ 0 := by intro h; subst x; simp [A] at hx
      let u := Units.mk0 x hx'
      exact ⟨u, (finiteUnit_norm' v u).mpr hx, rfl⟩
  let e := IsOpenUnits.isOpenEmbedding_unitsVal (M := K)
  have hAopen : IsOpen A :=
    hA ▸ e.isOpenMap _ (Submonoid.isOpen_units (Valued.isOpen_valuationSubring _))
  have hAcompact : IsCompact A := hA ▸ (Submonoid.units_isCompact
      (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v))).image
        Units.continuous_val
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_, hAcompact.of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by
      by_contra hc
      exact hx (by simp [finiteUnitWeight, show ‖x‖ ≠ 1 from hc])) hAcompact.isClosed)⟩
  by_cases hx : x ∈ A
  · obtain ⟨u, hu, rfl⟩ := hA.symm ▸ hx
    rw [← e.map_nhds_eq u, Filter.eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
        (unitCharacter_isLocallyConstant v ψ) u,
      (Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)).mem_nhds hu] with z hz hz'
    rw [finiteUnitWeight_unit, finiteUnitWeight_unit, ite_eq_left ((finiteUnit_norm' v _).mp hz'),
      ite_eq_left ((finiteUnit_norm' v _).mp hu)]
    exact congrArg (fun c : Circle ↦ (c : ℂ)) hz
  · filter_upwards [hAcompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp [finiteUnitWeight, show ‖y‖ ≠ 1 from hy, show ‖x‖ ≠ 1 from hx]

/-- The local Mellin transform of the finite unit weight is the mass of the integer units. -/
private theorem finiteLocalMellin (χ : PontryaginDual C𝔽) (v : V) (s : ℂ) :
    (∫ u : (v.adicCompletion F)ˣ, finiteUnitWeight χ v u.val *
      ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)
      ∂finiteLocalMultiplicativeTamagawaMeasure F v) =
      ((finiteLocalMultiplicativeTamagawaMeasure F v
        (v.adicCompletionIntegers F).units).toReal : ℂ) := by
  classical
  let U : Set (v.adicCompletion F)ˣ := {u | ‖u.val‖ = 1}
  have hU : MeasurableSet U :=
    (isClosed_eq (continuous_norm.comp Units.continuous_val) continuous_const).measurableSet
  have hpt (u : (v.adicCompletion F)ˣ) : finiteUnitWeight χ v u.val *
      ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) =
      U.indicator (fun _ ↦ (1 : ℂ)) u := by
    rw [finiteUnitWeight_unit]
    by_cases h : ‖u.val‖ = 1
    · rw [ite_eq_left h, Set.indicator_of_mem (show u ∈ U from h)]
      have htw : ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) =
          (χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) : ℂ)⁻¹ * ((‖u.val‖ : ℂ) ^ (1 - s)) := by
        change ((χ⁻¹ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) : Circle) : ℂ) *
          (((ideleClassNorm F (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) : ℝ≥0) : ℝ) : ℂ) ^
            (1 - s) = _
        rw [ideleClassNorm_ofAdicCompletion]
        rfl
      rw [htw, h, Complex.ofReal_one, Complex.one_cpow, mul_one,
        mul_inv_cancel₀ (Circle.coe_ne_zero _)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show u ∉ U from h), zero_mul]
  rw [integral_congr_ae (ae_of_all _ hpt), integral_indicator_const _ hU, Measure.real,
    Complex.real_smul, mul_one]
  congr 3
  ext u
  exact (finiteUnit_norm' v u).symm

/-- The mass of the integer units is positive. -/
private theorem finiteUnits_measure_toReal_pos (v : V) :
    0 < (finiteLocalMultiplicativeTamagawaMeasure F v
      (v.adicCompletionIntegers F).units).toReal := by
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits]
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hq _))

/-- The S-idelic integral of a product test factors into local integrals. -/
private theorem sIdele_integral_prod (S : Finset V)
    (P : (w : InfinitePlace F) → w.Completion → ℂ) (Q : (v : S) → v.val.adicCompletion F → ℂ)
    (c : HeckeCharacter (𝓞 F) F) :
    (∫ u : (SAdeleRing F S)ˣ, ((∏ w, P w (u.val.1 w)) * ∏ v, Q v (u.val.2 v)) *
        c (classOf (sIdeleInsertion F S u)) ∂sMultiplicativeTamagawaMeasure F S) =
      (∏ w, ∫ u : w.Completionˣ, P w u.val * c (IdeleClassGroup.ofCompletion (𝓞 F) F w u)
        ∂infiniteLocalMultiplicativeTamagawaMeasure F w) *
      ∏ v, ∫ u : (v.val.adicCompletion F)ˣ, Q v u.val *
        c (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v.val u)
        ∂finiteLocalMultiplicativeTamagawaMeasure F v.val := by
  classical
  let e := (sIdeleUnitsEquiv F S).toHomeomorph.toMeasurableEquiv
  let μ := Measure.pi (infiniteLocalMultiplicativeTamagawaMeasure F)
  let ν := Measure.pi (fun v : S ↦ finiteLocalMultiplicativeTamagawaMeasure F v.val)
  let G (u : (SAdeleRing F S)ˣ) := ((∏ w, P w (u.val.1 w)) * ∏ v, Q v (u.val.2 v)) *
    c (classOf (sIdeleInsertion F S u))
  let H₁ (x : (w : InfinitePlace F) → w.Completionˣ) :=
    ∏ w, P w (x w).val * c (IdeleClassGroup.ofCompletion (𝓞 F) F w (x w))
  let H₂ (y : (v : S) → (v.val.adicCompletion F)ˣ) :=
    ∏ v, Q v (y v).val * c (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v.val (y v))
  change (∫ u, G u ∂(μ.prod ν).map e) = _
  rw [e.measurableEmbedding.integral_map]
  have h (x) : G (e x) = H₁ x.1 * H₂ x.2 := by
    simp only [G, H₁, H₂, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm (∏ w, P w (x.1 w).val)]
    congr 1
    change c ((QuotientGroup.mk' _) (sIdeleInsertion F S (e x))) = _
    rw [sIdeleInsertion, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
      MonoidHom.finsetProd_apply, map_mul, map_mul, map_prod, map_prod, map_prod, map_prod]
    rfl
  rw [show (fun x ↦ G (e x)) = fun x ↦ H₁ x.1 * H₂ x.2 from funext h, integral_prod_mul]
  exact congrArg₂ (· * ·)
    (integral_fintype_prod_eq_prod (μ := infiniteLocalMultiplicativeTamagawaMeasure F)
      (fun w u ↦ P w u.val * c (IdeleClassGroup.ofCompletion (𝓞 F) F w u)))
    (integral_fintype_prod_eq_prod
      (μ := fun v : S ↦ finiteLocalMultiplicativeTamagawaMeasure F v.val)
      (fun v u ↦ Q v u.val * c (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v.val u)))

open scoped TensorProduct Classical in
/-- Tensoring a Schwartz function of the mixed archimedean coordinates with fixed finite tests is
a continuous linear map into the S-adelic Schwartz–Bruhat space. -/
private theorem exists_archTensorCLM (S : Finset V)
    (g : (v : S) → SchwartzBruhat (Multiplicative (v.val.adicCompletion F))) :
    ∃ T : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →L[ℂ] B(S), ∀ G x,
      T G (Multiplicative.ofAdd x) =
        G (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) *
          ∏ v, g v (Multiplicative.ofAdd (x.2 v)) := by
  obtain ⟨J, hJ⟩ := archimedeanSchwartzBruhat_equiv (F := F)
  obtain ⟨E, hE⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  let A := SchwartzBruhat (Multiplicative (InfiniteAdeleRing F))
  let W := FinestLocallyConvex
    (PiTensorProduct ℂ fun w : S ↦ SchwartzBruhat (Multiplicative (w.val.adicCompletion F)))
  let y : W := PiTensorProduct.tprod ℂ fun v ↦ g v
  have : IsTopologicalAddGroup A := PolynormableSpace.isTopologicalAddGroup ℂ A
  have hcont : @Continuous A (InductiveTensor A W) _ _ (fun f : A ↦ f ⊗ₜ[ℂ] y) :=
    (withGeneratingSeminorms_spec (A ⊗[ℂ] W)
      (fun p : {p : Seminorm ℂ (A ⊗[ℂ] W) //
        (∀ x : A, Continuous (fun y : W ↦ p (x ⊗ₜ[ℂ] y))) ∧
        (∀ y : W, Continuous (fun x : A ↦ p (x ⊗ₜ[ℂ] y)))} ↦ p.val)).continuous_of_continuous_comp
      ((TensorProduct.mk ℂ A W).flip y) fun p ↦ p.2.2 y
  let Tt : A →L[ℂ] InductiveTensor A W := ⟨(TensorProduct.mk ℂ A W).flip y, hcont⟩
  refine ⟨E.toContinuousLinearMap.comp (Tt.comp J.toContinuousLinearMap), fun G x ↦ ?_⟩
  change E (J G ⊗ₜ[ℂ] y) (Multiplicative.ofAdd x) = _
  rw [hE, hJ]

open Classical in
/-- The coordinate of the mixed space at an infinite place, as a complex number. -/
private def mixedCoord (w : InfinitePlace F) : mixedEmbedding.mixedSpace F →ₗ[ℝ] ℂ :=
  if hw : w.IsReal then
    Complex.ofRealCLM.toLinearMap ∘ₗ (LinearMap.proj (R := ℝ)
      (φ := fun _ : {w : InfinitePlace F // w.IsReal} ↦ ℝ) ⟨w, hw⟩) ∘ₗ
        (LinearMap.fst ℝ _ _)
  else
    (LinearMap.proj (R := ℝ) (φ := fun _ : {w : InfinitePlace F // w.IsComplex} ↦ ℂ)
      ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩) ∘ₗ (LinearMap.snd ℝ _ _)

omit [NumberField F] in
/-- The mixed coordinate of an infinite adele is its embedded coordinate. -/
private theorem mixedCoord_mixed (w : InfinitePlace F) (x : InfiniteAdeleRing F) :
    mixedCoord w (InfiniteAdeleRing.ringEquiv_mixedSpace F x) = extensionEmbedding w (x w) := by
  classical
  unfold mixedCoord
  split_ifs with hw
  · simp [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, extensionEmbeddingOfIsReal_apply]
  · simp [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]

open Classical in
/-- The mixed coordinates are contractions. -/
private theorem norm_mixedCoord_le (w : InfinitePlace F) (y : mixedEmbedding.mixedSpace F) :
    ‖mixedCoord w y‖ ≤ ‖y‖ := by
  unfold mixedCoord
  split_ifs with hw
  · simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply,
      ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply, Complex.norm_real]
    exact (norm_le_pi_norm y.1 ⟨w, hw⟩).trans (norm_fst_le y)
  · simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply]
    exact (norm_le_pi_norm y.2 _).trans (norm_snd_le y)

open Classical in
/-- The mixed coordinate as a continuous linear contraction. -/
private def mixedCoordCLM (w : InfinitePlace F) : mixedEmbedding.mixedSpace F →L[ℝ] ℂ :=
  (mixedCoord w).mkContinuous 1 fun y ↦ by rw [one_mul]; exact norm_mixedCoord_le w y

open Classical in
/-- The continuous mixed coordinate evaluates as the linear one. -/
private theorem mixedCoordCLM_apply (w : InfinitePlace F) (y : mixedEmbedding.mixedSpace F) :
    mixedCoordCLM w y = mixedCoord w y :=
  rfl

open Classical in
/-- The continuous mixed coordinates are contractions. -/
private theorem norm_mixedCoordCLM_le (w : InfinitePlace F) : ‖mixedCoordCLM (F := F) w‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

open Classical in
/-- A point of the mixed space whose coordinates are bounded by `ρ` has norm at most `ρ`. -/
private theorem norm_le_of_mixedCoord {ρ : ℝ} (hρ : 0 ≤ ρ) {y : mixedEmbedding.mixedSpace F}
    (h : ∀ w, ‖mixedCoord w y‖ ≤ ρ) : ‖y‖ ≤ ρ := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg hρ).mpr fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg hρ).mpr fun i ↦ ?_)
  · have := h i.1
    unfold mixedCoord at this
    rw [dite_eq_left i.2] at this
    simpa using this
  · have := h i.1
    unfold mixedCoord at this
    rw [dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr i.2)] at this
    simpa using this

section Assembly

/-- The fixed bump function on `[0, 1]`. -/
private def fixedBumpFun : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The fixed complex bump used at the archimedean places other than the distinguished one. -/
private def fixedBump (u : ℝ) : ℂ := ((fixedBumpFun u : ℝ) : ℂ)

/-- The fixed bump is smooth. -/
private theorem contDiff_fixedBump : ContDiff ℝ ∞ fixedBump :=
  Complex.ofRealCLM.contDiff.comp fixedBumpFun.contDiff

/-- The fixed bump is supported in `[0, 1]`. -/
private theorem tsupport_fixedBump : tsupport fixedBump ⊆ Icc 0 1 := by
  refine (tsupport_comp_subset Complex.ofReal_zero fixedBumpFun).trans ?_
  rw [fixedBumpFun.tsupport_eq, Real.closedBall_eq_Icc]
  norm_num [fixedBumpFun]

/-- The fixed bump has compact support. -/
private theorem hasCompactSupport_fixedBump : HasCompactSupport fixedBump :=
  fixedBumpFun.hasCompactSupport.comp_left Complex.ofReal_zero

/-- The transform of the fixed bump does not vanish at zero. -/
private theorem expTransform_fixedBump_zero : expTransform fixedBump 0 ≠ 0 := by
  have h : expTransform fixedBump 0 = ((∫ u, fixedBumpFun u : ℝ) : ℂ) := by
    simp only [expTransform, fixedBump, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    exact integral_ofReal
  rw [h]
  exact Complex.ofReal_ne_zero.mpr fixedBumpFun.integral_pos.ne'

open Classical in
/-- The profile at each archimedean place: `φ` at the distinguished place, the modulated fixed
bump elsewhere. -/
@[irreducible] private def placeProfile (w₀ : InfinitePlace F) (φ : ℝ → ℂ) (t₀ : ℝ)
    (w : InfinitePlace F) :
    ℝ → ℂ :=
  if w = w₀ then φ else modulate t₀ fixedBump

omit [NumberField F] in
/-- The profile at the distinguished place. -/
private theorem placeProfile_self (w₀ : InfinitePlace F) (φ : ℝ → ℂ) (t₀ : ℝ) :
    placeProfile w₀ φ t₀ w₀ = φ := by
  simp [placeProfile]

omit [NumberField F] in
/-- The profile away from the distinguished place. -/
private theorem placeProfile_of_ne {w₀ w : InfinitePlace F} (φ : ℝ → ℂ) (t₀ : ℝ) (h : w ≠ w₀) :
    placeProfile w₀ φ t₀ w = modulate t₀ fixedBump := by
  simp [placeProfile, h]

omit [NumberField F] in
/-- The profiles are smooth. -/
private theorem contDiff_placeProfile (w₀ : InfinitePlace F) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (t₀ : ℝ) (w : InfinitePlace F) :
    ContDiff ℝ ∞ (placeProfile w₀ φ t₀ w) := by
  by_cases hw : w = w₀
  · subst hw
    rw [placeProfile_self]
    exact hφ
  · rw [placeProfile_of_ne φ t₀ hw]
    exact contDiff_modulate t₀ contDiff_fixedBump

omit [NumberField F] in
/-- The profiles are supported in `[0, max R 1]`. -/
private theorem tsupport_placeProfile (w₀ : InfinitePlace F) {φ : ℝ → ℂ} {R : ℝ}
    (hs : tsupport φ ⊆ Icc 0 R) (t₀ : ℝ) (w : InfinitePlace F) :
    tsupport (placeProfile w₀ φ t₀ w) ⊆ Icc 0 (max R 1) := by
  by_cases hw : w = w₀
  · subst hw
    rw [placeProfile_self]
    exact hs.trans (Icc_subset_Icc le_rfl (le_max_left _ _))
  · rw [placeProfile_of_ne φ t₀ hw]
    exact (tsupport_modulate_subset t₀ _).trans
      (tsupport_fixedBump.trans (Icc_subset_Icc le_rfl (le_max_right _ _)))

/-- The local archimedean test at a place. -/
private def placeTest (K : InfinitePlace F → ℂ → ℂ) (w₀ : InfinitePlace F) (φ : ℝ → ℂ) (t₀ : ℝ)
    (w : InfinitePlace F) : ℂ → ℂ :=
  radialProfile w.mult (K w) (placeProfile w₀ φ t₀ w)

omit [NumberField F] in
/-- The local archimedean tests are smooth. -/
private theorem contDiff_placeTest {K : InfinitePlace F → ℂ → ℂ}
    (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0}) (w₀ : InfinitePlace F) {φ : ℝ → ℂ} {R : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Icc 0 R) (t₀ : ℝ) (w : InfinitePlace F) :
    ContDiff ℝ ∞ (placeTest K w₀ φ t₀ w) :=
  contDiff_radialProfile w.mult_ne_zero (hK w) (contDiff_placeProfile w₀ hφ t₀ w)
    (tsupport_placeProfile w₀ hs t₀ w)

open Classical in
/-- The archimedean test is smooth. -/
private theorem contDiff_archTest {K : InfinitePlace F → ℂ → ℂ}
    (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0}) (w₀ : InfinitePlace F) {φ : ℝ → ℂ} {R : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Icc 0 R) (t₀ : ℝ) :
    ContDiff ℝ ∞ (productTest mixedCoordCLM (placeTest K w₀ φ t₀)) :=
  contDiff_productTest _ (contDiff_placeTest hK w₀ hφ hs t₀)

open Classical in
/-- The archimedean test, the tensor product of the local tests, is supported in a fixed
ball. -/
private theorem tsupport_archTest {K : InfinitePlace F → ℂ → ℂ} (w₀ : InfinitePlace F)
    {φ : ℝ → ℂ} {R : ℝ} (hs : tsupport φ ⊆ Icc 0 R) (t₀ : ℝ) :
    tsupport (productTest mixedCoordCLM (placeTest K w₀ φ t₀)) ⊆
      Metric.closedBall 0 (Real.exp (max R 1)) := by
  refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
  have hy' : ∏ w, placeTest K w₀ φ t₀ w (mixedCoordCLM w y) ≠ 0 := hy
  simp only [mixedCoordCLM_apply] at hy'
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_le_of_mixedCoord (Real.exp_pos _).le fun w ↦ ?_
  exact norm_le_of_mem_profileAnnulus w.mult_ne_zero
    (support_radialProfile_subset w.mult_ne_zero (K w) (tsupport_placeProfile w₀ hs t₀ w)
      (Finset.prod_ne_zero_iff.mp hy' w (Finset.mem_univ w)))

open Classical in
/-- The archimedean test has compact support. -/
private theorem hasCompactSupport_archTest {K : InfinitePlace F → ℂ → ℂ} (w₀ : InfinitePlace F)
    {φ : ℝ → ℂ} {R : ℝ} (hs : tsupport φ ⊆ Icc 0 R) (t₀ : ℝ) :
    HasCompactSupport (productTest mixedCoordCLM (placeTest K w₀ φ t₀)) :=
  (isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_archTest w₀ hs t₀)

open Classical in
/-- The archimedean test at the mixed coordinates of an infinite adele. -/
private theorem archTest_mixed (K : InfinitePlace F → ℂ → ℂ) (w₀ : InfinitePlace F)
    (φ : ℝ → ℂ) (t₀ : ℝ) (x : InfiniteAdeleRing F) :
    productTest mixedCoordCLM (placeTest K w₀ φ t₀) (InfiniteAdeleRing.ringEquiv_mixedSpace F x) =
      ∏ w, placeTest K w₀ φ t₀ w (extensionEmbedding w (x w)) := by
  classical
  simp only [productTest, mixedCoordCLM_apply, mixedCoord_mixed]

open Classical in
/-- Every Schwartz seminorm of the archimedean test is bounded by a power of `1 + |t₀|` times a
bound for the first derivatives of `φ`. -/
private theorem archTest_seminorm_bound {K : InfinitePlace F → ℂ → ℂ}
    (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0}) (w₀ : InfinitePlace F) (R : ℝ) (N : ℕ) :
    ∃ A : ℕ × ℕ → ℝ, (∀ kn, 0 ≤ A kn) ∧ ∀ (φ : ℝ → ℂ) (t₀ b : ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hs : tsupport φ ⊆ Icc 0 R),
      (∀ j ≤ N * Fintype.card (InfinitePlace F), ∀ u, ‖iteratedDeriv j φ u‖ ≤ b) →
        ∀ kn : ℕ × ℕ, kn.2 ≤ N →
          SchwartzMap.seminorm ℂ kn.1 kn.2 ((hasCompactSupport_archTest w₀ hs t₀).toSchwartzMap
            (contDiff_archTest hK w₀ hφ hs t₀)) ≤
          A kn * ((1 + |t₀|) ^ (N * Fintype.card (InfinitePlace F)) * b) := by
  set m := Fintype.card (InfinitePlace F)
  set X := Real.exp (max R 1)
  have hm1 : 1 ≤ m := Fintype.card_pos
  obtain ⟨Cmod, hCmod0, hCmod⟩ :=
    modulate_iteratedDeriv_bound contDiff_fixedBump hasCompactSupport_fixedBump N
  choose Crad hCrad0 hCrad using fun (w : InfinitePlace F) (k : ℕ) ↦
    radialProfile_iteratedFDeriv_bound w.mult_ne_zero (hK w) (max R 1) k
  let Crad' (w : InfinitePlace F) : ℝ := ∑ k ∈ Finset.range (N + 1), Crad w k
  have hCr : 0 ≤ ∏ w, Crad' w :=
    Finset.prod_nonneg fun w _ ↦ Finset.sum_nonneg fun k _ ↦ hCrad0 w k
  refine ⟨fun kn ↦ X ^ kn.1 *
      ((∑ q ∈ (Finset.univ : Finset (InfinitePlace F)).sym kn.2,
        ((q : Multiset (InfinitePlace F)).countPerms : ℝ)) * ((∏ w, Crad' w) * (Cmod + 1) ^ m)),
    fun kn ↦ mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_nonneg hCr (by positivity))),
    fun φ t₀ b hφ hs hb kn hn ↦ ?_⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  have ht1 : 1 ≤ 1 + |t₀| := le_add_of_nonneg_right (abs_nonneg t₀)
  let B (w : InfinitePlace F) : ℝ := if w = w₀ then b else Cmod * (1 + |t₀|) ^ N
  have hB0 (w : InfinitePlace F) : 0 ≤ B w := by
    simp only [B]
    split_ifs
    · exact hb0
    · positivity
  have hM (w : InfinitePlace F) :
      ∀ k ≤ kn.2, ∀ z, ‖iteratedFDeriv ℝ k (placeTest K w₀ φ t₀ w) z‖ ≤ Crad' w * B w := by
    intro k hk z
    have hkN : k ≤ N := hk.trans hn
    have hderiv : ∀ j ≤ k, ∀ u, ‖iteratedDeriv j (placeProfile w₀ φ t₀ w) u‖ ≤ B w := by
      intro j hj u
      by_cases hw : w = w₀
      · subst hw
        rw [placeProfile_self]
        simp only [B, ite_true]
        exact hb j (hj.trans (hkN.trans (Nat.le_mul_of_pos_right N hm1))) u
      · rw [placeProfile_of_ne φ t₀ hw]
        simp only [B, hw, ite_false]
        exact hCmod t₀ j (hj.trans hkN) u
    calc ‖iteratedFDeriv ℝ k (placeTest K w₀ φ t₀ w) z‖
        ≤ Crad w k * B w := hCrad w k (placeProfile w₀ φ t₀ w) (contDiff_placeProfile w₀ hφ t₀ w)
            (tsupport_placeProfile w₀ hs t₀ w) (B w) hderiv z
      _ ≤ Crad' w * B w := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := Crad w) (fun i _ ↦ hCrad0 w i)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))) (hB0 w)
  have hprodB : ∏ w, B w ≤ (Cmod + 1) ^ m * ((1 + |t₀|) ^ (N * m) * b) := by
    have hcard : (Finset.univ.erase w₀).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ w₀),
      show B w₀ = b from ite_eq_left rfl,
      Finset.prod_congr rfl (fun w hw ↦ ite_eq_right (Finset.ne_of_mem_erase hw) :
        ∀ w ∈ Finset.univ.erase w₀, B w = Cmod * (1 + |t₀|) ^ N),
      Finset.prod_const, hcard]
    have e1 : (Cmod * (1 + |t₀|) ^ N) ^ (m - 1) ≤ (Cmod + 1) ^ m * (1 + |t₀|) ^ (N * m) := by
      rw [mul_pow, ← pow_mul]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · calc Cmod ^ (m - 1) ≤ (Cmod + 1) ^ (m - 1) :=
              pow_le_pow_left₀ hCmod0 (by linarith) _
          _ ≤ (Cmod + 1) ^ m := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      · exact pow_le_pow_right₀ ht1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc b * (Cmod * (1 + |t₀|) ^ N) ^ (m - 1)
        ≤ b * ((Cmod + 1) ^ m * (1 + |t₀|) ^ (N * m)) := mul_le_mul_of_nonneg_left e1 hb0
      _ = (Cmod + 1) ^ m * ((1 + |t₀|) ^ (N * m) * b) := by ring
  have h := productTest_seminorm_le (E := mixedEmbedding.mixedSpace F) (ι := InfinitePlace F)
    mixedCoordCLM norm_mixedCoordCLM_le
    (contDiff_placeTest hK w₀ hφ hs t₀) (hasCompactSupport_archTest w₀ hs t₀) (Real.exp_pos _).le
    (tsupport_archTest w₀ hs t₀) kn.1 kn.2 (fun w ↦ Crad' w * B w) hM
  refine h.trans ?_
  rw [Finset.prod_mul_distrib]
  calc X ^ kn.1 * ((∑ q ∈ (Finset.univ : Finset (InfinitePlace F)).sym kn.2,
        ((q : Multiset (InfinitePlace F)).countPerms : ℝ)) * ((∏ w, Crad' w) * ∏ w, B w))
      ≤ X ^ kn.1 * ((∑ q ∈ (Finset.univ : Finset (InfinitePlace F)).sym kn.2,
        ((q : Multiset (InfinitePlace F)).countPerms : ℝ)) *
          ((∏ w, Crad' w) * ((Cmod + 1) ^ m * ((1 + |t₀|) ^ (N * m) * b)))) := by
        gcongr
    _ = _ := by ring

open Classical in
/-- Tensoring with the finite unit weights. -/
private theorem exists_orbitalTensorCLM (S : Finset V) (χ : PontryaginDual C𝔽) :
    ∃ T : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →L[ℂ] B(S), ∀ G x,
      T G (Multiplicative.ofAdd x) =
        G (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) *
          ∏ v : S, finiteUnitWeight χ v.val (x.2 v) := by
  choose gv hgv using fun v : S ↦
    (mem_finitePlaceSchwartz_iff F v.val (finiteUnitWeight χ v.val)).mpr
      (finiteUnitWeight_regularity χ v.val)
  obtain ⟨T, hT⟩ := exists_archTensorCLM S gv
  exact ⟨T, fun G x ↦ by rw [hT]; simp only [hgv]⟩

open Classical in
/-- The Fourier-side test: the archimedean test tensored with the finite unit weights. -/
@[irreducible] private def orbitalTest (S : Finset V)
    (T : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →L[ℂ] B(S)) {K : InfinitePlace F → ℂ → ℂ}
    (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0}) (w₀ : InfinitePlace F) (R : ℝ) (φ : ℝ → ℂ)
    (t₀ : ℝ) : B(S) :=
  if h : ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Icc 0 R then
    T ((hasCompactSupport_archTest w₀ h.2 t₀).toSchwartzMap (contDiff_archTest hK w₀ h.1 h.2 t₀))
  else 0

open Classical in
/-- The test for an admissible profile. -/
private theorem orbitalTest_eq {S : Finset V}
    (T : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →L[ℂ] B(S)) {K : InfinitePlace F → ℂ → ℂ}
    (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0}) (w₀ : InfinitePlace F) {R : ℝ} {φ : ℝ → ℂ}
    (t₀ : ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Icc 0 R) :
    orbitalTest S T hK w₀ R φ t₀ =
      T ((hasCompactSupport_archTest w₀ hs t₀).toSchwartzMap
        (contDiff_archTest hK w₀ hφ hs t₀)) := by
  rw [orbitalTest, dite_eq_left ⟨hφ, hs⟩]

open Classical in
/-- The values of the test. -/
private theorem orbitalTest_apply {S : Finset V} (χ : PontryaginDual C𝔽)
    {T : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →L[ℂ] B(S)}
    (hT : ∀ G x, T G (Multiplicative.ofAdd x) =
      G (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ∏ v : S, finiteUnitWeight χ v.val (x.2 v))
    {K : InfinitePlace F → ℂ → ℂ} (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0})
    (w₀ : InfinitePlace F) {R : ℝ} {φ : ℝ → ℂ} (t₀ : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Icc 0 R) (x : SAdeleRing F S) :
    orbitalTest S T hK w₀ R φ t₀ (Multiplicative.ofAdd x) =
      (∏ w, placeTest K w₀ φ t₀ w (extensionEmbedding w (x.1 w))) *
        ∏ v : S, finiteUnitWeight χ v.val (x.2 v) := by
  rw [orbitalTest_eq T hK w₀ t₀ hφ hs, hT]
  congr 1
  exact archTest_mixed K w₀ φ t₀ x.1

open Classical in
/-- The test is supported on the units and in the box of size `e^{max R 1}`. -/
private theorem orbitalTest_support {S : Finset V} (χ : PontryaginDual C𝔽)
    {T : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →L[ℂ] B(S)}
    (hT : ∀ G x, T G (Multiplicative.ofAdd x) =
      G (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ∏ v : S, finiteUnitWeight χ v.val (x.2 v))
    {K : InfinitePlace F → ℂ → ℂ} (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0})
    (w₀ : InfinitePlace F) {R : ℝ} {φ : ℝ → ℂ} (t₀ : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Icc 0 R) :
    IsUnitSupported S (orbitalTest S T hK w₀ R φ t₀) ∧
      tsupport (orbitalTest S T hK w₀ R φ t₀) ⊆
        Multiplicative.toAdd ⁻¹' sLocalPWBox S (Real.exp (max R 1)) := by
  set X := Real.exp (max R 1)
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  let Kset : Set (Multiplicative (SAdeleRing F S)) :=
    {x | (∀ w, 1 ≤ ‖x.toAdd.1 w‖ ^ w.mult ∧ ‖x.toAdd.1 w‖ ^ w.mult ≤ X) ∧
      ∀ v, ‖x.toAdd.2 v‖ = 1}
  have hcw (w : InfinitePlace F) :
      Continuous (fun x : Multiplicative (SAdeleRing F S) ↦ ‖x.toAdd.1 w‖ ^ w.mult) :=
    ((continuous_apply w).comp (continuous_fst.comp continuous_toAdd)).norm.pow _
  have hcv (v : S) : Continuous (fun x : Multiplicative (SAdeleRing F S) ↦ ‖x.toAdd.2 v‖) :=
    ((continuous_apply v).comp (continuous_snd.comp continuous_toAdd)).norm
  have hKclosed : IsClosed Kset := by
    simp only [Kset, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun w ↦ (isClosed_le continuous_const (hcw w)).inter
      (isClosed_le (hcw w) continuous_const)).inter
        (isClosed_iInter fun v ↦ isClosed_eq (hcv v) continuous_const)
  have hsuppK : support (orbitalTest S T hK w₀ R φ t₀) ⊆ Kset := by
    intro x hx
    have hx' : orbitalTest S T hK w₀ R φ t₀ (Multiplicative.ofAdd x.toAdd) ≠ 0 := hx
    rw [orbitalTest_apply χ hT hK w₀ t₀ hφ hs] at hx'
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx'
    refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
    · have := support_radialProfile_subset w.mult_ne_zero (K w) (tsupport_placeProfile w₀ hs t₀ w)
        (Finset.prod_ne_zero_iff.mp h1 w (Finset.mem_univ _))
      simpa only [profileAnnulus, mem_ofPred_eq,
        (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)] using this
    · have := Finset.prod_ne_zero_iff.mp h2 v (Finset.mem_univ _)
      by_contra hne
      exact this (by simp [finiteUnitWeight, hne])
  have htsK : tsupport (orbitalTest S T hK w₀ R φ t₀) ⊆ Kset := closure_minimal hsuppK hKclosed
  have hKbox : Kset ⊆ Multiplicative.toAdd ⁻¹' sLocalPWBox S X :=
    fun x hx ↦ ⟨fun w ↦ (hx.1 w).2, fun v ↦ (hx.2 v).le.trans hX1⟩
  have hKunit : Kset ⊆ {x | IsUnit (Multiplicative.toAdd x)} := by
    intro x hx
    refine Prod.isUnit_iff.mpr ⟨Pi.isUnit_iff.mpr fun w ↦ isUnit_iff_ne_zero.mpr ?_,
      Pi.isUnit_iff.mpr fun v ↦ isUnit_iff_ne_zero.mpr ?_⟩
    · intro h0
      have := (hx.1 w).1
      rw [h0, norm_zero, zero_pow w.mult_ne_zero] at this
      norm_num at this
    · intro h0
      have := hx.2 v
      rw [h0, norm_zero] at this
      norm_num at this
  have hbox : IsCompact (Multiplicative.toAdd ⁻¹' sLocalPWBox S X :
      Set (Multiplicative (SAdeleRing F S))) :=
    isCompact_sLocalPWBox X
  exact ⟨⟨hbox.of_isClosed_subset (isClosed_tsupport _) (htsK.trans hKbox),
    htsK.trans hKunit⟩, htsK.trans hKbox⟩

open Classical in
/-- The S-idelic Mellin transform of the test. -/
private theorem orbitalTest_mellin {S : Finset V} (χ : PontryaginDual C𝔽)
    {T : SchwartzMap (mixedEmbedding.mixedSpace F) ℂ →L[ℂ] B(S)}
    (hT : ∀ G x, T G (Multiplicative.ofAdd x) =
      G (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) * ∏ v : S, finiteUnitWeight χ v.val (x.2 v))
    {K : InfinitePlace F → ℂ → ℂ} (hK : ∀ w, ContDiffOn ℝ ∞ (K w) {z | z ≠ 0})
    (hKχ : ∀ w (u : w.Completionˣ),
      K w (extensionEmbedding w u.val) = (χ (IdeleClassGroup.ofCompletion (𝓞 F) F w u) : ℂ))
    (w₀ : InfinitePlace F) {R : ℝ} {φ : ℝ → ℂ} (t₀ : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Icc 0 R) (s : ℂ) :
    sIdeleFourierMellin S χ (orbitalTest S T hK w₀ R φ t₀) s =
      ((∏ w : InfinitePlace F, (archConst w : ℂ)) * ∏ v : S,
        ((finiteLocalMultiplicativeTamagawaMeasure F v.val
          (v.val.adicCompletionIntegers F).units).toReal : ℂ)) *
        (∏ _w ∈ Finset.univ.erase w₀, expTransform fixedBump (s - (t₀ : ℂ) * Complex.I)) *
          expTransform φ s := by
  have hint (u : (SAdeleRing F S)ˣ) : orbitalTest S T hK w₀ R φ t₀ (Multiplicative.ofAdd u.val) *
      ideleClassNormTwist χ⁻¹ (1 - s) (classOf (sIdeleInsertion F S u)) =
      ((∏ w, placeTest K w₀ φ t₀ w (extensionEmbedding w (u.val.1 w))) *
        ∏ v : S, finiteUnitWeight χ v.val (u.val.2 v)) *
          ideleClassNormTwist χ⁻¹ (1 - s) (classOf (sIdeleInsertion F S u)) := by
    rw [orbitalTest_apply χ hT hK w₀ t₀ hφ hs]
  have harch (w : InfinitePlace F) :
      (∫ u : w.Completionˣ, placeTest K w₀ φ t₀ w (extensionEmbedding w u.val) *
        ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofCompletion (𝓞 F) F w u)
        ∂infiniteLocalMultiplicativeTamagawaMeasure F w) =
        (archConst w : ℂ) * expTransform (placeProfile w₀ φ t₀ w) s :=
    archLocalMellin χ w (hKχ w) (placeProfile w₀ φ t₀ w) s
  have hfin (v : S) :
      (∫ u : (v.val.adicCompletion F)ˣ, finiteUnitWeight χ v.val u.val *
        ideleClassNormTwist χ⁻¹ (1 - s) (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v.val u)
        ∂finiteLocalMultiplicativeTamagawaMeasure F v.val) =
        ((finiteLocalMultiplicativeTamagawaMeasure F v.val
          (v.val.adicCompletionIntegers F).units).toReal : ℂ) :=
    finiteLocalMellin χ v.val s
  have hPe : ∏ w ∈ Finset.univ.erase w₀, expTransform (placeProfile w₀ φ t₀ w) s =
      ∏ _w ∈ Finset.univ.erase w₀, expTransform fixedBump (s - (t₀ : ℂ) * Complex.I) :=
    Finset.prod_congr rfl fun w hw ↦ by
      rw [placeProfile_of_ne φ t₀ (Finset.ne_of_mem_erase hw), expTransform_modulate]
  rw [sIdeleFourierMellin, integral_congr_ae (ae_of_all _ hint),
    sIdele_integral_prod S (fun w z ↦ placeTest K w₀ φ t₀ w (extensionEmbedding w z))
      (fun v ↦ finiteUnitWeight χ v.val) (ideleClassNormTwist χ⁻¹ (1 - s)),
    Finset.prod_congr rfl fun w _ ↦ harch w, Finset.prod_congr rfl fun v _ ↦ hfin v,
    Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase Finset.univ (fun w ↦ expTransform (placeProfile w₀ φ t₀ w) s)
      (Finset.mem_univ w₀), placeProfile_self, hPe]
  ring

end Assembly

end LocalFactors

/-! ### The S-adelic tests -/

open scoped ContDiff in
/-- Paper: (11.3.1.3), p. 494, and Example 1.8.1.1, p. 40. Given a smooth profile `φ`
supported in `[0, R]` and an ordinate `t₀`, there is a unit-supported Fourier-side test in one
fixed box whose S-idelic Mellin transform is `κ(w - i t₀)` times the transform of `φ`, with `κ`
entire, fixed and nonzero at `0`. Every continuous seminorm of the test is bounded by a power of
`1 + |t₀|` times finitely many derivatives of `φ`.
Reconstruction: at one archimedean place take `φ(log|x|) χ(x) |x|^{-1}`; at the other
archimedean places a fixed bump in `log|x|` times `χ(x) |x|^{-1+it₀}`; at the finite places of
`S` the function `χ · 1_{O_v^×}`. -/
theorem exists_orbitalLiftTests (S : Finset V) (χ : PontryaginDual C𝔽) :
    ∃ κ : ℂ → ℂ, Differentiable ℂ κ ∧ κ 0 ≠ 0 ∧
      ∀ R : ℝ, 0 < R → ∃ X > (0 : ℝ), ∃ H : (ℝ → ℂ) → ℝ → B(S),
        (∀ (φ : ℝ → ℂ) (t₀ : ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ Icc 0 R →
          IsUnitSupported S (H φ t₀) ∧
          tsupport (H φ t₀) ⊆ Multiplicative.toAdd ⁻¹' sLocalPWBox S X ∧
          ∀ w : ℂ, sIdeleFourierMellin S χ (H φ t₀) w =
            κ (w - (t₀ : ℂ) * Complex.I) * expTransform φ w) ∧
        ∀ p : Seminorm ℂ B(S), Continuous p → ∃ (C : ℝ) (J : ℕ),
          ∀ (φ : ℝ → ℂ) (t₀ b : ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ Icc 0 R →
            (∀ j ≤ J, ∀ u, ‖iteratedDeriv j φ u‖ ≤ b) →
            p (H φ t₀) ≤ C * (1 + |t₀|) ^ J * b := by
  classical
  choose K hKs hK using exists_placeCharacterProfile (F := F) χ
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨T, hT⟩ := exists_orbitalTensorCLM S χ
  set c₀ : ℂ := (∏ w : InfinitePlace F, (archConst w : ℂ)) * ∏ v : S,
    ((finiteLocalMultiplicativeTamagawaMeasure F v.val
      (v.val.adicCompletionIntegers F).units).toReal : ℂ) with hc₀_def
  have hc₀ : c₀ ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦ Complex.ofReal_ne_zero.mpr (archConst_ne_zero w))
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦
      Complex.ofReal_ne_zero.mpr (finiteUnits_measure_toReal_pos v.val).ne')
  refine ⟨fun z ↦ c₀ * ∏ w ∈ Finset.univ.erase w₀, expTransform fixedBump z, ?_, ?_,
    fun R _ ↦ ⟨Real.exp (max R 1), Real.exp_pos _, orbitalTest S T hKs w₀ R,
      fun φ t₀ hφ hs ↦ ⟨(orbitalTest_support χ hT hKs w₀ t₀ hφ hs).1,
        (orbitalTest_support χ hT hKs w₀ t₀ hφ hs).2, fun s ↦ ?_⟩, fun p hp ↦ ?_⟩⟩
  · exact (differentiable_const c₀).mul (Differentiable.fun_finsetProd fun w _ ↦
      expTransform_differentiable contDiff_fixedBump.continuous hasCompactSupport_fixedBump)
  · exact mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ expTransform_fixedBump_zero)
  · rw [orbitalTest_mellin χ hT hKs hK w₀ t₀ hφ hs s]
  · obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (mixedEmbedding.mixedSpace F) ℂ) (p.comp T.toLinearMap)
      (hp.comp T.continuous)
    obtain ⟨A, hA0, hA⟩ := archTest_seminorm_bound hKs w₀ R (s.sup Prod.snd)
    refine ⟨C * ∑ kn ∈ s, A kn, s.sup Prod.snd * Fintype.card (InfinitePlace F),
      fun φ t₀ b hφ hsφ hb ↦ ?_⟩
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
    have hY : 0 ≤ (1 + |t₀|) ^ (s.sup Prod.snd * Fintype.card (InfinitePlace F)) * b :=
      mul_nonneg (by positivity) hb0
    have hsup := Seminorm.finset_sup_apply_le
      (p := schwartzSeminormFamily ℂ (mixedEmbedding.mixedSpace F) ℂ)
      (x := (hasCompactSupport_archTest w₀ hsφ t₀).toSchwartzMap
        (contDiff_archTest hKs w₀ hφ hsφ t₀))
      (mul_nonneg (Finset.sum_nonneg fun kn _ ↦ hA0 kn) hY)
      fun kn hkn ↦ (hA φ t₀ b hφ hsφ hb kn (Finset.le_sup (f := Prod.snd) hkn)).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun kn _ ↦ hA0 kn) hkn) hY)
    have hpG := hle ((hasCompactSupport_archTest w₀ hsφ t₀).toSchwartzMap
      (contDiff_archTest hKs w₀ hφ hsφ t₀))
    rw [orbitalTest_eq T hKs w₀ t₀ hφ hsφ]
    calc p (T _) ≤ (C : ℝ) * ((∑ kn ∈ s, A kn) *
          ((1 + |t₀|) ^ (s.sup Prod.snd * Fintype.card (InfinitePlace F)) * b)) :=
          hpG.trans (mul_le_mul_of_nonneg_left hsup C.2)
      _ = C * (∑ kn ∈ s, A kn) * (1 + |t₀|) ^ (s.sup Prod.snd * Fintype.card (InfinitePlace F)) *
          b := by ring

end OrbitalLifts

end RiemannMasullo
