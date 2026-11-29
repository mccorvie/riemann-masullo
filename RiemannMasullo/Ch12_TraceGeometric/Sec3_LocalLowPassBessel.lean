module
public import RiemannMasullo.Ch12_TraceGeometric.Sec3_LocalLowPassCrossing
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic
/-! # Trace norm at the endpoint of the local half-line Bessel crossing

The single real-place model for the rational trivial type in §12.3, pp. 519–520
(issue #5571, comments 7250772017 and 7255916395) folds the input and output onto
the same positive half-line. For `d = 1/2 - β`, the regular part `T_d` is the sum
of the rank-one exponential modes with positive index. The input polar vector
`q_d(x) = √(2d) exp(-dx)` has norm one for `d > 0`. This file proves

* `‖T_d - T₀‖₁ = O(d)` as `d ↓ 0`;
* `T_d q_d = √(2d) v_d`, with `v_d → v₀ ≠ 0` in the concrete half-line `L²` space;
* the projected one-way defect in trace norm divided by `√d` tends to `√2 ‖v₀‖`;
* the projected positive output compression differs from its endpoint by `O(d)` in trace norm.

All widths are compared on the common unweighted half-line space. Identifying
the folded operator trace with the global geometric trace on p. 520 remains open.
-/

@[expose] public noncomputable section
open MeasureTheory Set Real Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace RiemannMasullo

/-- An operator-norm limit of nuclear operators whose trace norms are eventually
bounded by `C` is nuclear and has trace norm at most `C`. -/
theorem nuclearEndomorphism_limit_of_traceNorm_bound
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} {l : Filter ι} [l.NeBot] (T : ι → nuclearEndomorphisms K)
    (A : K →L[ℂ] K) (ht : Tendsto (fun j ↦ (T j).val) l (𝓝 A))
    {C : ℝ} (hb : ∀ᶠ j in l, traceNorm (T j) ≤ C) :
    ∃ hA : IsNuclearOperator A, traceNorm ⟨A, hA⟩ ≤ C := by
  classical
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := K)
  let w (a : K →L[ℂ] K) (i : κ) : ℝ := (⟪b i, CFC.abs a (b i)⟫_ℂ).re
  have hpos (a : K →L[ℂ] K) (i : κ) : 0 ≤ w a i :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg a)).re_inner_nonneg_right _
  have hlim (i : κ) : Tendsto (fun j ↦ w (T j).val i) l (𝓝 (w A i)) := by
    have h : Continuous (fun a : K →L[ℂ] K ↦ (⟪b i, a (b i)⟫_ℂ).re) := by fun_prop
    exact (h.comp CFC.continuous_abs).continuousAt.tendsto.comp ht
  have hbound (s : Finset κ) : ∑ i ∈ s, w A i ≤ C := by
    apply le_of_tendsto (tendsto_finsetSum s (fun i _ ↦ hlim i))
    filter_upwards [hb] with j hj
    have h : HasSum (w (T j).val) (traceNorm (T j)) := hasSum_traceNorm_diagonal b (T j)
    exact ((h.summable.sum_le_tsum s (fun i _ ↦ hpos _ i)).trans_eq h.tsum_eq).trans hj
  have hA := (isNuclearOperator_iff_summable_traceNorm_diagonal b A).mpr (summable_of_sum_le (hpos A) hbound)
  refine ⟨hA, ?_⟩
  have h : HasSum (w A) (traceNorm ⟨A,hA⟩) := hasSum_traceNorm_diagonal b ⟨A,hA⟩
  exact le_of_tendsto h (Eventually.of_forall hbound)

namespace LowPassBessel

local notation "μ" => (volume.restrict (Ioi (0 : ℝ)))
local notation "BesselL2" => (Lp ℂ 2 μ)

/-- The pointwise complex exponential on the half-line. -/
def wave (u t : ℝ) : ℂ := (Real.exp (-u*t) : ℝ)

/-- A decaying exponential is square integrable on the positive half-line. -/
theorem wave_memLp {u : ℝ} (hu : 0 < u) : MemLp (wave u) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm (by unfold wave; fun_prop)).2 ?_
  have h := integrableOn_exp_mul_Ioi (show -u*2 < 0 by linarith) 0
  change Integrable (fun t : ℝ ↦ ‖wave u t‖^2) μ
  apply h.congr
  filter_upwards with x
  simp only [wave, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The half-line exponential $x ↦ e^{-ux}$ as an element of the physical `L²` space. -/
def mode (u : Ioi (0:ℝ)) : BesselL2 := (wave_memLp u.property).toLp _

private theorem inner_mode (u v : Ioi (0:ℝ)) : ⟪mode u, mode v⟫_ℂ = (1 / ((u:ℝ)+v) : ℝ) := by
  rw [MeasureTheory.L2.inner_def]
  have he : (∫ x, ⟪mode u x, mode v x⟫_ℂ ∂μ) =
      ∫ x, (Real.exp (-((u:ℝ)+v)*x) : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(wave_memLp u.property).coeFn_toLp, (wave_memLp v.property).coeFn_toLp] with x hu hv
    unfold mode
    rw [hu,hv]
    simp only [wave, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [he, integral_complex_ofReal]
  apply congrArg Complex.ofReal
  change (∫ x in Ioi (0:ℝ), Real.exp (-((u:ℝ)+v)*x)) = _
  rw [integral_exp_mul_Ioi (show -((u:ℝ)+v) < 0 from neg_lt_zero.mpr (add_pos u.property v.property)) 0]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq]

private theorem norm_mode_sq (u : Ioi (0:ℝ)) : ‖mode u‖^2 = 1 / (2*(u:ℝ)) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_mode, two_mul]
  rfl

private theorem norm_sub_mode_sq (u v : Ioi (0:ℝ)) :
    ‖mode u - mode v‖^2 = ((u:ℝ)-v)^2 / (2*(u:ℝ)*v*((u:ℝ)+v)) := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_mode_sq, norm_mode_sq, inner_mode]
  change _ - 2 * (1 / ((u:ℝ)+v)) + _ = _
  field_simp [u.property.ne', v.property.ne', (add_pos u.property v.property).ne']
  ring

private theorem norm_mode_le_one {u : Ioi (0:ℝ)} (hu : 1 ≤ (u:ℝ)) : ‖mode u‖ ≤ 1 := by
  have h := norm_mode_sq u
  have h' : 1/(2*(u:ℝ)) ≤ 1 := (div_le_one (by positivity : 0 < 2*(u:ℝ))).mpr (by linarith)
  nlinarith [norm_nonneg (mode u)]

private theorem norm_sub_mode_le {u v : Ioi (0:ℝ)} (hu : 1 ≤ (u:ℝ)) (hv : 1 ≤ (v:ℝ)) :
    ‖mode u - mode v‖ ≤ |(u:ℝ)-v| := by
  have h := norm_sub_mode_sq u v
  have hden : 1 ≤ 2*(u:ℝ)*v*((u:ℝ)+v) := by
    calc (1:ℝ) ≤ 2*1*1*(1+1) := by norm_num
         _ ≤ _ := by gcongr
  have h' := div_le_self (sq_nonneg ((u:ℝ)-v)) hden
  nlinarith [sq_abs ((u:ℝ)-v), abs_nonneg ((u:ℝ)-v)]

private theorem polarRow_norm (a b : BesselL2) : traceNorm (lowPassPolarRow a b) = ‖a‖*‖b‖ := by
  rw [lowPassPolarRow, traceNorm_smulRight, innerSL_apply_norm, mul_comm]

private theorem traceNorm_add_bound (A B : nuclearEndomorphisms BesselL2) :
    traceNorm (A+B) ≤ traceNorm A + traceNorm B := by
  let : Norm (nuclearEndomorphisms BesselL2) := ⟨traceNorm⟩
  exact (traceNorm_normedSpaceCore (H := BesselL2)).norm_triangle A B

private theorem traceNorm_sub_mode_projector {u v : Ioi (0:ℝ)} (hu : 1 ≤ (u:ℝ)) (hv : 1 ≤ (v:ℝ)) :
    traceNorm (lowPassPolarRow (mode u) (mode u) - lowPassPolarRow (mode v) (mode v)) ≤
      2 * |(u:ℝ)-v| := by
  let a := mode u
  let b := mode v
  have he : lowPassPolarRow a a - lowPassPolarRow b b =
      lowPassPolarRow (a-b) a + lowPassPolarRow b (a-b) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change ⟪a,x⟫_ℂ • a - ⟪b,x⟫_ℂ • b = ⟪a,x⟫_ℂ • (a-b) + ⟪a-b,x⟫_ℂ • b
    rw [inner_sub_left, smul_sub, sub_smul]
    abel
  change traceNorm (lowPassPolarRow a a - lowPassPolarRow b b) ≤ _
  rw [he]
  calc _ ≤ traceNorm (lowPassPolarRow (a-b) a) + traceNorm (lowPassPolarRow b (a-b)) := traceNorm_add_bound _ _
       _ = ‖a-b‖ * ‖a‖ + ‖b‖ * ‖a-b‖ := by rw [polarRow_norm, polarRow_norm]
       _ ≤ |(u:ℝ)-v| * 1 + 1 * |(u:ℝ)-v| := by
         gcongr
         · exact norm_sub_mode_le hu hv
         · exact norm_mode_le_one hu
         · exact norm_mode_le_one hv
         · exact norm_sub_mode_le hu hv
       _ = _ := by ring

private def scale (d : ℝ) : ℝ := π^d / Real.Gamma (1+d)

private theorem coeff_quotient {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    lowPassWidthBesselCoeff d n =
      lowPassWidthBesselCoeff 0 n * scale d * lowPassWidthProduct d n := by
  have h := lowPassWidthBesselCoeff_normalized hd n
  rw [lowPassWidthProduct] at h
  rw [← mul_assoc] at h
  apply mul_right_cancel₀ (b := ((n+1:ℝ)/(n+1+d))) (by positivity)
  exact h

private theorem scale_error :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ d in 𝓝[≥] (0:ℝ), |scale d - 1| ≤ A*d ∧ |scale d| ≤ 2 := by
  have hs : DifferentiableAt ℝ scale 0 := differentiableAt_lowPassWidthBesselCoeff_scale
  have hs0 : scale 0 = 1 := by simp [scale]
  obtain ⟨A,hA⟩ := Asymptotics.isBigO_iff.mp hs.isBigO_sub
  have h2 : ∀ᶠ d in 𝓝 (0:ℝ), |scale d| < 2 :=
    hs.continuousAt.abs.eventually_lt continuousAt_const (by rw [hs0]; norm_num)
  refine ⟨|A|, abs_nonneg _, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hA,mem_nhdsWithin_of_mem_nhds h2,self_mem_nhdsWithin]
    with d hA h2 hd
  change 0 ≤ d at hd
  refine ⟨?_, h2.le⟩
  simp only [hs0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hd] at hA
  exact hA.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd)

private theorem coeff_error {A d : ℝ} (hd : 0 ≤ d)
    (hA : |scale d - 1| ≤ A*d) (hS : |scale d| ≤ 2) (n : ℕ) :
    |lowPassWidthBesselCoeff d n - lowPassWidthBesselCoeff 0 n| ≤
      |lowPassWidthBesselCoeff 0 n| * (A+2*n) * d := by
  rw [coeff_quotient hd]
  have h := lowPassWidthProduct_bounds hd n
  let P := lowPassWidthProduct d n
  let c := lowPassWidthBesselCoeff 0 n
  have hrew : c * scale d * P - c = c * (scale d * (P-1)+(scale d-1)) := by ring
  rw [hrew, abs_mul]
  have hp : |P-1| ≤ n*d := by
    rw [abs_of_nonpos (sub_nonpos.mpr h.2.1), neg_sub]
    exact h.2.2
  calc _ ≤ |c| * (|scale d| * |P-1| + |scale d-1|) := by
          simpa only [abs_mul] using mul_le_mul_of_nonneg_left
            (abs_add_le (scale d*(P-1)) (scale d-1)) (abs_nonneg c)
       _ ≤ |c| * (2*(n*d)+A*d) := by gcongr
       _ = _ := by ring

/-- The shifted exponential mode of index `n+1` at distance `d` from the wall. -/
def besselMode (d : ℝ) (hd : 0 ≤ d) (n : ℕ) : BesselL2 :=
  mode ⟨2*((n:ℝ)+1)+d, by change 0 < _; positivity⟩

/-- A single rank-one operator in the folded Bessel expansion. -/
def nuclearMode (d : ℝ) (hd : 0 ≤ d) (n : ℕ) : nuclearEndomorphisms BesselL2 :=
  (lowPassWidthBesselCoeff d n : ℂ) • lowPassPolarRow (besselMode d hd n) (besselMode d hd n)

private theorem traceNorm_rcsmul (b : ℝ) (A : nuclearEndomorphisms BesselL2) :
    traceNorm ((b:ℂ) • A) = |b| * traceNorm A := by
  let : Norm (nuclearEndomorphisms BesselL2) := ⟨traceNorm⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    (traceNorm_normedSpaceCore (H := BesselL2)).norm_smul (b:ℂ) A

private theorem nuclearMode_diff {A d : ℝ} (hApos : 0 ≤ A) (hd : 0 ≤ d)
    (hA : |scale d-1| ≤ A*d) (hS : |scale d| ≤ 2) (n : ℕ) :
    traceNorm (nuclearMode d hd n - nuclearMode 0 le_rfl n) ≤
      |lowPassWidthBesselCoeff 0 n| * (A+2*(n+1))*d := by
  let b := lowPassWidthBesselCoeff d n
  let c := lowPassWidthBesselCoeff 0 n
  let u : Ioi (0:ℝ) := ⟨2*((n:ℝ)+1)+d, by change 0 < _; positivity⟩
  let v : Ioi (0:ℝ) := ⟨2*((n:ℝ)+1)+0, by change 0 < _; positivity⟩
  let P := lowPassPolarRow (mode u) (mode u)
  let Q := lowPassPolarRow (mode v) (mode v)
  have hu : 1 ≤ (u:ℝ) := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hv : 1 ≤ (v:ℝ) := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hP := polarRow_norm (mode u) (mode u)
  have hP' : traceNorm P ≤ 1 := hP.trans_le (by
    simpa only [mul_one] using mul_le_mul (norm_mode_le_one hu) (norm_mode_le_one hu)
      (norm_nonneg _) zero_le_one)
  have hPQ : traceNorm (P-Q) ≤ 2*d := by
    have h := traceNorm_sub_mode_projector hu hv
    change traceNorm (P-Q) ≤ 2*|(u:ℝ)-v| at h
    rwa [show (u:ℝ)-v = d by dsimp [u,v]; ring, abs_of_nonneg hd] at h
  have he : (b:ℂ) • P - (c:ℂ) • Q = ((b-c:ℝ):ℂ) • P + (c:ℂ) • (P-Q) := by
    rw [Complex.ofReal_sub]
    module
  change traceNorm ((b:ℂ) • P - (c:ℂ) • Q) ≤ _
  rw [he]
  calc _ ≤ traceNorm (((b-c:ℝ):ℂ) • P) + traceNorm ((c:ℂ) • (P-Q)) := traceNorm_add_bound _ _
       _ = |b-c| * traceNorm P + |c| * traceNorm (P-Q) := by rw [traceNorm_rcsmul, traceNorm_rcsmul]
       _ ≤ (|c| * (A+2*n)*d)*1 + |c| * (2*d) := by
         exact add_le_add (mul_le_mul (coeff_error hd hA hS n) hP'
           (by rw [hP]; positivity) (by positivity)) (mul_le_mul_of_nonneg_left hPQ (abs_nonneg _))
       _ = _ := by ring

private theorem weightedCoeff_summable (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun n : ℕ ↦ |lowPassWidthBesselCoeff 0 n| * (A+2*(n+1))) := by
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ ((Real.summable_pow_div_factorial
    (2*π^2)).mul_left ((2*π^2)*(A+2)))
  intro n
  have hc := lowPassWidthBesselCoeff_zero_abs_le n
  have h2 : (n+1:ℝ) ≤ 2^n := by exact_mod_cast n.lt_two_pow_self
  have h2' : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hN : A+2*(n+1:ℝ) ≤ (A+2)*2^n := by nlinarith [mul_nonneg hA (sub_nonneg.mpr h2')]
  calc _ ≤ (2*π^2)*((π^2)^n/n.factorial) * ((A+2)*2^n) := mul_le_mul hc hN (by positivity) (by positivity)
       _ = _ := by rw [mul_pow]; ring

private theorem tr_sum_le (S : Finset ℕ) (D : ℕ → nuclearEndomorphisms BesselL2) :
    traceNorm (∑ n ∈ S, D n) ≤ ∑ n ∈ S, traceNorm (D n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let : Norm (nuclearEndomorphisms BesselL2) := ⟨traceNorm⟩
    simpa using (((traceNorm_normedSpaceCore (H := BesselL2)).norm_eq_zero_iff (0 : nuclearEndomorphisms BesselL2)).mpr rfl).le
  | insert n S hn h =>
    simp only [Finset.sum_insert hn]
    exact (traceNorm_add_bound _ _).trans (add_le_add le_rfl h)

/-- The Bessel regular remainder is uniformly Lipschitz in the project's physical trace norm
on every finite exhaustion of the nonpolar modes. -/
private theorem uniform_regular_nuclearMode_sum :
    ∃ C : ℝ, ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ (hd : 0 ≤ d) (S : Finset ℕ),
      traceNorm ((∑ n ∈ S, nuclearMode d hd n) - ∑ n ∈ S, nuclearMode 0 le_rfl n) ≤ C*d := by
  obtain ⟨A,hA,hev⟩ := scale_error
  let cost (n : ℕ) := |lowPassWidthBesselCoeff 0 n| * (A+2*(n+1))
  have hc := weightedCoeff_summable A hA
  refine ⟨∑' n, cost n, ?_⟩
  filter_upwards [hev] with d hh
  intro hd S
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ n ∈ S, traceNorm (nuclearMode d hd n - nuclearMode 0 le_rfl n) := tr_sum_le _ _
       _ ≤ ∑ n ∈ S, cost n * d := Finset.sum_le_sum fun n _ ↦ nuclearMode_diff hA hd hh.1 hh.2 n
       _ = (∑ n ∈ S, cost n)*d := (Finset.sum_mul _ _ _).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right (hc.sum_le_tsum _ (fun _ _ ↦ by positivity)) hd

/-- The unit polar input on the folded half-line at positive width distance. -/
def polar (d : Ioi (0:ℝ)) : BesselL2 := (Real.sqrt (2*d) : ℂ) • mode d

/-- The explicit polar normalization gives norm one. -/
theorem norm_polar (d : Ioi (0:ℝ)) : ‖polar d‖ = 1 := by
  rw [polar,norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := norm_mode_sq d
  have hs := Real.sq_sqrt (show 0 ≤ 2*(d:ℝ) from mul_nonneg (by norm_num) d.property.le)
  have hsq : (Real.sqrt (2*(d:ℝ)) * ‖mode d‖)^2 = 1 := by
    rw [mul_pow, hs, h]
    field_simp [d.property.ne']
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2*(d:ℝ))) (norm_nonneg (mode d))]

private def finitePolarOutput (d : ℝ) (hd : 0 ≤ d) (S : Finset ℕ) : BesselL2 :=
  ∑ n ∈ S, ((lowPassWidthBesselCoeff d n / (2*((n:ℝ)+1)+2*d) : ℝ) : ℂ) • besselMode d hd n

private theorem nuclearModeSum_polar (d : Ioi (0:ℝ)) (S : Finset ℕ) :
    (∑ n ∈ S, nuclearMode d d.property.le n).val (polar d) =
      (Real.sqrt (2*d) : ℂ) • finitePolarOutput d d.property.le S := by
  rw [Submodule.coe_sum, sum_apply, finitePolarOutput, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  let u : Ioi (0:ℝ) := ⟨2*((n:ℝ)+1)+d, by change 0 < _; exact add_pos (by positivity) d.property⟩
  have huv : (u:ℝ)+(d:ℝ) = 2*((n:ℝ)+1)+2*d := by dsimp [u]; ring
  change (lowPassWidthBesselCoeff d n : ℂ) •
    (⟪mode u, (Real.sqrt (2*d) : ℂ) • mode d⟫_ℂ • mode u) = _
  rw [inner_smul_right, inner_mode, huv]
  change _ = (Real.sqrt (2*d) : ℂ) •
    (((lowPassWidthBesselCoeff d n / (2*((n:ℝ)+1)+2*d) : ℝ) : ℂ) • mode u)
  rw [smul_smul, smul_smul]
  congr 1
  push_cast
  ring

private theorem absCoeff_bound (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    |lowPassWidthBesselCoeff d n| ≤ |lowPassWidthBesselCoeff 0 n| * |scale d| := by
  rw [coeff_quotient hd, abs_mul, abs_mul, abs_of_nonneg (lowPassWidthProduct_bounds hd n).1]
  exact mul_le_of_le_one_right (by positivity) (lowPassWidthProduct_bounds hd n).2.1

private theorem mode_norm_bound (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    ‖besselMode d hd n‖ ≤ 1 :=
  norm_mode_le_one (by dsimp; linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem nuclearMode_cost (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    traceNorm (nuclearMode d hd n) ≤ |lowPassWidthBesselCoeff 0 n| * |scale d| := by
  rw [nuclearMode, traceNorm_rcsmul, polarRow_norm]
  apply le_trans _ (absCoeff_bound d hd n)
  apply mul_le_of_le_one_right (abs_nonneg _)
  have h := mode_norm_bound d hd n
  simpa only [one_mul] using mul_le_mul h h (norm_nonneg _) zero_le_one

private theorem nuclearMode_norm_eq_cost (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    ‖(nuclearMode d hd n).val‖ = traceNorm (nuclearMode d hd n) := by
  simp only [nuclearMode, traceNorm_rcsmul, traceNorm_smulRight, Submodule.coe_smul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, lowPassPolarRow, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm]

private theorem opMode_summable (d : ℝ) (hd : 0 ≤ d) :
    Summable (fun n ↦ (nuclearMode d hd n).val) :=
  (summable_lowPassWidthBesselCoeff_zero.mul_right |scale d|).of_norm_bounded fun n ↦
    (nuclearMode_norm_eq_cost d hd n).trans_le (nuclearMode_cost d hd n)

/-- The sum of the positive-index rank-one Bessel terms in operator norm. -/
def regularOperator (d : ℝ) (hd : 0 ≤ d) : BesselL2 →L[ℂ] BesselL2 :=
  ∑' n, (nuclearMode d hd n).val

/-- The regular half-line operator is nuclear at every nonnegative distance. -/
theorem regularOperator_nuclear (d : ℝ) (hd : 0 ≤ d) :
    IsNuclearOperator (regularOperator d hd) := by
  let R (s : Finset ℕ) := ∑ n ∈ s, nuclearMode d hd n
  have hlim : Tendsto (fun s ↦ (R s).val) atTop (𝓝 (regularOperator d hd)) := by
    have h : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, (nuclearMode d hd n).val) atTop
        (𝓝 (regularOperator d hd)) := (opMode_summable d hd).hasSum
    simpa only [R, Submodule.coe_sum] using h
  have hb (s : Finset ℕ) : traceNorm (R s) ≤ ∑' n, |lowPassWidthBesselCoeff 0 n| * |scale d| := by
    calc _ ≤ ∑ n ∈ s, traceNorm (nuclearMode d hd n) := tr_sum_le _ _
         _ ≤ ∑ n ∈ s, |lowPassWidthBesselCoeff 0 n| * |scale d| :=
           Finset.sum_le_sum fun n _ ↦ nuclearMode_cost d hd n
         _ ≤ _ := (summable_lowPassWidthBesselCoeff_zero.mul_right |scale d|).sum_le_tsum _ (fun _ _ ↦ by positivity)
  obtain ⟨hn,-⟩ := nuclearEndomorphism_limit_of_traceNorm_bound R _ hlim (Eventually.of_forall hb)
  exact hn

/-- The regular operator with its nuclearity proof, for the project trace norm. -/
def regularNuclearOperator (d : ℝ) (hd : 0 ≤ d) : nuclearEndomorphisms BesselL2 :=
  ⟨regularOperator d hd, regularOperator_nuclear d hd⟩

/-- The regular infinite Bessel sum differs from its endpoint by `O(d)` in trace norm. -/
theorem regular_traceNorm_error :
    ∃ C : ℝ, ∀ᶠ d in 𝓝[≥] (0:ℝ), ∀ hd : 0 ≤ d,
      traceNorm (regularNuclearOperator d hd - regularNuclearOperator 0 le_rfl) ≤ C*d := by
  obtain ⟨C,hC⟩ := uniform_regular_nuclearMode_sum
  refine ⟨C, ?_⟩
  filter_upwards [hC] with d h
  intro hd
  let R (s : Finset ℕ) := (∑ n ∈ s, nuclearMode d hd n) - ∑ n ∈ s, nuclearMode 0 le_rfl n
  have hlim : Tendsto (fun s ↦ (R s).val) atTop (𝓝 (regularOperator d hd - regularOperator 0 le_rfl)) := by
    have hlim' (t : ℝ) (ht : 0 ≤ t) :
        Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, (nuclearMode t ht n).val) atTop (𝓝 (regularOperator t ht)) :=
      (opMode_summable t ht).hasSum
    simpa only [R, Submodule.coe_sub, Submodule.coe_sum] using (hlim' d hd).sub (hlim' 0 le_rfl)
  exact (nuclearEndomorphism_limit_of_traceNorm_bound R _ hlim (Eventually.of_forall (h hd))).choose_spec

/-- The scalar coefficient after evaluation on the polar input and removal of its square root factor. -/
def polarCoeff (d : ℝ) (n : ℕ) : ℝ :=
  lowPassWidthBesselCoeff d n / (2*((n:ℝ)+1)+2*d)

/-- One term of the normalized polar output series. -/
def polarMode (d : ℝ) (hd : 0 ≤ d) (n : ℕ) : BesselL2 :=
  (polarCoeff d n : ℂ) • besselMode d hd n

/-- The normalized polar output, extended to the endpoint by its convergent mode series. -/
def polarOutput (d : ℝ) (hd : 0 ≤ d) : BesselL2 := ∑' n, polarMode d hd n

private theorem polarMode_norm_bound (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    ‖polarMode d hd n‖ ≤ |lowPassWidthBesselCoeff 0 n| * |scale d| := by
  rw [polarMode,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (mode_norm_bound d hd n))
  apply le_trans _ (absCoeff_bound d hd n)
  rw [polarCoeff,abs_div]
  apply div_le_self (abs_nonneg _)
  rw [abs_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem polarMode_summable_norm (d : ℝ) (hd : 0 ≤ d) :
    Summable (fun n ↦ ‖polarMode d hd n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (polarMode_norm_bound d hd)
    (summable_lowPassWidthBesselCoeff_zero.mul_right |scale d|)

/-- The physical operator on the polar input has an exact factor `√(2d)`. -/
theorem regularOperator_polar (d : Ioi (0:ℝ)) :
    regularOperator d d.property.le (polar d) =
      (Real.sqrt (2*d) : ℂ) • polarOutput d d.property.le := by
  have hL : Tendsto (fun s : Finset ℕ ↦ (∑ n ∈ s, nuclearMode d d.property.le n).val (polar d))
      atTop (𝓝 (regularOperator d d.property.le (polar d))) := by
    have h : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, (nuclearMode d d.property.le n).val)
      atTop (𝓝 (regularOperator d d.property.le)) := (opMode_summable d d.property.le).hasSum
    have hf : Continuous (fun a : BesselL2 →L[ℂ] BesselL2 ↦ a (polar d)) := by fun_prop
    simpa only [Submodule.coe_sum,Function.comp_def] using hf.continuousAt.tendsto.comp h
  have hR : Tendsto (fun s : Finset ℕ ↦ (Real.sqrt (2*d):ℂ) • finitePolarOutput d d.property.le s)
      atTop (𝓝 ((Real.sqrt (2*d):ℂ) • polarOutput d d.property.le)) := by
    have h : Tendsto (finitePolarOutput d d.property.le) atTop (𝓝 (polarOutput d d.property.le)) :=
      (polarMode_summable_norm d d.property.le).of_norm.hasSum
    exact tendsto_const_nhds.smul h
  exact tendsto_nhds_unique (hL.congr fun s ↦ nuclearModeSum_polar d s) hR

/-- The endpoint vector is represented almost everywhere by the scalar Bessel series. -/
theorem polarOutput_zero_coeFn :
    ⇑(polarOutput 0 le_rfl) =ᵐ[μ] fun x ↦ (lowPassWidthEndpointVector x : ℂ) := by
  have hterm (n : ℕ) : ⇑(polarMode 0 le_rfl n) =ᵐ[μ] fun x ↦
      (polarCoeff 0 n : ℂ) * (Real.exp (-(2*((n:ℝ)+1))*x) : ℂ) := by
    let u : Ioi (0:ℝ) := ⟨2*((n:ℝ)+1)+0, by change 0 < _; positivity⟩
    filter_upwards [Lp.coeFn_smul (polarCoeff 0 n : ℂ) (mode u), (wave_memLp u.property).coeFn_toLp]
      with x hs hx
    change ((polarCoeff 0 n : ℂ) • mode u) x = _
    rw [hs]
    change (polarCoeff 0 n : ℂ) * mode u x = _
    rw [show mode u x = wave u x from hx]
    simp [wave,u]
  filter_upwards [Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr (polarMode_summable_norm 0 le_rfl)),
    ae_all_iff.mpr hterm] with x h hx
  change (∑' n, polarMode 0 le_rfl n) x = _
  rw [h]
  change ∑' n, polarMode 0 le_rfl n x = _
  simp_rw [hx]
  unfold lowPassWidthEndpointVector
  rw [← tsum_mul_left, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [polarCoeff,mul_zero,add_zero,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The scalar exponential tail forces the endpoint vector to be nonzero in `L²`. -/
theorem polarOutput_zero_ne : polarOutput 0 le_rfl ≠ 0 := by
  intro h0
  have he : ∀ᵐ x ∂μ, lowPassWidthEndpointVector x = 0 := by
    filter_upwards [polarOutput_zero_coeFn, Lp.coeFn_zero ℂ 2 μ] with x h hx
    rw [h0,hx] at h
    exact Complex.ofReal_eq_zero.mp (show (lowPassWidthEndpointVector x : ℂ) = 0 from h.symm)
  have ht := lowPassWidthEndpointVector_tail.eventually_lt_const (show -(π^2) < 0 from neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos))
  obtain ⟨R,hR⟩ := eventually_atTop.1 ht
  let J := Ioi (max R 0)
  have hvol : μ J ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (le_max_right R 0)),
      Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  obtain ⟨x,hx,hzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae he)
  exact (hR x ((le_max_left R 0).trans hx.le)).ne (by simp [hzero])

private def clip (d : ℝ) : ℝ := max d 0
private theorem clip_nonneg (d : ℝ) : 0 ≤ clip d := le_max_right _ _

private theorem clip_tendsto :
    Tendsto clip (𝓝[>] (0:ℝ)) (𝓝[≥] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall clip_nonneg⟩
  have h : Continuous clip := by unfold clip; fun_prop
  simpa [clip] using h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

private theorem polarOutput_tendsto_clip :
    Tendsto (fun d ↦ polarOutput (clip d) (clip_nonneg d)) (𝓝[>] 0)
      (𝓝 (polarOutput 0 le_rfl)) := by
  have hc := tendsto_nhdsWithin_iff.mp clip_tendsto |>.1
  obtain ⟨A,hA,hev⟩ := scale_error
  have hev' := clip_tendsto.eventually hev
  apply tendsto_tsum_of_dominated_convergence (summable_lowPassWidthBesselCoeff_zero.mul_right 2)
  · intro n
    have hcoeff : Tendsto (fun d ↦ lowPassWidthBesselCoeff (clip d) n) (𝓝[>] 0)
        (𝓝 (lowPassWidthBesselCoeff 0 n)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun d ↦ |lowPassWidthBesselCoeff 0 n| * (A+2*n)*clip d) _ (by simpa using
          (tendsto_const_nhds (x := |lowPassWidthBesselCoeff 0 n| * (A+2*n))).mul hc)
      filter_upwards [hev'] with d h
      exact coeff_error (clip_nonneg d) h.1 h.2 n
    have hden : Tendsto (fun d ↦ 2*((n:ℝ)+1)+2*clip d) (𝓝[>] 0) (𝓝 (2*((n:ℝ)+1)+2*0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hc)
    have hs : Tendsto (fun d ↦ (polarCoeff (clip d) n : ℂ)) (𝓝[>] 0) (𝓝 (polarCoeff 0 n : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hcoeff.div hden (by positivity))
    have hmode : Tendsto (fun d ↦ besselMode (clip d) (clip_nonneg d) n) (𝓝[>] 0)
        (𝓝 (besselMode 0 le_rfl n)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hc
      apply Eventually.of_forall
      intro d
      let u : Ioi (0:ℝ) := ⟨2*((n:ℝ)+1)+clip d, by change 0 < _; have := clip_nonneg d; positivity⟩
      let v : Ioi (0:ℝ) := ⟨2*((n:ℝ)+1)+0, by change 0 < _; positivity⟩
      have h := @norm_sub_mode_le u v (by dsimp [u]; linarith [clip_nonneg d,Nat.cast_nonneg (α := ℝ) n])
        (by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) n])
      rwa [show (u:ℝ)-v = clip d by dsimp [u,v]; ring, abs_of_nonneg (clip_nonneg d)] at h
    exact hs.smul hmode
  · filter_upwards [hev'] with d hd n
    exact (polarMode_norm_bound _ _ _).trans (mul_le_mul_of_nonneg_left hd.2 (abs_nonneg _))

/-- The normalized polar output converges in `L²` along every positive approach to the wall. -/
theorem polarOutput_tendsto {ι : Type*} {l : Filter ι} (d : ι → Ioi (0 : ℝ))
    (hd : Tendsto (fun i ↦ (d i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ polarOutput (d i) (d i).property.le) l (𝓝 (polarOutput 0 le_rfl)) := by
  have h : Tendsto (fun i ↦ (d i : ℝ)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall fun i ↦ (d i).property⟩
  apply (polarOutput_tendsto_clip.comp h).congr
  intro i
  simp only [Function.comp_def, clip, max_eq_left (d i).property.le]

/-- The coefficient of the square-root trace-norm error is strictly positive. -/
theorem oneWay_traceNorm_limit_pos : 0 < Real.sqrt 2 * ‖polarOutput 0 le_rfl‖ :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (norm_pos_iff.mpr polarOutput_zero_ne)

/-- The regular operator after projecting its moving unit input away. -/
def oneWay (d : ℝ) : nuclearEndomorphisms BesselL2 :=
  if hd : 0 < d then regularNuclearOperator d hd.le -
    lowPassPolarRow (regularOperator d hd.le (polar ⟨d,hd⟩)) (polar ⟨d,hd⟩)
  else regularNuclearOperator 0 le_rfl

/-- The actual projected crossing has a sharp square-root defect in trace norm. -/
theorem oneWay_traceNorm_tendsto :
    Tendsto (fun d ↦ traceNorm (oneWay d - regularNuclearOperator 0 le_rfl) / Real.sqrt d)
      (𝓝[>] 0) (𝓝 (Real.sqrt 2 * ‖polarOutput 0 le_rfl‖)) := by
  let T (d : ℝ) := regularNuclearOperator (clip d) (clip_nonneg d)
  let v (d : ℝ) := polarOutput (clip d) (clip_nonneg d)
  let q (d : ℝ) := if hd : 0 < d then polar ⟨d,hd⟩ else 0
  have hqs (d : ℝ) (hd : 0 < d) : ‖q d‖ = 1 := by simpa only [q,dite_eq_left hd] using norm_polar ⟨d,hd⟩
  obtain ⟨C,hC⟩ := regular_traceNorm_error
  have hT : Tendsto (fun d ↦ traceNorm (T d - regularNuclearOperator 0 le_rfl) / Real.sqrt d)
      (𝓝[>] 0) (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply squeeze_zero' _ _ (g := fun d ↦ C * Real.sqrt d) (by simpa using (tendsto_const_nhds (x := C)).mul hs)
    · apply Eventually.of_forall
      intro d
      let : Norm (nuclearEndomorphisms BesselL2) := ⟨traceNorm⟩
      exact div_nonneg ((traceNorm_normedSpaceCore (H := BesselL2)).norm_nonneg _) (Real.sqrt_nonneg d)
    · filter_upwards [clip_tendsto.eventually hC,self_mem_nhdsWithin] with d h hd
      have hd : 0 < d := hd
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hd)).mpr
      have he : clip d = d := max_eq_left hd.le
      calc _ ≤ C * clip d := h (clip_nonneg d)
           _ = _ := by rw [he,mul_assoc,Real.mul_self_sqrt hd.le]
  have h := lowPassWidth_oneWay_traceNorm_tendsto T _ q v _ hT hqs polarOutput_tendsto_clip
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd : 0 < d := hd
  simp only [oneWay,T,q,v,dite_eq_left hd,clip,max_eq_left hd.le]
  rw [regularOperator_polar ⟨d,hd⟩]
  have hrow (a : ℂ) (w z : BesselL2) : a • lowPassPolarRow w z = lowPassPolarRow (a • w) z := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact smul_comm a ⟪z,x⟫_ℂ w
  rw [hrow]


private theorem regularOperator_norm_bound (d : ℝ) (hd : 0 ≤ d) :
    ‖regularOperator d hd‖ ≤ (∑' n, |lowPassWidthBesselCoeff 0 n|) * |scale d| := by
  let cost (n : ℕ) := |lowPassWidthBesselCoeff 0 n| * |scale d|
  have hcost : Summable cost := summable_lowPassWidthBesselCoeff_zero.mul_right _
  have hb (n : ℕ) : ‖(nuclearMode d hd n).val‖ ≤ cost n :=
    (nuclearMode_norm_eq_cost d hd n).trans_le (nuclearMode_cost d hd n)
  have h := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hcost
  exact ((norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum hb hcost)).trans_eq tsum_mul_right

private theorem regularOperator_selfAdjoint (d : ℝ) (hd : 0 ≤ d) :
    (regularOperator d hd).adjoint = regularOperator d hd := by
  change IsSelfAdjoint (∑' n, (nuclearMode d hd n).val)
  apply IsSelfAdjoint.tsum
  intro n
  let w := besselMode d hd n
  change star ((lowPassWidthBesselCoeff d n : ℂ) • (InnerProductSpace.rankOne ℂ w w)) = _
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, ContinuousLinearMap.star_eq_adjoint,
    InnerProductSpace.adjoint_rankOne]
  rfl

/-- The positive output compression of the projected one-way operator. -/
def positiveBlock (d : ℝ) : nuclearEndomorphisms BesselL2 :=
  ⟨(oneWay d).val * (oneWay d).val.adjoint, mul_mem_nuclearEndomorphisms_right _ _⟩

private theorem positiveBlock_error {d : ℝ} (hd : 0 < d) :
    traceNorm (positiveBlock d - positiveBlock 0) ≤
      (‖regularOperator d hd.le‖ + ‖regularOperator 0 le_rfl‖) *
        traceNorm (regularNuclearOperator d hd.le - regularNuclearOperator 0 le_rfl) +
      2*d*‖polarOutput d hd.le‖^2 := by
  let T := regularNuclearOperator d hd.le
  let Z := regularNuclearOperator 0 le_rfl
  let Δ := T-Z
  let q := polar ⟨d,hd⟩
  let y := T.val q
  let A : nuclearEndomorphisms BesselL2 := ⟨Δ.val * T.val, mul_mem_nuclearEndomorphisms_right _ _⟩
  let B : nuclearEndomorphisms BesselL2 := ⟨Z.val * Δ.val, mul_mem_nuclearEndomorphisms_left _ _⟩
  have hP : (positiveBlock d).val = T.val*T.val - (lowPassPolarRow y y).val := by
    have h := lowPassWidth_positiveCompression T.val q (norm_polar ⟨d,hd⟩)
    change (T.val - (lowPassPolarRow y q).val) * (T.val - (lowPassPolarRow y q).val).adjoint =
      T.val*T.val.adjoint - (lowPassPolarRow y y).val at h
    rw [show T.val.adjoint = T.val from regularOperator_selfAdjoint d hd.le] at h
    simpa only [positiveBlock,oneWay,dite_eq_left hd, Submodule.coe_sub, T, q, y, regularNuclearOperator] using h
  have hP0 : (positiveBlock 0).val = Z.val * Z.val := by
    change (oneWay 0).val * (oneWay 0).val.adjoint = _
    rw [show oneWay 0 = Z by simp [oneWay,Z]]
    rw [show Z.val.adjoint = Z.val from regularOperator_selfAdjoint 0 le_rfl]
  have he : positiveBlock d - positiveBlock 0 = A + B + (-lowPassPolarRow y y) := by
    apply Subtype.ext
    simp only [Submodule.coe_sub,Submodule.coe_add,Submodule.coe_neg,hP,hP0]
    change T.val*T.val - (lowPassPolarRow y y).val - Z.val*Z.val =
      (T.val-Z.val)*T.val + Z.val*(T.val-Z.val) + -(lowPassPolarRow y y).val
    noncomm_ring
  have hy : ‖y‖^2 = 2*d*‖polarOutput d hd.le‖^2 := by
    change ‖regularOperator d hd.le (polar ⟨d,hd⟩)‖^2 = _
    rw [regularOperator_polar ⟨d,hd⟩,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (by change 0 ≤ 2*d; positivity)]
  have hrow : traceNorm (-lowPassPolarRow y y) = ‖y‖^2 := by
    calc traceNorm (-lowPassPolarRow y y) = traceNorm (((-1 : ℝ):ℂ) • lowPassPolarRow y y) := by
           rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
         _ = _ := by rw [traceNorm_rcsmul, polarRow_norm]; simp [pow_two]
  rw [he]
  calc _ ≤ traceNorm (A+B) + traceNorm (-lowPassPolarRow y y) := traceNorm_add_bound _ _
       _ ≤ (‖T.val‖*traceNorm Δ + ‖Z.val‖*traceNorm Δ) + ‖y‖^2 := by
         rw [hrow]
         gcongr
         exact (traceNorm_add_bound _ _).trans (add_le_add (traceNorm_mul_right_le T.val Δ)
           (traceNorm_mul_left_le Z.val Δ))
       _ = _ := by rw [← add_mul,hy]; rfl

/-- Projection cancels the square-root term on the positive compression:
the actual positive-block defect is at most linear in distance to the wall. -/
theorem positiveBlock_traceNorm_error :
    ∃ C : ℝ, ∀ᶠ d in 𝓝[>] (0:ℝ), traceNorm (positiveBlock d - positiveBlock 0) ≤ C*d := by
  let S := ∑' n, |lowPassWidthBesselCoeff 0 n|
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  let V := ‖polarOutput 0 le_rfl‖ + 1
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlim := polarOutput_tendsto_clip.norm
  have hV' := hlim.eventually_lt_const (show ‖polarOutput 0 le_rfl‖ < V by dsimp [V]; linarith)
  obtain ⟨C,hC⟩ := regular_traceNorm_error
  obtain ⟨A,hA,hscale⟩ := scale_error
  refine ⟨(2*S + ‖regularOperator 0 le_rfl‖)*|C| + 2*V^2, ?_⟩
  filter_upwards [clip_tendsto.eventually hC,clip_tendsto.eventually hscale,hV',self_mem_nhdsWithin]
    with d hC hscale hv hd
  have hd : 0 < d := hd
  have he : clip d = d := max_eq_left hd.le
  simp only [he] at hC hscale hv
  have hn : ‖regularOperator d hd.le‖ ≤ 2*S := (regularOperator_norm_bound d hd.le).trans
    ((mul_le_mul_of_nonneg_left hscale.2 hS).trans_eq (mul_comm _ _))
  have ht : traceNorm (regularNuclearOperator d hd.le - regularNuclearOperator 0 le_rfl) ≤ |C| * d :=
    (hC hd.le).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hd.le)
  have hpos : 0 ≤ traceNorm (regularNuclearOperator d hd.le - regularNuclearOperator 0 le_rfl) := by
    let : Norm (nuclearEndomorphisms BesselL2) := ⟨traceNorm⟩
    exact (traceNorm_normedSpaceCore (H := BesselL2)).norm_nonneg _
  calc _ ≤ _ := positiveBlock_error hd
       _ ≤ (2*S + ‖regularOperator 0 le_rfl‖) * (|C| * d) + 2*d*V^2 := by
          gcongr
       _ = _ := by ring

end LowPassBessel
end RiemannMasullo
