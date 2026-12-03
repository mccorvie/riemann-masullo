module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ArchimedeanShellFourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Archimedean Fourier decay with independent coordinate scales

A coordinate dilation has the product Jacobian. Applying the isotropic
Fourier estimate to a normalized shell gives simultaneous decay in every
coordinate, using one derivative order on the Euclidean product.
-/

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
open WithLp

public noncomputable section

namespace RiemannMasullo

section Fourier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem map_volume_comp_symm
    (A : V ≃L[ℝ] V) : Measure.map (fun x => A.symm x) (volume : Measure V) =
      ENNReal.ofReal |LinearMap.det (A.toLinearEquiv : V →ₗ[ℝ] V)| • volume := by
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V)
    (LinearEquiv.isUnit_det' A.symm.toLinearEquiv).ne_zero
  change Measure.map (A.symm.toLinearEquiv : V →ₗ[ℝ] V) volume = _
  rw [hmap]
  change ENNReal.ofReal |(LinearMap.det (A.toLinearEquiv.symm : V →ₗ[ℝ] V))⁻¹| • volume = _
  rw [LinearEquiv.det_coe_symm, inv_inv]

/-- Fourier change of variables under an invertible self-adjoint real linear map. -/
private theorem fourier_comp_symm_of_inner_comm
    (A : V ≃L[ℝ] V) (hA : ∀ x w, ⟪A x, w⟫ = ⟪x, A w⟫)
    (f : V → E) (w : V) :
    𝓕 (f ∘ A.symm) w =
      |LinearMap.det (A.toLinearEquiv : V →ₗ[ℝ] V)| • 𝓕 f (A w) := by
  let g (x : V) := Real.fourierChar (-⟪x, A w⟫) • f x
  calc
    _ = ∫ x, g (A.symm x) := by
      rw [Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards with x
      have h := hA (A.symm x) w
      rw [A.apply_symm_apply] at h
      simp only [Function.comp_apply, g, ← h]
    _ = ∫ x, g x ∂Measure.map (fun y => A.symm y) volume :=
      (integral_map_equiv A.symm.toHomeomorph.toMeasurableEquiv g).symm
    _ = _ := by
      rw [map_volume_comp_symm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Real.fourier_eq]

end Fourier

section Coordinates

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)]
  [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)]

local instance archProductFourierFiniteDimensional : FiniteDimensional ℝ (PiLp 2 V) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ (∀ i, V i)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (∀ i, V i)).injective

private def coordDilation (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) : PiLp 2 V ≃L[ℝ] PiLp 2 V :=
  ((WithLp.linearEquiv 2 ℝ (∀ i, V i)).trans
    ((LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ (V i) (r i) (hr i)).trans
      (WithLp.linearEquiv 2 ℝ (∀ i, V i)).symm)).toContinuousLinearEquiv

omit [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)] in
private theorem coordDilation_apply (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (x : PiLp 2 V) (i : ι) :
    coordDilation r hr x i = r i • x i :=
  rfl

private theorem coordDilation_symm_apply (r : ι → ℝ) (hr : ∀ i, r i ≠ 0)
    (x : PiLp 2 V) (i : ι) :
    (coordDilation r hr).symm x i = (r i)⁻¹ • x i := by
  have h := congrArg (fun y : PiLp 2 V => y i) ((coordDilation r hr).apply_symm_apply x)
  rw [coordDilation_apply] at h
  rw [← h, ← mul_smul, inv_mul_cancel₀ (hr i), one_smul]

private theorem det_coordDilation (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) :
    LinearMap.det ((coordDilation (V := V) r hr).toLinearEquiv : PiLp 2 V →ₗ[ℝ] PiLp 2 V) =
      ∏ i, r i ^ Module.finrank ℝ (V i) := by
  classical
  let O := Pi.orthonormalBasis (fun i => stdOrthonormalBasis ℝ (V i))
  let b := O.toBasis
  let A := (coordDilation (V := V) r hr).toLinearEquiv
  have hb (j : Σ i, Fin (Module.finrank ℝ (V i))) : A (b j) = r j.1 • b j := by
    change coordDilation r hr (O j) = r j.1 • O j
    rw [Pi.orthonormalBasis_apply]
    let y : V j.1 := (stdOrthonormalBasis ℝ (V j.1)) j.2
    ext i
    change coordDilation r hr (PiLp.single (β := V) 2 j.1 y) i =
      r j.1 • (PiLp.single (β := V) 2 j.1 y) i
    rw [coordDilation_apply]
    by_cases h : i = j.1
    · subst i
      rfl
    · simp only [PiLp.single_eq_of_ne 2 h, smul_zero]
  have hmat : LinearMap.toMatrix b b (A : PiLp 2 V →ₗ[ℝ] PiLp 2 V) =
      Matrix.diagonal (fun j : Σ i, Fin (Module.finrank ℝ (V i)) => r j.1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hb, map_smul, Finsupp.smul_apply,
      b.repr_self_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  change LinearMap.det (A : PiLp 2 V →ₗ[ℝ] PiLp 2 V) = _
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  simp [Fintype.prod_sigma]

/-- Exact product Jacobian for independent real dilations of the Euclidean coordinates.
Each block may itself be the real space underlying a complex place. -/
theorem fourier_piLp_comp_inv_coordinate_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (f : PiLp 2 V → E) (w : PiLp 2 V) :
    𝓕 (fun x : PiLp 2 V => f (toLp 2 fun i => (r i)⁻¹ • x i)) w =
      (∏ i, r i ^ Module.finrank ℝ (V i)) • 𝓕 f (toLp 2 fun i => r i • w i) := by
  let A := coordDilation (V := V) r (fun i => (hr i).ne')
  have hA (x w : PiLp 2 V) : ⟪A x, w⟫ = ⟪x, A w⟫ := by
    simp only [PiLp.inner_apply, A, coordDilation_apply, real_inner_smul_left,
      real_inner_smul_right]
  have hAx (x : PiLp 2 V) : A x = toLp 2 fun i => r i • x i := by
    ext i
    exact coordDilation_apply r _ x i
  have hAinv (x : PiLp 2 V) : A.symm x = toLp 2 fun i => (r i)⁻¹ • x i := by
    ext i
    exact coordDilation_symm_apply r _ x i
  have h := fourier_comp_symm_of_inner_comm A hA f w
  rw [show LinearMap.det (A.toLinearEquiv : PiLp 2 V →ₗ[ℝ] PiLp 2 V) =
      ∏ i, r i ^ Module.finrank ℝ (V i) from det_coordDilation r _,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hr i).le _), hAx] at h
  simpa only [Function.comp_def, hAinv] using h

omit [∀ i, FiniteDimensional ℝ (V i)] [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)] in
/-- Product weights in the block frequencies are controlled by one total Euclidean weight. -/
private theorem prod_one_add_norm_pow_le_piLp
    (n : ℕ) (w : PiLp 2 V) :
    (∏ i, (1 + (2 * Real.pi * ‖w i‖) ^ n)) ≤
      (2 : ℝ) ^ Fintype.card ι * (1 + (2 * Real.pi * ‖w‖) ^ (n * Fintype.card ι)) := by
  let t := 2 * Real.pi * ‖w‖
  let q := max 1 t
  have ht : 0 ≤ t := by positivity [Real.pi_pos]
  have hq : 0 ≤ q := zero_le_one.trans (le_max_left _ _)
  have hfactor (i : ι) : 1 + (2 * Real.pi * ‖w i‖) ^ n ≤ 2 * q ^ n := by
    have h1 : (1 : ℝ) ≤ q ^ n := by
      simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left 1 t) n
    have hnorm : 2 * Real.pi * ‖w i‖ ≤ t :=
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) (by positivity [Real.pi_pos])
    have h2 := pow_le_pow_left₀ (show 0 ≤ 2 * Real.pi * ‖w i‖ by positivity [Real.pi_pos])
      (hnorm.trans (le_max_right 1 t)) n
    linarith
  calc
    _ ≤ ∏ _i : ι, (2 * q ^ n) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity [Real.pi_pos]) (fun i _ => hfactor i)
    _ = (2 : ℝ) ^ Fintype.card ι * q ^ (n * Fintype.card ι) := by
      rw [Finset.prod_const, Finset.card_univ, mul_pow, pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_or_gt t 1 with h | h
      · rw [show q = 1 from max_eq_left h, one_pow]
        linarith [pow_nonneg ht (n * Fintype.card ι)]
      · rw [show q = t from max_eq_right h.le]
        linarith

/-- A scaled compactly supported shell has simultaneous Fourier decay in every
coordinate. The derivative mass is computed on the single normalized test. -/
theorem prod_one_add_scaled_norm_pow_mul_norm_fourier_piLp_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {f : PiLp 2 V → E} (n : ℕ) (hf : ContDiff ℝ (n * Fintype.card ι : ℕ) f)
    (hs : HasCompactSupport f) (w : PiLp 2 V) :
    (∏ i, (1 + (2 * Real.pi * r i * ‖w i‖) ^ n)) *
      ‖𝓕 (fun x : PiLp 2 V => f (toLp 2 fun i => (r i)⁻¹ • x i)) w‖ ≤
        (∏ i, r i ^ Module.finrank ℝ (V i)) * (2 : ℝ) ^ Fintype.card ι *
          ((∫ x, ‖f x‖) + ∫ x, ‖iteratedFDeriv ℝ (n * Fintype.card ι) f x‖) := by
  let J := ∏ i, r i ^ Module.finrank ℝ (V i)
  let v : PiLp 2 V := toLp 2 fun i => r i • w i
  have hJ : 0 ≤ J := Finset.prod_nonneg fun i _ => pow_nonneg (hr i).le _
  have hcoord (i : ι) : 2 * Real.pi * r i * ‖w i‖ = 2 * Real.pi * ‖v i‖ := by
    change _ = 2 * Real.pi * ‖r i • w i‖
    rw [norm_smul, Real.norm_of_nonneg (hr i).le, mul_assoc]
  have h := RiemannMasullo.one_add_scaled_norm_pow_mul_norm_fourier_le_of_hasCompactSupport
    hf hs 1 zero_le_one v
  simp only [mul_one, one_pow, one_mul] at h
  rw [fourier_piLp_comp_inv_coordinate_smul (V := V) r hr f w]
  change _ * ‖J • 𝓕 f v‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hJ]
  simp_rw [hcoord]
  rw [mul_left_comm _ J, mul_assoc J]
  apply mul_le_mul_of_nonneg_left _ hJ
  calc
    _ ≤ ((2 : ℝ) ^ Fintype.card ι * (1 + (2 * Real.pi * ‖v‖) ^ (n * Fintype.card ι))) *
        ‖𝓕 f v‖ := mul_le_mul_of_nonneg_right (prod_one_add_norm_pow_le_piLp n v) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

end Coordinates

private theorem hasSum_prod_fin {n : ℕ} {J : Fin n → Type*}
    {f : (i : Fin n) → J i → ℝ} {a : Fin n → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (ha : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun j : (i : Fin n) → J i ↦ ∏ i, f i (j i)) (∏ i, a i) := by
  classical
  induction n with
  | zero =>
    let : Unique ((i : Fin 0) → J i) := inferInstance
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique 1
  | succ n ih =>
    let tail (j : (i : Fin n) → J i.succ) : ℝ := ∏ i, f i.succ (j i)
    have ht : HasSum tail (∏ i : Fin n, a i.succ) := ih (fun i ↦ hf i.succ) (fun i ↦ ha i.succ)
    have hprod := (ha 0).mul ht ((ha 0).summable.mul_of_nonneg ht.summable (hf 0) (fun _ ↦
      Finset.prod_nonneg (fun _ _ ↦ hf _ _)))
    let e := Fin.consEquiv J
    rw [Fin.prod_univ_succ, ← e.hasSum_iff]
    have hEq : (fun j : (i : Fin (n + 1)) → J i ↦ ∏ i, f i (j i)) ∘ e =
        fun j ↦ f 0 j.1 * tail j.2 := by
      funext j
      change (∏ i, f i (Fin.cons j.1 j.2 i)) = _
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, tail]
    rw [hEq]
    exact hprod

/-- Independent nonnegative summable factors have the product of their sums over the full tuple. -/
theorem hasSum_fintype_prod_of_nonneg {ι : Type*} [Fintype ι] {J : ι → Type*}
    {f : (i : ι) → J i → ℝ} {a : ι → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (ha : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun j : (i : ι) → J i ↦ ∏ i, f i (j i)) (∏ i, a i) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let E := Equiv.piCongrLeft J e
  rw [← E.hasSum_iff]
  change HasSum (fun j ↦ ∏ i, f i ((Equiv.piCongrLeft J e) j i)) _
  simp_rw [← e.prod_comp, Equiv.piCongrLeft_apply_apply]
  exact hasSum_prod_fin (fun i ↦ hf (e i)) (fun i ↦ ha (e i))


section ShellTuples

open Filter
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)]
  [MeasurableSpace (PiLp 2 V)] [BorelSpace (PiLp 2 V)]

local instance archShellTuplesFiniteDimensional : FiniteDimensional ℝ (PiLp 2 V) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℝ (∀ i, V i)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (∀ i, V i)).injective

/-- Separate summable shell bounds imply separate frequency decay for the
Fourier transform of their almost-everywhere sum. -/
private theorem norm_fourier_le_of_summable_product_shells
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {J : ι → Type*} [Countable ((i : ι) → J i)] (f : X → ℂ) (g : ((i : ι) → J i) → X → ℂ)
    (hInt : ∀ j, Integrable (g j))
    (hMass : Summable (fun j ↦ ∫ x, ‖g j x‖))
    (hDecomp : ∀ᵐ x ∂(volume : Measure (X)), HasSum (fun j ↦ g j x) (f x))
    (w : X) {W : (i : ι) → J i → ℝ} {a : ι → ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (ha : ∀ i, HasSum (W i) (a i))
    {C : ℝ} (hShell : ∀ j, ‖𝓕 (g j) w‖ ≤ C * ∏ i, W i (j i)) :
    ‖𝓕 f w‖ ≤ C * ∏ i, a i := by
  let phase (x : X) := Complex.exp ((↑(-2 * Real.pi * ⟪x, w⟫) : ℂ) * Complex.I)
  have hPhase (x : X) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hPhaseCont : Continuous phase := by dsimp [phase]; fun_prop
  have hInt' (j : (i : ι) → J i) : Integrable (fun x ↦ phase x * g j x) :=
    Integrable.bdd_mul (c := 1) (hInt j) hPhaseCont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hPhase x).le)
  have hMass' : Summable (fun j ↦ ∫ x, ‖phase x * g j x‖) := by
    simpa only [norm_mul, hPhase, one_mul] using hMass
  have hFourier (h : X → ℂ) : 𝓕 h w = ∫ x, phase x * h x := by
    rw [Real.fourier_eq']
    rfl
  have hEquality : 𝓕 f w = ∑' j, 𝓕 (g j) w := by
    simp_rw [hFourier]
    rw [integral_tsum_of_summable_integral_norm hInt' hMass']
    apply integral_congr_ae
    filter_upwards [hDecomp] with x hx
    exact (hx.mul_left (phase x)).tsum_eq.symm
  let bound (j : (i : ι) → J i) := C * ∏ i, W i (j i)
  have hBound : HasSum bound (C * ∏ i, a i) :=
    (hasSum_fintype_prod_of_nonneg hW ha).mul_left C
  have hShell' (j : (i : ι) → J i) : ‖𝓕 (g j) w‖ ≤ bound j := hShell j
  have hSum : Summable (fun j ↦ ‖𝓕 (g j) w‖) :=
    hBound.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hShell'
  rw [hEquality]
  calc
    _ ≤ ∑' j, ‖𝓕 (g j) w‖ := norm_tsum_le_tsum_norm hSum
    _ ≤ ∑' j, bound j := hSum.tsum_le_tsum hShell' hBound.summable
    _ = _ := hBound.tsum_eq


set_option maxHeartbeats 850000 in
/-- Dyadic shell estimates give inverse normalized modulus decay simultaneously
in all coordinates. The product mass estimates are on normalized shells. -/
theorem exists_bound_norm_fourier_of_coordinate_dyadicShells
    {n : ℕ} (hDimPos : ∀ i, 0 < Module.finrank ℝ (V i))
    (hDimLt : ∀ i, Module.finrank ℝ (V i) < n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : PiLp 2 V → ℂ) (g : (ι → ℤ) → PiLp 2 V → ℂ),
      let r (j : ι → ℤ) (i : ι) := (2 : ℝ) ^ j i
      let G (j : ι → ℤ) (x : PiLp 2 V) := g j (toLp 2 fun i ↦ (r j i)⁻¹ • x i)
      (∀ j, ContDiff ℝ (n * Fintype.card ι : ℕ) (g j)) →
      (∀ j, HasCompactSupport (g j)) →
      (∀ᵐ x ∂(volume : Measure (PiLp 2 V)), HasSum (fun j ↦ G j x) (f x)) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j, (∫ x, ‖g j x‖) + (∫ x, ‖iteratedFDeriv ℝ (n * Fintype.card ι) (g j) x‖) ≤
        C * ∏ i, (1 + r j i ^ n)⁻¹) →
      ∀ w : PiLp 2 V, ‖𝓕 f w‖ ≤ C * B *
        ∏ i, (1 + (2 * Real.pi * ‖w i‖) ^ Module.finrank ℝ (V i))⁻¹ := by
  classical
  let d (i : ι) := Module.finrank ℝ (V i)
  choose B hB hBw using fun i ↦ exists_bound_sum_dyadicFourierShells (hDimPos i) (hDimLt i)
  let D := (2 : ℝ) ^ Fintype.card ι
  refine ⟨D * ∏ i, B i, mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ ↦ hB i)), ?_⟩
  intro f g r G hSmooth hSupp hDecomp C hC hG w
  have hr (j : ι → ℤ) (i : ι) : 0 < r j i := by dsimp [r]; positivity
  let A (j : ι → ℤ) := coordDilation (V := V) (r j) (fun i ↦ (hr j i).ne')
  have hPull (j : ι → ℤ) : G j = g j ∘ (A j).symm := by
    funext x
    apply congrArg (g j)
    ext i
    exact (coordDilation_symm_apply (r j) _ x i).symm
  have hInt (j : ι → ℤ) : Integrable (G j) := by
    rw [hPull]
    exact ((hSmooth j).continuous.comp (A j).symm.continuous).integrable_of_hasCompactSupport
      ((hSupp j).comp_homeomorph (A j).symm.toHomeomorph)
  let W₀ (i : ι) (j : ℤ) := ((2 : ℝ) ^ j) ^ d i / (1 + ((2 : ℝ) ^ j) ^ n)
  have hW₀ (i : ι) (j : ℤ) : 0 ≤ W₀ i j := by dsimp [W₀]; positivity
  have hW₀s (i : ι) : Summable (W₀ i) := by
    have hn : n ≠ 0 := (hDimPos i).trans (hDimLt i) |>.ne'
    simpa only [W₀, d, zero_mul, zero_pow hn, add_zero, mul_one] using (hBw i 0 (le_refl 0)).1
  have hMassBound (j : ι → ℤ) : (∫ x, ‖G j x‖) ≤ C * ∏ i, W₀ i (j i) := by
    rw [hPull]
    let q (x : PiLp 2 V) := ‖g j x‖
    change (∫ x, q ((A j).symm x)) ≤ _
    have hChange : (∫ x, q ((A j).symm x)) =
        ∫ x, q x ∂Measure.map (fun y ↦ (A j).symm y) volume :=
      (integral_map_equiv (μ := volume) (A j).symm.toHomeomorph.toMeasurableEquiv q).symm
    rw [hChange]
    rw [map_volume_comp_symm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      show LinearMap.det ((A j).toLinearEquiv : PiLp 2 V →ₗ[ℝ] PiLp 2 V) = ∏ i, r j i ^ d i
        from det_coordDilation _ _, abs_of_nonneg (Finset.prod_nonneg (fun i _ ↦ by positivity)),
      smul_eq_mul]
    have hL1 : (∫ x, q x) ≤ C * ∏ i, (1 + r j i ^ n)⁻¹ := by
      refine le_trans ?_ (hG j)
      exact le_add_of_nonneg_right (integral_nonneg (fun _ ↦ norm_nonneg _))
    calc
      _ ≤ (∏ i, r j i ^ d i) * (C * ∏ i, (1 + r j i ^ n)⁻¹) :=
        mul_le_mul_of_nonneg_left hL1 (Finset.prod_nonneg (fun _ _ ↦ by positivity))
      _ = _ := by
        simp only [W₀, r, div_eq_mul_inv, Finset.prod_inv_distrib, Finset.prod_mul_distrib]
        ring
  have hMass : Summable (fun j ↦ ∫ x, ‖G j x‖) := by
    have h := (hasSum_fintype_prod_of_nonneg hW₀ (fun i ↦ (hW₀s i).hasSum)).summable.mul_left C
    exact h.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hMassBound
  let u (i : ι) := 2 * Real.pi * ‖w i‖
  let W (i : ι) (j : ℤ) := ((2 : ℝ) ^ j) ^ d i /
    ((1 + ((2 : ℝ) ^ j) ^ n) * (1 + (u i * (2 : ℝ) ^ j) ^ n))
  have hW (i : ι) (j : ℤ) : 0 ≤ W i j := by dsimp [W, u]; positivity
  have hWu (i : ι) := hBw i (u i) (by dsimp [u]; positivity)
  have hShell (j : ι → ℤ) : ‖𝓕 (G j) w‖ ≤ (C * D) * ∏ i, W i (j i) := by
    have hScale (i : ι) : 2 * Real.pi * r j i * ‖w i‖ = u i * r j i := by
      dsimp [u]; ring
    have hPoint := prod_one_add_scaled_norm_pow_mul_norm_fourier_piLp_le
      (r j) (hr j) n (hSmooth j) (hSupp j) w
    simp_rw [hScale] at hPoint
    have hDen : 0 < ∏ i, (1 + (u i * r j i) ^ n) := by
      apply Finset.prod_pos
      intro i _
      dsimp [u]
      positivity
    have h := hPoint.trans (mul_le_mul_of_nonneg_left (hG j) (by positivity))
    have hDiv := (le_div_iff₀ hDen).mpr ((mul_comm _ _).symm.trans_le h)
    convert hDiv using 1
    simp only [W, r, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    simp only [div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]
    dsimp [d, D]
    ring
  refine (norm_fourier_le_of_summable_product_shells f G hInt hMass hDecomp w hW
    (fun i ↦ (hWu i).1.hasSum) hShell).trans ?_
  calc
    _ ≤ (C * D) * ∏ i, B i / (1 + u i ^ d i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg (hW i)) (fun i _ ↦ (hWu i).2)
    _ = _ := by
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
      dsimp [d, u]
      ring

end ShellTuples

open Filter Set
open scoped Topology ContDiff

/-- The nonnegative dyadic annular profile, obtained by subtracting two nested bumps. -/
def dyadicAnnulusProfile (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t) - Real.smoothTransition (2 - 2 * t)

theorem dyadicAnnulusProfile_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ dyadicAnnulusProfile t := by
  exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

theorem dyadicAnnulusProfile_eq_zero_of_le_half {t : ℝ} (ht : t ≤ 1 / 2) :
    dyadicAnnulusProfile t = 0 := by
  rw [dyadicAnnulusProfile, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem dyadicAnnulusProfile_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    dyadicAnnulusProfile t = 0 := by
  rw [dyadicAnnulusProfile, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- The radial profile is smooth, including at the origin where it is locally zero. -/
theorem contDiff_dyadicAnnulusProfile_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : ContDiff ℝ ∞ (fun x : V ↦ dyadicAnnulusProfile ‖x‖) := by
  have hProfile : ContDiff ℝ ∞ dyadicAnnulusProfile := by
    unfold dyadicAnnulusProfile
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).sub
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hb : ∀ᶠ y : V in 𝓝 0, ‖y‖ < 1 / 2 := by
      apply IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const)
      simp
    filter_upwards [hb] with y hy
    exact dyadicAnnulusProfile_eq_zero_of_le_half hy.le
  · exact hProfile.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

/-- At each positive radius exactly two adjacent shells suffice to sum the
annular partition of unity. -/
theorem hasSum_dyadicAnnulusProfile_div_zpow {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℤ ↦ dyadicAnnulusProfile (t / (2 : ℝ) ^ j)) 1 := by
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow ht (by norm_num : (1 : ℝ) < 2)
  let W (j : ℤ) := dyadicAnnulusProfile (t / (2 : ℝ) ^ j)
  have hNext (j : ℤ) : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hZero (j : ℤ) (hj : j ∉ ({m, m + 1} : Finset ℤ)) : W j = 0 := by
    have hj₁ : j ≠ m := by aesop
    have hj₂ : j ≠ m + 1 := by aesop
    change dyadicAnnulusProfile (t / (2 : ℝ) ^ j) = 0
    rcases le_or_gt j (m - 1) with hj' | hj'
    · apply dyadicAnnulusProfile_eq_zero_of_two_le
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_comm, ← hNext]
      exact (zpow_le_zpow_right₀ (by norm_num) (by omega : j + 1 ≤ m)).trans hm
    · apply dyadicAnnulusProfile_eq_zero_of_le_half
      apply (div_le_iff₀ (by positivity)).mpr
      have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m + 2 ≤ j)
      rw [show m + 2 = (m + 1) + 1 by omega, hNext] at h
      linarith
  have hSum : HasSum W (∑ j ∈ ({m, m + 1} : Finset ℤ), W j) :=
    hasSum_sum_of_ne_finset_zero hZero
  have hEq : (∑ j ∈ ({m, m + 1} : Finset ℤ), W j) = 1 := by
    rw [Finset.sum_pair (by omega : m ≠ m + 1)]
    change dyadicAnnulusProfile (t / (2 : ℝ) ^ m) +
      dyadicAnnulusProfile (t / (2 : ℝ) ^ (m + 1)) = 1
    have hTop : Real.smoothTransition (2 - 2 * (t / (2 : ℝ) ^ m)) = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      have hh : 1 ≤ t / (2 : ℝ) ^ m := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ m)).mpr (by simpa using hm)
      linarith
    have hBottom : Real.smoothTransition (2 - t / (2 : ℝ) ^ (m + 1)) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hh : t / (2 : ℝ) ^ (m + 1) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (m + 1))).mpr (by simpa using hm'.le)
      linarith
    have hCross : 2 * (t / (2 : ℝ) ^ (m + 1)) = t / (2 : ℝ) ^ m := by
      rw [hNext]; field_simp
    rw [dyadicAnnulusProfile, dyadicAnnulusProfile, hTop, hBottom, hCross]
    ring
  exact hEq ▸ hSum


section DyadicDecomposition

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- The normalized source shell, with its compact support in the fixed product annulus. -/
def archProductDyadicShell (f : PiLp 2 V → ℂ) (j : ι → ℤ) (z : PiLp 2 V) : ℂ :=
  (∏ i, dyadicAnnulusProfile ‖z i‖) • f (toLp 2 fun i ↦ ((2 : ℝ) ^ j i) • z i)

/-- The normalized source shell evaluated on its Euclidean coordinates. -/
theorem archProductDyadicShell_apply (f : PiLp 2 V → ℂ) (j : ι → ℤ) (z : PiLp 2 V) :
    archProductDyadicShell f j z =
      (∏ i, dyadicAnnulusProfile ‖z i‖) • f (toLp 2 fun i ↦ ((2 : ℝ) ^ j i) • z i) := by
  rw [archProductDyadicShell]

/-- Undoing the coordinate dilation gives a partition of unity for every function
vanishing where one of the source coordinates is zero. -/
theorem hasSum_archProductDyadicShell {f : PiLp 2 V → ℂ}
    (hf : ∀ x : PiLp 2 V, (∃ i : ι, x i = 0) → f x = 0) (x : PiLp 2 V) :
    HasSum (fun j : ι → ℤ ↦ archProductDyadicShell f j
      (toLp 2 fun i ↦ ((2 : ℝ) ^ j i)⁻¹ • x i)) (f x) := by
  have hUnscale (j : ι → ℤ) :
      archProductDyadicShell f j (toLp 2 fun i ↦ ((2 : ℝ) ^ j i)⁻¹ • x i) =
        (∏ i, dyadicAnnulusProfile (‖x i‖ / (2 : ℝ) ^ j i)) • f x := by
    have hPos (i : ι) : 0 < (2 : ℝ) ^ j i := by positivity
    have hBack : (toLp 2 fun i ↦ ((2 : ℝ) ^ j i) • (((2 : ℝ) ^ j i)⁻¹ • x i)) = x := by
      ext i
      simp [← mul_smul, mul_inv_cancel₀ (hPos i).ne']
    unfold archProductDyadicShell
    rw [hBack]
    simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hPos _).le), div_eq_inv_mul]
  simp_rw [hUnscale]
  by_cases hx : ∀ i, x i ≠ 0
  · have hNonneg (i : ι) (j : ℤ) : 0 ≤ dyadicAnnulusProfile (‖x i‖ / (2 : ℝ) ^ j) :=
      dyadicAnnulusProfile_nonneg (by positivity)
    have h := hasSum_fintype_prod_of_nonneg hNonneg
      (fun i ↦ hasSum_dyadicAnnulusProfile_div_zpow (norm_pos_iff.mpr (hx i)))
    simpa using h.smul_const (f x)
  · have hz : f x = 0 := hf x (by simpa only [not_not] using not_forall.mp hx)
    simp [hz]

end DyadicDecomposition

end RiemannMasullo
