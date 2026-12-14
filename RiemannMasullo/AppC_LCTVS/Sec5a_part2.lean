module

public import RiemannMasullo.AppC_LCTVS.Sec5a
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import RiemannMasullo.AppC_LCTVS.Sec1
import RiemannMasullo.AppC_LCTVS.Sec2a
import RiemannMasullo.ForMathlib.Analysis.Calculus.Deriv.Weak
import RiemannMasullo.ForMathlib.Analysis.Calculus.FDeriv.Partial
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Completion
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.HahnBanach
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.WeakSpace
import RiemannMasullo.ForMathlib.Topology.Algebra.Module.OpenMapping
import RiemannMasullo.ForMathlib.Topology.ContinuousMap.LocallyConvex

/-!
# Spaces of smooth vector-valued functions

Masullo, Appendix C, §C.5.1.5. Periodic functions are represented on the Euclidean
cover. Definition C.5.1.26 tests all derivatives uniformly, with polynomial
weights in the Euclidean case.
-/

@[expose] public noncomputable section

open Bornology Filter Function Set Topology
open scoped ContDiff UniformConvergence

namespace RiemannMasullo

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "eucInt" n => (WithLp.toLp 2 (fun i ↦ ((n i : ℤ) : ℝ)))

/-- Paper: Definition C.5.1.26(2), p. 960. A multi-index derivative is witnessed by
successive vector-valued lifts of weak coordinate derivatives in coordinate order. -/
def HasVectorMultiPartial (α : Fin d → ℕ) (f g : V → E) : Prop :=
  let rec hasPartials (h : V → E) : List (Fin d) → Prop
    | [] => h = g
    | i :: rest => ∃ h' : V → E,
        HasWeakPartialOn (k := ℝ) (Ω := univ) i h
          (fun x ↦ toPettisWeakCompletion E (h' x)) ∧ hasPartials h' rest
  hasPartials f (List.finRange d |>.flatMap fun i ↦ List.replicate (α i) i)

/-- Paper: Definition C.5.1.26(2), p. 960. The derivative for the zero multi-index
is the original function. -/
theorem hasVectorMultiPartial_zero_iff (f g : V → E) :
    HasVectorMultiPartial 0 f g ↔ f = g := by
  have h : (List.finRange d).flatMap (fun i ↦ List.replicate ((0 : Fin d → ℕ) i) i) = [] := by
    simp [List.flatMap_eq_nil_iff]
  unfold HasVectorMultiPartial
  rw [h]
  rfl

/-- Paper: Definition C.5.1.26(2), p. 960. Differentiating a coordinate function
once gives the corresponding entry of the identity matrix. -/
theorem hasVectorMultiPartial_coordinate (i j : Fin d) :
    HasVectorMultiPartial (Pi.single i 1) (fun x : V ↦ (x j : ℂ))
      (fun _ ↦ if i = j then (1 : ℂ) else 0) := by
  have hIndices :
      (List.finRange d).flatMap (fun k ↦ List.replicate ((Pi.single i 1 : Fin d → ℕ) k) k) =
        [i] := by
    calc
      _ = (List.finRange d).filter (fun k ↦ decide (k = i)) := by
        rw [← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList]
        congr 1
        funext k
        by_cases hk : k = i <;> simp [Option.guard, hk]
      _ = [i] := by rw [List.filter_eq, List.count_finRange]; rfl
  unfold HasVectorMultiPartial
  rw [hIndices]
  refine ⟨fun _ ↦ if i = j then (1 : ℂ) else 0, ?_, rfl⟩
  intro φ x
  change HasDerivWithinAt _ (φ (if i = j then 1 else 0)) _ _
  apply HasDerivAt.hasDerivWithinAt
  let L : ℝ →L[ℝ] ℂ :=
    (if i = j then (1 : ℝ) else 0) • (φ.restrictScalars ℝ).comp Complex.ofRealCLM
  have hDeriv := (L.hasFDerivAt.hasDerivAt (x := 0)).const_add (φ ((x : V) j))
  by_cases hij : i = j <;>
    simpa [L, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, eq_comm (a := j), hij]
      using hDeriv

variable [hAdd : IsTopologicalAddGroup E] [hSMul : ContinuousSMul ℂ E]
  [hSemi : PolynormableSpace ℂ E] [hT2 : T2Space E]

variable (d E) in
/-- Paper: Definition C.5.1.23, p. 958. Smooth functions on the full Euclidean
space satisfy every finite vector order. -/
def euclideanSmoothSubmodule : Submodule ℂ (V → E) :=
  ⨅ m : ℕ, vectorContDiffOrderSubmodule (E := E) (univ : Set V) m

variable (d E) in
/-- Paper: Definition C.5.1.26(1), p. 960. The periodic smooth space consists of the
smooth maps on the Euclidean cover fixed by every integer translation.
Deviation: The underlying submodule is available without assuming quasi-completeness. -/
def vectorPeriodicSmoothSubmodule : Submodule ℂ (V → E) :=
  euclideanSmoothSubmodule d E ⊓
    ⨅ (n : Fin d → ℤ) (x : V), LinearMap.ker
      ((LinearMap.proj (x + eucInt n) : (V → E) →ₗ[ℂ] E) - LinearMap.proj x)

omit hSemi hT2 in
/-- The bounded normalized differences in the order-zero condition imply continuity. -/
private theorem continuous_of_vectorContDiffOrderOn_zero {f : V → E}
    (hf : VectorContDiffOrderOn f univ 0) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_sub_nhds_zero_iff.mp
  have ht : Tendsto (fun y : V ↦ (‖y - x‖ : ℂ)) (𝓝 x) (𝓝 0) := by
    have h : Continuous fun y : V ↦ (‖y - x‖ : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_id.sub continuous_const).norm
    simpa using h.tendsto x
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Metric.closedBall x 1 := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    exact Metric.ball_subset_closedBall hy
  have hq : ∀ᶠ y in 𝓝 x,
      ((‖y - x‖⁻¹ : ℝ) : ℂ) • (f y - f x) ∈
        insert 0 {z : E | ∃ a ∈ Metric.closedBall x 1, ∃ b ∈ Metric.closedBall x 1,
          a ≠ b ∧ z = ((‖b - a‖⁻¹ : ℝ) : ℂ) • (f b - f a)} := by
    filter_upwards [hnear] with y hy
    rcases eq_or_ne x y with rfl | hne
    · simp
    · exact mem_insert_of_mem _ ⟨x, Metric.mem_closedBall_self zero_le_one, y, hy, hne, rfl⟩
  have hb := (isVonNBounded_insert (0 : E)).mpr (hf x 1 (subset_univ _))
  apply (hb.smul_tendsto_zero hq ht).congr
  intro y
  change (‖y - x‖ : ℂ) • (((‖y - x‖⁻¹ : ℝ) : ℂ) • (f y - f x)) = f y - f x
  rcases eq_or_ne y x with rfl | hne
  · simp
  · rw [Complex.ofReal_inv, smul_inv_smul₀ (by simpa using sub_ne_zero.mpr hne)]

/-- At positive order, the scalar vector differentiability condition implies ordinary
continuous differentiability of that order. -/
private theorem contDiff_of_vectorContDiffOrderOn_succ (m : ℕ) {f : V → ℂ}
    (hf : VectorContDiffOrderOn (k := ℝ) f univ (m + 1)) :
    ContDiff ℝ (↑(m + 1 : ℕ)) f := by
  have step {m : ℕ} {f : V → ℂ} {g : Fin d → V → ℂ}
      (hg : ∀ i, HasWeakPartialOn (k := ℝ) (Ω := univ) i f
        (fun x ↦ toPettisWeakCompletion ℂ (g i x)))
      (hc : ∀ i, ContDiff ℝ (m : ℕ∞) (g i)) : ContDiff ℝ (↑(m + 1 : ℕ)) f := by
    have hderiv (x : V) : HasFDerivAt f
        (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i x)) x := by
      refine hasFDerivAt_of_continuous_coordinate_derivatives g
        (fun i ↦ Eventually.of_forall fun y ↦ ?_) (fun i ↦ (hc i).continuous.continuousAt)
      have h := hg i (ContinuousLinearMap.id ℂ ℂ) ⟨y, mem_univ y⟩
      simpa [HasLineDerivAt, toPettisWeakCompletion_apply] using h
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hderiv x).differentiableAt, by simp, ?_⟩
    have hformula : fderiv ℝ f = fun x ↦
        ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i x) :=
      funext fun x ↦ (hderiv x).fderiv
    rw [hformula]
    exact ContDiff.sum fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ V ℂ (EuclideanSpace.proj i)).contDiff.comp (hc i)
  induction m generalizing f with
  | zero =>
    choose g hg hc _ using hf
    exact step hg fun i ↦ contDiff_zero.mpr (continuousOn_univ.mp (hc i))
  | succ m ih =>
    choose g hg _ horder using hf
    exact step hg fun i ↦ ih (horder i)

/-- The Fréchet derivative of an integer-periodic function has the same periods. -/
private theorem fderiv_integer_periodic {f : V → ℂ}
    (hp : ∀ n : Fin d → ℤ, Periodic f (eucInt n)) (n : Fin d → ℤ) :
    Periodic (fderiv ℝ f) (eucInt n) := by
  intro x
  rw [← fderiv_comp_add_right, show (fun y ↦ f (y + eucInt n)) = f from funext (hp n)]

/-- A smooth scalar periodic map satisfies the vector order condition at every finite order.
At order zero, the derivative bound on the unit cube controls all normalized differences. -/
private theorem vectorContDiffOrderOn_of_contDiff_periodic (m : ℕ) {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ n : Fin d → ℤ, Periodic f (eucInt n)) :
    VectorContDiffOrderOn (k := ℝ) f univ m := by
  induction m generalizing f with
  | zero =>
    intro c r hB
    have h' := contDiff_infty_iff_fderiv.mp hf
    let Q : Set (Fin d → ℝ) := univ.pi fun _ ↦ Icc 0 1
    have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨C, hC⟩ := ((hQ.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))).image
      h'.2.continuous).isBounded.exists_norm_le
    have hbound (x : V) : ‖fderiv ℝ f x‖ ≤ C := by
      let n : Fin d → ℤ := fun i ↦ ⌊x i⌋
      have hx : (x - eucInt n) ∈ WithLp.toLp 2 '' Q := by
        refine ⟨WithLp.ofLp (x - eucInt n), ?_, rfl⟩
        intro i _
        change x i - (⌊x i⌋ : ℝ) ∈ Icc 0 1
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have heq := fderiv_integer_periodic hp n (x - eucInt n)
      rw [sub_add_cancel] at heq
      rw [heq]
      exact hC _ (mem_image_of_mem _ hx)
    apply (NormedSpace.isVonNBounded_iff ℂ).mpr
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨x, _, y, _, hxy, rfl⟩
    have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
      ← div_eq_inv_mul, div_le_iff₀ hnorm]
    exact (convex_univ : Convex ℝ (univ : Set V)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ h'.1 z) (fun z _ ↦ hbound z) (mem_univ x) (mem_univ y)
  | succ m ih =>
    have h' := contDiff_infty_iff_fderiv.mp hf
    intro i
    let v : V := EuclideanSpace.single i 1
    let g (x : V) := fderiv ℝ f x v
    have hg : ContDiff ℝ ∞ g := h'.2.clm_apply contDiff_const
    refine ⟨g, ?_, hg.continuous.continuousOn,
      ih hg (fun n x ↦ congrArg (fun L : V →L[ℝ] ℂ ↦ L v) (fderiv_integer_periodic hp n x))⟩
    intro φ x
    have h : HasLineDerivAt ℝ f (g x) x v := (h'.1 x).hasFDerivAt.hasLineDerivAt v
    change HasDerivWithinAt (fun t : ℝ ↦ φ (f ((x : V) + t • v))) (φ (g x)) _ 0
    exact ((φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).hasDerivWithinAt

/-- Paper: Definition C.5.1.26(1), p. 960. On the complex scalar line as target,
membership means ordinary smoothness and invariance under the integer translations. -/
theorem mem_vectorPeriodicSmoothSubmodule_complex_iff (f : V → ℂ) :
    f ∈ vectorPeriodicSmoothSubmodule d ℂ ↔
      ContDiff ℝ ∞ f ∧ ∀ n : Fin d → ℤ, Periodic f (eucInt n) := by
  simp only [vectorPeriodicSmoothSubmodule, euclideanSmoothSubmodule, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero, Periodic]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨contDiff_infty.mpr fun m ↦ ?_, hp⟩
    exact (contDiff_of_vectorContDiffOrderOn_succ m (h (m + 1))).of_le (by simp)
  · rintro ⟨hf, hp⟩
    exact ⟨fun m ↦ vectorContDiffOrderOn_of_contDiff_periodic m hf hp, hp⟩

/-- Paper: Definition C.5.1.26(2), p. 960. Every mixed coordinate derivative,
multiplied by any complex polynomial in the real coordinates, has bounded range. -/
def HasVectorSchwartzDecay (f : V → E) : Prop :=
  ∀ (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ), ∃ g : V → E,
    HasVectorMultiPartial α f g ∧
      IsVonNBounded ℂ (range fun x : V ↦ p.eval (fun i ↦ (x i : ℂ)) • g x)

omit hAdd hSMul hSemi hT2 in
/-- A chain of successive weak coordinate partials from zero to zero exists along every list of
coordinates. -/
private theorem hasPartials_zero :
    ∀ l : List (Fin d), HasVectorMultiPartial.hasPartials (0 : V → E) 0 l
  | [] => rfl
  | i :: rest => by
    refine ⟨0, fun φ x ↦ ?_, hasPartials_zero rest⟩
    change HasDerivWithinAt _ (φ ((0 : V → E) x)) _ _
    simpa only [Pi.zero_apply, map_zero] using hasDerivWithinAt_const (0 : ℝ) _ (0 : ℂ)

omit hAdd hSMul hSemi hT2 in
/-- Chains of successive weak coordinate partials add along a common list of coordinates. -/
private theorem hasPartials_add (g₁ g₂ : V → E) :
    ∀ (l : List (Fin d)) (h₁ h₂ : V → E), HasVectorMultiPartial.hasPartials g₁ h₁ l →
      HasVectorMultiPartial.hasPartials g₂ h₂ l →
        HasVectorMultiPartial.hasPartials (g₁ + g₂) (h₁ + h₂) l
  | [], _, _, e₁, e₂ => by
    change _ = _ at e₁ e₂
    change _ = _
    rw [e₁, e₂]
  | i :: rest, _, _, ⟨h₁', d₁, r₁⟩, ⟨h₂', d₂, r₂⟩ => by
    refine ⟨h₁' + h₂', fun φ x ↦ ?_, hasPartials_add g₁ g₂ rest _ _ r₁ r₂⟩
    have e₁ : HasDerivWithinAt _ (φ (h₁' x)) _ _ := d₁ φ x
    have e₂ : HasDerivWithinAt _ (φ (h₂' x)) _ _ := d₂ φ x
    change HasDerivWithinAt _ (φ ((h₁' + h₂') x)) _ _
    simpa only [Pi.add_apply, map_add, Pi.add_def] using e₁.add e₂

omit hAdd hSMul hSemi hT2 in
/-- Chains of successive weak coordinate partials scale along a common list of coordinates. -/
private theorem hasPartials_smul (c : ℂ) (g : V → E) :
    ∀ (l : List (Fin d)) (h : V → E), HasVectorMultiPartial.hasPartials g h l →
      HasVectorMultiPartial.hasPartials (c • g) (c • h) l
  | [], _, e => by
    change _ = _ at e
    change _ = _
    rw [e]
  | i :: rest, _, ⟨h', dh, r⟩ => by
    refine ⟨c • h', fun φ x ↦ ?_, hasPartials_smul c g rest _ r⟩
    have e : HasDerivWithinAt _ (φ (h' x)) _ _ := dh φ x
    change HasDerivWithinAt _ (φ ((c • h') x)) _ _
    simpa only [Pi.smul_apply, map_smul, Pi.smul_def] using HasDerivWithinAt.const_smul c e

include hAdd hSMul in
/-- Paper: Definition C.5.1.26(2), p. 960. The zero function satisfies the
Schwartz bounds. -/
theorem hasVectorSchwartzDecay_zero : HasVectorSchwartzDecay (0 : V → E) := by
  intro α p
  refine ⟨0, hasPartials_zero _, ?_⟩
  refine (isVonNBounded_singleton (0 : E)).subset ?_
  rintro _ ⟨x, rfl⟩
  simp

include hAdd hSMul in
/-- Paper: Definition C.5.1.26(2), p. 960. The Schwartz bounds are stable
under addition. -/
theorem HasVectorSchwartzDecay.add {f g : V → E}
    (hf : HasVectorSchwartzDecay f) (hg : HasVectorSchwartzDecay g) :
    HasVectorSchwartzDecay (f + g) := by
  intro α p
  obtain ⟨g₁, hg₁, b₁⟩ := hf α p
  obtain ⟨g₂, hg₂, b₂⟩ := hg α p
  refine ⟨g₁ + g₂, hasPartials_add g₁ g₂ _ f g hg₁ hg₂, (b₁.add b₂).subset ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, by simp [smul_add]⟩

include hAdd hSMul in
/-- Paper: Definition C.5.1.26(2), p. 960. The Schwartz bounds are stable
under complex scalar multiplication. -/
theorem HasVectorSchwartzDecay.smul {f : V → E} (c : ℂ) (hf : HasVectorSchwartzDecay f) :
    HasVectorSchwartzDecay (c • f) := by
  intro α p
  obtain ⟨g, hg, b⟩ := hf α p
  refine ⟨c • g, hasPartials_smul c g _ f hg, (b.image (c • ContinuousLinearMap.id ℂ E)).subset ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨x, rfl⟩, by simp⟩

variable (d E) in
/-- Paper: Definition C.5.1.26(2), p. 960. The vector-valued Schwartz space is the
subspace of smooth functions satisfying all polynomially weighted derivative bounds.
Deviation: The underlying submodule is available without assuming quasi-completeness. -/
def vectorSchwartzSubmodule : Submodule ℂ (V → E) :=
  euclideanSmoothSubmodule d E ⊓
    { carrier := {f | HasVectorSchwartzDecay f}
      zero_mem' := hasVectorSchwartzDecay_zero
      add_mem' := HasVectorSchwartzDecay.add
      smul_mem' := fun c _ hf ↦ hf.smul c }

include hAdd hSMul hT2 in
/-- Paper: Definition C.5.1.26(2), p. 960. In positive dimension a nonzero constant
fails the bound with a linear coordinate weight. -/
theorem not_hasVectorSchwartzDecay_const (hd : 0 < d) {z : E} (hz : z ≠ 0) :
    ¬ HasVectorSchwartzDecay (fun _ : V ↦ z) := by
  intro h
  let i : Fin d := ⟨0, hd⟩
  obtain ⟨g, hg, hb⟩ := h 0 (MvPolynomial.X i)
  rw [← (hasVectorMultiPartial_zero_iff _ _).mp hg] at hb
  obtain ⟨r, hr, hsub⟩ := (hb (compl_singleton_mem_nhds hz.symm)).exists_pos
  have hmem : (r : ℂ) • z ∈ range (fun x : V ↦
      (MvPolynomial.X i).eval (fun j ↦ (x j : ℂ)) • z) := by
    exact ⟨EuclideanSpace.single i r, by simp [PiLp.single_apply]⟩
  have hnorm : r ≤ ‖(r : ℂ)‖ := by simp [abs_of_pos hr]
  have hzU := (Set.smul_mem_smul_set_iff₀ (Complex.ofReal_ne_zero.mpr hr.ne') _ _).mp
    (hsub (r : ℂ) hnorm hmem)
  exact hzU (mem_singleton z)

/-- On the complex line, testing with the identity recovers the ordinary coordinate derivative. -/
private theorem hasWeakPartialOn_complex_iff (i : Fin d) (f g : V → ℂ) :
    HasWeakPartialOn (k := ℝ) (Ω := univ) i f (fun x ↦ toPettisWeakCompletion ℂ (g x)) ↔
      ∀ x, HasLineDerivAt ℝ f (g x) x (EuclideanSpace.single i 1) := by
  have hset (x : V) : {t : ℝ | x + t • EuclideanSpace.single i 1 ∈ (univ : Set V)} =
      univ := by simp
  constructor
  · intro h x
    have hx := h (ContinuousLinearMap.id ℂ ℂ) ⟨x, mem_univ x⟩
    change HasDerivWithinAt _ (g x) {t : ℝ | x + t • EuclideanSpace.single i 1 ∈
      (univ : Set V)} 0 at hx
    rw [hset, hasDerivWithinAt_univ] at hx
    exact hx
  · intro h φ x
    change HasDerivWithinAt _ (φ (g x)) {t : ℝ | (x : V) + t •
      EuclideanSpace.single i 1 ∈ (univ : Set V)} 0
    rw [hset, hasDerivWithinAt_univ]
    exact (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (h x)

/-- Each vector differentiability order for complex-valued maps gives the corresponding
ordinary Fréchet differentiability order. -/
private theorem contDiff_of_vectorContDiffOrderOn_complex {f : V → ℂ} {m : ℕ}
    (hf : VectorContDiffOrderOn f univ m) : ContDiff ℝ m f := by
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_of_vectorContDiffOrderOn_zero hf
  | succ m ih =>
    choose g hg hc hm using (show ∀ i : Fin d, ∃ g : V → ℂ,
      HasWeakPartialOn (k := ℝ) (Ω := univ) i f (fun x ↦ toPettisWeakCompletion ℂ (g x)) ∧
        ContinuousOn g univ ∧ VectorContDiffOrderOn g univ m from hf)
    have hD (x : V) : HasFDerivAt f
        (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i x)) x :=
      hasFDerivAt_of_continuous_coordinate_derivatives g
        (fun i ↦ Eventually.of_forall ((hasWeakPartialOn_complex_iff i f (g i)).mp (hg i)))
        (fun i ↦ (continuousOn_univ.mp (hc i)).continuousAt)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x ↦ (hD x).differentiableAt, by simp, fun v ↦ ?_⟩
    have heq : (fun x ↦ fderiv ℝ f x v) = fun x ↦ ∑ i, v i • g i x := by
      funext x
      simp [(hD x).fderiv]
    rw [heq]
    simpa only [Finset.sum_apply] using
      (ContDiff.sum (s := Finset.univ) fun i _ ↦ (ih (hm i)).const_smul (v i))

/-- Directional differentiation preserves the Schwartz conditions and hence every vector
differentiability order, including the ball-local difference bound at order zero. -/
private theorem vectorContDiffOrderOn_of_schwartzMap (f : SchwartzMap V ℂ) (m : ℕ) :
    VectorContDiffOrderOn (f : V → ℂ) univ m := by
  induction m generalizing f with
  | zero =>
    intro c r hB
    obtain ⟨C, hC, hbound⟩ := f.decay 0 1
    let K : NNReal := ⟨C, hC.le⟩
    have hlip : LipschitzWith K f := lipschitzWith_of_nnNorm_fderiv_le f.differentiable fun x ↦ by
      change ‖fderiv ℝ (f : V → ℂ) x‖ ≤ C
      simpa [← norm_iteratedFDeriv_fderiv (n := 0)] using hbound x
    apply (NormedSpace.isVonNBounded_iff' ℂ).mpr
    refine ⟨C, ?_⟩
    rintro z ⟨x, -, y, -, hxy, rfl⟩
    have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), mul_comm,
      ← div_eq_mul_inv, div_le_iff₀ hd]
    exact hlip.norm_sub_le y x
  | succ m ih =>
    intro i
    let g : SchwartzMap V ℂ := LineDeriv.lineDerivOp (EuclideanSpace.single i 1 : V) f
    refine ⟨g, (hasWeakPartialOn_complex_iff i f g).mpr (fun x ↦ ?_),
      g.continuous.continuousOn, ih g⟩
    exact (f.differentiable x).hasFDerivAt.hasLineDerivAt _

/-- Successive weak coordinate partials of a Schwartz function can all be represented by
Schwartz functions. -/
private theorem schwartzMap_hasPartials (f : SchwartzMap V ℂ) (l : List (Fin d)) :
    ∃ g : SchwartzMap V ℂ, HasVectorMultiPartial.hasPartials (g : V → ℂ) (f : V → ℂ) l := by
  induction l generalizing f with
  | nil => exact ⟨f, rfl⟩
  | cons i l ih =>
    let g : SchwartzMap V ℂ := LineDeriv.lineDerivOp (EuclideanSpace.single i 1 : V) f
    obtain ⟨h, hh⟩ := ih g
    exact ⟨h, g, (hasWeakPartialOn_complex_iff i f g).mpr (fun x ↦
      (f.differentiable x).hasFDerivAt.hasLineDerivAt _), hh⟩

/-- A polynomial in the real coordinates is a multiplier of temperate growth. -/
private theorem polynomial_hasTemperateGrowth (p : MvPolynomial (Fin d) ℂ) :
    Function.HasTemperateGrowth (fun x : V ↦ p.eval (fun i ↦ (x i : ℂ))) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using Function.HasTemperateGrowth.const (E := V) c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).hasTemperateGrowth

/-- A Schwartz map satisfies all the polynomially weighted weak partial bounds. -/
private theorem hasVectorSchwartzDecay_of_schwartzMap (f : SchwartzMap V ℂ) :
    HasVectorSchwartzDecay (f : V → ℂ) := by
  intro α p
  obtain ⟨g, hg⟩ := schwartzMap_hasPartials f
    ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i)
  let h := SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ p.eval (fun i ↦ (x i : ℂ))) g
  have hh : (h : V → ℂ) = _ := SchwartzMap.smulLeftCLM_apply (polynomial_hasTemperateGrowth p) g
  refine ⟨g, hg, (NormedSpace.isVonNBounded_iff' ℂ).mpr
    ⟨SchwartzMap.seminorm ℂ 0 0 h, ?_⟩⟩
  rintro _ ⟨x, rfl⟩
  simpa only [hh] using h.norm_le_seminorm ℂ x

/-- Paper: Definition C.5.1.14, p. 951. The scalar partial in direction `i` is the
derivative of the restriction to the corresponding coordinate line. -/
def scalarCoordinatePartial (f : V → ℂ) (i : Fin d) : V → ℂ :=
  fun x ↦ lineDeriv ℝ f x (EuclideanSpace.single i 1)

/-- For a differentiable function the line derivative is the differential on the basis vector. -/
theorem scalarCoordinatePartial_eq_fderiv {f : V → ℂ} (hf : Differentiable ℝ f) (i : Fin d) :
    scalarCoordinatePartial f i = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
  funext fun x ↦ (hf x).lineDeriv_eq_fderiv

/-- The coordinate partial of a smooth function is smooth. -/
private theorem contDiff_coordPartial {f : V → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (scalarCoordinatePartial f i) := by
  rw [scalarCoordinatePartial_eq_fderiv (hf.differentiable (by simp))]
  exact ((contDiff_infty_iff_fderiv.mp hf).2).clm_apply contDiff_const

/-- For a smooth function, each weak chain ends at the iterated ordinary coordinate partial. -/
private theorem hasPartials_eq_foldl (l : List (Fin d)) {f g : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (h : HasVectorMultiPartial.hasPartials g f l) :
    g = l.foldl scalarCoordinatePartial f := by
  induction l generalizing f with
  | nil => exact h.symm
  | cons i l ih =>
    obtain ⟨f', hf', hrest⟩ := h
    have heq : f' = scalarCoordinatePartial f i := by
      funext x
      have h₁ : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) (f' x) 0 :=
        (hasWeakPartialOn_complex_iff i f f').mp hf' x
      exact h₁.deriv.symm
    subst f'
    exact ih (contDiff_coordPartial hf i) hrest

/-- For smooth functions the result of successive coordinate differentiation depends only
on the multiplicities of the coordinates. -/
private theorem foldl_coordPartial_eq_of_perm {l₁ l₂ : List (Fin d)} (h : l₁.Perm l₂)
    {f : V → ℂ} (hf : ContDiff ℝ ∞ f) :
    l₁.foldl scalarCoordinatePartial f = l₂.foldl scalarCoordinatePartial f := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (contDiff_coordPartial hf i)
  | swap i j l =>
    have hswap : scalarCoordinatePartial (scalarCoordinatePartial f j) i = scalarCoordinatePartial (scalarCoordinatePartial f i) j := by
      funext x
      have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
        ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)) x
      let ev (k : Fin d) := ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k (1 : ℝ))
      rw [scalarCoordinatePartial_eq_fderiv ((contDiff_coordPartial hf j).differentiable (by simp)),
        scalarCoordinatePartial_eq_fderiv ((contDiff_coordPartial hf i).differentiable (by simp)),
        scalarCoordinatePartial_eq_fderiv (hf.differentiable (by simp)) j,
        scalarCoordinatePartial_eq_fderiv (hf.differentiable (by simp)) i]
      change fderiv ℝ (ev j ∘ fderiv ℝ f) x (EuclideanSpace.single i 1) =
        fderiv ℝ (ev i ∘ fderiv ℝ f) x (EuclideanSpace.single j 1)
      rw [(ev j).fderiv_comp_left hd, (ev i).fderiv_comp_left hd]
      exact (hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq _ _
    simp only [List.foldl_cons, hswap]
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

/-- A list of coordinates is a permutation of the list grouped by its multiplicities. -/
private theorem perm_grouped_coordinates (l : List (Fin d)) :
    l.Perm ((List.finRange d).flatMap fun i ↦ List.replicate (l.count i) i) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
  rw [List.sum_map_ite]
  have hi : (List.finRange d).filter (fun j ↦ decide (j = i)) = [i] := by
    rw [List.filter_eq, List.count_finRange]
    rfl
  simp [hi]

/-- The Fréchet derivative evaluated on a coordinate tuple is the corresponding chain of
coordinate derivatives, starting with the last slot of the tuple. -/
private theorem iteratedFDeriv_apply_coordinates {n : ℕ} (v : Fin n → Fin d) {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : V) :
    iteratedFDeriv ℝ n f x (fun i ↦ EuclideanSpace.single (v i) 1) =
      ((List.ofFn v).reverse.foldl scalarCoordinatePartial f) x := by
  induction n generalizing f with
  | zero => simp [iteratedFDeriv_zero_eq_comp]
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat', List.foldl_cons, ← ih _ (contDiff_coordPartial hf _),
      iteratedFDeriv_succ_apply_right]
    let ev := ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single (v (Fin.last n)) (1 : ℝ))
    rw [scalarCoordinatePartial_eq_fderiv (hf.differentiable (by simp))]
    change iteratedFDeriv ℝ n (fderiv ℝ f) x
        (fun i ↦ EuclideanSpace.single (v i.castSucc) 1) (EuclideanSpace.single (v (Fin.last n)) 1) =
      iteratedFDeriv ℝ n (ev ∘ fderiv ℝ f) x (fun i ↦ EuclideanSpace.single (v i.castSucc) 1)
    rw [ev.iteratedFDeriv_comp_left (contDiff_infty_iff_fderiv.mp hf).2.contDiffAt (by simp)]
    rfl

/-- Polynomial decay of the weak partials gives uniform norm-weighted bounds on the
Fréchet derivative evaluated at any fixed tuple of standard coordinate vectors. -/
private theorem coordinate_decay_of_hasVectorSchwartzDecay {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (h : HasVectorSchwartzDecay f) (k n : ℕ) (v : Fin n → Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ^ k *
      ‖iteratedFDeriv ℝ n f x (fun i ↦ EuclideanSpace.single (v i) 1)‖ ≤ C := by
  let l := (List.ofFn v).reverse
  let p : MvPolynomial (Fin d) ℂ := (1 + ∑ i, MvPolynomial.X i ^ 2) ^ k
  obtain ⟨g, hg, hb⟩ := h (fun i ↦ l.count i) p
  have hg' : HasVectorMultiPartial.hasPartials g f
      ((List.finRange d).flatMap fun i ↦ List.replicate (l.count i) i) := by
    simpa only [HasVectorMultiPartial] using hg
  have heq := (foldl_coordPartial_eq_of_perm (perm_grouped_coordinates l) hf).trans
    (hasPartials_eq_foldl _ hf hg').symm
  obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp hb
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [iteratedFDeriv_apply_coordinates v hf, show l.foldl scalarCoordinatePartial f x = g x from congrFun heq x]
  have hweight : ‖x‖ ^ k ≤ ‖p.eval (fun i ↦ (x i : ℂ))‖ := by
    have heval : p.eval (fun i ↦ (x i : ℂ)) = (((1 + ‖x‖ ^ 2) ^ k : ℝ) : ℂ) := by
      simp only [p, map_pow, map_add, map_sum, map_one, MvPolynomial.eval_X,
        EuclideanSpace.real_norm_sq_eq, Complex.ofReal_pow, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_sum]
    rw [heval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (by nlinarith [sq_nonneg (‖x‖ - 1)]) _
  calc
    _ ≤ ‖p.eval (fun i ↦ (x i : ℂ))‖ * ‖g x‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = ‖p.eval (fun i ↦ (x i : ℂ)) • g x‖ := (norm_smul _ _).symm
    _ ≤ C := hC _ (mem_range_self x)
    _ ≤ max C 0 := le_max_left _ _

/-- A uniform bound on the weighted coordinate evaluations controls the full operator norm
by expanding each argument in the standard Euclidean basis. -/
private theorem schwartz_decay_of_hasVectorSchwartzDecay {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (h : HasVectorSchwartzDecay f) (k n : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  classical
  choose C hC hbound using coordinate_decay_of_hasVectorSchwartzDecay hf h k n
  refine ⟨∑ v, C v, fun x ↦ ?_⟩
  let A := ‖x‖ ^ k • iteratedFDeriv ℝ n f x
  have hA (v : Fin n → Fin d) : ‖A (fun i ↦ EuclideanSpace.single (v i) 1)‖ ≤ C v := by
    simpa [A, norm_smul, abs_of_nonneg (pow_nonneg (norm_nonneg x) k)] using hbound v x
  have hnorm : ‖A‖ ≤ ∑ v, C v := by
    apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun v _ ↦ hC v)
    intro m
    let e (i : Fin d) : V := EuclideanSpace.single i 1
    have hexpand : (fun i ↦ ∑ j, m i j • e j) = m := by
      funext i
      have hs := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (m i)
      change (∑ j, m i j • EuclideanSpace.basisFun (Fin d) ℝ j) = m i at hs
      simpa only [e, EuclideanSpace.basisFun_apply] using hs
    calc
      ‖A m‖ = ‖∑ v : Fin n → Fin d, (∏ i, m i (v i)) • A (fun i ↦ e (v i))‖ := by
        rw [show A m = A (fun i ↦ ∑ j, m i j • e j) from
          congrArg (fun a ↦ A a) hexpand.symm]
        rw [show A (fun i ↦ ∑ j, m i j • e j) = ∑ v : Fin n → Fin d,
          A (fun i ↦ m i (v i) • e (v i)) from A.toMultilinearMap.map_sum _]
        simp only [ContinuousMultilinearMap.map_smul_univ]
      _ ≤ ∑ v : Fin n → Fin d, ‖(∏ i, m i (v i)) • A (fun i ↦ e (v i))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ v : Fin n → Fin d, (∏ i, ‖m i‖) * C v := by
        apply Finset.sum_le_sum
        intro v _
        rw [norm_smul, norm_prod]
        exact mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ PiLp.norm_apply_le _ _)
          (hA v) (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_comm (∑ v, C v), Finset.mul_sum]
  simpa [A, norm_smul, abs_of_nonneg (pow_nonneg (norm_nonneg x) k)] using hnorm

/-- Paper: Definition C.5.1.26(2), p. 960. For scalar-valued functions, the carrier
of the Schwartz submodule agrees with Mathlib's Schwartz functions. -/
theorem mem_vectorSchwartzSubmodule_complex_iff (f : V → ℂ) :
    f ∈ vectorSchwartzSubmodule d ℂ ↔ ∃ g : SchwartzMap V ℂ, (g : V → ℂ) = f := by
  rw [vectorSchwartzSubmodule, euclideanSmoothSubmodule, Submodule.mem_inf, Submodule.mem_iInf]
  change ((∀ m, VectorContDiffOrderOn f univ m) ∧ HasVectorSchwartzDecay f) ↔ _
  constructor
  · rintro ⟨hm, hd⟩
    have hf := contDiff_infty.mpr (fun m ↦ contDiff_of_vectorContDiffOrderOn_complex (hm m))
    exact ⟨⟨f, hf, schwartz_decay_of_hasVectorSchwartzDecay hf hd⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨vectorContDiffOrderOn_of_schwartzMap g, hasVectorSchwartzDecay_of_schwartzMap g⟩

/-- Paper: Definition C.5.1.26, p. 960. The ordinary scalar mixed partial iterates
coordinate derivatives with the multiplicities of the given multi-index. -/
def scalarMultiPartial (α : Fin d → ℕ) (f : V → ℂ) : V → ℂ :=
  ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i).foldl scalarCoordinatePartial f

/-- Paper: Definition C.5.1.26, p. 960. The multi-index of order zero tests the function itself. -/
theorem scalarMultiPartial_zero (f : V → ℂ) : scalarMultiPartial 0 f = f := by
  have h : (List.finRange d).flatMap (fun i ↦ List.replicate ((0 : Fin d → ℕ) i) i) = [] := by
    simp [List.flatMap_eq_nil_iff]
  change List.foldl scalarCoordinatePartial f _ = f
  rw [h, List.foldl_nil]

/-- Paper: Definition C.5.1.26, p. 960. On smooth scalar functions a vector
multi-partial agrees with the iterated ordinary coordinate derivative. -/
theorem scalarMultiPartial_eq_of_hasVectorMultiPartial {f g : V → ℂ} (α : Fin d → ℕ)
    (hf : ContDiff ℝ ∞ f) (hg : HasVectorMultiPartial α f g) :
    scalarMultiPartial α f = g := by
  exact (hasPartials_eq_foldl _ hf hg).symm

/-- Paper: Definition C.5.1.26, p. 960. Each weighted scalar mixed partial is
tested uniformly over the chosen region and an equicontinuous set of functionals.
The torus uses the whole cover and weight one, and Euclidean Schwartz space uses
the whole space and all polynomial weights. -/
@[instance_reducible]
def uniformValueTopology (S : Submodule ℂ (V → E)) (regions : Set (Set V))
    (weights : Set (MvPolynomial (Fin d) ℂ)) : TopologicalSpace S :=
  ⨅ (α : Fin d → ℕ) (K : regions) (p : weights) (A : Set (StrongDual ℂ E))
      (_ : EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0),
    TopologicalSpace.induced (fun f : S ↦ UniformFun.ofFun (fun z : K.val × A ↦
      p.val.eval (fun i ↦ ((z.1.val i : ℝ) : ℂ)) *
        scalarMultiPartial α (z.2.val ∘ f.val) z.1.val)) inferInstance

private theorem tendsto_uniformValueTopology_iff {I : Type*} (S : Submodule ℂ (V → E))
    (regions : Set (Set V)) (weights : Set (MvPolynomial (Fin d) ℂ))
    (l : Filter I) (f : I → S) (g : S) :
    letI := uniformValueTopology S regions weights
    Tendsto f l (𝓝 g) ↔ ∀ (α : Fin d → ℕ) (K : Set V), K ∈ regions →
      ∀ p ∈ weights, ∀ A : Set (StrongDual ℂ E), EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0 →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ x ∈ K, ∀ φ ∈ A,
          dist (p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ g.val) x)
            (p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ (f j).val) x) < ε := by
  let := uniformValueTopology S regions weights
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff,
    UniformFun.tendsto_iff_tendstoUniformly, UniformFun.toFun_ofFun,
    Function.comp_apply, Metric.tendstoUniformly_iff, SetCoe.forall, Prod.forall]

private theorem scalarMultiPartial_zero_function (α : Fin d → ℕ) :
    scalarMultiPartial α (0 : V → ℂ) = 0 := by
  have h (l : List (Fin d)) : l.foldl scalarCoordinatePartial (0 : V → ℂ) = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hz : scalarCoordinatePartial (0 : V → ℂ) i = 0 := by
        funext x
        simp [scalarCoordinatePartial, lineDeriv]
      simpa only [List.foldl_cons, hz] using ih
  exact h _

/-- Paper: Definition C.5.1.26, p. 960. Convergence to zero tests each mixed partial,
region and weight uniformly in the point and in the equicontinuous family. -/
theorem tendsto_uniformValueTopology_zero_iff {I : Type*} (S : Submodule ℂ (V → E))
    (regions : Set (Set V)) (weights : Set (MvPolynomial (Fin d) ℂ)) (l : Filter I) (f : I → S) :
    letI := uniformValueTopology S regions weights
    Tendsto f l (𝓝 0) ↔ ∀ (α : Fin d → ℕ) (K : Set V), K ∈ regions →
      ∀ p ∈ weights, ∀ A : Set (StrongDual ℂ E), EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0 →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, ∀ x ∈ K, ∀ φ ∈ A,
          ‖p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ (f j).val) x‖ < ε := by
  simpa only [Submodule.coe_zero, show ∀ φ : StrongDual ℂ E,
    φ ∘ (0 : V → E) = (0 : V → ℂ) from fun φ ↦ funext fun _ ↦ map_zero φ,
    scalarMultiPartial_zero_function, Pi.zero_apply, mul_zero, dist_zero_left]
    using tendsto_uniformValueTopology_iff S regions weights l f 0

/-- Paper: Definition C.5.1.26, p. 960. The order-zero tests with weight one
separate points when the tested regions cover the domain. -/
theorem uniformValueTopology_t2Space (S : Submodule ℂ (V → E)) (regions : Set (Set V))
    (weights : Set (MvPolynomial (Fin d) ℂ)) (hcover : ⋃₀ regions = univ) (hone : 1 ∈ weights) :
    letI := uniformValueTopology S regions weights
    T2Space S := by
  let := uniformValueTopology S regions weights
  have := polynormableSpace_separatingDual ℂ E
  apply T2Space.of_injective_continuous
    (f := fun f : S ↦ fun (x : V) (φ : StrongDual ℂ E) ↦ φ (f.val x))
  · intro f g hfg
    apply Subtype.ext
    funext x
    exact SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦ congrFun (congrFun hfg x) φ
  · refine continuous_pi fun x ↦ continuous_pi fun φ ↦ ?_
    obtain ⟨K, hK, hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ regions by rw [hcover]; trivial)
    let A : Set (StrongDual ℂ E) := {φ}
    have hA : EquicontinuousAt (fun ψ : A ↦ (ψ.val : E → ℂ)) 0 :=
      equicontinuousAt_finite.mpr fun ψ ↦ ψ.val.continuous.continuousAt
    let test (f : S) : K × A →ᵤ ℂ := UniformFun.ofFun fun z ↦
      (1 : MvPolynomial (Fin d) ℂ).eval (fun i ↦ (z.1.val i : ℂ)) *
        scalarMultiPartial 0 (z.2.val ∘ f.val) z.1.val
    have ht : Continuous test := by
      apply continuous_iff_le_induced.mpr
      exact iInf_le_of_le 0 (iInf_le_of_le ⟨K, hK⟩
        (iInf_le_of_le ⟨1, hone⟩ (iInf_le_of_le A (iInf_le _ hA))))
    simpa only [Function.comp_def, Function.eval, test, UniformFun.toFun_ofFun, map_one, one_mul,
      scalarMultiPartial_zero] using
      (UniformFun.uniformContinuous_eval ℂ (⟨x, hx⟩, ⟨φ, mem_singleton φ⟩)).continuous.comp ht

/-- Paper: Definition C.5.1.26(1), p. 960. The torus topology tests all derivatives
with weight one on the periodic cover. -/
instance vectorPeriodicSmoothTopology : TopologicalSpace (vectorPeriodicSmoothSubmodule d E) :=
  uniformValueTopology _ {univ} {1}

/-- Paper: Definition C.5.1.26(2), p. 960. The Euclidean Schwartz topology tests all
polynomially weighted derivatives on the entire domain. -/
instance vectorSchwartzTopology : TopologicalSpace (vectorSchwartzSubmodule d E) :=
  uniformValueTopology _ {univ} univ

variable (d E) in
/-- Paper: Remark C.5.1.27, p. 961. Each scalar evaluation of a weakly smooth
periodic map is a scalar smooth periodic function. -/
def weakPeriodicSmoothSubmodule : Submodule ℂ (V → E) :=
  ⨅ φ : StrongDual ℂ E, (vectorPeriodicSmoothSubmodule d ℂ).comap (φ.toLinearMap.compLeft V)

-- Retain the section instances in the existing signature.
set_option linter.unusedSectionVars false in
/-- Paper: Remark C.5.1.27, p. 961. The weak periodic condition tests ordinary
smoothness and integer translation invariance of each scalar evaluation. -/
theorem mem_weakPeriodicSmoothSubmodule_iff (f : V → E) :
    f ∈ weakPeriodicSmoothSubmodule d E ↔
      ∀ φ : StrongDual ℂ E, ContDiff ℝ ∞ (φ ∘ f) ∧
        ∀ n : Fin d → ℤ, Periodic (φ ∘ f) (eucInt n) := by
  rw [weakPeriodicSmoothSubmodule, Submodule.mem_iInf]
  exact forall_congr' fun φ ↦
    Submodule.mem_comap.trans (mem_vectorPeriodicSmoothSubmodule_complex_iff (φ ∘ f))

variable (d E) in
/-- Paper: Remark C.5.1.27, p. 961. Each scalar evaluation of a weak Schwartz
function is a scalar Schwartz function. -/
def weakSchwartzSubmodule : Submodule ℂ (V → E) :=
  ⨅ φ : StrongDual ℂ E, (vectorSchwartzSubmodule d ℂ).comap (φ.toLinearMap.compLeft V)

/-- Paper: Remark C.5.1.27, p. 961. Every scalar evaluation of a weak Schwartz
function is represented by a Mathlib Schwartz map. -/
theorem mem_weakSchwartzSubmodule_iff (f : V → E) :
    f ∈ weakSchwartzSubmodule d E ↔
      ∀ φ : StrongDual ℂ E, ∃ g : SchwartzMap V ℂ, (g : V → ℂ) = φ ∘ f := by
  rw [weakSchwartzSubmodule, Submodule.mem_iInf]
  simp only [Submodule.mem_comap]
  change (∀ φ : StrongDual ℂ E, φ ∘ f ∈ vectorSchwartzSubmodule d ℂ) ↔ _
  exact forall_congr' fun φ ↦ mem_vectorSchwartzSubmodule_complex_iff (φ ∘ f)

/-- Paper: Remark C.5.1.27, p. 961. Scalar-tested periodic maps carry the topology
of uniform convergence of all scalar derivatives over equicontinuous families. -/
instance weakPeriodicSmoothTopology : TopologicalSpace (weakPeriodicSmoothSubmodule d E) :=
  uniformValueTopology _ {univ} {1}

/-- Paper: Remark C.5.1.27, p. 961. Scalar-tested Schwartz maps carry the topology
of uniform convergence of all weighted scalar derivatives over equicontinuous families. -/
instance weakSchwartzTopology : TopologicalSpace (weakSchwartzSubmodule d E) :=
  uniformValueTopology _ {univ} univ

private theorem hasPartials_foldl_coordPartial (l : List (Fin d)) {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) :
    HasVectorMultiPartial.hasPartials (l.foldl scalarCoordinatePartial f) f l := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    refine ⟨scalarCoordinatePartial f i, (hasWeakPartialOn_complex_iff _ _ _).mpr fun x ↦ ?_,
      ih (contDiff_coordPartial hf i)⟩
    rw [scalarCoordinatePartial_eq_fderiv (hf.differentiable (by simp))]
    exact (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _

/-- Each scalar test is linear on a submodule whose scalar evaluations are smooth. -/
private def scalarDerivativeTestLinear (S : Submodule ℂ (V → E))
    (hs : ∀ (f : S) (φ : StrongDual ℂ E), ContDiff ℝ ∞ (φ ∘ f.val))
    (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ) (K : Set V) (A : Set (StrongDual ℂ E)) :
    S →ₗ[ℂ] (K × A → ℂ) where
  toFun f z := p.eval (fun i ↦ (z.1.val i : ℂ)) *
    scalarMultiPartial α (z.2.val ∘ f.val) z.1.val
  map_add' f g := by
    funext z
    let φ := z.2.val
    let l := (List.finRange d).flatMap fun i ↦ List.replicate (α i) i
    have h := hasPartials_eq_foldl l (hs (f + g) φ)
      (show HasVectorMultiPartial.hasPartials
        (scalarMultiPartial α (φ ∘ f.val) + scalarMultiPartial α (φ ∘ g.val))
        (φ ∘ (f + g).val) l from by
          have heq : φ ∘ (f + g).val = (φ ∘ f.val) + (φ ∘ g.val) :=
            funext fun x ↦ map_add φ (f.val x) (g.val x)
          rw [heq]
          exact hasPartials_add _ _ l _ _ (hasPartials_foldl_coordPartial l (hs f φ))
            (hasPartials_foldl_coordPartial l (hs g φ)))
    change _ * l.foldl scalarCoordinatePartial (φ ∘ (f + g).val) z.1.val = _
    rw [← h]
    exact mul_add _ _ _
  map_smul' c f := by
    funext z
    let φ := z.2.val
    let l := (List.finRange d).flatMap fun i ↦ List.replicate (α i) i
    have h := hasPartials_eq_foldl l (hs (c • f) φ)
      (show HasVectorMultiPartial.hasPartials
        (c • scalarMultiPartial α (φ ∘ f.val)) (φ ∘ (c • f).val) l from by
          have heq : φ ∘ (c • f).val = c • (φ ∘ f.val) :=
            funext fun x ↦ map_smul φ c (f.val x)
          rw [heq]
          exact hasPartials_smul c _ l _ (hasPartials_foldl_coordPartial l (hs f φ)))
    change _ * l.foldl scalarCoordinatePartial (φ ∘ (c • f).val) z.1.val = _
    rw [← h]
    exact mul_left_comm _ _ _

/-- A linear family of bounded scalar functions induces a seminorm topology via
the sup norm on bounded continuous functions on the discrete domain. -/
private theorem polynormable_induced_bounded_tests {M X : Type*} [AddCommGroup M] [Module ℂ M]
    (L : M →ₗ[ℂ] (X → ℂ)) (hL : ∀ f, ∃ C : ℝ, ∀ x, ‖L f x‖ ≤ C) :
    PolynormableSpace ℂ M (topology :=
      TopologicalSpace.induced (UniformFun.ofFun ∘ L) inferInstance) := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  let L' : M →ₗ[ℂ] BoundedContinuousFunction X ℂ :=
    { toFun := fun f ↦ BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (L f) (hL f).choose (hL f).choose_spec
      map_add' := fun f g ↦ BoundedContinuousFunction.ext fun x ↦ congrFun (map_add L f g) x
      map_smul' := fun c f ↦ BoundedContinuousFunction.ext fun x ↦ congrFun (map_smul L c f) x }
  let : TopologicalSpace M := TopologicalSpace.induced L' inferInstance
  have hL' : IsInducing L' := ⟨rfl⟩
  have htop := congrArg (TopologicalSpace.induced (L' : M → BoundedContinuousFunction X ℂ))
    (BoundedContinuousFunction.isInducing_coeFn (α := X) (β := ℂ)).eq_induced
  rw [induced_compose] at htop
  exact htop ▸ hL'.polynormableSpace

private theorem uniformValueTopology_polynormable (S : Submodule ℂ (V → E))
    (regions : Set (Set V)) (weights : Set (MvPolynomial (Fin d) ℂ))
    (hs : ∀ (f : S) (φ : StrongDual ℂ E), ContDiff ℝ ∞ (φ ∘ f.val))
    (hb : ∀ (f : S) (α : Fin d → ℕ) (p : weights) (A : Set (StrongDual ℂ E)),
      EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0 → ∃ C : ℝ,
        ∀ x : V, ∀ φ : A, ‖p.val.eval (fun i ↦ (x i : ℂ)) *
          scalarMultiPartial α (φ.val ∘ f.val) x‖ ≤ C) :
    PolynormableSpace ℂ S (topology := uniformValueTopology S regions weights) := by
  unfold uniformValueTopology
  refine .iInf fun α ↦ .iInf fun K ↦ .iInf fun p ↦ .iInf fun A ↦ ?_
  rw [← iInf_plift_down]
  exact .iInf fun hA ↦
    polynormable_induced_bounded_tests (scalarDerivativeTestLinear S hs α p.val K.val A)
      (fun f ↦ (hb f α p A hA.down).imp fun C hC z ↦ hC z.1.val z.2)

/-- In a quasi-complete range, the scalar iterated partials of a weakly smooth map
are evaluations of a single vector-valued map. -/
private theorem exists_foldl_coordPartial_lift (l : List (Fin d)) {f : V → E}
    (hf : ∀ φ : StrongDual ℂ E, ContDiff ℝ ∞ (φ ∘ f))
    (hqc : letI := IsTopologicalAddGroup.rightUniformSpace E; QuasiCompleteSpace ℂ E) :
    ∃ g : V → E, ∀ φ : StrongDual ℂ E, l.foldl scalarCoordinatePartial (φ ∘ f) = φ ∘ g := by
  induction l generalizing f with
  | nil => exact ⟨f, fun _ ↦ rfl⟩
  | cons i l ih =>
    let e : V := EuclideanSpace.single i 1
    have hex (x : V) : ∃ y : E, ∀ φ : StrongDual ℂ E,
        HasLineDerivAt ℝ (φ ∘ f) (φ y) x e := by
      apply exists_hasDerivAt_eval_zero_of_contDiff
        (F := fun t : ℝ ↦ f (x + t • e)) _ hqc
      intro φ
      exact ((hf φ).of_le (by simp : 2 ≤ ∞)).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    choose g hg using hex
    have heq (φ : StrongDual ℂ E) : scalarCoordinatePartial (φ ∘ f) i = φ ∘ g :=
      funext fun x ↦ (hg x φ).lineDeriv
    obtain ⟨v, hv⟩ := ih (f := g) fun φ ↦ heq φ ▸ contDiff_coordPartial (hf φ) i
    exact ⟨v, fun φ ↦ by simpa only [List.foldl_cons, heq] using hv φ⟩

open scoped Pointwise in
/-- Pointwise bounds for the weighted scalar derivatives become uniform on
equicontinuous families by lifting the derivatives to the completion. -/
private theorem bounded_scalarDerivative_tests {f : V → E}
    (hf : ∀ φ : StrongDual ℂ E, ContDiff ℝ ∞ (φ ∘ f)) (α : Fin d → ℕ) (w : V → ℂ)
    (hb : ∀ φ : StrongDual ℂ E, ∃ C : ℝ, ∀ x, ‖w x * scalarMultiPartial α (φ ∘ f) x‖ ≤ C)
    (A : Set (StrongDual ℂ E)) (hA : EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0) :
    ∃ C : ℝ, ∀ x, ∀ φ : A, ‖w x * scalarMultiPartial α (φ.val ∘ f) x‖ ≤ C := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : UniformContinuousConstSMul ℂ E := uniformContinuousConstSMul_of_continuousConstSMul ℂ E
  let J : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have : PolynormableSpace ℂ (UniformSpace.Completion E) := polynormableSpace_completion
  have : ContinuousSMul ℂ (UniformSpace.Completion E) := PolynormableSpace.continuousSMul ℂ _
  have hqc : letI := IsTopologicalAddGroup.rightUniformSpace (UniformSpace.Completion E)
      QuasiCompleteSpace ℂ (UniformSpace.Completion E) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  obtain ⟨g, hg⟩ := exists_foldl_coordPartial_lift
    ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i) (f := J ∘ f)
    (fun ψ ↦ hf (ψ.comp J)) hqc
  have heval (ψ : StrongDual ℂ (UniformSpace.Completion E)) (x : V) :
      scalarMultiPartial α (ψ.comp J ∘ f) x = ψ (g x) := congrFun (hg ψ) x
  let s := range fun x ↦ w x • g x
  have hs : IsVonNBounded ℂ s := by
    apply isVonNBounded_of_dual_bounded
    intro ψ
    obtain ⟨C, hC⟩ := hb (ψ.comp J)
    exact ⟨C, by rintro _ ⟨x, rfl⟩; simpa only [heval, map_smul, smul_eq_mul] using hC x⟩
  let U : Set E := {y | ∀ φ : A, ‖φ.val y‖ ≤ 1}
  have hU : U ∈ 𝓝 0 := by
    filter_upwards [Metric.equicontinuousAt_iff_right.mp hA 1 one_pos] with y hy φ
    simpa only [map_zero, dist_zero_left] using (hy φ).le
  let W := closure (J '' U)
  have hW : W ∈ 𝓝 0 := by
    simpa only [W, J, UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.coe_zero] using
      UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds hU
  have hbound (φ : A) (z : W) : ‖φ.val.fromCompletion z.val‖ ≤ 1 := by
    apply closure_minimal _
      (isClosed_le φ.val.fromCompletion.continuous.norm continuous_const) z.property
    rintro _ ⟨y, hy, rfl⟩
    change ‖φ.val.fromCompletion (y : UniformSpace.Completion E)‖ ≤ 1
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    exact hy φ
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hs hW)
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℂ r
  refine ⟨‖c‖, fun x φ ↦ ?_⟩
  have hmem : w x • g x ∈ c • W := hr c hc.le (mem_range_self x)
  obtain ⟨z, hz, heq⟩ := hmem
  have hcompose : φ.val.fromCompletion.comp J = φ.val := by
    ext y
    exact φ.val.fromCompletion_apply_coe y
  rw [← hcompose, heval, ← smul_eq_mul, ← map_smul, ← heq, map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hbound φ ⟨z, hz⟩) (norm_nonneg c)).trans_eq (mul_one _)

private theorem foldl_coordPartial_smooth_periodic (l : List (Fin d)) {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ n : Fin d → ℤ, Periodic f (eucInt n)) :
    ContDiff ℝ ∞ (l.foldl scalarCoordinatePartial f) ∧
      ∀ n : Fin d → ℤ, Periodic (l.foldl scalarCoordinatePartial f) (eucInt n) := by
  induction l generalizing f with
  | nil => exact ⟨hf, hp⟩
  | cons i l ih =>
    apply ih (contDiff_coordPartial hf i)
    rw [scalarCoordinatePartial_eq_fderiv (hf.differentiable (by simp))]
    exact fun n x ↦ congrArg (fun L : V →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1))
      (fderiv_integer_periodic hp n x)

omit hAdd hSMul hSemi hT2 in
/-- A continuous integer-periodic map takes all its values on the compact unit cube,
so each continuous seminorm on its range is bounded above. -/
private theorem bddAbove_seminorm_of_continuous_integer_periodic (q : Seminorm ℂ E)
    (hq : Continuous q) {g : V → E} (hg : Continuous g)
    (hp : ∀ n : Fin d → ℤ, Periodic g (eucInt n)) : BddAbove (range (q ∘ g)) := by
  let Q : Set (Fin d → ℝ) := univ.pi fun _ ↦ Icc 0 1
  have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hCube := hQ.image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  apply (hCube.bddAbove_image (hq.comp hg).continuousOn).mono
  rintro _ ⟨x, rfl⟩
  let n : Fin d → ℤ := fun i ↦ ⌊x i⌋
  have hx : (x - eucInt n) ∈ WithLp.toLp 2 '' Q := by
    refine ⟨WithLp.ofLp (x - eucInt n), ?_, rfl⟩
    intro i _
    change x i - (⌊x i⌋ : ℝ) ∈ Icc 0 1
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨x - eucInt n, hx, congrArg q ?_⟩
  have heq := hp n (x - eucInt n)
  rw [sub_add_cancel] at heq
  exact heq.symm

/-- Paper: Remark C.5.1.27, p. 961. Uniform scalar derivative tests on the torus
give a locally convex topology for every Hausdorff locally convex range. -/
@[instance] theorem weakPeriodicSmooth_polynormable :
    PolynormableSpace ℂ (weakPeriodicSmoothSubmodule d E) := by
  apply uniformValueTopology_polynormable (regions := {univ}) (weights := {1})
  · exact fun f φ ↦ ((mem_weakPeriodicSmoothSubmodule_iff f.val).mp f.property φ).1
  · intro f α p A hA
    have hf := (mem_weakPeriodicSmoothSubmodule_iff f.val).mp f.property
    apply bounded_scalarDerivative_tests (fun φ ↦ (hf φ).1) α _ _ A hA
    intro φ
    have hp : p.val = 1 := mem_singleton_iff.mp p.property
    rw [hp]
    simp only [map_one, one_mul]
    let l := (List.finRange d).flatMap fun i ↦ List.replicate (α i) i
    obtain ⟨hsmooth, hperiodic⟩ := foldl_coordPartial_smooth_periodic l (hf φ).1 (hf φ).2
    have hb := bddAbove_seminorm_of_continuous_integer_periodic (normSeminorm ℂ ℂ)
      continuous_norm hsmooth.continuous hperiodic
    exact hb.imp fun C hC x ↦ hC (mem_range_self x)

/-- Paper: Remark C.5.1.27, p. 961. The scalar derivative tests of order zero separate functions. -/
instance weakPeriodicSmooth_t2Space :
    T2Space (weakPeriodicSmoothSubmodule d E) :=
  uniformValueTopology_t2Space _ {univ} {1} (sUnion_singleton univ) (mem_singleton 1)

/-- Paper: Remark C.5.1.27, p. 961. Addition and negation are continuous
in the scalar derivative topology. -/
instance weakPeriodicSmooth_isTopologicalAddGroup :
    IsTopologicalAddGroup (weakPeriodicSmoothSubmodule d E) :=
  PolynormableSpace.isTopologicalAddGroup ℂ _

/-- Paper: Remark C.5.1.27, p. 961. The scalar derivative topology gives the
function space its additive uniformity. -/
instance weakPeriodicSmooth_uniformSpace :
    UniformSpace (weakPeriodicSmoothSubmodule d E) :=
  IsTopologicalAddGroup.rightUniformSpace _

/-- Paper: Remark C.5.1.27, p. 961. Addition and negation are uniformly
continuous for the additive uniformity. -/
instance weakPeriodicSmooth_isUniformAddGroup :
    IsUniformAddGroup (weakPeriodicSmoothSubmodule d E) :=
  isUniformAddGroup_of_addCommGroup

/-- Paper: Remark C.5.1.27, p. 961. Uniform weighted scalar derivative tests
give a locally convex topology for every Hausdorff locally convex range. -/
@[instance] theorem weakSchwartz_polynormable :
    PolynormableSpace ℂ (weakSchwartzSubmodule d E) := by
  have hs (f : weakSchwartzSubmodule d E) (φ : StrongDual ℂ E) :
      ContDiff ℝ ∞ (φ ∘ f.val) := by
    obtain ⟨F, hF⟩ := (mem_weakSchwartzSubmodule_iff f.val).mp f.property φ
    rw [← hF]
    exact F.smooth'
  apply uniformValueTopology_polynormable (weakSchwartzSubmodule d E) {univ} univ hs
  intro f α p A hA
  apply bounded_scalarDerivative_tests (hs f) α _ _ A hA
  intro φ
  obtain ⟨F, hF⟩ := (mem_weakSchwartzSubmodule_iff f.val).mp f.property φ
  obtain ⟨g, hg, hb⟩ := hasVectorSchwartzDecay_of_schwartzMap F α p.val
  rw [← hF, scalarMultiPartial_eq_of_hasVectorMultiPartial (f := (F : V → ℂ)) α F.smooth' hg]
  obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp hb
  exact ⟨C, fun x ↦ hC _ (mem_range_self x)⟩

/-- Paper: Remark C.5.1.27, p. 961. The scalar derivative tests of order zero separate functions. -/
instance weakSchwartz_t2Space :
    T2Space (weakSchwartzSubmodule d E) :=
  uniformValueTopology_t2Space _ {univ} univ (sUnion_singleton univ) (mem_univ 1)

/-- Paper: Remark C.5.1.27, p. 961. Addition and negation are continuous
in the scalar derivative topology. -/
instance weakSchwartz_isTopologicalAddGroup :
    IsTopologicalAddGroup (weakSchwartzSubmodule d E) :=
  PolynormableSpace.isTopologicalAddGroup ℂ _

/-- Paper: Remark C.5.1.27, p. 961. The scalar derivative topology gives the
function space its additive uniformity. -/
instance weakSchwartz_uniformSpace :
    UniformSpace (weakSchwartzSubmodule d E) :=
  IsTopologicalAddGroup.rightUniformSpace _

/-- Paper: Remark C.5.1.27, p. 961. Addition and negation are uniformly
continuous for the additive uniformity. -/
instance weakSchwartz_isUniformAddGroup :
    IsUniformAddGroup (weakSchwartzSubmodule d E) :=
  isUniformAddGroup_of_addCommGroup

omit hAdd hSMul hSemi hT2 in
/-- Scalar evaluation preserves each order of vector differentiability on the Euclidean cover. -/
private theorem vectorContDiffOrderOn_univ_comp_dual (φ : StrongDual ℂ E) (m : ℕ) {f : V → E}
    (hf : VectorContDiffOrderOn (k := ℝ) f univ m) :
    VectorContDiffOrderOn (k := ℝ) (φ ∘ f) univ m := by
  induction m generalizing f with
  | zero =>
    unfold VectorContDiffOrderOn at hf ⊢
    intro c r hB
    apply ((hf c r hB).image φ).subset
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, by simp⟩
  | succ m ih =>
    intro i
    obtain ⟨g, hg, hc, hm⟩ := hf i
    refine ⟨φ ∘ g, ?_, φ.continuous.comp_continuousOn hc, ih hm⟩
    intro ψ x
    exact hg (ψ.comp φ) x

/-- If all scalar evaluations are smooth and periodic, the vector map has bounded normalized
differences and is continuous. -/
private theorem periodic_order_zero_of_scalar {f : V → E}
    (hf : ∀ φ : StrongDual ℂ E, ContDiff ℝ ∞ (φ ∘ f) ∧
      ∀ n : Fin d → ℤ, Periodic (φ ∘ f) (eucInt n)) :
    VectorContDiffOrderOn (k := ℝ) f univ 0 ∧ Continuous f := by
  have hb : VectorContDiffOrderOn (k := ℝ) f univ 0 := by
    intro c r hB
    apply (isVonNBounded_iff_dual_image _).mpr
    intro φ
    have hφ := vectorContDiffOrderOn_of_contDiff_periodic 0 (hf φ).1 (hf φ).2 c r hB
    apply ((NormedSpace.isVonNBounded_iff ℂ).mp hφ).subset
    rintro _ ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy, by simp⟩
  exact ⟨hb, continuous_of_vectorContDiffOrderOn_zero hb⟩

/-- In a quasi-complete target, a coordinate derivative has an E-valued representative if every
scalar evaluation is twice continuously differentiable. The scalar Taylor remainder bounds the
differences of the vector difference quotients after rescaling. -/
private theorem exists_vector_coordinate_lift {f : V → E}
    (hf : ∀ φ : StrongDual ℂ E, ContDiff ℝ 2 (φ ∘ f)) (i : Fin d) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      ∃ g : V → E, ∀ (φ : StrongDual ℂ E) (x : V),
        φ (g x) = fderiv ℝ (φ ∘ f) x (EuclideanSpace.single i 1) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  intro hcomplete
  have hpoint (x : V) : ∃ y : E, ∀ φ : StrongDual ℂ E,
      φ y = fderiv ℝ (φ ∘ f) x (EuclideanSpace.single i 1) := by
    let v : V := EuclideanSpace.single i 1
    let F (φ : StrongDual ℂ E) (s : ℝ) := φ (f (x + s • v))
    let t (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    let q (n : ℕ) : E := (((t n)⁻¹ : ℝ) : ℂ) • (f (x + t n • v) - f x)
    have htpos (n : ℕ) : 0 < t n := by positivity
    have htone (n : ℕ) : t n ≤ 1 := by
      apply inv_le_one_of_one_le₀
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have ht : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hline : ContDiff ℝ 2 (fun s : ℝ ↦ x + s • v) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hq (φ : StrongDual ℂ E) (n : ℕ) :
        φ (q n) = (t n)⁻¹ • (F φ (t n) - F φ 0) := by
      simp [q, F, Complex.real_smul]
    have hderiv (φ : StrongDual ℂ E) :
        HasDerivAt (F φ) (fderiv ℝ (φ ∘ f) x v) 0 :=
      ((hf φ).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v
    have hscalar (φ : StrongDual ℂ E) : Tendsto (φ ∘ q) atTop
        (𝓝 (fderiv ℝ (φ ∘ f) x v)) := by
      refine ((hderiv φ).tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨ht, Eventually.of_forall fun n ↦ (htpos n).ne'⟩)).congr ?_
      intro n
      simpa only [zero_add, Function.comp_apply] using (hq φ n).symm
    have hb : IsVonNBounded ℂ (range q) := by
      apply (isVonNBounded_iff_dual_image _).mpr
      intro φ
      rw [← range_comp]
      exact (NormedSpace.isVonNBounded_iff ℂ).mp ((hscalar φ).isVonNBounded_range ℂ)
    let r (p : ℕ × ℕ) : ℝ := t p.1 + t p.2
    let z (p : ℕ × ℕ) : E := (((r p)⁻¹ : ℝ) : ℂ) • (q p.2 - q p.1)
    have hrpos (p : ℕ × ℕ) : 0 < r p := add_pos (htpos _) (htpos _)
    have hz : IsVonNBounded ℂ (range z) := by
      apply (isVonNBounded_iff_dual_image _).mpr
      intro φ
      have hF : ContDiffOn ℝ 2 (F φ) (Icc 0 1) := ((hf φ).comp hline).contDiffOn
      obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) hF
      have hTaylor (s : ℝ) :
          taylorWithinEval (F φ) 1 (Icc 0 1) 0 s =
            F φ 0 + s • fderiv ℝ (φ ∘ f) x v := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
        simp [iteratedDerivWithin_one, (hderiv φ).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
      have herr (n : ℕ) :
          ‖φ (q n) - fderiv ℝ (φ ∘ f) x v‖ ≤ C * t n := by
        have h := hC (t n) ⟨(htpos n).le, htone n⟩
        rw [hTaylor, sub_zero] at h
        calc
          ‖φ (q n) - fderiv ℝ (φ ∘ f) x v‖ =
              (t n)⁻¹ * ‖F φ (t n) - (F φ 0 + t n • fderiv ℝ (φ ∘ f) x v)‖ := by
            have he : (t n)⁻¹ • (F φ (t n) - (F φ 0 + t n • fderiv ℝ (φ ∘ f) x v)) =
                φ (q n) - fderiv ℝ (φ ∘ f) x v := by
              rw [sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ (htpos n).ne', hq φ n]
            rw [← he, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (htpos n)]
          _ ≤ C * t n := (inv_mul_le_iff₀ (htpos n)).mpr (by simpa [pow_two, mul_left_comm,
            mul_comm, mul_assoc] using h)
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      simp only [z, map_smul, map_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hrpos p)]
      apply (inv_mul_le_iff₀ (hrpos p)).mpr
      rw [mul_comm, show r p = t p.1 + t p.2 from rfl, add_comm (t p.1), mul_add]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (herr p.2) (by simpa [norm_sub_rev] using herr p.1))
    have hr : Tendsto (fun p : ℕ × ℕ ↦ (r p : ℂ)) (atTop ×ˢ atTop) (𝓝 0) := by
      have h : Tendsto r (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [r, Function.comp_apply, add_zero] using
          (ht.comp tendsto_fst).add (ht.comp tendsto_snd)
      change Tendsto (Complex.ofReal ∘ r) _ _
      simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp h
    have hc : Cauchy (atTop.map q) := by
      rw [cauchy_map_iff, uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
      refine ⟨inferInstance, (hz.smul_tendsto_zero
        (Eventually.of_forall fun p ↦ mem_range_self p) hr).congr fun p ↦ ?_⟩
      change (r p : ℂ) • ((((r p)⁻¹ : ℝ) : ℂ) • (q p.2 - q p.1)) = _
      rw [Complex.ofReal_inv]
      exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (hrpos p).ne') _
    have hmem : atTop.map q ≤ 𝓟 (closure (range q)) :=
      le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n ↦
        subset_closure (mem_range_self n)))
    obtain ⟨y, _, hy⟩ := hcomplete.quasiComplete hb.closure isClosed_closure _ hc hmem
    exact ⟨y, fun φ ↦ tendsto_nhds_unique ((φ.continuous.tendsto y).comp hy) (hscalar φ)⟩
  choose g hg using hpoint
  exact ⟨g, fun φ x ↦ hg x φ⟩

/-- Paper: Remark C.5.1.27, p. 961. In a quasi-complete target the two
definitions of the periodic smooth space agree. -/
theorem vectorPeriodicSmoothSubmodule_eq_weak :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      vectorPeriodicSmoothSubmodule d E = weakPeriodicSmoothSubmodule d E := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  let : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  intro hcomplete
  have hweak (f : V → E) : f ∈ weakPeriodicSmoothSubmodule d E ↔
      ∀ φ : StrongDual ℂ E, ContDiff ℝ ∞ (φ ∘ f) ∧
        ∀ n : Fin d → ℤ, Periodic (φ ∘ f) (eucInt n) := by
    rw [weakPeriodicSmoothSubmodule, Submodule.mem_iInf]
    exact forall_congr' fun φ ↦ mem_vectorPeriodicSmoothSubmodule_complex_iff (φ ∘ f)
  have hstrong (f : V → E) : f ∈ vectorPeriodicSmoothSubmodule d E ↔
      (∀ m, VectorContDiffOrderOn (k := ℝ) f univ m) ∧
        ∀ n : Fin d → ℤ, Periodic f (eucInt n) := by
    unfold vectorPeriodicSmoothSubmodule euclideanSmoothSubmodule
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.proj_apply, sub_eq_zero, Periodic]
    rfl
  apply SetLike.ext
  intro f
  rw [hstrong, hweak]
  constructor
  · rintro ⟨hm, hp⟩ φ
    refine ⟨contDiff_infty.mpr fun m ↦ ?_, fun n x ↦ congrArg φ (hp n x)⟩
    exact (contDiff_of_vectorContDiffOrderOn_succ m
      (vectorContDiffOrderOn_univ_comp_dual φ (m + 1) (hm (m + 1)))).of_le (by simp)
  · intro hf
    refine ⟨?_, fun n x ↦ SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦ (hf φ).2 n x⟩
    intro m
    induction m generalizing f with
    | zero => exact (periodic_order_zero_of_scalar hf).1
    | succ m ih =>
      intro i
      obtain ⟨g, hg⟩ := exists_vector_coordinate_lift (fun φ ↦ (hf φ).1.of_le (by simp)) i hcomplete
      let v : V := EuclideanSpace.single i 1
      have heval (φ : StrongDual ℂ E) : φ ∘ g = fun x ↦ fderiv ℝ (φ ∘ f) x v :=
        funext (hg φ)
      have hgscalar (φ : StrongDual ℂ E) :
          ContDiff ℝ ∞ (φ ∘ g) ∧ ∀ n : Fin d → ℤ, Periodic (φ ∘ g) (eucInt n) := by
        rw [heval]
        exact ⟨(contDiff_infty_iff_fderiv.mp (hf φ).1).2.clm_apply contDiff_const,
          fun n x ↦ congrArg (fun L : V →L[ℝ] ℂ ↦ L v) (fderiv_integer_periodic (hf φ).2 n x)⟩
      refine ⟨g, ?_, (periodic_order_zero_of_scalar hgscalar).2.continuousOn, ih g hgscalar⟩
      intro φ x
      change HasDerivWithinAt (fun t : ℝ ↦ φ (f ((x : V) + t • v))) (φ (g x)) _ 0
      rw [hg φ x]
      have h : HasDerivAt (fun t : ℝ ↦ φ (f ((x : V) + t • v)))
          (fderiv ℝ (φ ∘ f) x v) 0 :=
        ((hf φ).1.differentiable (by simp) (x : V)).hasFDerivAt.hasLineDerivAt v
      exact h.hasDerivWithinAt

omit hAdd hSMul hSemi hT2 in
/-- A vector-valued weak coordinate derivative turns into the ordinary line derivative
after applying a continuous linear functional. -/
private theorem HasWeakPartialOn.hasLineDerivAt_eval
    {f g : V → E} {i : Fin d}
    (h : HasWeakPartialOn (k := ℝ) (Ω := univ) i f
      (fun x ↦ toPettisWeakCompletion E (g x))) (φ : StrongDual ℂ E) (x : V) :
    HasLineDerivAt ℝ (φ ∘ f) (φ (g x)) x (EuclideanSpace.single i 1) := by
  simpa [HasLineDerivAt, Function.comp_def, toPettisWeakCompletion_apply] using
    h φ ⟨x, mem_univ x⟩

omit hAdd hSMul hSemi hT2 in
/-- Testing by a continuous functional preserves each finite vector differentiability order. -/
private theorem vectorContDiffOrderOn_eval (φ : StrongDual ℂ E) {f : V → E}
    {m : ℕ} (h : VectorContDiffOrderOn f univ m) :
    VectorContDiffOrderOn (φ ∘ f) univ m := by
  induction m generalizing f with
  | zero =>
    intro c r hB
    apply ((h c r hB).image φ).subset
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, by simp⟩
  | succ m ih =>
    intro i
    obtain ⟨g, hg, hc, hm⟩ := h i
    exact ⟨φ ∘ g, (hasWeakPartialOn_complex_iff i _ _).mpr (hg.hasLineDerivAt_eval φ),
      φ.continuous.comp_continuousOn hc, ih hm⟩

omit hAdd hSMul hSemi hT2 in
/-- Testing by a continuous functional preserves every chain of coordinate derivatives. -/
private theorem hasPartials_eval (φ : StrongDual ℂ E) (l : List (Fin d))
    {f g : V → E} (h : HasVectorMultiPartial.hasPartials g f l) :
    HasVectorMultiPartial.hasPartials (φ ∘ g) (φ ∘ f) l := by
  induction l generalizing f with
  | nil => exact congrArg (φ ∘ ·) (show f = g from h)
  | cons i l ih =>
    obtain ⟨f', hf', hrest⟩ := h
    exact ⟨φ ∘ f', (hasWeakPartialOn_complex_iff i _ _).mpr (hf'.hasLineDerivAt_eval φ),
      ih hrest⟩

omit hAdd hSMul hT2 in
/-- Weak Schwartz maps satisfy the order-zero bounded difference condition. -/
private theorem vectorContDiffOrderOn_zero_of_weakSchwartz {f : V → E}
    (hf : f ∈ weakSchwartzSubmodule d E) : VectorContDiffOrderOn f univ 0 := by
  intro c r hB
  apply isVonNBounded_of_dual_bounded
  intro φ
  rw [weakSchwartzSubmodule, Submodule.mem_iInf] at hf
  obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_inf.mp (hf φ)).1) 0 c r hB)
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  simpa [map_smul, map_sub] using hC _ ⟨x, hx, y, hy, hxy, rfl⟩

/-- Each weak Schwartz coordinate derivative has a vector-valued lift which is again
weak Schwartz, since its scalar evaluations are Schwartz directional derivatives. -/
private theorem exists_weakSchwartz_partial {f : V → E}
    (hf : f ∈ weakSchwartzSubmodule d E) (i : Fin d) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → ∃ g : V → E, g ∈ weakSchwartzSubmodule d E ∧
      HasWeakPartialOn (k := ℝ) (Ω := univ) i f (fun x ↦ toPettisWeakCompletion E (g x)) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hqc
  let v : V := EuclideanSpace.single i 1
  have hscalar (φ : StrongDual ℂ E) : ∃ F : SchwartzMap V ℂ, (F : V → ℂ) = φ ∘ f :=
    (mem_vectorSchwartzSubmodule_complex_iff _).mp ((Submodule.mem_iInf _).mp hf φ)
  have hex (x : V) : ∃ z : E, ∀ φ : StrongDual ℂ E,
      HasLineDerivAt ℝ (φ ∘ f) (φ z) x v := by
    apply exists_hasDerivAt_eval_zero_of_contDiff (F := fun t : ℝ ↦ f (x + t • v)) _ hqc
    intro φ
    obtain ⟨F, h⟩ := hscalar φ
    change ContDiff ℝ 2 ((φ ∘ f) ∘ fun t : ℝ ↦ x + t • v)
    rw [← h]
    exact (F.smooth 2).comp (by fun_prop)
  choose g hg using hex
  refine ⟨g, ?_, fun φ x ↦ (hg x φ).hasDerivWithinAt⟩
  apply (Submodule.mem_iInf _).mpr
  intro φ
  obtain ⟨F, hF⟩ := hscalar φ
  let G : SchwartzMap V ℂ := LineDeriv.lineDerivOp v F
  apply (mem_vectorSchwartzSubmodule_complex_iff _).mpr
  refine ⟨G, funext fun x ↦ ?_⟩
  change G x = φ (g x)
  have hG : HasLineDerivAt ℝ (F : V → ℂ) (G x) x v :=
    (F.differentiable x).hasFDerivAt.hasLineDerivAt v
  rw [hF] at hG
  exact hG.unique (hg x φ)

/-- Paper: Remark C.5.1.27, p. 961. In a quasi-complete target the two
definitions of the Schwartz space agree. -/
theorem vectorSchwartzSubmodule_eq_weak :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E →
      vectorSchwartzSubmodule d E = weakSchwartzSubmodule d E := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hqc
  ext f
  rw [vectorSchwartzSubmodule, euclideanSmoothSubmodule, Submodule.mem_inf, Submodule.mem_iInf]
  change ((∀ m, VectorContDiffOrderOn f univ m) ∧ HasVectorSchwartzDecay f) ↔ _
  constructor
  · rintro ⟨ho, hd⟩
    apply (Submodule.mem_iInf _).mpr
    intro φ
    rw [Submodule.mem_comap, vectorSchwartzSubmodule, euclideanSmoothSubmodule, Submodule.mem_inf, Submodule.mem_iInf]
    change (∀ m, VectorContDiffOrderOn (φ ∘ f) univ m) ∧ HasVectorSchwartzDecay (φ ∘ f)
    refine ⟨fun m ↦ vectorContDiffOrderOn_eval φ (ho m), fun α p ↦ ?_⟩
    obtain ⟨g, hg, hb⟩ := hd α p
    refine ⟨φ ∘ g, hasPartials_eval φ _ hg, (hb.image φ).subset ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨_, mem_range_self x, map_smul φ _ _⟩
  · intro hf
    have horder (m : ℕ) {f : V → E} (hf : f ∈ weakSchwartzSubmodule d E) :
        VectorContDiffOrderOn f univ m := by
      induction m generalizing f with
      | zero => exact vectorContDiffOrderOn_zero_of_weakSchwartz hf
      | succ m ih =>
        intro i
        obtain ⟨g, hg, hpartial⟩ := exists_weakSchwartz_partial hf i hqc
        exact ⟨g, hpartial, (continuous_of_vectorContDiffOrderOn_zero
          (vectorContDiffOrderOn_zero_of_weakSchwartz hg)).continuousOn, ih hg⟩
    have hchain (l : List (Fin d)) {f : V → E} (hf : f ∈ weakSchwartzSubmodule d E) :
        ∃ g ∈ weakSchwartzSubmodule d E, HasVectorMultiPartial.hasPartials g f l := by
      induction l generalizing f with
      | nil => exact ⟨f, hf, rfl⟩
      | cons i l ih =>
        obtain ⟨g, hg, hpartial⟩ := exists_weakSchwartz_partial hf i hqc
        obtain ⟨h, hh, hrest⟩ := ih hg
        exact ⟨h, hh, g, hpartial, hrest⟩
    refine ⟨fun m ↦ horder m hf, fun α p ↦ ?_⟩
    obtain ⟨g, hg, hpartial⟩ := hchain
      ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i) hf
    refine ⟨g, hpartial, isVonNBounded_of_dual_bounded fun φ ↦ ?_⟩
    obtain ⟨F, hF⟩ := (mem_vectorSchwartzSubmodule_complex_iff (φ ∘ g)).mp
      ((Submodule.mem_iInf _).mp hg φ)
    let G := SchwartzMap.smulLeftCLM ℂ (fun x : V ↦ p.eval (fun i ↦ (x i : ℂ))) F
    have hG : (G : V → ℂ) = _ :=
      SchwartzMap.smulLeftCLM_apply (polynomial_hasTemperateGrowth p) F
    refine ⟨SchwartzMap.seminorm ℂ 0 0 G, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [hG, hF, Function.comp_apply, map_smul] using G.norm_le_seminorm ℂ x

omit hAdd hSMul hSemi hT2 in
/-- The continuous dual separates points, so a chain of weak coordinate derivatives
has a unique vector-valued endpoint. -/
private theorem hasPartials_unique [SeparatingDual ℂ E] (l : List (Fin d)) {f g₁ g₂ : V → E}
    (h₁ : HasVectorMultiPartial.hasPartials g₁ f l)
    (h₂ : HasVectorMultiPartial.hasPartials g₂ f l) : g₁ = g₂ := by
  induction l generalizing f with
  | nil => exact (show f = g₁ from h₁).symm.trans (show f = g₂ from h₂)
  | cons i l ih =>
    obtain ⟨f₁, hd₁, hr₁⟩ := h₁
    obtain ⟨f₂, hd₂, hr₂⟩ := h₂
    have heq : f₁ = f₂ := funext fun x ↦ SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦
      (hd₁.hasLineDerivAt_eval φ x).unique (hd₂.hasLineDerivAt_eval φ x)
    rw [← heq] at hr₂
    exact ih hr₁ hr₂

omit hAdd hSMul hSemi hT2 in
/-- A differentiability order matching the chain length supplies continuous lifts
throughout the chain. A separating dual transfers all periods to those lifts. -/
private theorem exists_continuous_integer_periodic_hasPartials [SeparatingDual ℂ E]
    (l : List (Fin d)) {f : V → E} (hf : VectorContDiffOrderOn f univ l.length)
    (hc : Continuous f)
    (hp : ∀ n : Fin d → ℤ, Periodic f (eucInt n)) :
    ∃ g : V → E, HasVectorMultiPartial.hasPartials g f l ∧ Continuous g ∧
      ∀ n : Fin d → ℤ, Periodic g (eucInt n) := by
  induction l generalizing f with
  | nil => exact ⟨f, rfl, hc, hp⟩
  | cons i l ih =>
    obtain ⟨f', hd, hc', ho⟩ := hf i
    have hp' (n : Fin d → ℤ) : Periodic f' (eucInt n) := by
      intro x
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      intro φ
      have hline (t : ℝ) : φ (f ((x + eucInt n) + t • EuclideanSpace.single i 1)) =
          φ (f (x + t • EuclideanSpace.single i 1)) := by
        rw [add_right_comm x, hp n]
      have h' : HasDerivAt (fun t : ℝ ↦ φ (f ((x + eucInt n) +
          t • EuclideanSpace.single i 1))) (φ (f' (x + eucInt n))) 0 :=
        hd.hasLineDerivAt_eval φ (x + eucInt n)
      rw [funext hline] at h'
      exact h'.unique (hd.hasLineDerivAt_eval φ x)
    obtain ⟨g, hg, hgc, hgp⟩ := ih ho (continuousOn_univ.mp hc') hp'
    exact ⟨g, ⟨f', hd, hg⟩, hgc, hgp⟩

/-- Paper: (C.5.1.45), p. 961. The supremum of a continuous seminorm on a mixed
derivative of a periodic smooth function is finite and defines a seminorm.
Deviation: The supremum is over the Euclidean cover of the torus. -/
theorem exists_vectorPeriodicSmoothDerivativeSeminorm (q : Seminorm ℂ E) (hq : Continuous q)
    (α : Fin d → ℕ) :
    ∃ s : Seminorm ℂ (vectorPeriodicSmoothSubmodule d E),
      ∀ f : vectorPeriodicSmoothSubmodule d E, ∃ g : V → E,
        HasVectorMultiPartial α f.val g ∧ BddAbove (range (q ∘ g)) ∧
          s f = ⨆ x : V, q (g x) := by
  let : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  let l := (List.finRange d).flatMap fun i ↦ List.replicate (α i) i
  have hderiv (f : vectorPeriodicSmoothSubmodule d E) :
      ∃ g : V → E, HasVectorMultiPartial.hasPartials g f.val l ∧
        BddAbove (range (q ∘ g)) := by
    have hf := f.property
    simp only [vectorPeriodicSmoothSubmodule, euclideanSmoothSubmodule, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero] at hf
    obtain ⟨g, hg, hc, hp⟩ := exists_continuous_integer_periodic_hasPartials l
      (hf.1 l.length) (continuous_of_vectorContDiffOrderOn_zero (hf.1 0)) hf.2
    exact ⟨g, hg, bddAbove_seminorm_of_continuous_integer_periodic q hq hc hp⟩
  choose g hg hb using hderiv
  let D : vectorPeriodicSmoothSubmodule d E →ₗ[ℂ] (V → E) :=
    { toFun := g
      map_add' := fun f₁ f₂ ↦ hasPartials_unique l (hg (f₁ + f₂))
        (hasPartials_add (g f₁) (g f₂) l f₁.val f₂.val (hg f₁) (hg f₂))
      map_smul' := fun c f ↦ hasPartials_unique l (hg (c • f))
        (hasPartials_smul c (g f) l f.val (hg f)) }
  let p (x : V) := q.comp ((LinearMap.proj x).comp D)
  have hp : BddAbove (range p) := Seminorm.bddAbove_range_iff.mpr hb
  exact ⟨⨆ x, p x, fun f ↦ ⟨g f, hg f, hb f, Seminorm.iSup_apply hp⟩⟩

/-- Paper: (C.5.1.46), p. 961. The supremum of a continuous seminorm on
a polynomially weighted mixed derivative is finite and defines a seminorm. -/
theorem exists_vectorSchwartzDerivativeSeminorm (q : Seminorm ℂ E) (hq : Continuous q)
    (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ) :
    ∃ s : Seminorm ℂ (vectorSchwartzSubmodule d E),
      ∀ f : vectorSchwartzSubmodule d E, ∃ g : V → E,
        HasVectorMultiPartial α f.val g ∧
          BddAbove (range fun x : V ↦ q (p.eval (fun i ↦ (x i : ℂ)) • g x)) ∧
          s f = ⨆ x : V, q (p.eval (fun i ↦ (x i : ℂ)) • g x) := by
  let : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  let l := (List.finRange d).flatMap fun i ↦ List.replicate (α i) i
  let weight (x : V) : ℂ := p.eval (fun i ↦ (x i : ℂ))
  have hderiv (f : vectorSchwartzSubmodule d E) :
      ∃ g : V → E, HasVectorMultiPartial.hasPartials g f.val l ∧
        BddAbove (range fun x : V ↦ q (weight x • g x)) := by
    have hdecay : HasVectorSchwartzDecay f.val := (Submodule.mem_inf.mp f.property).2
    obtain ⟨g, hg, hb⟩ := hdecay α p
    refine ⟨g, hg, ?_⟩
    rw [Set.range_comp']
    exact (PolynormableSpace.withSeminorms ℂ E).isVonNBounded_iff_seminorm_bddAbove.mp
      hb ⟨q, hq⟩
  choose g hg hb using hderiv
  let D : vectorSchwartzSubmodule d E →ₗ[ℂ] (V → E) :=
    { toFun := g
      map_add' := fun f₁ f₂ ↦ hasPartials_unique l (hg (f₁ + f₂))
        (hasPartials_add (g f₁) (g f₂) l f₁.val f₂.val (hg f₁) (hg f₂))
      map_smul' := fun c f ↦ hasPartials_unique l (hg (c • f))
        (hasPartials_smul c (g f) l f.val (hg f)) }
  let r (x : V) := q.comp (weight x • (LinearMap.proj x).comp D)
  have hr : BddAbove (range r) := Seminorm.bddAbove_range_iff.mpr hb
  exact ⟨⨆ x, r x, fun f ↦ ⟨g f, hg f, hb f, Seminorm.iSup_apply hr⟩⟩

private theorem scalarDerivativeTest_dist (S : Submodule ℂ (V → E))
    (hs : ∀ (f : S) (φ : StrongDual ℂ E), ContDiff ℝ ∞ (φ ∘ f.val))
    (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ) (f g : S) (x : V) (φ : StrongDual ℂ E) :
    dist (p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ g.val) x)
      (p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ f.val) x) =
      ‖p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ (f - g).val) x‖ := by
  let L := scalarDerivativeTestLinear S hs α p {x} {φ}
  let z : (↥({x} : Set V)) × (↥({φ} : Set (StrongDual ℂ E))) :=
    (⟨x, mem_singleton x⟩, ⟨φ, mem_singleton φ⟩)
  change dist (L g z) (L f z) = ‖L (f - g) z‖
  rw [dist_comm, dist_eq_norm, map_sub]
  rfl

private theorem scalar_smooth_of_mem_euclideanSmoothSubmodule {f : V → E}
    (hf : f ∈ euclideanSmoothSubmodule d E) (φ : StrongDual ℂ E) :
    ContDiff ℝ ∞ (φ ∘ f) := by
  refine contDiff_infty.mpr fun m ↦ contDiff_of_vectorContDiffOrderOn_complex ?_
  exact vectorContDiffOrderOn_eval φ ((Submodule.mem_iInf _).mp hf m)

private theorem vectorMultiPartial_unique {α : Fin d → ℕ} {f g₁ g₂ : V → E}
    (h₁ : HasVectorMultiPartial α f g₁) (h₂ : HasVectorMultiPartial α f g₂) : g₁ = g₂ := by
  have : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  exact hasPartials_unique ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i) h₁ h₂

/-- The derivative seminorms generate the scalar-test topology by equicontinuity
in one direction and by Hahn–Banach in the other. -/
private theorem withSeminorms_uniformValueTopology {ι W : Type*} (S : Submodule ℂ (V → E))
    (q : SeminormFamily ℂ E ι) (hq : WithSeminorms q) (w : W → MvPolynomial (Fin d) ℂ)
    (s : SeminormFamily ℂ S (ι × (Fin d → ℕ) × W))
    (hs : ∀ (f : S) (φ : StrongDual ℂ E), ContDiff ℝ ∞ (φ ∘ f.val))
    (hderiv : ∀ (f : S) (α : Fin d → ℕ), ∃ g, HasVectorMultiPartial α f.val g)
    (hsup : ∀ (i : ι) (α : Fin d → ℕ) (p : W) (f : S) (g : V → E),
      HasVectorMultiPartial α f.val g →
        BddAbove (range fun x : V ↦ q i ((w p).eval (fun j ↦ (x j : ℂ)) • g x)) ∧
          s (i, α, p) f = ⨆ x : V, q i ((w p).eval (fun j ↦ (x j : ℂ)) • g x)) :
    WithSeminorms (topology := uniformValueTopology S {univ} (range w)) s := by
  classical
  have htest (f : S) (α : Fin d → ℕ) (p : W) (g : V → E)
      (hg : HasVectorMultiPartial α f.val g) (x : V) (φ : StrongDual ℂ E) :
      (w p).eval (fun j ↦ (x j : ℂ)) * scalarMultiPartial α (φ ∘ f.val) x =
        φ ((w p).eval (fun j ↦ (x j : ℂ)) • g x) := by
    have heq := scalarMultiPartial_eq_of_hasVectorMultiPartial α (hs f φ)
      (hasPartials_eval φ ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i) hg)
    rw [heq, Function.comp_apply, map_smul, smul_eq_mul]
  refine WithSeminorms.mk (topology := uniformValueTopology S {univ} (range w)) ?_
  refine TopologicalSpace.ext_nhds fun g ↦ eq_of_forall_le_iff fun l ↦ ?_
  have hseminorms :
      Tendsto id l (@nhds S s.moduleFilterBasis.topology g) ↔
        ∀ i ε, 0 < ε → ∀ᶠ f in l, s i (f - g) < ε := by
    let : TopologicalSpace S := s.moduleFilterBasis.topology
    have hws : WithSeminorms s := ⟨rfl⟩
    simpa only [id_eq] using hws.tendsto_nhds id g
  rw [← tendsto_id', ← tendsto_id',
    tendsto_uniformValueTopology_iff S {univ} (range w) l id g, hseminorms]
  simp only [scalarDerivativeTest_dist S hs, id_eq]
  constructor
  · rintro h ⟨i, α, p⟩ ε hε
    let A : Set (StrongDual ℂ E) := {φ | ∀ y, ‖φ y‖ ≤ q i y}
    have hA : EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0 := by
      rw [Metric.equicontinuousAt_iff_right]
      intro δ hδ
      filter_upwards [(q i).ball_mem_nhds (hq.continuous_seminorm i) hδ] with y hy φ
      simpa only [map_zero, dist_zero_left] using
        (φ.property y).trans_lt ((q i).mem_ball_zero.mp hy)
    filter_upwards [h α univ (mem_singleton univ) (w p) (mem_range_self p) A hA (ε / 2)
      (half_pos hε)] with f hf
    obtain ⟨u, hu⟩ := hderiv (f - g) α
    rw [(hsup i α p (f - g) u hu).2]
    apply lt_of_le_of_lt (ciSup_le fun x ↦ ?_) (half_lt_self hε)
    obtain ⟨φ, hφ, hnorm⟩ := exists_dual_norm_eq_seminorm (q i) (hq.continuous_seminorm i)
      ((w p).eval (fun j ↦ (x j : ℂ)) • u x)
    have hlt := hf x (mem_univ x) φ hφ
    rw [htest (f - g) α p u hu x φ, hnorm] at hlt
    exact hlt.le
  · intro h α K hK p hp A hA ε hε
    obtain rfl := mem_singleton_iff.mp hK
    obtain ⟨p, rfl⟩ := hp
    have hnear : {y : E | ∀ φ : A, ‖φ.val y‖ < ε} ∈ 𝓝 0 := by
      change ∀ᶠ y in 𝓝 (0 : E), ∀ φ : A, ‖φ.val y‖ < ε
      simpa only [map_zero, dist_zero_left] using Metric.equicontinuousAt_iff_right.mp hA ε hε
    obtain ⟨⟨t, δ⟩, hδ, ht⟩ := hq.hasBasis_zero_ball.mem_iff.mp hnear
    filter_upwards [t.eventually_all.mpr fun i _ ↦ h (i, α, p) δ hδ] with f hf x _ φ hφ
    obtain ⟨u, hu⟩ := hderiv (f - g) α
    rw [htest (f - g) α p u hu x φ]
    apply ht _ ⟨φ, hφ⟩
    apply (t.sup q).mem_ball_zero.mpr
    apply Seminorm.finset_sup_apply_lt hδ
    intro i hi
    obtain ⟨hb, heq⟩ := hsup i α p (f - g) u hu
    exact (le_ciSup hb x).trans_lt (heq ▸ hf i hi)

/-- Paper: Remark C.5.1.28, p. 961. Every fundamental family on the range gives a
fundamental family on the torus by taking suprema of all mixed derivatives. -/
theorem vectorPeriodicSmoothSubmodule_withSeminorms {ι : Type*} (q : SeminormFamily ℂ E ι)
    (hq : WithSeminorms q) :
    WithSeminorms (fun a : ι × (Fin d → ℕ) ↦
      (exists_vectorPeriodicSmoothDerivativeSeminorm (q a.1) (hq.continuous_seminorm a.1) a.2).choose) := by
  let S := vectorPeriodicSmoothSubmodule d E
  let s : SeminormFamily ℂ S (ι × (Fin d → ℕ) × Unit) := fun a ↦
    (exists_vectorPeriodicSmoothDerivativeSeminorm (q a.1)
      (hq.continuous_seminorm a.1) a.2.1).choose
  have h := withSeminorms_uniformValueTopology S q hq (fun _ : Unit ↦ 1) s
    (fun f ↦ scalar_smooth_of_mem_euclideanSmoothSubmodule (Submodule.mem_inf.mp f.property).1)
    (fun f α ↦ by
      obtain ⟨g, hg, _, _⟩ := (exists_vectorPeriodicSmoothDerivativeSeminorm
        (0 : Seminorm ℂ E) (by exact continuous_zero) α).choose_spec f
      exact ⟨g, hg⟩)
    (fun i α p f g hg ↦ by
      obtain ⟨g', hg', hb, hs⟩ := (exists_vectorPeriodicSmoothDerivativeSeminorm (q i)
        (hq.continuous_seminorm i) α).choose_spec f
      obtain rfl := vectorMultiPartial_unique hg hg'
      simpa only [s, map_one, one_smul, Function.comp_def] using And.intro hb hs)
  rw [range_const] at h
  exact h.congr_equiv ((Equiv.refl ι).prodCongr (Equiv.prodUnique (Fin d → ℕ) Unit).symm)

private theorem vectorSchwartzDerivativeSeminorm_eq_of_partial (q : Seminorm ℂ E)
    (hq : Continuous q) (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ)
    (f : vectorSchwartzSubmodule d E) {g : V → E} (hg : HasVectorMultiPartial α f.val g) :
    BddAbove (range fun x : V ↦ q (p.eval (fun i ↦ (x i : ℂ)) • g x)) ∧
      (exists_vectorSchwartzDerivativeSeminorm q hq α p).choose f =
        ⨆ x : V, q (p.eval (fun i ↦ (x i : ℂ)) • g x) := by
  obtain ⟨g', hg', hb, heq⟩ := (exists_vectorSchwartzDerivativeSeminorm q hq α p).choose_spec f
  obtain rfl := vectorMultiPartial_unique hg hg'
  exact ⟨hb, heq⟩

/-- Paper: Remark C.5.1.28, p. 961. All polynomially weighted derivative suprema
formed from any fundamental family on the range generate the Euclidean Schwartz topology. -/
theorem vectorSchwartzSubmodule_withSeminorms {ι : Type*} (q : SeminormFamily ℂ E ι)
    (hq : WithSeminorms q) :
    WithSeminorms (fun a : ι × (Fin d → ℕ) × MvPolynomial (Fin d) ℂ ↦
      (exists_vectorSchwartzDerivativeSeminorm (q a.1) (hq.continuous_seminorm a.1) a.2.1 a.2.2).choose) := by
  let S := vectorSchwartzSubmodule d E
  let s : SeminormFamily ℂ S (ι × (Fin d → ℕ) × MvPolynomial (Fin d) ℂ) := fun a ↦
    (exists_vectorSchwartzDerivativeSeminorm (q a.1)
      (hq.continuous_seminorm a.1) a.2.1 a.2.2).choose
  have h := withSeminorms_uniformValueTopology S q hq id s
    (fun f ↦ scalar_smooth_of_mem_euclideanSmoothSubmodule (Submodule.mem_inf.mp f.property).1)
    (fun f α ↦ by
      obtain ⟨g, hg, _⟩ := (Submodule.mem_inf.mp f.property).2 α 1
      exact ⟨g, hg⟩)
    (fun i α p f g hg ↦ vectorSchwartzDerivativeSeminorm_eq_of_partial
      (q i) (hq.continuous_seminorm i) α p f hg)
  rw [range_id] at h
  exact h

/-- Paper: Remark C.5.1.28, p. 961. Monomial weights suffice in the fundamental family. -/
theorem vectorSchwartzSubmodule_withSeminorms_monomial {ι : Type*} (q : SeminormFamily ℂ E ι)
    (hq : WithSeminorms q) :
    WithSeminorms (fun a : ι × (Fin d → ℕ) × (Fin d →₀ ℕ) ↦
      (exists_vectorSchwartzDerivativeSeminorm (q a.1) (hq.continuous_seminorm a.1) a.2.1
        (MvPolynomial.monomial a.2.2 1)).choose) := by
  classical
  let S := vectorSchwartzSubmodule d E
  let P : SeminormFamily ℂ S (ι × (Fin d → ℕ) × MvPolynomial (Fin d) ℂ) := fun a ↦
    (exists_vectorSchwartzDerivativeSeminorm (q a.1)
      (hq.continuous_seminorm a.1) a.2.1 a.2.2).choose
  let M : SeminormFamily ℂ S (ι × (Fin d → ℕ) × (Fin d →₀ ℕ)) := fun a ↦
    P (a.1, a.2.1, MvPolynomial.monomial a.2.2 1)
  have hP : WithSeminorms P := vectorSchwartzSubmodule_withSeminorms q hq
  change WithSeminorms M
  refine hP.congr ?_ ?_
  · rintro ⟨i, α, b⟩
    exact ⟨{(i, α, MvPolynomial.monomial b 1)}, 1, by
      rw [Seminorm.comp_id, Finset.sup_singleton, one_smul]⟩
  · rintro ⟨i, α, p⟩
    let t := p.support.image (fun b ↦ (i, α, b))
    let C : NNReal := ∑ b ∈ p.support, ‖p.coeff b‖₊
    refine ⟨t, C, fun f ↦ ?_⟩
    obtain ⟨g, hg, _, heq⟩ := (exists_vectorSchwartzDerivativeSeminorm (q i)
      (hq.continuous_seminorm i) α p).choose_spec f
    change P (i, α, p) f ≤ (C : ℝ) * (t.sup M) f
    rw [show P (i, α, p) f = _ from heq]
    apply ciSup_le
    intro x
    let v (b : Fin d →₀ ℕ) := (MvPolynomial.monomial b (1 : ℂ)).eval (fun j ↦ (x j : ℂ))
    have hweight : p.eval (fun j ↦ (x j : ℂ)) = ∑ b ∈ p.support, p.coeff b * v b := by
      calc
        _ = (∑ b ∈ p.support, MvPolynomial.monomial b (p.coeff b)).eval
              (fun j ↦ (x j : ℂ)) :=
          congrArg (MvPolynomial.eval (fun j ↦ (x j : ℂ))) p.as_sum
        _ = _ := by simp only [v, map_sum, MvPolynomial.eval_monomial, one_mul]
    rw [hweight, Finset.sum_smul]
    calc
      _ ≤ ∑ b ∈ p.support, q i ((p.coeff b * v b) • g x) :=
        Finset.le_sum_of_subadditive (q i) (map_zero _).le (map_add_le_add _) _ _
      _ ≤ ∑ b ∈ p.support, ‖p.coeff b‖ * (t.sup M) f := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        rw [mul_smul, map_smul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        obtain ⟨hbounded, hmono⟩ := vectorSchwartzDerivativeSeminorm_eq_of_partial
          (q i) (hq.continuous_seminorm i) α (MvPolynomial.monomial b 1) f hg
        have hx : q i (v b • g x) ≤ M (i, α, b) f := by
          change q i (v b • g x) ≤
            (exists_vectorSchwartzDerivativeSeminorm (q i) (hq.continuous_seminorm i) α
              (MvPolynomial.monomial b 1)).choose f
          rw [hmono]
          exact le_ciSup hbounded x
        exact hx.trans (Seminorm.le_finset_sup_apply (Finset.mem_image_of_mem _ hb))
      _ = _ := by simp only [C, NNReal.coe_sum, coe_nnNorm, Finset.sum_mul]

/-- Paper: Remark C.5.1.28, p. 961. The topology testing all derivatives on the torus
is locally convex. -/
theorem vectorPeriodicSmoothSubmodule_uniformValue_polynormable :
    PolynormableSpace ℂ (vectorPeriodicSmoothSubmodule d E) := by
  exact (vectorPeriodicSmoothSubmodule_withSeminorms _
    (PolynormableSpace.withSeminorms ℂ E)).toPolynormableSpace

/-- Paper: Remark C.5.1.28, p. 961. The topology testing all polynomially weighted
derivatives on Euclidean space is locally convex. -/
theorem vectorSchwartzSubmodule_uniformValue_polynormable :
    PolynormableSpace ℂ (vectorSchwartzSubmodule d E) := by
  exact (vectorSchwartzSubmodule_withSeminorms _
    (PolynormableSpace.withSeminorms ℂ E)).toPolynormableSpace

/-- Paper: Remark C.5.1.29, p. 961. Periodicity of every scalar evaluation forces
periodicity of the vector-valued function on the cover. -/
theorem periodic_of_mem_weakPeriodicSmoothSubmodule {f : V → E}
    (hf : f ∈ weakPeriodicSmoothSubmodule d E) (n : Fin d → ℤ) : Periodic f (eucInt n) := by
  have : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
  intro x
  exact SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦
    ((mem_weakPeriodicSmoothSubmodule_iff f).mp hf φ).2 n x

attribute [instance] vectorPeriodicSmoothSubmodule_uniformValue_polynormable
  vectorSchwartzSubmodule_uniformValue_polynormable

/-- Paper: Definition C.5.1.26, p. 960. The periodic smooth derivative topology
separates functions. -/
instance vectorPeriodicSmooth_t2Space : T2Space (vectorPeriodicSmoothSubmodule d E) :=
  uniformValueTopology_t2Space _ {univ} {1} (sUnion_singleton univ) (mem_singleton 1)

/-- Paper: Remark C.5.1.28, p. 961. Addition and negation are continuous
in the periodic smooth derivative topology. -/
instance vectorPeriodicSmooth_isTopologicalAddGroup : IsTopologicalAddGroup (vectorPeriodicSmoothSubmodule d E) :=
  PolynormableSpace.isTopologicalAddGroup ℂ _

/-- Paper: Theorem C.5.1.30, p. 962. Cauchy filters in the periodic smooth space
use the additive uniformity of the derivative topology. -/
instance vectorPeriodicSmooth_uniformSpace : UniformSpace (vectorPeriodicSmoothSubmodule d E) :=
  IsTopologicalAddGroup.rightUniformSpace _

/-- Paper: Theorem C.5.1.30, p. 962. The additive uniformity makes the function space
a uniform additive group. -/
instance vectorPeriodicSmooth_isUniformAddGroup : IsUniformAddGroup (vectorPeriodicSmoothSubmodule d E) :=
  isUniformAddGroup_of_addCommGroup

/-- Paper: Definition C.5.1.26, p. 960. The Schwartz derivative topology
separates functions. -/
instance vectorSchwartz_t2Space : T2Space (vectorSchwartzSubmodule d E) :=
  uniformValueTopology_t2Space _ {univ} univ (sUnion_singleton univ) (mem_univ 1)

/-- Paper: Remark C.5.1.28, p. 961. Addition and negation are continuous
in the Schwartz derivative topology. -/
instance vectorSchwartz_isTopologicalAddGroup : IsTopologicalAddGroup (vectorSchwartzSubmodule d E) :=
  PolynormableSpace.isTopologicalAddGroup ℂ _

/-- Paper: Theorem C.5.1.30, p. 962. Cauchy filters in the Schwartz space
use the additive uniformity of the derivative topology. -/
instance vectorSchwartz_uniformSpace : UniformSpace (vectorSchwartzSubmodule d E) :=
  IsTopologicalAddGroup.rightUniformSpace _

/-- Paper: Theorem C.5.1.30, p. 962. The additive uniformity makes the function space
a uniform additive group. -/
instance vectorSchwartz_isUniformAddGroup : IsUniformAddGroup (vectorSchwartzSubmodule d E) :=
  isUniformAddGroup_of_addCommGroup

section SmoothCompleteness

/-- Evaluation at a point tested by the derivative topology is continuous. -/
private theorem continuousAt_smooth_eval_zero (S : Submodule ℂ (V → E)) [TopologicalSpace S]
    (regions : Set (Set V)) (weights : Set (MvPolynomial (Fin d) ℂ))
    (htop : (inferInstance : TopologicalSpace S) = uniformValueTopology S regions weights)
    (hone : 1 ∈ weights) {K : Set V} (hK : K ∈ regions) {x : V} (hx : x ∈ K) :
    ContinuousAt (fun f : S ↦ f.val x) 0 := by
  let q := fun p : {q : Seminorm ℂ E // Continuous q} ↦ p.val
  have hq : WithSeminorms q := PolynormableSpace.withSeminorms ℂ E
  have htest := (tendsto_uniformValueTopology_zero_iff S regions weights (𝓝 (0 : S)) id).mp
    (by rw [← htop]; exact tendsto_id)
  change Tendsto (fun f : S ↦ f.val x) (𝓝 0) (𝓝 (0 : E))
  apply (hq.tendsto_nhds _ 0).mpr
  intro i ε hε
  let A : Set (StrongDual ℂ E) := {φ | ∀ y, ‖φ y‖ ≤ q i y}
  have hA : EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0 := by
    rw [Metric.equicontinuousAt_iff_right]
    intro δ hδ
    filter_upwards [(q i).ball_mem_nhds (hq.continuous_seminorm i) hδ] with y hy φ
    simpa only [map_zero, dist_zero_left] using (φ.property y).trans_lt ((q i).mem_ball_zero.mp hy)
  filter_upwards [htest 0 K hK 1 hone A hA ε hε] with f hf
  obtain ⟨φ, hφ, heq⟩ := exists_dual_norm_eq_seminorm (q i) (hq.continuous_seminorm i) (f.val x)
  simpa only [sub_zero, scalarMultiPartial_zero, map_one, one_mul, id_eq, Function.comp_apply, heq]
    using hf x hx φ hφ

/-- A Cauchy filter for the derivative topology is uniformly Cauchy in each scalar test. -/
private theorem cauchy_map_scalarDerivativeTest (S : Submodule ℂ (V → E)) [u : UniformSpace S]
    [IsUniformAddGroup S] (weights : Set (MvPolynomial (Fin d) ℂ))
    (htop : u.toTopologicalSpace = uniformValueTopology S {univ} weights)
    (hs : ∀ (f : S) (φ : StrongDual ℂ E), ContDiff ℝ ∞ (φ ∘ f.val)) {l : Filter S} (hl : Cauchy l)
    (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ) (hp : p ∈ weights)
    (A : Set (StrongDual ℂ E)) (hA : EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0) :
    Cauchy (l.map fun f : S ↦ (UniformFun.ofFun fun z : V × A ↦
      p.eval (fun i ↦ (z.1 i : ℂ)) * scalarMultiPartial α (z.2.val ∘ f.val) z.1)) := by
  have : l.NeBot := hl.1
  rw [cauchy_map_iff', (UniformFun.hasBasis_uniformity_of_basis (V × A) ℂ
    Metric.uniformity_basis_dist).tendsto_right_iff]
  have hsub := (IsUniformAddGroup.cauchy_iff_tendsto l).mp hl |>.2
  rw [htop] at hsub
  have htest := (tendsto_uniformValueTopology_zero_iff S {univ} weights _ _).mp hsub
  intro ε hε
  filter_upwards [htest α univ (mem_singleton _) p hp A hA ε hε] with fg hfg z
  change dist (p.eval (fun i ↦ (z.1 i : ℂ)) * scalarMultiPartial α (z.2.val ∘ fg.1.val) z.1)
    (p.eval (fun i ↦ (z.1 i : ℂ)) * scalarMultiPartial α (z.2.val ∘ fg.2.val) z.1) < ε
  rw [dist_comm, scalarDerivativeTest_dist S hs α p fg.1 fg.2 z.1 z.2.val]
  exact hfg z.1 (mem_univ _) z.2 z.2.property

/-- If all ordered coordinate derivatives of smooth functions have uniform limits,
those limits are the coordinate derivatives of a smooth function. -/
private theorem smooth_of_uniform_coordinate_limits {I : Type*} {l : Filter I} [l.NeBot]
    {f : I → V → ℂ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {g : List (Fin d) → V → ℂ}
    (hg : ∀ L, TendstoUniformly (fun j ↦ L.foldl scalarCoordinatePartial (f j)) (g L) l) :
    ContDiff ℝ ∞ (g []) ∧ ∀ L, g L = L.foldl scalarCoordinatePartial (g []) := by
  have hfun (j : I) (L : List (Fin d)) : ContDiff ℝ ∞ (L.foldl scalarCoordinatePartial (f j)) := by
    induction L using List.reverseRecOn with
    | nil => exact hf j
    | append_singleton L i ih =>
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using contDiff_coordPartial ih i
  have hcont (L : List (Fin d)) : Continuous (g L) :=
    (hg L).continuous (Eventually.of_forall fun j ↦ (hfun j L).continuous).frequently
  have hline (L : List (Fin d)) (i : Fin d) (x : V) :
      HasLineDerivAt ℝ (g L) (g (L ++ [i]) x) x (EuclideanSpace.single i 1) := by
    let v : V := EuclideanSpace.single i 1
    let line (t : ℝ) := x + t • v
    have hD (j : I) (t : ℝ) : HasDerivAt (fun s ↦ L.foldl scalarCoordinatePartial (f j) (line s))
        ((L ++ [i]).foldl scalarCoordinatePartial (f j) (line t)) t := by
      have hdiff := (hfun j L).differentiable (by simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        scalarCoordinatePartial_eq_fderiv hdiff]
      apply (hdiff (line t)).hasFDerivAt.comp_hasDerivAt t
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have h := hasDerivAt_of_tendstoUniformly ((hg (L ++ [i])).comp line)
      (Eventually.of_forall hD) (fun t ↦ (hg L).tendsto_at (line t)) 0
    simpa only [HasLineDerivAt, Function.comp_apply, line, zero_smul, add_zero] using h
  have hs (m : ℕ) (L : List (Fin d)) : ContDiff ℝ m (g L) := by
    induction m generalizing L with
    | zero => simpa only [Nat.cast_zero, contDiff_zero] using hcont L
    | succ m ih =>
      have hF (x : V) : HasFDerivAt (g L)
          (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g (L ++ [i]) x)) x :=
        hasFDerivAt_of_continuous_coordinate_derivatives (fun i ↦ g (L ++ [i]))
          (fun i ↦ Eventually.of_forall (hline L i)) (fun i ↦ (hcont _).continuousAt)
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hF x).differentiableAt, by simp, ?_⟩
      have heq : fderiv ℝ (g L) = fun x ↦
          ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g (L ++ [i]) x) :=
        funext fun x ↦ (hF x).fderiv
      rw [heq]
      exact ContDiff.sum fun i _ ↦
        (ContinuousLinearMap.smulRightL ℝ V ℂ (EuclideanSpace.proj i)).contDiff.comp (ih _)
  refine ⟨contDiff_infty.mpr fun m ↦ hs m [], fun L ↦ ?_⟩
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L i ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    exact funext fun x ↦ (hline L i x).lineDeriv.symm

/-- A scalar weighted test converges uniformly if its pointwise limit is known.
The Cauchy property is simultaneous in the point and in the functional. -/
private theorem tendstoUniformly_scalarDerivativeTest {I X : Type*} {l : Filter I} [l.NeBot]
    {f : I → X → ℂ} {g : X → ℂ} (hc : Cauchy (l.map (UniformFun.ofFun ∘ f)))
    (hg : ∀ x, Tendsto (fun j ↦ f j x) l (𝓝 (g x))) : TendstoUniformly f g l := by
  obtain ⟨a, ha⟩ := CompleteSpace.complete hc
  have hu := UniformFun.tendsto_iff_tendstoUniformly.mp (show Tendsto _ l (𝓝 a) from ha)
  have h : UniformFun.toFun a = g := funext fun x ↦ tendsto_nhds_unique (hu.tendsto_at x) (hg x)
  exact h ▸ hu

/-- A Cauchy filter with pointwise limits in the range has smooth scalar limits.
If the limit satisfies the extra carrier conditions, it is the limit in the full derivative topology. -/
private theorem exists_tendsto_smooth_of_cauchy (S : Submodule ℂ (V → E)) [u : UniformSpace S]
    [IsUniformAddGroup S] (weights : Set (MvPolynomial (Fin d) ℂ))
    (htop : u.toTopologicalSpace = uniformValueTopology S {univ} weights) (hone : 1 ∈ weights)
    (hs : ∀ (f : S) (φ : StrongDual ℂ E), ContDiff ℝ ∞ (φ ∘ f.val))
    {l : Filter S} (hl : Cauchy l) {g : V → E}
    (hg : ∀ x, Tendsto (fun f : S ↦ f.val x) l (𝓝 (g x)))
    (hmem : (∀ φ : StrongDual ℂ E, ContDiff ℝ ∞ (φ ∘ g)) →
      (∀ (φ : StrongDual ℂ E) (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ), p ∈ weights →
        TendstoUniformly
          (fun (f : S) x ↦ p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ f.val) x)
          (fun x ↦ p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (φ ∘ g) x) l) → g ∈ S) :
    ∃ f : S, l ≤ @nhds S u.toTopologicalSpace f := by
  have : l.NeBot := hl.1
  have hc := cauchy_map_scalarDerivativeTest S weights htop hs hl
  have hscalar (φ : StrongDual ℂ E) : ContDiff ℝ ∞ (φ ∘ g) ∧
      ∀ α, TendstoUniformly (fun f : S ↦ scalarMultiPartial α (φ ∘ f.val))
        (scalarMultiPartial α (φ ∘ g)) l := by
    let A : Set (StrongDual ℂ E) := {φ}
    have hA : EquicontinuousAt (fun ψ : A ↦ (ψ.val : E → ℂ)) 0 :=
      equicontinuousAt_finite.mpr fun ψ ↦ ψ.val.continuous.continuousAt
    have hlim (α : Fin d → ℕ) : ∃ a : V → ℂ,
        TendstoUniformly (fun f : S ↦ scalarMultiPartial α (φ ∘ f.val)) a l := by
      obtain ⟨a, ha⟩ := CompleteSpace.complete (hc α 1 hone A hA)
      have hu := UniformFun.tendsto_iff_tendstoUniformly.mp (show Tendsto _ l (𝓝 a) from ha)
      refine ⟨fun x ↦ UniformFun.toFun a (x, ⟨φ, mem_singleton φ⟩), ?_⟩
      simpa only [Function.comp_def, UniformFun.toFun_ofFun, map_one, one_mul] using
        hu.comp (fun x : V ↦ (x, (⟨φ, mem_singleton φ⟩ : A)))
    choose a ha using hlim
    let b (L : List (Fin d)) := a (fun i ↦ L.count i)
    have hb (L : List (Fin d)) :
        TendstoUniformly (fun f : S ↦ L.foldl scalarCoordinatePartial (φ ∘ f.val)) (b L) l := by
      have heq (f : S) : L.foldl scalarCoordinatePartial (φ ∘ f.val) =
          scalarMultiPartial (fun i ↦ L.count i) (φ ∘ f.val) :=
        foldl_coordPartial_eq_of_perm (perm_grouped_coordinates L) (hs f φ)
      simp only [heq]
      exact ha _
    obtain ⟨hbSmooth, hbEq⟩ := smooth_of_uniform_coordinate_limits (fun f ↦ hs f φ) hb
    have hzero : b [] = φ ∘ g := funext fun x ↦
      tendsto_nhds_unique ((hb []).tendsto_at x) ((φ.continuous.tendsto (g x)).comp (hg x))
    refine ⟨hzero ▸ hbSmooth, fun α ↦ ?_⟩
    let L := (List.finRange d).flatMap fun i ↦ List.replicate (α i) i
    change TendstoUniformly (fun f : S ↦ L.foldl scalarCoordinatePartial (φ ∘ f.val))
      (L.foldl scalarCoordinatePartial (φ ∘ g)) l
    rw [← hzero, ← hbEq L]
    exact hb L
  have htests (α : Fin d → ℕ) (p : MvPolynomial (Fin d) ℂ) (hp : p ∈ weights)
      (A : Set (StrongDual ℂ E)) (hA : EquicontinuousAt (fun φ : A ↦ (φ.val : E → ℂ)) 0) :
      TendstoUniformly (fun (f : S) (z : V × A) ↦
        p.eval (fun i ↦ (z.1 i : ℂ)) * scalarMultiPartial α (z.2.val ∘ f.val) z.1)
        (fun z ↦ p.eval (fun i ↦ (z.1 i : ℂ)) * scalarMultiPartial α (z.2.val ∘ g) z.1) l := by
    apply tendstoUniformly_scalarDerivativeTest (hc α p hp A hA)
    intro z
    exact tendsto_const_nhds.mul (((hscalar z.2.val).2 α).tendsto_at z.1)
  have hgS := hmem (fun φ ↦ (hscalar φ).1) fun φ α p hp ↦ by
    let A : Set (StrongDual ℂ E) := {φ}
    have hA : EquicontinuousAt (fun ψ : A ↦ (ψ.val : E → ℂ)) 0 :=
      equicontinuousAt_finite.mpr fun ψ ↦ ψ.val.continuous.continuousAt
    exact (htests α p hp A hA).comp (fun x : V ↦ (x, (⟨φ, mem_singleton φ⟩ : A)))
  refine ⟨⟨g, hgS⟩, ?_⟩
  change Tendsto id l (@nhds S u.toTopologicalSpace ⟨g, hgS⟩)
  rw [htop, tendsto_uniformValueTopology_iff]
  intro α K _ p hp A hA ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (htests α p hp A hA) ε hε] with f hf x _ φ hφ
  exact hf (x, ⟨φ, hφ⟩)

/-- Pointwise limits of a Cauchy filter are supplied by quasi-completeness when the
filter is supported on a bounded set, and by completeness for every Cauchy filter. -/
private theorem exists_pointwise_tendsto_of_cauchy (S : Submodule ℂ (V → E)) [u : UniformSpace S]
    [IsUniformAddGroup S] (weights : Set (MvPolynomial (Fin d) ℂ))
    (htop : u.toTopologicalSpace = uniformValueTopology S {univ} weights) (hone : 1 ∈ weights)
    {l : Filter S} (hl : Cauchy l) :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    (CompleteSpace E ∨ (QuasiCompleteSpace ℂ E ∧
      ∃ s : Set S, @IsVonNBounded ℂ S _ _ _ u.toTopologicalSpace s ∧ l ≤ 𝓟 s)) →
    ∃ g : V → E, ∀ x, Tendsto (fun f : S ↦ f.val x) l (𝓝 (g x)) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : TopologicalSpace S := u.toTopologicalSpace
  intro hE
  have h (x : V) : ∃ y : E, Tendsto (fun f : S ↦ f.val x) l (𝓝 y) := by
    let L : S →ₗ[ℂ] E := (LinearMap.proj x).comp S.subtype
    have hL := continuousAt_smooth_eval_zero S {univ} weights htop hone (mem_singleton univ)
      (mem_univ x)
    have hU : UniformContinuous L := uniformContinuous_of_continuousAt_zero L hL
    have hc := hl.map hU
    rcases hE with hcomplete | ⟨hqc, s, hs, hls⟩
    · exact CompleteSpace.complete hc
    · let L' : S →L[ℂ] E := ⟨L, hU.continuous⟩
      have hb := (@Bornology.IsVonNBounded.image S E ℂ ℂ _ _ _ _ _ _
        u.toTopologicalSpace _ _ _ _ s hs L').closure
      have hm : l.map L ≤ 𝓟 (closure (L' '' s)) := by
        rw [le_principal_iff]
        exact mem_map.mpr (mem_of_superset (le_principal_iff.mp hls)
          fun f hf ↦ subset_closure (mem_image_of_mem L' hf))
      obtain ⟨y, _, hy⟩ := hqc.quasiComplete hb isClosed_closure _ hc hm
      exact ⟨y, hy⟩
  exact ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec⟩

/-- The pointwise limit of a periodic Cauchy filter is periodic, so the scalar
smoothness of the limit is enough to apply the strong/weak comparison. -/
private theorem exists_tendsto_periodicSmooth_of_cauchy
    (hqc : letI := IsTopologicalAddGroup.rightUniformSpace E; QuasiCompleteSpace ℂ E)
    {l : Filter (vectorPeriodicSmoothSubmodule d E)} (hl : Cauchy l) {g : V → E}
    (hg : ∀ x, Tendsto (fun f : vectorPeriodicSmoothSubmodule d E ↦ f.val x) l (𝓝 (g x))) :
    ∃ f : vectorPeriodicSmoothSubmodule d E, l ≤ 𝓝 f := by
  have : l.NeBot := hl.1
  refine exists_tendsto_smooth_of_cauchy (vectorPeriodicSmoothSubmodule d E) {1} rfl (mem_singleton 1)
    (fun f ↦ scalar_smooth_of_mem_euclideanSmoothSubmodule (Submodule.mem_inf.mp f.property).1)
    hl hg (fun hs _ ↦ ?_)
  rw [vectorPeriodicSmoothSubmodule_eq_weak (d := d) hqc]
  apply (mem_weakPeriodicSmoothSubmodule_iff g).mpr
  refine fun φ ↦ ⟨hs φ, fun n x ↦ congrArg φ ?_⟩
  have hperiod (f : vectorPeriodicSmoothSubmodule d E) : f.val (x + eucInt n) = f.val x := by
    have hf := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp f.property).2 n
    have hx := (Submodule.mem_iInf _).mp hf x
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero] using hx
  exact tendsto_nhds_unique (hg (x + eucInt n)) ((hg x).congr fun f ↦ (hperiod f).symm)

end SmoothCompleteness

/-- Paper: Theorem C.5.1.30(1), p. 962. The torus function space inherits
quasi-completeness from its range for the additive uniformity of the derivative topology. -/
theorem vectorPeriodicSmoothSubmodule_quasiComplete :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → QuasiCompleteSpace ℂ (vectorPeriodicSmoothSubmodule d E) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hqc
  constructor
  intro s hs hclosed l hl hls
  have : l.NeBot := hl.1
  obtain ⟨g, hg⟩ := exists_pointwise_tendsto_of_cauchy
    (vectorPeriodicSmoothSubmodule d E) {1} rfl (mem_singleton 1) hl
    (Or.inr ⟨hqc, s, hs, hls⟩)
  obtain ⟨f, hf⟩ := exists_tendsto_periodicSmooth_of_cauchy hqc hl hg
  exact ⟨f, hclosed.mem_of_tendsto hf (le_principal_iff.mp hls), hf⟩

/-- Paper: Theorem C.5.1.30(2), p. 962. The torus function space inherits
completeness from its range for the additive uniformity of the derivative topology. -/
theorem vectorPeriodicSmoothSubmodule_complete :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    CompleteSpace E → CompleteSpace (vectorPeriodicSmoothSubmodule d E) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hE
  have hqc : QuasiCompleteSpace ℂ E := inferInstance
  constructor
  intro l hl
  obtain ⟨g, hg⟩ := exists_pointwise_tendsto_of_cauchy
    (vectorPeriodicSmoothSubmodule d E) {1} rfl (mem_singleton 1) hl (Or.inl hE)
  exact exists_tendsto_periodicSmooth_of_cauchy hqc hl hg

section CountableSeminorms

/-- A countable neighborhood basis at zero selects a fundamental sequence of seminorms. -/
private theorem exists_nat_withSeminorms [FirstCountableTopology E] :
    ∃ q : SeminormFamily ℂ E ℕ, WithSeminorms q := by
  let p := fun q : {q : Seminorm ℂ E // Continuous q} ↦ q.val
  have hp : WithSeminorms p := PolynormableSpace.withSeminorms ℂ E
  obtain ⟨s, hs, hb⟩ := hp.hasBasis_zero_ball.exists_antitone_subbasis
  let q : SeminormFamily ℂ E ℕ := fun n ↦ (s n).1.sup p
  refine ⟨q, (q.withSeminorms_iff_nhds_eq_iInf).mpr (le_antisymm ?_ ?_)⟩
  · refine le_iInf fun n ↦ tendsto_iff_comap.mp ?_
    exact (hp.continuous_finsetSup_seminorm (s n).1).tendsto' 0 0 (map_zero _)
  · refine hb.1.ge_iff.mpr fun n _ ↦ Filter.mem_iInf_of_mem n ?_
    exact ⟨Metric.ball 0 (s n).2, Metric.ball_mem_nhds 0 (hs n),
      (q n).ball_zero_eq_preimage_ball.symm.subset⟩

end CountableSeminorms

/-- Paper: Theorem C.5.1.30(3), p. 962. The torus function space with Fréchet
range is Fréchet in its derivative topology. -/
theorem vectorPeriodicSmoothSubmodule_isFrechetTVS (hE : IsFrechetTVS E) :
    IsFrechetTVS (vectorPeriodicSmoothSubmodule d E) := by
  have : TopologicalSpace.MetrizableSpace E := hE.2.2.1
  obtain ⟨q, hq⟩ := exists_nat_withSeminorms (E := E)
  have : FirstCountableTopology (vectorPeriodicSmoothSubmodule d E) :=
    (vectorPeriodicSmoothSubmodule_withSeminorms (d := d) q hq).firstCountableTopology
  have := IsUniformAddGroup.uniformity_countably_generated (α := vectorPeriodicSmoothSubmodule d E)
  exact ⟨inferInstance, inferInstance, UniformSpace.metrizableSpace,
    vectorPeriodicSmoothSubmodule_complete hE.2.2.2⟩

/-- A uniform limit of weighted scalar derivatives is bounded because it is within
one unit, uniformly in the point, of a bounded weighted derivative from the filter. -/
private theorem exists_tendsto_vectorSchwartz_of_cauchy
    (hqc : letI := IsTopologicalAddGroup.rightUniformSpace E; QuasiCompleteSpace ℂ E)
    {l : Filter (vectorSchwartzSubmodule d E)} (hl : Cauchy l) {g : V → E}
    (hg : ∀ x, Tendsto (fun f : vectorSchwartzSubmodule d E ↦ f.val x) l (𝓝 (g x))) :
    ∃ f : vectorSchwartzSubmodule d E, l ≤ 𝓝 f := by
  have : l.NeBot := hl.1
  refine exists_tendsto_smooth_of_cauchy (vectorSchwartzSubmodule d E) univ rfl (mem_univ 1)
    (fun f ↦ scalar_smooth_of_mem_euclideanSmoothSubmodule (Submodule.mem_inf.mp f.property).1)
    hl hg (fun hs hu ↦ ?_)
  have heq := vectorSchwartzSubmodule_eq_weak (d := d) hqc
  rw [heq, weakSchwartzSubmodule, Submodule.mem_iInf]
  intro φ
  change φ ∘ g ∈ vectorSchwartzSubmodule d ℂ
  apply Submodule.mem_inf.mpr
  refine ⟨?_, ?_⟩
  · rw [euclideanSmoothSubmodule, Submodule.mem_iInf]
    intro m
    exact vectorContDiffOrderOn_of_scalar isOpen_univ _ m
      (fun ψ ↦ ((ψ.restrictScalars ℝ).contDiff.comp (hs φ)).of_le (by simp) |>.contDiffOn) (by
        rw [IsUniformAddGroup.rightUniformSpace_eq (G := ℂ)]
        infer_instance)
  · intro α p
    refine ⟨scalarMultiPartial α (φ ∘ g), hasPartials_foldl_coordPartial _ (hs φ), ?_⟩
    obtain ⟨f, hf⟩ := (Metric.tendstoUniformly_iff.mp (hu φ α p (mem_univ p)) 1 one_pos).exists
    have hfWeak : f.val ∈ weakSchwartzSubmodule d E := by
      rw [← heq]
      exact f.property
    have hfφ : φ ∘ f.val ∈ vectorSchwartzSubmodule d ℂ :=
      (Submodule.mem_iInf _).mp hfWeak φ
    obtain ⟨v, hv, hb⟩ := (Submodule.mem_inf.mp hfφ).2 α p
    have hvEq := scalarMultiPartial_eq_of_hasVectorMultiPartial α
      (scalar_smooth_of_mem_euclideanSmoothSubmodule (Submodule.mem_inf.mp hfφ).1
        (ContinuousLinearMap.id ℂ ℂ)) hv
    obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp hb
    refine (NormedSpace.isVonNBounded_iff' ℂ).mpr ⟨C + 1, ?_⟩
    rintro _ ⟨x, rfl⟩
    let w := p.eval (fun i ↦ (x i : ℂ))
    let a := w • scalarMultiPartial α (φ ∘ f.val) x
    let b := w • scalarMultiPartial α (φ ∘ g) x
    have ha : ‖a‖ ≤ C := by
      have hvEq' : scalarMultiPartial α (φ ∘ f.val) = v := hvEq
      change ‖w • scalarMultiPartial α (φ ∘ f.val) x‖ ≤ C
      rw [hvEq']
      exact hC _ (mem_range_self x)
    have hab : dist b a ≤ 1 := (hf x).le
    rw [dist_comm, dist_eq_norm] at hab
    exact (norm_le_norm_add_norm_sub a b).trans (add_le_add ha hab)

/-- Paper: Theorem C.5.1.30(1), p. 962. The Euclidean Schwartz function space inherits
quasi-completeness from its range for the additive uniformity of the derivative topology. -/
theorem vectorSchwartzSubmodule_quasiComplete :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    QuasiCompleteSpace ℂ E → QuasiCompleteSpace ℂ (vectorSchwartzSubmodule d E) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hqc
  constructor
  intro s hs hclosed l hl hls
  have : l.NeBot := hl.1
  obtain ⟨g, hg⟩ := exists_pointwise_tendsto_of_cauchy
    (vectorSchwartzSubmodule d E) univ rfl (mem_univ 1) hl (Or.inr ⟨hqc, s, hs, hls⟩)
  obtain ⟨f, hf⟩ := exists_tendsto_vectorSchwartz_of_cauchy hqc hl hg
  exact ⟨f, hclosed.mem_of_tendsto hf (le_principal_iff.mp hls), hf⟩

/-- Paper: Theorem C.5.1.30(2), p. 962. The Euclidean Schwartz function space inherits
completeness from its range for the additive uniformity of the derivative topology. -/
theorem vectorSchwartzSubmodule_complete :
    letI := IsTopologicalAddGroup.rightUniformSpace E
    CompleteSpace E → CompleteSpace (vectorSchwartzSubmodule d E) := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  intro hE
  have hqc : QuasiCompleteSpace ℂ E := inferInstance
  constructor
  intro l hl
  obtain ⟨g, hg⟩ := exists_pointwise_tendsto_of_cauchy
    (vectorSchwartzSubmodule d E) univ rfl (mem_univ 1) hl (Or.inl hE)
  exact exists_tendsto_vectorSchwartz_of_cauchy hqc hl hg

/-- Paper: Theorem C.5.1.30(3), p. 962. The Euclidean Schwartz function space with Fréchet
range is Fréchet in its derivative topology. -/
theorem vectorSchwartzSubmodule_isFrechetTVS (hE : IsFrechetTVS E) :
    IsFrechetTVS (vectorSchwartzSubmodule d E) := by
  have : TopologicalSpace.MetrizableSpace E := hE.2.2.1
  obtain ⟨q, hq⟩ := exists_nat_withSeminorms (E := E)
  have : Countable (Fin d →₀ ℕ) :=
    Function.Injective.countable (f := fun p : Fin d →₀ ℕ ↦ (p : Fin d → ℕ))
      (fun _ _ h ↦ Finsupp.ext (congrFun h))
  have : FirstCountableTopology (vectorSchwartzSubmodule d E) :=
    (vectorSchwartzSubmodule_withSeminorms_monomial (d := d) q hq).firstCountableTopology
  have := IsUniformAddGroup.uniformity_countably_generated (α := vectorSchwartzSubmodule d E)
  exact ⟨inferInstance, inferInstance, UniformSpace.metrizableSpace,
    vectorSchwartzSubmodule_complete hE.2.2.2⟩

section Currying

/-- Paper: Theorem C.5.1.30(4), p. 962. The unrestricted smooth scalar functions
are exactly the ordinary smooth functions on Euclidean space. -/
theorem mem_euclideanSmoothSubmodule_complex_iff (f : V → ℂ) :
    f ∈ euclideanSmoothSubmodule d ℂ ↔ ContDiff ℝ ∞ f := by
  rw [euclideanSmoothSubmodule, Submodule.mem_iInf]
  refine ⟨fun h ↦ contDiff_infty.mpr fun m ↦ contDiff_of_vectorContDiffOrderOn_complex (h m),
    fun hf m ↦ ?_⟩
  exact vectorContDiffOrderOn_of_scalar isOpen_univ f m
    (fun φ ↦ ((φ.restrictScalars ℝ).contDiff.comp hf).contDiffOn.of_le (by simp)) (by
      rw [IsUniformAddGroup.rightUniformSpace_eq (G := ℂ)]
      infer_instance)

/-- Paper: Theorem C.5.1.30(4), p. 962. On the scalar smooth functions used as the
inner range of currying, each derivative is tested uniformly on every compact subset. -/
instance euclideanSmoothScalarTopology (n : ℕ) :
    TopologicalSpace (euclideanSmoothSubmodule n ℂ) :=
  uniformValueTopology _ {K | IsCompact K} {1}

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Successive coordinate differentiation preserves scalar smoothness. -/
private theorem contDiff_foldl_coordPartial {n : ℕ} (L : List (Fin n)) {f : 𝔼[n] → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (L.foldl scalarCoordinatePartial f) := by
  induction L generalizing f with
  | nil => exact hf
  | cons i L ih => exact ih (contDiff_coordPartial hf i)

/-- Scalar differentiation commutes with a continuous complex-linear functional. -/
private theorem scalarMultiPartial_comp_dual (α : Fin d → ℕ) (φ : StrongDual ℂ ℂ)
    {f : V → ℂ} (hf : ContDiff ℝ ∞ f) :
    scalarMultiPartial α (φ ∘ f) = φ ∘ scalarMultiPartial α f :=
  scalarMultiPartial_eq_of_hasVectorMultiPartial α ((φ.restrictScalars ℝ).contDiff.comp hf)
    (hasPartials_eval φ _ (hasPartials_foldl_coordPartial _ hf))

/-- In a scalar-valued space, the scalar-test topology is generated by the suprema
of weighted absolute partial derivatives on the test regions. -/
private theorem exists_scalar_derivative_seminorms (S : Submodule ℂ (V → ℂ))
    (regions : Set (Set V)) (weights : Set (MvPolynomial (Fin d) ℂ))
    (hs : ∀ f : S, ContDiff ℝ ∞ f.val)
    (hb : ∀ (f : S) (α : Fin d → ℕ) (K : regions) (p : weights), BddAbove
      (range fun x : K.val ↦ ‖p.val.eval (fun i ↦ (x.val i : ℂ)) * scalarMultiPartial α f.val x‖)) :
    ∃ q : SeminormFamily ℂ S ((Fin d → ℕ) × regions × weights),
      WithSeminorms (topology := uniformValueTopology S regions weights) q ∧
      ∀ (f : S) (α : Fin d → ℕ) (K : regions) (p : weights),
        (∀ x ∈ K.val, ‖p.val.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α f.val x‖ ≤ q (α, K, p) f) ∧
        ∀ C : ℝ, 0 ≤ C →
          (∀ x ∈ K.val, ‖p.val.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α f.val x‖ ≤ C) →
          q (α, K, p) f ≤ C := by
  let idC := ContinuousLinearMap.id ℂ ℂ
  let A : Set (StrongDual ℂ ℂ) := {idC}
  have hA : EquicontinuousAt (fun φ : A ↦ (φ.val : ℂ → ℂ)) 0 :=
    equicontinuousAt_finite.mpr fun φ ↦ φ.val.continuous.continuousAt
  have hsc (f : S) (φ : StrongDual ℂ ℂ) : ContDiff ℝ ∞ (φ ∘ f.val) :=
    (φ.restrictScalars ℝ).contDiff.comp (hs f)
  let s (α : Fin d → ℕ) (K : regions) (p : weights) (x : K.val) : Seminorm ℂ S :=
    (normSeminorm ℂ ℂ).comp ((LinearMap.proj (x, (⟨idC, mem_singleton idC⟩ : A))).comp
      (scalarDerivativeTestLinear S hsc α p.val K.val A))
  have hs_apply (α : Fin d → ℕ) (K : regions) (p : weights) (x : K.val) (f : S) :
      s α K p x f = ‖p.val.eval (fun i ↦ (x.val i : ℂ)) * scalarMultiPartial α f.val x‖ := rfl
  have hs_bdd (α : Fin d → ℕ) (K : regions) (p : weights) : BddAbove (range (s α K p)) :=
    Seminorm.bddAbove_range_iff.mpr fun f ↦ by simpa only [hs_apply] using hb f α K p
  let q : SeminormFamily ℂ S ((Fin d → ℕ) × regions × weights) :=
    fun a ↦ ⨆ x : a.2.1.val, s a.1 a.2.1 a.2.2 x
  have hlow (f : S) (α : Fin d → ℕ) (K : regions) (p : weights) (x : V) (hx : x ∈ K.val) :
      ‖p.val.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α f.val x‖ ≤ q (α, K, p) f := by
    change _ ≤ (⨆ x : K.val, s α K p x) f
    rw [Seminorm.iSup_apply (hs_bdd α K p)]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp (hs_bdd α K p) f) (⟨x, hx⟩ : K.val)
  have hupp (f : S) (α : Fin d → ℕ) (K : regions) (p : weights) (C : ℝ) (hC : 0 ≤ C)
      (hc : ∀ x ∈ K.val, ‖p.val.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α f.val x‖ ≤ C) :
      q (α, K, p) f ≤ C := by
    change (⨆ x : K.val, s α K p x) f ≤ _
    rw [Seminorm.iSup_apply (hs_bdd α K p)]
    exact Real.iSup_le (fun x ↦ hc x.val x.property) hC
  let : TopologicalSpace S := uniformValueTopology S regions weights
  refine ⟨q, ⟨?_⟩, fun f α K p ↦ ⟨hlow f α K p, hupp f α K p⟩⟩
  refine TopologicalSpace.ext_nhds fun g ↦ eq_of_forall_le_iff fun l ↦ ?_
  have hsem : Tendsto id l (@nhds S q.moduleFilterBasis.topology g) ↔
      ∀ a ε, 0 < ε → ∀ᶠ f in l, q a (f - g) < ε := by
    let : TopologicalSpace S := q.moduleFilterBasis.topology
    have hq : WithSeminorms q := ⟨rfl⟩
    simpa only [id_eq] using hq.tendsto_nhds id g
  rw [← tendsto_id', ← tendsto_id', tendsto_uniformValueTopology_iff S regions weights l id g, hsem]
  simp only [scalarDerivativeTest_dist S hsc, id_eq]
  constructor
  · rintro h ⟨α, K, p⟩ ε hε
    filter_upwards [h α K.val K.property p.val p.property A hA (ε / 2) (half_pos hε)] with f hf
    refine (hupp (f - g) α K p (ε / 2) (half_pos hε).le fun x hx ↦ ?_).trans_lt (half_lt_self hε)
    exact (hf x hx idC (mem_singleton idC)).le
  · intro h α K hK p hp B hB ε hε
    obtain ⟨C, hC, hbound⟩ := ((NormedSpace.equicontinuous_tfae (fun φ : B ↦ φ.val)).out 1 5).mp hB
    let δ := ε / (C + 1)
    have hC' : 0 < C + 1 := by positivity
    filter_upwards [h (α, ⟨K, hK⟩, ⟨p, hp⟩) δ (div_pos hε hC') ] with f hf x hx φ hφ
    rw [scalarMultiPartial_comp_dual α φ (hs (f - g))]
    change ‖(p.eval (fun i ↦ (x i : ℂ))) • φ (scalarMultiPartial α (f - g).val x)‖ < ε
    rw [← map_smul]
    have hlow' := hlow (f - g) α ⟨K, hK⟩ ⟨p, hp⟩ x hx
    calc
      _ ≤ C * ‖p.eval (fun i ↦ (x i : ℂ)) * scalarMultiPartial α (f - g).val x‖ :=
        hbound ⟨φ, hφ⟩ _
      _ ≤ (C + 1) * q (α, ⟨K, hK⟩, ⟨p, hp⟩) (f - g) :=
        (mul_le_mul_of_nonneg_left hlow' hC).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (apply_nonneg ..))
      _ < (C + 1) * δ := mul_lt_mul_of_pos_left hf hC'
      _ = ε := by dsimp [δ]; field_simp

private theorem bddAbove_scalarDerivative_on_compact {n : ℕ} {f : 𝔼[n] → ℂ}
    (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) {K : Set (𝔼[n])} (hK : IsCompact K)
    (p : MvPolynomial (Fin n) ℂ) : BddAbove
    (range fun x : K ↦ ‖p.eval (fun i ↦ (x.val i : ℂ)) * scalarMultiPartial α f x‖) := by
  have hp := (polynomial_hasTemperateGrowth p).1.continuous
  have hα := (contDiff_foldl_coordPartial
    ((List.finRange n).flatMap fun i ↦ List.replicate (α i) i) hf).continuous
  exact (hK.bddAbove_image (hp.mul hα).norm.continuousOn).mono fun a ha ↦ by
    obtain ⟨x, rfl⟩ := ha
    exact mem_image_of_mem _ x.property

/-- Paper: Theorem C.5.1.30(4), p. 962. The compact derivative topology of the
inner smooth scalar function space is locally convex. -/
theorem euclideanSmoothScalar_polynormable (n : ℕ) :
    PolynormableSpace ℂ (euclideanSmoothSubmodule n ℂ) := by
  let S := euclideanSmoothSubmodule n ℂ
  have hs (f : S) := (mem_euclideanSmoothSubmodule_complex_iff f.val).mp f.property
  obtain ⟨q, hq, _⟩ := exists_scalar_derivative_seminorms S {K | IsCompact K} {1} hs
    (fun f α K p ↦ bddAbove_scalarDerivative_on_compact (hs f) α K.property p.val)
  exact hq.toPolynormableSpace

attribute [instance] euclideanSmoothScalar_polynormable

/-- Paper: Theorem C.5.1.30(4), p. 962. The compact derivative topology gives
the inner smooth space its topological additive group structure. -/
instance euclideanSmoothScalar_isTopologicalAddGroup (n : ℕ) :
    IsTopologicalAddGroup (euclideanSmoothSubmodule n ℂ) :=
  PolynormableSpace.isTopologicalAddGroup ℂ _

/-- Paper: Theorem C.5.1.30(4), p. 962. The inner smooth space carries the additive
uniformity of compact convergence of every derivative. -/
instance euclideanSmoothScalar_uniformSpace (n : ℕ) : UniformSpace (euclideanSmoothSubmodule n ℂ) :=
  IsTopologicalAddGroup.rightUniformSpace _

/-- Paper: Theorem C.5.1.30, p. 962. The additive uniformity makes the function space
a uniform additive group. -/
instance euclideanSmoothScalar_isUniformAddGroup (n : ℕ) : IsUniformAddGroup (euclideanSmoothSubmodule n ℂ) :=
  isUniformAddGroup_of_addCommGroup

/-- Paper: Theorem C.5.1.30(4), p. 962. The compact derivative topology of the
inner smooth space is Hausdorff. -/
instance euclideanSmoothScalar_t2Space (n : ℕ) : T2Space (euclideanSmoothSubmodule n ℂ) :=
  uniformValueTopology_t2Space _ {K | IsCompact K} {1}
    (Set.eq_univ_of_forall fun x ↦ ⟨{x}, isCompact_singleton, mem_singleton x⟩) (mem_singleton 1)

private theorem finAddEquivProd_symm_castAdd {m n : ℕ} (x : 𝔼[m]) (y : 𝔼[n]) (i : Fin m) :
    EuclideanSpace.finAddEquivProd.symm (x, y) (Fin.castAdd n i) = x i := by
  simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    ContinuousLinearEquiv.symm_trans_apply, Equiv.piCongrLeft']

private theorem finAddEquivProd_symm_natAdd {m n : ℕ} (x : 𝔼[m]) (y : 𝔼[n]) (j : Fin n) :
    EuclideanSpace.finAddEquivProd.symm (x, y) (Fin.natAdd m j) = y j := by
  simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    ContinuousLinearEquiv.symm_trans_apply, Equiv.piCongrLeft']

/-- Concatenating the coordinate vectors identifies coordinate lines in the two factors. -/
private theorem finAddEquivProd_symm_add_left {m n : ℕ} (x : 𝔼[m]) (y : 𝔼[n]) (i : Fin m) (t : ℝ) :
    EuclideanSpace.finAddEquivProd.symm (x + t • EuclideanSpace.single i 1, y) =
      EuclideanSpace.finAddEquivProd.symm (x, y) + t • EuclideanSpace.single (Fin.castAdd n i) 1 := by
  apply PiLp.ext
  intro j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · simp only [finAddEquivProd_symm_castAdd, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.castAdd_inj]
  · have hj : Fin.natAdd m j ≠ Fin.castAdd n i := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [hj]

private theorem finAddEquivProd_symm_add_right {m n : ℕ} (x : 𝔼[m]) (y : 𝔼[n]) (j : Fin n) (t : ℝ) :
    EuclideanSpace.finAddEquivProd.symm (x, y + t • EuclideanSpace.single j 1) =
      EuclideanSpace.finAddEquivProd.symm (x, y) + t • EuclideanSpace.single (Fin.natAdd m j) 1 := by
  apply PiLp.ext
  intro i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · have hi : Fin.castAdd n i ≠ Fin.natAdd m j := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [hi]
  · simp only [finAddEquivProd_symm_natAdd, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.natAdd_inj]

private theorem contDiff_finAdd_section_left {m n : ℕ} {f : 𝔼[m + n] → ℂ}
    (hf : ContDiff ℝ ∞ f) (y : 𝔼[n]) :
    ContDiff ℝ ∞ (fun x : 𝔼[m] ↦ f (EuclideanSpace.finAddEquivProd.symm (x, y))) := by
  let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
  have h : ContDiff ℝ ∞ (fun x : 𝔼[m] ↦ (x, y)) := contDiff_id.prodMk contDiff_const
  exact hf.comp (e.symm.toContinuousLinearMap.contDiff.comp h)

private theorem contDiff_finAdd_section_right {m n : ℕ} {f : 𝔼[m + n] → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : 𝔼[m]) :
    ContDiff ℝ ∞ (fun y : 𝔼[n] ↦ f (EuclideanSpace.finAddEquivProd.symm (x, y))) := by
  let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
  have h : ContDiff ℝ ∞ (fun y : 𝔼[n] ↦ (x, y)) := contDiff_const.prodMk contDiff_id
  exact hf.comp (e.symm.toContinuousLinearMap.contDiff.comp h)

private theorem hasLineDerivAt_finAdd_section_left {m n : ℕ} {f : 𝔼[m + n] → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : 𝔼[m]) (y : 𝔼[n]) (i : Fin m) :
    HasLineDerivAt ℝ (fun x' ↦ f (EuclideanSpace.finAddEquivProd.symm (x', y)))
      (scalarCoordinatePartial f (Fin.castAdd n i) (EuclideanSpace.finAddEquivProd.symm (x, y)))
      x (EuclideanSpace.single i 1) := by
  have hD := hf.differentiable (by simp)
  rw [scalarCoordinatePartial_eq_fderiv hD]
  simpa only [HasLineDerivAt, finAddEquivProd_symm_add_left] using
    (hD (EuclideanSpace.finAddEquivProd.symm (x, y))).hasFDerivAt.hasLineDerivAt
      (EuclideanSpace.single (Fin.castAdd n i) 1)

private theorem hasLineDerivAt_finAdd_section_right {m n : ℕ} {f : 𝔼[m + n] → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : 𝔼[m]) (y : 𝔼[n]) (j : Fin n) :
    HasLineDerivAt ℝ (fun y' ↦ f (EuclideanSpace.finAddEquivProd.symm (x, y')))
      (scalarCoordinatePartial f (Fin.natAdd m j) (EuclideanSpace.finAddEquivProd.symm (x, y)))
      y (EuclideanSpace.single j 1) := by
  have hD := hf.differentiable (by simp)
  rw [scalarCoordinatePartial_eq_fderiv hD]
  simpa only [HasLineDerivAt, finAddEquivProd_symm_add_right] using
    (hD (EuclideanSpace.finAddEquivProd.symm (x, y))).hasFDerivAt.hasLineDerivAt
      (EuclideanSpace.single (Fin.natAdd m j) 1)

/-- Derivatives along the second factor are the restrictions of the corresponding
coordinate derivatives on the product. -/
private theorem foldl_coordPartial_finAdd_section_right {m n : ℕ} (L : List (Fin n))
    {f : 𝔼[m + n] → ℂ} (hf : ContDiff ℝ ∞ f) (x : 𝔼[m]) :
    L.foldl scalarCoordinatePartial (fun y : 𝔼[n] ↦ f (EuclideanSpace.finAddEquivProd.symm (x, y))) =
      fun y : 𝔼[n] ↦ (L.map (Fin.natAdd m)).foldl scalarCoordinatePartial f
        (EuclideanSpace.finAddEquivProd.symm (x, y)) := by
  induction L generalizing f with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [show scalarCoordinatePartial (fun y : 𝔼[n] ↦ f (EuclideanSpace.finAddEquivProd.symm (x, y))) j =
      _ from funext fun y ↦ (hasLineDerivAt_finAdd_section_right hf x y j).lineDeriv]
    exact ih (contDiff_coordPartial hf _)

/-- Uniform coordinate derivative bounds give a uniform mean-value bound on a convex set. -/
private theorem exists_norm_sub_le_of_bounded_coordinate_partials {m : ℕ} {Y : Type*}
    {D : Set (𝔼[m])} (hD : Convex ℝ D) {f : Y → 𝔼[m] → ℂ}
    (hf : ∀ y, ContDiff ℝ ∞ (f y))
    (hb : ∀ i : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ y x, x ∈ D → ‖scalarCoordinatePartial (f y) i x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y x, x ∈ D → ∀ z ∈ D, ‖f y z - f y x‖ ≤ C * ‖z - x‖ := by
  classical
  choose C hC hbound using hb
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, fun y x hx z hz ↦ ?_⟩
  have hd := (hf y).differentiable (by simp)
  refine hD.norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hd w) (fun w hw ↦ ?_) hx hz
  let g (i : Fin m) := scalarCoordinatePartial (f y) i
  have hF : HasFDerivAt (f y)
      (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i w)) w :=
    hasFDerivAt_of_continuous_coordinate_derivatives g
      (fun i ↦ Eventually.of_forall fun u ↦ by
        rw [show g i u = fderiv ℝ (f y) u (EuclideanSpace.single i 1) from
          congrFun (scalarCoordinatePartial_eq_fderiv hd i) u]
        exact (hd u).hasFDerivAt.hasLineDerivAt _)
      (fun i ↦ (contDiff_coordPartial (hf y) i).continuous.continuousAt)
  rw [hF.fderiv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖v i‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact PiLp.norm_apply_le v i
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (by simpa [g] using hbound i y w hw)

/-- A Lipschitz bound for a coordinate derivative controls the normalized first-order
remainder on the corresponding segment. -/
private theorem norm_coordinate_slope_sub_le {m : ℕ} {a b : 𝔼[m] → ℂ} (x : 𝔼[m]) (i : Fin m)
    (hd : ∀ z, HasLineDerivAt ℝ a (b z) z (EuclideanSpace.single i 1))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z ∈ Metric.closedBall x 1, ‖b z - b x‖ ≤ C * ‖z - x‖)
    {t : ℝ} (ht : |t| ≤ 1) (hne : t ≠ 0) :
    ‖t⁻¹ • (a (x + t • EuclideanSpace.single i 1) - a x) - b x‖ ≤ C * |t| := by
  let v : 𝔼[m] := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  let L (u : ℝ) : 𝔼[m] := x + u • v
  let R (u : ℝ) : ℂ := a (L u) - u • b x
  have hL (u : ℝ) : HasDerivAt (a ∘ L) (b (L u)) u := by
    have h : HasDerivAt (fun z : ℝ ↦ a (L u + z • v)) (b (L u)) 0 := hd (L u)
    have hsub : HasDerivAt (fun w : ℝ ↦ w - u) 1 u := (hasDerivAt_id u).sub_const u
    have hEq : (fun w : ℝ ↦ a (L u + (w - u) • v)) = a ∘ L := by
      funext w
      simp only [Function.comp_apply, L, sub_smul]
      congr 1
      abel
    have h' := HasDerivAt.scomp_of_eq u (h := fun w ↦ w - u) h hsub (by simp)
    simpa only [Function.comp_def, one_smul, hEq] using h'
  have hR (u : ℝ) : HasDerivAt R (b (L u) - b x) u := by
    simpa only [R, Pi.sub_def, Function.comp_apply, id_eq, one_smul] using
      (hL u).sub ((hasDerivAt_id u).smul_const (b x))
  have hbound (u : ℝ) (hu : u ∈ uIcc 0 t) : ‖b (L u) - b x‖ ≤ C * |t| := by
    have hu' : |u| ≤ |t| := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le t)).trans hu.1,
        hu.2.trans (max_le (abs_nonneg _) (le_abs_self t))⟩
    have hnorm : ‖L u - x‖ = |u| := by
      simp [L, norm_smul, hv, Real.norm_eq_abs]
    have hx : L u ∈ Metric.closedBall x 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm]
      exact hu'.trans ht
    rw [← hnorm] at hu'
    exact (hb _ hx).trans (mul_le_mul_of_nonneg_left hu' hC)
  have hmean := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hR u).hasDerivWithinAt) hbound left_mem_uIcc right_mem_uIcc
  have hnorm : ‖t⁻¹ • (R t - R 0)‖ ≤ C * |t| := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    apply (inv_mul_le_iff₀ (abs_pos.mpr hne)).mpr
    simpa only [sub_zero, Real.norm_eq_abs, mul_comm |t| (C * |t|)] using hmean
  have hzero : L 0 = x := by simp [L]
  have heq : R t - R 0 = (a (L t) - a x) - t • b x := by simp [R, hzero]; abel
  rwa [heq, smul_sub, inv_smul_smul₀ hne] at hnorm

/-- Weighted derivative evaluations are linear on any submodule of smooth scalar functions. -/
private theorem exists_weighted_partial_eval {n : ℕ} (S : Submodule ℂ (𝔼[n] → ℂ))
    (hs : ∀ f : S, ContDiff ℝ ∞ f.val) (β : Fin n → ℕ)
    (p : MvPolynomial (Fin n) ℂ) (y : 𝔼[n]) :
    ∃ D : S →ₗ[ℂ] ℂ, ∀ f : S, D f = p.eval (fun j ↦ (y j : ℂ)) * scalarMultiPartial β f.val y := by
  let idC := ContinuousLinearMap.id ℂ ℂ
  let A : Set (StrongDual ℂ ℂ) := {idC}
  let K : Set (𝔼[n]) := {y}
  let z : K × A := (⟨y, mem_singleton y⟩, ⟨idC, mem_singleton idC⟩)
  let D := (LinearMap.proj z).comp (scalarDerivativeTestLinear S
    (fun f φ ↦ (φ.restrictScalars ℝ).contDiff.comp (hs f)) β p K A)
  exact ⟨D, fun _ ↦ rfl⟩

/-- The derivatives of a curried function are the curried coordinate derivatives.
Local bounds on rectangles give bounded normalized increments and allow the
coordinate difference quotients to converge in each seminorm of the inner space. -/
private theorem exists_curry_section_family {m n : ℕ} (S : Submodule ℂ (𝔼[n] → ℂ))
    [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousSMul ℂ S]
    [PolynormableSpace ℂ S] [T2Space S]
    (regions : Set (Set (𝔼[n]))) (weights : Set (MvPolynomial (Fin n) ℂ))
    (q : SeminormFamily ℂ S ((Fin n → ℕ) × regions × weights)) (hq : WithSeminorms q)
    (hs : ∀ u : S, ContDiff ℝ ∞ u.val)
    (hq_le : ∀ (u : S) (β : Fin n → ℕ) (K : regions) (p : weights) (C : ℝ), 0 ≤ C →
      (∀ y ∈ K.val, ‖p.val.eval (fun i ↦ (y i : ℂ)) * scalarMultiPartial β u.val y‖ ≤ C) →
      q (β, K, p) u ≤ C)
    {f : 𝔼[m + n] → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsection : ∀ (L : List (Fin m)) (x : 𝔼[m]),
      (fun y : 𝔼[n] ↦ (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial f
        (EuclideanSpace.finAddEquivProd.symm (x, y))) ∈ S)
    (hbound : ∀ (L : List (Fin (m + n))) (K : regions) (p : weights) (c : 𝔼[m]) (r : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall c r, ∀ y ∈ K.val,
        ‖p.val.eval (fun j ↦ (y j : ℂ)) * L.foldl scalarCoordinatePartial f
          (EuclideanSpace.finAddEquivProd.symm (x, y))‖ ≤ C) :
    ∃ F : List (Fin m) → 𝔼[m] → S,
      (∀ L x y, (F L x).val y = (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial f
        (EuclideanSpace.finAddEquivProd.symm (x, y))) ∧
      (∀ L, F L ∈ euclideanSmoothSubmodule m S) ∧
      ∀ L (i : Fin m), HasWeakPartialOn (k := ℝ) (Ω := univ) i (F L)
        (fun x ↦ toPettisWeakCompletion S (F (L ++ [i]) x)) := by
  let F (L : List (Fin m)) (x : 𝔼[m]) : S := ⟨_, hsection L x⟩
  let R (β : Fin n → ℕ) := ((List.finRange n).flatMap (fun j ↦ List.replicate (β j) j)).map (Fin.natAdd m)
  let G (L : List (Fin m)) (β : Fin n → ℕ) :=
    ((L.map (Fin.castAdd n)) ++ R β).foldl scalarCoordinatePartial f
  let w (p : weights) (y : 𝔼[n]) := p.val.eval (fun j ↦ (y j : ℂ))
  let u (L : List (Fin m)) (β : Fin n → ℕ) (p : weights) (y : 𝔼[n]) (x : 𝔼[m]) :=
    w p y * G L β (EuclideanSpace.finAddEquivProd.symm (x, y))
  have hG (L : List (Fin m)) (β : Fin n → ℕ) := contDiff_foldl_coordPartial
    (L.map (Fin.castAdd n) ++ R β) hf
  have hcomm (L : List (Fin m)) (β : Fin n → ℕ) (i : Fin m) :
      scalarCoordinatePartial (G L β) (Fin.castAdd n i) = G (L ++ [i]) β := by
    have hp : (R β ++ [Fin.castAdd n i]).Perm ([Fin.castAdd n i] ++ R β) := List.perm_append_comm
    simpa only [G, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      (foldl_coordPartial_eq_of_perm hp (contDiff_foldl_coordPartial (L.map (Fin.castAdd n)) hf))
  have hline (L : List (Fin m)) (β : Fin n → ℕ) (p : weights) (y : 𝔼[n]) (i : Fin m) (x : 𝔼[m]) :
      HasLineDerivAt ℝ (u L β p y) (u (L ++ [i]) β p y x) x (EuclideanSpace.single i 1) := by
    have h := hasLineDerivAt_finAdd_section_left (hG L β) x y i
    rw [hcomm] at h
    exact (show HasDerivAt _ _ (0 : ℝ) from h).const_smul (w p y)
  have hLip (L : List (Fin m)) (β : Fin n → ℕ) (K : regions) (p : weights) (c : 𝔼[m]) (r : ℝ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : K.val) x, x ∈ Metric.closedBall c r →
        ∀ z ∈ Metric.closedBall c r, ‖u L β p y z - u L β p y x‖ ≤ C * ‖z - x‖ := by
    apply exists_norm_sub_le_of_bounded_coordinate_partials (convex_closedBall c r)
    · intro y
      exact (contDiff_finAdd_section_left (hG L β) y.val).const_smul (w p y)
    · intro i
      obtain ⟨C, hC, h⟩ := hbound ((L ++ [i]).map (Fin.castAdd n) ++ R β) K p c r
      exact ⟨C, hC, fun y x hx ↦ by
        change ‖lineDeriv ℝ (u L β p y) x (EuclideanSpace.single i 1)‖ ≤ C
        rw [(hline L β p y i x).lineDeriv]
        exact h x hx y y.property⟩
  choose D hD using fun (β : Fin n → ℕ) (p : weights) (y : 𝔼[n]) ↦
    exists_weighted_partial_eval S hs β p.val y
  have heval (L : List (Fin m)) (β : Fin n → ℕ) (p : weights) (y : 𝔼[n]) (x : 𝔼[m]) :
      D β p y (F L x) = u L β p y x := by
    rw [hD]
    have h := foldl_coordPartial_finAdd_section_right
      ((List.finRange n).flatMap fun j ↦ List.replicate (β j) j)
      (contDiff_foldl_coordPartial (L.map (Fin.castAdd n)) hf) x
    exact congrArg (w p y * ·) (congrFun h y) |>.trans (by simp only [u, G, List.foldl_append, R])
  have hzero (L : List (Fin m)) : VectorContDiffOrderOn (F L) univ 0 := by
    intro c r _
    apply hq.isVonNBounded_iff_seminorm_bddAbove.mpr
    rintro ⟨β, K, p⟩
    obtain ⟨C, hC, h⟩ := hLip L β K p c r
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨x, hx, z, hz, hxz, rfl⟩, rfl⟩
    refine hq_le _ β K p C hC fun y hy ↦ ?_
    rw [← hD, map_smul, map_sub, heval, heval, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _))]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxz.symm))).mpr
      (by simpa only [mul_comm] using h ⟨y, hy⟩ x hx z hz)
  have hweak (L : List (Fin m)) (i : Fin m) :
      HasWeakPartialOn (k := ℝ) (Ω := univ) i (F L)
        (fun x ↦ toPettisWeakCompletion S (F (L ++ [i]) x)) := by
    intro φ x
    let v : 𝔼[m] := EuclideanSpace.single i 1
    let slopeF (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • (F L (x.val + t • v) - F L x.val)
    have ht : Tendsto slopeF (𝓝[≠] 0) (𝓝 (F (L ++ [i]) x.val)) := by
      apply (hq.tendsto_nhds _ _).mpr
      rintro ⟨β, K, p⟩ ε hε
      obtain ⟨C, hC, h⟩ := hLip (L ++ [i]) β K p x.val 1
      have hsmall : Tendsto (fun t : ℝ ↦ C * |t|) (𝓝[≠] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
      have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
        filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)] with t ht
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht
      filter_upwards [hne, hnear, hsmall.eventually (Iio_mem_nhds hε)] with t htne ht1 hεt
      refine (hq_le _ β K p (C * |t|) (mul_nonneg hC (abs_nonneg _)) fun y hy ↦ ?_).trans_lt hεt
      rw [← hD, map_sub, map_smul, map_sub, heval, heval, heval, smul_eq_mul, ← Complex.real_smul]
      exact norm_coordinate_slope_sub_le x.val i (hline L β p y i) hC
        (fun z hz ↦ h ⟨y, hy⟩ x.val (Metric.mem_closedBall_self zero_le_one) z hz) ht1 htne
    have hslope := (φ.continuous.tendsto (F (L ++ [i]) x.val)).comp ht
    apply HasDerivAt.hasDerivWithinAt
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [Function.comp_def, slopeF, v, map_smul, map_sub, smul_eq_mul,
      Complex.real_smul, zero_smul, add_zero, zero_add, toPettisWeakCompletion_apply] using hslope
  refine ⟨F, fun _ _ _ ↦ rfl, fun L ↦ (Submodule.mem_iInf _).mpr fun k ↦ ?_, hweak⟩
  induction k generalizing L with
  | zero => exact hzero L
  | succ k ih =>
    intro i
    exact ⟨F (L ++ [i]), hweak L i,
      (continuous_of_vectorContDiffOrderOn_zero (hzero (L ++ [i]))).continuousOn, ih (L ++ [i])⟩

/-- A derivative evaluation at a point is continuous when bounded by a defining seminorm. -/
private theorem exists_continuous_partial_eval {n : ℕ} (S : Submodule ℂ (𝔼[n] → ℂ))
    [TopologicalSpace S] [IsTopologicalAddGroup S] {J : Type*}
    (q : SeminormFamily ℂ S J) (hq : WithSeminorms q) (hs : ∀ f : S, ContDiff ℝ ∞ f.val)
    (β : Fin n → ℕ) (y : 𝔼[n]) (j : J)
    (hb : ∀ f : S, ‖scalarMultiPartial β f.val y‖ ≤ q j f) :
    ∃ D : S →L[ℂ] ℂ, ∀ f : S, D f = scalarMultiPartial β f.val y := by
  obtain ⟨D, hD⟩ := exists_weighted_partial_eval S hs β 1 y
  simp only [map_one, one_mul] at hD
  refine ⟨⟨D, ?_⟩, hD⟩
  apply continuous_of_continuousAt_zero D
  rw [ContinuousAt, map_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(q j).ball_mem_nhds (hq.continuous_seminorm j) hε] with f hf
  rw [dist_zero_right, hD]
  exact (hb f).trans_lt ((q j).mem_ball_zero.mp hf)

/-- A seminorm bounding a mixed derivative on a neighborhood of each point makes
joint evaluation of that derivative continuous. -/
private theorem continuous_prod_partial_eval {n : ℕ} (S : Submodule ℂ (𝔼[n] → ℂ))
    [TopologicalSpace S] [IsTopologicalAddGroup S] {J : Type*}
    (q : SeminormFamily ℂ S J) (hq : WithSeminorms q) (hs : ∀ f : S, ContDiff ℝ ∞ f.val)
    (β : Fin n → ℕ)
    (hb : ∀ y : 𝔼[n], ∃ j : J, ∃ K ∈ 𝓝 y,
      ∀ (u : S) x, x ∈ K → ‖scalarMultiPartial β u.val x‖ ≤ q j u) :
    Continuous (fun z : S × 𝔼[n] ↦ scalarMultiPartial β z.1.val z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨j, K, hK, hb'⟩ := hb z.2
  have hqz : Tendsto (fun w : S × 𝔼[n] ↦ q j (w.1 - z.1)) (𝓝 z) (𝓝 0) := by
    have hd : Continuous (fun w : S × 𝔼[n] ↦ w.1 - z.1) := continuous_fst.sub continuous_const
    have hc := (hq.continuous_seminorm j).comp hd
    simpa only [Function.comp_def, sub_self, map_zero] using hc.tendsto z
  have hnear : Tendsto (fun w : S × 𝔼[n] ↦
      scalarMultiPartial β w.1.val w.2 - scalarMultiPartial β z.1.val w.2) (𝓝 z) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hK,
      hqz.eventually (Iio_mem_nhds hε)] with w hw hεw
    obtain ⟨D, hD⟩ := exists_weighted_partial_eval S hs β 1 w.2
    have heq := map_sub D w.1 z.1
    simp only [hD, map_one, one_mul] at heq
    rw [dist_zero_right, ← heq]
    exact (hb' (w.1 - z.1) w.2 hw).trans_lt hεw
  have hfixed : Continuous (scalarMultiPartial β z.1.val) :=
    (contDiff_foldl_coordPartial _ (hs z.1)).continuous
  have hadd := hnear.add ((hfixed.comp continuous_snd).tendsto z)
  simpa only [ContinuousAt, Function.comp_apply, sub_add_cancel, zero_add] using hadd

/-- A coordinate partial of a smooth vector-valued function is smooth. Its lift
is uniquely determined by separation by the continuous dual. -/
private theorem exists_weak_partial_of_vectorSmooth {m : ℕ} {G : Type*} [AddCommGroup G]
    [Module ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℂ G]
    [PolynormableSpace ℂ G] [T2Space G] (f : euclideanSmoothSubmodule m G) (i : Fin m) :
    ∃ g : euclideanSmoothSubmodule m G,
      HasWeakPartialOn (k := ℝ) (Ω := univ) i f.val
        (fun x ↦ toPettisWeakCompletion G (g.val x)) := by
  have horder (k : ℕ) : VectorContDiffOrderOn f.val univ k := (Submodule.mem_iInf _).mp f.property k
  obtain ⟨g, hg, _, _⟩ := horder 1 i
  let : SeparatingDual ℂ G := polynormableSpace_separatingDual ℂ G
  refine ⟨⟨g, (Submodule.mem_iInf _).mpr fun k ↦ ?_⟩, hg⟩
  obtain ⟨v, hv, _, hkv⟩ := horder (k + 1) i
  have heq : g = v := funext fun x ↦ SeparatingDual.eq_iff_forall_dual_eq.mpr fun φ ↦
    (hg.hasLineDerivAt_eval φ x).unique (hv.hasLineDerivAt_eval φ x)
  exact heq ▸ hkv

/-- Uncurrying smooth vector-valued sections is smooth when the mixed evaluations
are jointly continuous. The coordinate derivatives in the first variable agree
with the vector-valued partial lifts. -/
private theorem exists_uncurry_section_family {m n : ℕ} (S : Submodule ℂ (𝔼[n] → ℂ))
    [TopologicalSpace S] [IsTopologicalAddGroup S] [ContinuousSMul ℂ S]
    [PolynormableSpace ℂ S] [T2Space S] {J : Type*}
    (q : SeminormFamily ℂ S J) (hq : WithSeminorms q) (hs : ∀ u : S, ContDiff ℝ ∞ u.val)
    (hb : ∀ (β : Fin n → ℕ) (y : 𝔼[n]), ∃ j : J, ∃ K ∈ 𝓝 y,
      ∀ (u : S) x, x ∈ K → ‖scalarMultiPartial β u.val x‖ ≤ q j u)
    (f : euclideanSmoothSubmodule m S) :
    let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
    let g (z : 𝔼[m + n]) := (f.val (e z).1).val (e z).2
    ∃ F : List (Fin m) → 𝔼[m] → S, F [] = f.val ∧
      (∀ L (i : Fin m), HasWeakPartialOn (k := ℝ) (Ω := univ) i (F L)
        (fun x ↦ toPettisWeakCompletion S (F (L ++ [i]) x))) ∧ ContDiff ℝ ∞ g ∧
      ∀ L x y, (F L x).val y =
        (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial g (e.symm (x, y)) := by
  let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
  choose D hD using fun (u : euclideanSmoothSubmodule m S) (i : Fin m) ↦
    exists_weak_partial_of_vectorSmooth u i
  let F (L : List (Fin m)) := L.foldl D f
  have hstep (L : List (Fin m)) (i : Fin m) : F (L ++ [i]) = D (F L) i := by
    change (L ++ [i]).foldl D f = D (L.foldl D f) i
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hweak (L : List (Fin m)) (i : Fin m) : HasWeakPartialOn (k := ℝ) (Ω := univ) i (F L).val
      (fun x ↦ toPettisWeakCompletion S ((F (L ++ [i])).val x)) := by
    rw [hstep]
    exact hD (F L) i
  let u (L : List (Fin m)) (M : List (Fin n)) (z : 𝔼[m + n]) :=
    M.foldl scalarCoordinatePartial ((F L).val (e z).1).val (e z).2
  have hgroup (M : List (Fin n)) (u : S) :
      M.foldl scalarCoordinatePartial u.val = scalarMultiPartial (fun j ↦ M.count j) u.val :=
    foldl_coordPartial_eq_of_perm (perm_grouped_coordinates M) (hs u)
  have hcont (L : List (Fin m)) (M : List (Fin n)) : Continuous (u L M) := by
    have hF : Continuous (F L).val := continuous_of_vectorContDiffOrderOn_zero
      ((Submodule.mem_iInf _).mp (F L).property 0)
    have hEval := continuous_prod_partial_eval S q hq hs (fun j ↦ M.count j) (hb _)
    simpa only [u, hgroup, Function.comp_def] using
      hEval.comp (((hF.comp continuous_fst).prodMk continuous_snd).comp e.continuous)
  have hleft (L : List (Fin m)) (M : List (Fin n)) (i : Fin m) (z : 𝔼[m + n]) :
      HasLineDerivAt ℝ (u L M) (u (L ++ [i]) M z) z (EuclideanSpace.single (Fin.castAdd n i) 1) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.symm.surjective z
    obtain ⟨j, K, hK, hq'⟩ := hb (fun j ↦ M.count j) y
    obtain ⟨eval, heval⟩ := exists_continuous_partial_eval S q hq hs (fun j ↦ M.count j) y j
      (fun u ↦ hq' u y (mem_of_mem_nhds hK))
    have h := (hweak L i).hasLineDerivAt_eval eval x
    change HasDerivAt (fun t : ℝ ↦ eval ((F L).val (x + t • EuclideanSpace.single i 1)))
      (eval ((F (L ++ [i])).val x)) 0 at h
    change HasDerivAt (fun t : ℝ ↦ u L M (e.symm (x, y) + t • EuclideanSpace.single (Fin.castAdd n i) 1))
      (u (L ++ [i]) M (e.symm (x, y))) 0
    simp_rw [show ∀ t : ℝ, e.symm (x, y) + t • EuclideanSpace.single (Fin.castAdd n i) 1 =
      e.symm (x + t • EuclideanSpace.single i 1, y) from fun t ↦ (finAddEquivProd_symm_add_left x y i t).symm]
    simpa only [u, e.apply_symm_apply, hgroup, heval] using h
  have hright (L : List (Fin m)) (M : List (Fin n)) (j : Fin n) (z : 𝔼[m + n]) :
      HasLineDerivAt ℝ (u L M) (u L (M ++ [j]) z) z (EuclideanSpace.single (Fin.natAdd m j) 1) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.symm.surjective z
    let w := M.foldl scalarCoordinatePartial ((F L).val x).val
    have hw := contDiff_foldl_coordPartial M (hs ((F L).val x))
    have h : HasLineDerivAt ℝ w (scalarCoordinatePartial w j y) y (EuclideanSpace.single j 1) :=
      (((hw.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt
        (EuclideanSpace.single j 1)).lineDifferentiableAt).hasLineDerivAt
    change HasDerivAt (fun t : ℝ ↦ u L M (e.symm (x, y) + t • EuclideanSpace.single (Fin.natAdd m j) 1))
      (u L (M ++ [j]) (e.symm (x, y))) 0
    simp_rw [show ∀ t : ℝ, e.symm (x, y) + t • EuclideanSpace.single (Fin.natAdd m j) 1 =
      e.symm (x, y + t • EuclideanSpace.single j 1) from fun t ↦ (finAddEquivProd_symm_add_right x y j t).symm]
    simpa only [u, e.apply_symm_apply, List.foldl_append, List.foldl_cons, List.foldl_nil,
      HasLineDerivAt, w] using h
  have hsmooth (k : ℕ) (L : List (Fin m)) (M : List (Fin n)) : ContDiff ℝ k (u L M) := by
    induction k generalizing L M with
    | zero => simpa only [Nat.cast_zero, contDiff_zero] using hcont L M
    | succ k ih =>
      let g : Fin (m + n) → 𝔼[m + n] → ℂ := Fin.addCases
        (fun i ↦ u (L ++ [i]) M) (fun j ↦ u L (M ++ [j]))
      have hg (i : Fin (m + n)) : ContDiff ℝ k (g i) := by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
        · simpa only [g, Fin.addCases_left] using ih (L ++ [i]) M
        · simpa only [g, Fin.addCases_right] using ih L (M ++ [j])
      have hl (i : Fin (m + n)) (z : 𝔼[m + n]) :
          HasLineDerivAt ℝ (u L M) (g i z) z (EuclideanSpace.single i 1) := by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
        · simpa only [g, Fin.addCases_left] using hleft L M i z
        · simpa only [g, Fin.addCases_right] using hright L M j z
      have hF (z : 𝔼[m + n]) : HasFDerivAt (u L M)
          (∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i z)) z :=
        hasFDerivAt_of_continuous_coordinate_derivatives g
          (fun i ↦ Eventually.of_forall (hl i)) (fun i ↦ (hg i).continuous.continuousAt)
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun z ↦ (hF z).differentiableAt, by simp, ?_⟩
      have heq : fderiv ℝ (u L M) = fun z ↦ ∑ i, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (g i z) :=
        funext fun z ↦ (hF z).fderiv
      rw [heq]
      exact ContDiff.sum fun i _ ↦
        (ContinuousLinearMap.smulRightL ℝ (𝔼[m + n]) ℂ (EuclideanSpace.proj i)).contDiff.comp (hg i)
  have hfold (L : List (Fin m)) :
      (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial (u [] []) = u L [] := by
    induction L using List.reverseRecOn with
    | nil => rfl
    | append_singleton L i ih =>
      rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      exact funext fun z ↦ (hleft L [] i z).lineDeriv
  refine ⟨fun L ↦ (F L).val, rfl, hweak, contDiff_infty.mpr fun k ↦ hsmooth k [] [], fun L x y ↦ ?_⟩
  rw [show (fun z : 𝔼[m + n] ↦ (f.val (e z).1).val (e z).2) = u [] [] from rfl, hfold L]
  change ((F L).val x).val y = u L [] (e.symm (x, y))
  simp only [u, List.foldl_nil, e.apply_symm_apply]

/-- Pointwise currying and uncurrying restrict to inverse linear maps whenever
they preserve the specified submodules. -/
private theorem exists_linearEquiv_finAdd_curry {m n : ℕ} {S : Submodule ℂ (𝔼[n] → ℂ)}
    (T : Submodule ℂ (𝔼[m + n] → ℂ)) (W : Submodule ℂ (𝔼[m] → S))
    (hf : ∀ f : T, ∃ g : W, ∀ x y, (g.val x).val y = f.val (EuclideanSpace.finAddEquivProd.symm (x, y)))
    (hg : ∀ g : W, (fun z ↦ (g.val (EuclideanSpace.finAddEquivProd z).1).val
      (EuclideanSpace.finAddEquivProd z).2) ∈ T) :
    ∃ e : T ≃ₗ[ℂ] W, ∀ f x y, ((e f).val x).val y = f.val (EuclideanSpace.finAddEquivProd.symm (x, y)) := by
  choose g hg_def using hf
  let L : T →ₗ[ℂ] W := {
    toFun := g
    map_add' := fun a b ↦ Subtype.ext (funext fun x ↦ Subtype.ext (funext fun y ↦ by
      change ((g (a + b)).val x).val y = ((g a).val x).val y + ((g b).val x).val y
      rw [hg_def, hg_def, hg_def]
      rfl))
    map_smul' := fun c a ↦ Subtype.ext (funext fun x ↦ Subtype.ext (funext fun y ↦ by
      change ((g (c • a)).val x).val y = c • ((g a).val x).val y
      rw [hg_def, hg_def]
      rfl)) }
  have hinj : Injective L := by
    intro a b h
    apply Subtype.ext
    funext z
    obtain ⟨⟨x, y⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective z
    rw [← hg_def a x y, ← hg_def b x y]
    exact congrArg (fun g : W ↦ (g.val x).val y) h
  have hsurj : Surjective L := by
    intro u
    refine ⟨⟨_, hg u⟩, Subtype.ext (funext fun x ↦ Subtype.ext (funext fun y ↦ ?_))⟩
    change ((g ⟨_, hg u⟩).val x).val y = (u.val x).val y
    rw [hg_def]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, hg_def⟩

/-- Paper: Theorem C.5.1.30(4), p. 962. Currying a smooth scalar function on a
Euclidean product gives a linear bijection onto smooth maps valued in the inner
compact-derivative smooth space. -/
theorem exists_euclideanSmooth_curry (m n : ℕ) :
    ∃ e : euclideanSmoothSubmodule (m + n) ℂ ≃ₗ[ℂ]
        euclideanSmoothSubmodule m (euclideanSmoothSubmodule n ℂ),
      ∀ f x y, ((e f).val x).val y = f.val (EuclideanSpace.finAddEquivProd.symm (x, y)) := by
  let S := euclideanSmoothSubmodule n ℂ
  let T := euclideanSmoothSubmodule (m + n) ℂ
  let regions : Set (Set (𝔼[n])) := {K | IsCompact K}
  let weights : Set (MvPolynomial (Fin n) ℂ) := {1}
  have hs (u : S) : ContDiff ℝ ∞ u.val := (mem_euclideanSmoothSubmodule_complex_iff u.val).mp u.property
  have : ContinuousSMul ℂ S := PolynormableSpace.continuousSMul ℂ S
  obtain ⟨q, hq, hq'⟩ := exists_scalar_derivative_seminorms S regions weights hs
    (fun f β K p ↦ bddAbove_scalarDerivative_on_compact (hs f) β K.property p.val)
  apply exists_linearEquiv_finAdd_curry T (euclideanSmoothSubmodule m S)
  · intro f
    have hf : ContDiff ℝ ∞ f.val := (mem_euclideanSmoothSubmodule_complex_iff f.val).mp f.property
    have hsection (L : List (Fin m)) (x : 𝔼[m]) :
        (fun y : 𝔼[n] ↦ (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial f.val
          (EuclideanSpace.finAddEquivProd.symm (x, y))) ∈ S :=
      (mem_euclideanSmoothSubmodule_complex_iff _).mpr
        (contDiff_finAdd_section_right (contDiff_foldl_coordPartial _ hf) x)
    have hbound (L : List (Fin (m + n))) (K : regions) (p : weights) (c : 𝔼[m]) (r : ℝ) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall c r, ∀ y ∈ K.val,
          ‖p.val.eval (fun j ↦ (y j : ℂ)) * L.foldl scalarCoordinatePartial f.val
            (EuclideanSpace.finAddEquivProd.symm (x, y))‖ ≤ C := by
      let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
      have hp := (polynomial_hasTemperateGrowth p.val).1.continuous
      have hL := (contDiff_foldl_coordPartial L hf).continuous
      have hcont : Continuous (fun z : 𝔼[m] × 𝔼[n] ↦ p.val.eval (fun j ↦ (z.2 j : ℂ)) *
          L.foldl scalarCoordinatePartial f.val (e.symm z)) :=
        (hp.comp continuous_snd).mul (hL.comp e.symm.continuous)
      obtain ⟨C, hC⟩ := ((isCompact_closedBall c r).prod K.property).bddAbove_image hcont.norm.continuousOn
      exact ⟨max C 0, le_max_right _ _, fun x hx y hy ↦
        (hC (mem_image_of_mem _ (show (x, y) ∈ Metric.closedBall c r ×ˢ K.val from ⟨hx, hy⟩))).trans
          (le_max_left _ _)⟩
    obtain ⟨F, hF, hfS, _⟩ := exists_curry_section_family S regions weights q hq hs
      (fun u β K p ↦ (hq' u β K p).2) hf hsection hbound
    exact ⟨⟨F [], hfS []⟩, hF []⟩
  · intro F
    have hb (β : Fin n → ℕ) (y : 𝔼[n]) : ∃ j, ∃ K ∈ 𝓝 y,
        ∀ (u : S) x, x ∈ K → ‖scalarMultiPartial β u.val x‖ ≤ q j u := by
      let K : regions := ⟨Metric.closedBall y 1, isCompact_closedBall _ _⟩
      let p : weights := ⟨1, mem_singleton 1⟩
      refine ⟨(β, K, p), K.val, Metric.closedBall_mem_nhds y zero_lt_one, fun u x hx ↦ ?_⟩
      simpa only [p, map_one, one_mul] using (hq' u β K p).1 x hx
    obtain ⟨_, _, _, hF, _⟩ := exists_uncurry_section_family S q hq hs hb F
    exact (mem_euclideanSmoothSubmodule_complex_iff _).mpr hF

/-- For a closed graph between Fréchet spaces, the first projection is open by
the open mapping theorem. -/
private theorem curry_continuous_of_closed_graph {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y]
    (hX : IsFrechetTVS X) (hY : IsFrechetTVS Y) (L : X →ₗ[ℂ] Y)
    (hL : IsClosed (L.graph : Set (X × Y))) : Continuous L := by
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace X := hX.2.2.2
  have : CompleteSpace Y := hY.2.2.2
  have : TopologicalSpace.MetrizableSpace X := hX.2.2.1
  have : TopologicalSpace.MetrizableSpace Y := hY.2.2.1
  have : (uniformity X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : BaireSpace X := BaireSpace.of_completelyPseudoMetrizable
  let Γ := L.graph
  have : CompleteSpace Γ := completeSpace_coe_iff_isComplete.mpr hL.isComplete
  have : IsUniformAddGroup Γ := Γ.toAddSubgroup.isUniformAddGroup
  have : TopologicalSpace.MetrizableSpace Γ := inferInstanceAs (TopologicalSpace.MetrizableSpace (Γ : Set (X × Y)))
  let fst : Γ →L[ℂ] X := (ContinuousLinearMap.fst ℂ X Y).comp Γ.subtypeL
  have hw (x : Γ) : x.val.2 = L x.val.1 := (LinearMap.mem_graph_iff _ _).mp x.property
  have hinj : Injective fst := fun x y h ↦
    have h' : x.val.1 = y.val.1 := h
    Subtype.ext (Prod.ext h' ((hw x).trans ((congrArg L h').trans (hw y).symm)))
  have hsurj : Surjective fst := fun x ↦ ⟨⟨(x, L x), (LinearMap.mem_graph_iff _ _).mpr rfl⟩, rfl⟩
  have hopen : IsOpenMap fst := by
    apply isOpenMap_of_not_isMeagre_range fst
    rw [hsurj.range_eq]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  let e : Γ ≃ₜ X := (Equiv.ofBijective fst ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen fst.continuous hopen
  refine (continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)).congr fun x ↦ ?_
  have hx : (e.symm x).val.1 = x := e.apply_symm_apply x
  exact (hw _).trans (congrArg L hx)

/-- Order-zero tests imply continuity of point evaluation on the whole domain. -/
private theorem continuous_smooth_eval (S : Submodule ℂ (V → E)) [TopologicalSpace S]
    [IsTopologicalAddGroup S] (weights : Set (MvPolynomial (Fin d) ℂ))
    (htop : (inferInstance : TopologicalSpace S) = uniformValueTopology S {univ} weights)
    (hone : 1 ∈ weights) (x : V) : Continuous (fun f : S ↦ f.val x) := by
  let L : S →ₗ[ℂ] E := (LinearMap.proj x).comp S.subtype
  exact continuous_of_continuousAt_zero L
    (continuousAt_smooth_eval_zero S {univ} weights htop hone (mem_singleton _) (mem_univ x))

/-- A pointwise currying bijection has closed graph when the evaluations on both
spaces are continuous. The Fréchet closed graph theorem gives both continuities. -/
private theorem exists_continuousLinearEquiv_finAdd_curry {m n : ℕ}
    (S : Submodule ℂ (𝔼[n] → ℂ)) (T : Submodule ℂ (𝔼[m + n] → ℂ)) (W : Submodule ℂ (𝔼[m] → S))
    [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousSMul ℂ T]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    (hT : IsFrechetTVS T) (hW : IsFrechetTVS W)
    (hTeval : ∀ z, Continuous (fun f : T ↦ f.val z))
    (hWeval : ∀ x y, Continuous (fun f : W ↦ (f.val x).val y))
    (L : T ≃ₗ[ℂ] W) (hL : ∀ f x y, ((L f).val x).val y = f.val (EuclideanSpace.finAddEquivProd.symm (x, y))) :
    ∃ e : T ≃L[ℂ] W,
      ∀ f x y, ((e f).val x).val y = f.val (EuclideanSpace.finAddEquivProd.symm (x, y)) := by
  have hgraph : (L.toLinearMap.graph : Set (T × W)) = ⋂ (x : 𝔼[m]) (y : 𝔼[n]),
      {p : T × W | (p.2.val x).val y = p.1.val (EuclideanSpace.finAddEquivProd.symm (x, y))} := by
    ext p
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hp x y
      rw [hp]
      exact hL p.1 x y
    · intro hp
      apply Subtype.ext
      funext x
      apply Subtype.ext
      funext y
      exact (hp x y).trans (hL p.1 x y).symm
  have hc : IsClosed (L.toLinearMap.graph : Set (T × W)) := by
    rw [hgraph]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq ((hWeval x y).comp continuous_snd) ((hTeval _).comp continuous_fst)
  have hs : IsClosed (L.symm.toLinearMap.graph : Set (W × T)) := by
    convert hc.preimage continuous_swap using 1
    ext p
    change p.2 = L.symm p.1 ↔ p.1 = L p.2
    exact eq_comm.trans L.symm_apply_eq
  exact ⟨{ L with
    continuous_toFun := curry_continuous_of_closed_graph hT hW L.toLinearMap hc
    continuous_invFun := curry_continuous_of_closed_graph hW hT L.symm.toLinearMap hs }, hL⟩

private theorem mem_vectorPeriodicSmooth_iff {f : V → E} :
    f ∈ vectorPeriodicSmoothSubmodule d E ↔
      f ∈ euclideanSmoothSubmodule d E ∧ ∀ n : Fin d → ℤ, Periodic f (eucInt n) := by
  rw [vectorPeriodicSmoothSubmodule, Submodule.mem_inf]
  refine and_congr_right fun _ ↦ ?_
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply,
    sub_eq_zero, Periodic]

private theorem finAddEquivProd_symm_add_integer {m n : ℕ} (x : 𝔼[m]) (y : 𝔼[n])
    (a : Fin m → ℤ) (b : Fin n → ℤ) :
    EuclideanSpace.finAddEquivProd.symm (x + eucInt a, y + eucInt b) =
      EuclideanSpace.finAddEquivProd.symm (x, y) + eucInt (@Fin.addCases m n (fun _ ↦ ℤ) a b) := by
  apply PiLp.ext
  intro j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp only [finAddEquivProd_symm_castAdd, PiLp.add_apply]
    change x i + ((a i : ℤ) : ℝ) = x i + ((@Fin.addCases m n (fun _ ↦ ℤ) a b (Fin.castAdd n i)) : ℝ)
    rw [Fin.addCases_left]
  · simp only [finAddEquivProd_symm_natAdd, PiLp.add_apply]
    change y i + ((b i : ℤ) : ℝ) = y i + ((@Fin.addCases m n (fun _ ↦ ℤ) a b (Fin.natAdd m i)) : ℝ)
    rw [Fin.addCases_right]

private theorem euclidean_integer_zero (n : ℕ) : (eucInt (0 : Fin n → ℤ) : 𝔼[n]) = 0 := by
  apply PiLp.ext
  intro i
  change ((0 : ℤ) : ℝ) = 0
  exact Int.cast_zero

private theorem bounded_periodic_scalar_partial {n : ℕ} {f : 𝔼[n] → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : ∀ a : Fin n → ℤ, Periodic f (eucInt a)) (L : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖L.foldl scalarCoordinatePartial f x‖ ≤ C := by
  obtain ⟨h, hper⟩ := foldl_coordPartial_smooth_periodic L hf hp
  obtain ⟨C, hC⟩ := bddAbove_seminorm_of_continuous_integer_periodic (normSeminorm ℂ ℂ)
    continuous_norm h.continuous hper
  exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC (mem_range_self x)).trans (le_max_left _ _)⟩

/-- Paper: Theorem C.5.1.30(4), p. 962. On two tori the smooth and Schwartz spaces
coincide. Currying periodic functions on the product cover is a linear homeomorphism. -/
theorem exists_vectorPeriodicSmooth_curry (m n : ℕ) :
    ∃ e : vectorPeriodicSmoothSubmodule (m + n) ℂ ≃L[ℂ]
        vectorPeriodicSmoothSubmodule m (vectorPeriodicSmoothSubmodule n ℂ),
      ∀ f x y, ((e f).val x).val y = f.val (EuclideanSpace.finAddEquivProd.symm (x, y)) := by
  let S := vectorPeriodicSmoothSubmodule n ℂ
  let T := vectorPeriodicSmoothSubmodule (m + n) ℂ
  let W := vectorPeriodicSmoothSubmodule m S
  let regions : Set (Set (𝔼[n])) := {univ}
  let weights : Set (MvPolynomial (Fin n) ℂ) := {1}
  let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
  have hS (f : S) := (mem_vectorPeriodicSmoothSubmodule_complex_iff f.val).mp f.property
  have hs (f : S) := (hS f).1
  have : ContinuousSMul ℂ S := PolynormableSpace.continuousSMul ℂ S
  have : ContinuousSMul ℂ T := PolynormableSpace.continuousSMul ℂ T
  have : ContinuousSMul ℂ W := PolynormableSpace.continuousSMul ℂ W
  obtain ⟨q, hq, hq'⟩ := exists_scalar_derivative_seminorms S regions weights hs (by
    intro f β K p
    have hp : p.val = 1 := mem_singleton_iff.mp p.property
    obtain ⟨C, _, hC⟩ := bounded_periodic_scalar_partial (hS f).1 (hS f).2
      ((List.finRange n).flatMap fun j ↦ List.replicate (β j) j)
    exact ⟨C, by rintro _ ⟨y, rfl⟩; simpa only [hp, map_one, one_mul, scalarMultiPartial] using hC y.val⟩)
  have hforward (f : T) : ∃ g : W, ∀ x y, (g.val x).val y = f.val (e.symm (x, y)) := by
    obtain ⟨hf, hper⟩ := (mem_vectorPeriodicSmoothSubmodule_complex_iff f.val).mp f.property
    have hsection (L : List (Fin m)) (x : 𝔼[m]) :
        (fun y : 𝔼[n] ↦ (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial f.val
          (e.symm (x, y))) ∈ S := by
      obtain ⟨hL, hLper⟩ := foldl_coordPartial_smooth_periodic (L.map (Fin.castAdd n)) hf hper
      refine (mem_vectorPeriodicSmoothSubmodule_complex_iff _).mpr ⟨contDiff_finAdd_section_right hL x, ?_⟩
      intro b y
      have heq := finAddEquivProd_symm_add_integer x y (0 : Fin m → ℤ) b
      rw [euclidean_integer_zero, add_zero] at heq
      change (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial f.val (e.symm (x, y + eucInt b)) = _
      rw [heq]
      exact hLper _ _
    have hbound (L : List (Fin (m + n))) (K : regions) (p : weights) (c : 𝔼[m]) (r : ℝ) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall c r, ∀ y ∈ K.val,
          ‖p.val.eval (fun j ↦ (y j : ℂ)) * L.foldl scalarCoordinatePartial f.val (e.symm (x, y))‖ ≤ C := by
      have hp : p.val = 1 := mem_singleton_iff.mp p.property
      obtain ⟨C, hC, h⟩ := bounded_periodic_scalar_partial hf hper L
      exact ⟨C, hC, fun x _ y _ ↦ by simpa only [hp, map_one, one_mul] using h (e.symm (x, y))⟩
    obtain ⟨F, hF, hFs, _⟩ := exists_curry_section_family S regions weights q hq hs
      (fun u β K p ↦ (hq' u β K p).2) hf hsection hbound
    have hperiod : ∀ a : Fin m → ℤ, Periodic (F []) (eucInt a) := by
      intro a x
      apply Subtype.ext
      funext y
      change (F [] (x + eucInt a)).val y = (F [] x).val y
      rw [hF, hF]
      have heq := finAddEquivProd_symm_add_integer x y a (0 : Fin n → ℤ)
      rw [euclidean_integer_zero, add_zero] at heq
      rw [heq]
      exact hper _ _
    exact ⟨⟨F [], mem_vectorPeriodicSmooth_iff.mpr ⟨hFs [], hperiod⟩⟩, hF []⟩
  have hinverse (F : W) : (fun z ↦ (F.val (e z).1).val (e z).2) ∈ T := by
    obtain ⟨hSmooth, hper⟩ := mem_vectorPeriodicSmooth_iff.mp F.property
    have hb (β : Fin n → ℕ) (y : 𝔼[n]) : ∃ j, ∃ K ∈ 𝓝 y,
        ∀ (u : S) x, x ∈ K → ‖scalarMultiPartial β u.val x‖ ≤ q j u := by
      let K : regions := ⟨univ, mem_singleton univ⟩
      let p : weights := ⟨1, mem_singleton 1⟩
      refine ⟨(β, K, p), univ, univ_mem, fun u x hx ↦ ?_⟩
      simpa only [p, map_one, one_mul] using (hq' u β K p).1 x hx
    obtain ⟨_, _, _, hF, _⟩ := exists_uncurry_section_family S q hq hs hb ⟨F.val, hSmooth⟩
    refine (mem_vectorPeriodicSmoothSubmodule_complex_iff _).mpr ⟨hF, fun c z ↦ ?_⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := e.symm.surjective z
    let a (i : Fin m) := c (Fin.castAdd n i)
    let b (j : Fin n) := c (Fin.natAdd m j)
    have hc : (Fin.addCases a b : Fin (m + n) → ℤ) = c := funext (Fin.addCases_castAdd_natAdd c)
    have heq : e.symm (x + eucInt a, y + eucInt b) = e.symm (x, y) + eucInt c :=
      (finAddEquivProd_symm_add_integer x y a b).trans (congrArg (fun c ↦ e.symm (x, y) + eucInt c) hc)
    change (F.val (e (e.symm (x, y) + eucInt c)).1).val (e (e.symm (x, y) + eucInt c)).2 = _
    rw [← heq]
    simp only [e.apply_symm_apply]
    rw [hper a x]
    exact (hS (F.val x)).2 b y
  obtain ⟨L, hL⟩ := exists_linearEquiv_finAdd_curry T W hforward hinverse
  have hC := isFrechetTVS_of_banach ℂ
  refine exists_continuousLinearEquiv_finAdd_curry S T W
    (vectorPeriodicSmoothSubmodule_isFrechetTVS hC)
    (vectorPeriodicSmoothSubmodule_isFrechetTVS (vectorPeriodicSmoothSubmodule_isFrechetTVS hC))
    (continuous_smooth_eval T {1} rfl (mem_singleton 1)) (fun x y ↦ ?_) L hL
  exact (continuous_smooth_eval S {1} rfl (mem_singleton 1) y).comp
    (continuous_smooth_eval W {1} rfl (mem_singleton 1) x)

/-- The scalar Schwartz carrier can be tested with coordinate derivatives in any order. -/
private theorem mem_scalarSchwartz_iff_bounded_partials {n : ℕ} (f : 𝔼[n] → ℂ) :
    f ∈ vectorSchwartzSubmodule n ℂ ↔ ContDiff ℝ ∞ f ∧
      ∀ (L : List (Fin n)) (p : MvPolynomial (Fin n) ℂ), ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖p.eval (fun i ↦ (x i : ℂ)) * L.foldl scalarCoordinatePartial f x‖ ≤ C := by
  constructor
  · intro hf
    obtain ⟨hm, hd⟩ := Submodule.mem_inf.mp hf
    have hs := (mem_euclideanSmoothSubmodule_complex_iff f).mp hm
    refine ⟨hs, fun L p ↦ ?_⟩
    let α : Fin n → ℕ := fun i ↦ L.count i
    obtain ⟨g, hg, hb⟩ := hd α p
    have heq : L.foldl scalarCoordinatePartial f = g :=
      (foldl_coordPartial_eq_of_perm (perm_grouped_coordinates L) hs).trans
        (scalarMultiPartial_eq_of_hasVectorMultiPartial α hs hg)
    obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp hb
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    rw [heq]
    exact (hC _ (mem_range_self x)).trans (le_max_left _ _)
  · rintro ⟨hs, hb⟩
    refine Submodule.mem_inf.mpr ⟨(mem_euclideanSmoothSubmodule_complex_iff f).mpr hs, fun α p ↦ ?_⟩
    let L := (List.finRange n).flatMap fun i ↦ List.replicate (α i) i
    obtain ⟨C, _, hC⟩ := hb L p
    refine ⟨scalarMultiPartial α f, hasPartials_foldl_coordPartial L hs,
      (NormedSpace.isVonNBounded_iff' ℂ).mpr ⟨C, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    exact hC x

/-- A full coordinate chain can be grouped into a multi-index for each factor. -/
private theorem exists_perm_grouped_finAdd {m n : ℕ} (L : List (Fin (m + n))) :
    ∃ (α : Fin m → ℕ) (β : Fin n → ℕ),
      L.Perm ((((List.finRange m).flatMap fun i ↦ List.replicate (α i) i).map (Fin.castAdd n)) ++
        (((List.finRange n).flatMap fun j ↦ List.replicate (β j) j).map (Fin.natAdd m))) := by
  have hsplit : ∃ (A : List (Fin m)) (B : List (Fin n)),
      L.Perm (A.map (Fin.castAdd n) ++ B.map (Fin.natAdd m)) := by
    induction L with
    | nil => exact ⟨[], [], .nil⟩
    | cons i L ih =>
      obtain ⟨A, B, h⟩ := ih
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · exact ⟨a :: A, B, h.cons _⟩
      · exact ⟨A, b :: B, (h.cons _).trans List.perm_middle.symm⟩
  obtain ⟨A, B, h⟩ := hsplit
  exact ⟨fun i ↦ A.count i, fun j ↦ B.count j,
    h.trans (((perm_grouped_coordinates A).map _).append ((perm_grouped_coordinates B).map _))⟩

/-- A family of compatible weak partial lifts supplies the successive lifts along any list. -/
private theorem hasPartials_of_section_family {m : ℕ} {Y : Type*} [AddCommGroup Y]
    [Module ℂ Y] [TopologicalSpace Y] (F : List (Fin m) → 𝔼[m] → Y)
    (hF : ∀ L (i : Fin m), HasWeakPartialOn (k := ℝ) (Ω := univ) i (F L)
      (fun x ↦ toPettisWeakCompletion Y (F (L ++ [i]) x))) (A B : List (Fin m)) :
    HasVectorMultiPartial.hasPartials (F (A ++ B)) (F A) B := by
  induction B generalizing A with
  | nil => simp only [List.append_nil, HasVectorMultiPartial.hasPartials]
  | cons i B ih =>
    exact ⟨F (A ++ [i]), hF A i, by simpa only [List.append_assoc, List.singleton_append] using ih (A ++ [i])⟩

/-- Polynomial weights on the two factors pull back to a polynomial weight on the product. -/
private theorem bounded_product_of_polynomial_weights {m n : ℕ} (f : 𝔼[m + n] → ℂ)
    (hf : ∀ p : MvPolynomial (Fin (m + n)) ℂ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z, ‖p.eval (fun i ↦ (z i : ℂ)) * f z‖ ≤ C)
    (p : MvPolynomial (Fin m) ℂ) (q : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝔼[m]) (y : 𝔼[n]),
      ‖p.eval (fun i ↦ (x i : ℂ)) * q.eval (fun j ↦ (y j : ℂ)) *
        f (EuclideanSpace.finAddEquivProd.symm (x, y))‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hf (MvPolynomial.rename (Fin.castAdd n) p * MvPolynomial.rename (Fin.natAdd m) q)
  refine ⟨C, hC, fun x y ↦ ?_⟩
  simpa only [map_mul, MvPolynomial.eval_rename, Function.comp_def,
    finAddEquivProd_symm_castAdd, finAddEquivProd_symm_natAdd] using
    h (EuclideanSpace.finAddEquivProd.symm (x, y))

/-- Bounds for products of separate polynomial weights imply bounds for every polynomial
weight, by closing under sums and multiplication by a coordinate on either factor. -/
private theorem bounded_polynomial_of_product_weights {m n : ℕ} (f : 𝔼[m + n] → ℂ)
    (hf : ∀ (p : MvPolynomial (Fin m) ℂ) (q : MvPolynomial (Fin n) ℂ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝔼[m]) (y : 𝔼[n]),
        ‖p.eval (fun i ↦ (x i : ℂ)) * q.eval (fun j ↦ (y j : ℂ)) *
          f (EuclideanSpace.finAddEquivProd.symm (x, y))‖ ≤ C)
    (r : MvPolynomial (Fin (m + n)) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖r.eval (fun i ↦ (z i : ℂ)) * f z‖ ≤ C := by
  let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
  have hleft (a b c d z : ℂ) : (a * b) * (c * d * z) = a * ((c * b) * d * z) := by
    ac_rfl
  have hright (a b c d z : ℂ) : (a * b) * (c * d * z) = a * (c * (d * b) * z) := by
    ac_rfl
  have h (r : MvPolynomial (Fin (m + n)) ℂ) :
      ∀ (p : MvPolynomial (Fin m) ℂ) (q : MvPolynomial (Fin n) ℂ),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝔼[m]) (y : 𝔼[n]),
          ‖r.eval (fun i ↦ (e.symm (x, y) i : ℂ)) *
            (p.eval (fun i ↦ (x i : ℂ)) * q.eval (fun j ↦ (y j : ℂ)) * f (e.symm (x, y)))‖ ≤ C := by
    induction r using MvPolynomial.induction_on with
    | C c =>
      intro p q
      obtain ⟨C, hC, h⟩ := hf p q
      refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun x y ↦ ?_⟩
      rw [MvPolynomial.eval_C, norm_mul]
      exact mul_le_mul_of_nonneg_left (h x y) (norm_nonneg _)
    | add r s hr hs =>
      intro p q
      obtain ⟨C, hC, h₁⟩ := hr p q
      obtain ⟨D, hD, h₂⟩ := hs p q
      refine ⟨C + D, add_nonneg hC hD, fun x y ↦ ?_⟩
      rw [map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ x y) (h₂ x y))
    | mul_X r j hr =>
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) j
      · intro p q
        obtain ⟨C, hC, h⟩ := hr (p * MvPolynomial.X i) q
        refine ⟨C, hC, fun x y ↦ ?_⟩
        rw [map_mul, MvPolynomial.eval_X, show e.symm (x, y) (Fin.castAdd n i) = x i from
          finAddEquivProd_symm_castAdd x y i, hleft]
        simpa only [map_mul, MvPolynomial.eval_X] using h x y
      · intro p q
        obtain ⟨C, hC, h⟩ := hr p (q * MvPolynomial.X j)
        refine ⟨C, hC, fun x y ↦ ?_⟩
        rw [map_mul, MvPolynomial.eval_X, show e.symm (x, y) (Fin.natAdd m j) = y j from
          finAddEquivProd_symm_natAdd x y j, hright]
        simpa only [map_mul, MvPolynomial.eval_X] using h x y
  obtain ⟨C, hC, h⟩ := h r 1 1
  refine ⟨C, hC, fun z ↦ ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := e.symm.surjective z
  simpa only [map_one, one_mul] using h x y

/-- Paper: Theorem C.5.1.30(4), p. 962. On Euclidean Schwartz functions the
smooth currying map restricts to a linear homeomorphism for the weighted derivative
topologies, including the topology on the inner Schwartz range. -/
theorem exists_vectorSchwartz_curry (m n : ℕ) :
    ∃ e : vectorSchwartzSubmodule (m + n) ℂ ≃L[ℂ]
        vectorSchwartzSubmodule m (vectorSchwartzSubmodule n ℂ),
      ∀ f x y, ((e f).val x).val y = f.val (EuclideanSpace.finAddEquivProd.symm (x, y)) := by
  let S := vectorSchwartzSubmodule n ℂ
  let T := vectorSchwartzSubmodule (m + n) ℂ
  let W := vectorSchwartzSubmodule m S
  let regions : Set (Set (𝔼[n])) := {univ}
  let weights : Set (MvPolynomial (Fin n) ℂ) := univ
  let e : 𝔼[m + n] ≃L[ℝ] 𝔼[m] × 𝔼[n] := EuclideanSpace.finAddEquivProd
  have hS (f : S) := (mem_scalarSchwartz_iff_bounded_partials f.val).mp f.property
  have hs (f : S) := (hS f).1
  have : ContinuousSMul ℂ S := PolynormableSpace.continuousSMul ℂ S
  have : ContinuousSMul ℂ T := PolynormableSpace.continuousSMul ℂ T
  have : ContinuousSMul ℂ W := PolynormableSpace.continuousSMul ℂ W
  obtain ⟨q, hq, hq'⟩ := exists_scalar_derivative_seminorms S regions weights hs (by
    intro f β K p
    obtain ⟨C, _, hC⟩ := (hS f).2 ((List.finRange n).flatMap fun j ↦ List.replicate (β j) j) p.val
    exact ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y.val⟩)
  have hforward (f : T) : ∃ g : W, ∀ x y, (g.val x).val y = f.val (e.symm (x, y)) := by
    obtain ⟨hf, hfBound⟩ := (mem_scalarSchwartz_iff_bounded_partials f.val).mp f.property
    have hproduct (L : List (Fin (m + n))) (p : MvPolynomial (Fin m) ℂ) (s : MvPolynomial (Fin n) ℂ) :=
      bounded_product_of_polynomial_weights (L.foldl scalarCoordinatePartial f.val) (hfBound L) p s
    have hsection (L : List (Fin m)) (x : 𝔼[m]) :
        (fun y : 𝔼[n] ↦ (L.map (Fin.castAdd n)).foldl scalarCoordinatePartial f.val (e.symm (x, y))) ∈ S := by
      have hL := contDiff_foldl_coordPartial (L.map (Fin.castAdd n)) hf
      refine (mem_scalarSchwartz_iff_bounded_partials _).mpr ⟨contDiff_finAdd_section_right hL x, fun M p ↦ ?_⟩
      obtain ⟨C, hC, h⟩ := hproduct (L.map (Fin.castAdd n) ++ M.map (Fin.natAdd m)) 1 p
      refine ⟨C, hC, fun y ↦ ?_⟩
      rw [foldl_coordPartial_finAdd_section_right M hL x]
      simpa only [map_one, one_mul, List.foldl_append] using h x y
    have hbound (L : List (Fin (m + n))) (K : regions) (p : weights) (c : 𝔼[m]) (r : ℝ) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall c r, ∀ y ∈ K.val,
          ‖p.val.eval (fun j ↦ (y j : ℂ)) * L.foldl scalarCoordinatePartial f.val (e.symm (x, y))‖ ≤ C := by
      obtain ⟨C, hC, h⟩ := hproduct L 1 p.val
      exact ⟨C, hC, fun x _ y _ ↦ by simpa only [map_one, one_mul] using h x y⟩
    obtain ⟨F, hF, hFs, hpart⟩ := exists_curry_section_family S regions weights q hq hs
      (fun u β K p ↦ (hq' u β K p).2) hf hsection hbound
    have hdecay : HasVectorSchwartzDecay (F []) := by
      intro α p
      let A := (List.finRange m).flatMap fun i ↦ List.replicate (α i) i
      refine ⟨F A, hasPartials_of_section_family F hpart [] A, ?_⟩
      apply hq.isVonNBounded_iff_seminorm_bddAbove.mpr
      rintro ⟨β, K, s⟩
      let B := (List.finRange n).flatMap fun j ↦ List.replicate (β j) j
      obtain ⟨C, hC, h⟩ := hproduct (A.map (Fin.castAdd n) ++ B.map (Fin.natAdd m)) p s.val
      refine ⟨C, ?_⟩
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine (hq' _ β K s).2 C hC fun y _ ↦ ?_
      obtain ⟨D, hD⟩ := exists_weighted_partial_eval S hs β s.val y
      rw [← hD, map_smul, hD, smul_eq_mul]
      have heq : (F A x).val = fun y ↦ (A.map (Fin.castAdd n)).foldl scalarCoordinatePartial f.val
          (e.symm (x, y)) := funext (hF A x)
      rw [heq]
      change ‖p.eval (fun i ↦ (x i : ℂ)) * (s.val.eval (fun j ↦ (y j : ℂ)) *
        B.foldl scalarCoordinatePartial _ y)‖ ≤ C
      rw [foldl_coordPartial_finAdd_section_right B (contDiff_foldl_coordPartial (A.map (Fin.castAdd n)) hf) x]
      simpa only [List.foldl_append, mul_assoc] using h x y
    exact ⟨⟨F [], Submodule.mem_inf.mpr ⟨hFs [], hdecay⟩⟩, hF []⟩
  have hinverse (G : W) : (fun z ↦ (G.val (e z).1).val (e z).2) ∈ T := by
    let g (z : 𝔼[m + n]) := (G.val (e z).1).val (e z).2
    obtain ⟨hg, hdec⟩ := Submodule.mem_inf.mp G.property
    let K : regions := ⟨univ, mem_singleton univ⟩
    have hb (β : Fin n → ℕ) (y : 𝔼[n]) : ∃ j, ∃ K ∈ 𝓝 y,
        ∀ (u : S) x, x ∈ K → ‖scalarMultiPartial β u.val x‖ ≤ q j u := by
      let s : weights := ⟨1, mem_univ 1⟩
      refine ⟨(β, K, s), univ, univ_mem, fun u x hx ↦ ?_⟩
      simpa only [s, map_one, one_mul] using (hq' u β K s).1 x hx
    obtain ⟨F, hF₀, hpart, hSmooth, hF⟩ := exists_uncurry_section_family S q hq hs hb ⟨G.val, hg⟩
    refine (mem_scalarSchwartz_iff_bounded_partials g).mpr ⟨hSmooth, fun L r ↦ ?_⟩
    obtain ⟨α, β, hperm⟩ := exists_perm_grouped_finAdd L
    let A := (List.finRange m).flatMap fun i ↦ List.replicate (α i) i
    let B := (List.finRange n).flatMap fun j ↦ List.replicate (β j) j
    have hchain : HasVectorMultiPartial α G.val (F A) := by
      rw [← hF₀]
      exact hasPartials_of_section_family F hpart [] A
    have hEq (x : 𝔼[m]) (y : 𝔼[n]) : scalarMultiPartial β (F A x).val y =
        L.foldl scalarCoordinatePartial g (e.symm (x, y)) := by
      have hg' : ContDiff ℝ ∞ g := hSmooth
      rw [foldl_coordPartial_eq_of_perm hperm hg', List.foldl_append]
      have hfun : (F A x).val = fun y ↦ (A.map (Fin.castAdd n)).foldl scalarCoordinatePartial g
          (e.symm (x, y)) := funext (hF A x)
      change B.foldl scalarCoordinatePartial (F A x).val y = _
      rw [hfun, foldl_coordPartial_finAdd_section_right B (contDiff_foldl_coordPartial (A.map (Fin.castAdd n)) hg') x]
    apply bounded_polynomial_of_product_weights (L.foldl scalarCoordinatePartial g) _ r
    intro p s
    obtain ⟨D, hD, hDb⟩ := hdec α p
    obtain rfl := vectorMultiPartial_unique hD hchain
    let s' : weights := ⟨s, mem_univ s⟩
    obtain ⟨C, hC⟩ := hq.isVonNBounded_iff_seminorm_bddAbove.mp hDb (β, K, s')
    refine ⟨max C 0, le_max_right _ _, fun x y ↦ ?_⟩
    let v : S := p.eval (fun i ↦ (x i : ℂ)) • F A x
    have hv : q (β, K, s') v ≤ C := hC (mem_image_of_mem _ (mem_range_self x))
    have h := ((hq' v β K s').1 y (mem_univ y)).trans hv
    obtain ⟨L', hL'⟩ := exists_weighted_partial_eval S hs β s y
    change ‖s.eval (fun j ↦ (y j : ℂ)) * scalarMultiPartial β v.val y‖ ≤ C at h
    rw [← hL', show v = p.eval (fun i ↦ (x i : ℂ)) • F A x from rfl, map_smul, hL', smul_eq_mul, hEq] at h
    simpa only [mul_assoc] using h.trans (le_max_left C 0)
  obtain ⟨L, hL⟩ := exists_linearEquiv_finAdd_curry T W hforward hinverse
  have hC := isFrechetTVS_of_banach ℂ
  refine exists_continuousLinearEquiv_finAdd_curry S T W
    (vectorSchwartzSubmodule_isFrechetTVS hC)
    (vectorSchwartzSubmodule_isFrechetTVS (vectorSchwartzSubmodule_isFrechetTVS hC))
    (continuous_smooth_eval T univ rfl (mem_univ 1)) (fun x y ↦ ?_) L hL
  exact (continuous_smooth_eval S univ rfl (mem_univ 1) y).comp
    (continuous_smooth_eval W univ rfl (mem_univ 1) x)

end Currying

end RiemannMasullo
