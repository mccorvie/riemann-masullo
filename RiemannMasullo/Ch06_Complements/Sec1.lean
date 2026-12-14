module

public import RiemannMasullo.Ch06_Complements.Sec1a
public import RiemannMasullo.Ch06_Complements.Sec1b
public import RiemannMasullo.Ch06_Complements.Sec1c
public import RiemannMasullo.Ch06_Complements.Sec1d
public import RiemannMasullo.Ch06_Complements.Sec1e

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Basic
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Completion
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual

/-! # The relative Čech sequence

Masullo, §6.1, pp. 293–297. -/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set Topology UniformSpace
open scoped NNReal

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "mₛ" => continuousSIdeleQuotientNorm F S
local notation "Ω" => PontryaginDual (sIdeleQuotientNorm F S).ker
local notation "tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "Θₛ" => SLocalAdelicThetaSpace F S
local notation "I₊" => Ioi (0 : ℝ)
local notation "I₋" => Iio (1 : ℝ)
local notation "I₀" => Ioo (0 : ℝ) 1
local notation "chart(" B ")" => Completion (InductiveTensor (SchwartzBruhat Ω) (SchwartzBergman B))
local notation "pairs" => chart(I₊) × chart(I₋)

local notation "surjₛ" => (sIdeleQuotientNormSection_rightInverse F S).surjective
local notation "modₛ" => (show IsModulation mₛ from
  ⟨isProperMap_sIdeleQuotientNorm F S, (surjₛ).exists.mp (exists_ne (1 : ℝ≥0ˣ))⟩)
local notation "coord(" B ", " ho ", " hc ", " hn ")" =>
  (existsUnique_relativeCauchyRealization mₛ modₛ surjₛ B ho hc hn).exists.choose
local notation "coord₊" => coord(I₊, isOpen_Ioi, ordConnected_Ioi, nonempty_Ioi)
local notation "coord₋" => coord(I₋, isOpen_Iio, ordConnected_Iio, nonempty_Iio)
local notation "coord₀" => coord(I₀, isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.mpr zero_lt_one)
local notation "twist(" χ ", " s ")" => quasiCharacterNormTwist (sIdeleQuotientNorm F S) (mₛ).continuous
  ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ)) (s)

variable (τ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S) (hτ : RightInverse τ (sIdeleQuotientNorm F S))

local notation "liftχ(" ω ")" => (existsUnique_sLocalNormSectionCharacter τ hτ (ω)).exists.choose
local notation "ρ(" ω ", " s ")" => sLocalRhoFactor (F := F) (S := S) (twist(liftχ(ω), s))

section UniqueCoordinateDifference

private theorem exact_of_unique_coordinate_difference {X Y E A : Type*} [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] [SeparatingDual ℂ E] {B : Set ℝ}
    (U : X → Y) (C : E →ₗ[ℂ] (A → SchwartzBergman B)) (a b : Y → A → ℂ → ℂ)
    (hD : ∃! D : Y →L[ℂ] E, ∀ (p : Y) (ω : A) (s : ℂ), s.re ∈ B →
      (C (D p) ω).val s = a p ω s - b p ω s)
    (hU : ∀ p, p ∈ Set.range U ↔ ∀ (ω : A) (s : ℂ), s.re ∈ B → a p ω s = b p ω s) :
    Exact U hD.exists.choose := by
  let D := hD.exists.choose
  have hval := hD.exists.choose_spec
  have h0 (ω : A) : C 0 ω = 0 := congrFun (map_zero C) ω
  intro p
  constructor
  · intro hp
    refine (hU p).mpr fun ω s hs ↦ sub_eq_zero.mp ((hval p ω s hs).symm.trans ?_)
    exact (congrArg (fun x : E ↦ (C x ω).val s) hp).trans
      (congrArg (fun v : SchwartzBergman B ↦ v.val s) (h0 ω))
  · intro hp
    change D p = 0
    by_contra hn
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero' (R := ℂ) (D p) hn
    let T := D + (ℓ.comp D).smulRight (D p)
    have hT (q : Y) (ω : A) (s : ℂ) (hs : s.re ∈ B) :
        (C (T q) ω).val s = a q ω s - b q ω s := by
      have hz := (hval p ω s hs).trans (sub_eq_zero.mpr ((hU p).mp hp ω s hs))
      change (C (D q + ℓ (D q) • D p) ω).val s = _
      rw [map_add, map_smul]
      change (C (D q) ω).val s + ℓ (D q) * (C (D p) ω).val s = _
      rw [hz, mul_zero, add_zero, hval q ω s hs]
    have heq := DFunLike.congr_fun (hD.unique hT hval) p
    change D p + ℓ (D p) • D p = D p at heq
    have hz : ℓ (D p) • D p = 0 := add_left_cancel (heq.trans (add_zero (D p)).symm)
    exact hn ((smul_eq_zero.mp hz).resolve_left hℓ)

end UniqueCoordinateDifference

/-- Paper: Theorem 6.1.2.1, p. 285. Exactness at the chart pair identifies
the kernel of Δ with the image of the simultaneous Mellin map U. -/
theorem sLocalRelativeCech_exact :
    Exact (sLocalRelativeZetaPair τ hτ) (sLocalRelativeCechDifference τ hτ) := by
  let : PolynormableSpace ℂ chart(I₀) := polynormableSpace_completion
  let : IsTopologicalAddGroup chart(I₀) := PolynormableSpace.isTopologicalAddGroup ℂ _
  let : SeparatingDual ℂ chart(I₀) := polynormableSpace_separatingDual ℂ _
  refine exact_of_unique_coordinate_difference (sLocalRelativeZetaPair τ hτ) (coord₀).toLinearMap
    (fun p ω s ↦ (coord₊ p.1 ω).val s) (fun p ω s ↦ ρ(ω, s) * (coord₋ p.2 ω).val s)
    (existsUnique_sLocalRelativeCechDifference τ hτ) ?_
  intro p
  exact (SetLike.ext_iff.mp (sLocalRelativeZetaPair_range τ hτ) p).trans
    (mem_sLocalRelativeZetaMatching_iff τ hτ p)

section ChartScalarLift

open scoped TensorProduct
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "Γ" => PontryaginDual m.toMonoidHom.ker
local notation "C(" B ")" => Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman B))
local notation "j(" B "," o "," c "," b ")" => (existsUnique_relativeCauchyRealization m hm hsurj B o c b).exists.choose

private theorem relativeChart_scalar_map {I J : Set ℝ}
    (oi : IsOpen I) (ci : I.OrdConnected) (ni : I.Nonempty) (oj : IsOpen J) (cj : J.OrdConnected) (nj : J.Nonempty)
    (f : SchwartzBergman I →L[ℂ] SchwartzBergman J) :
    ∃ T : C(I) →L[ℂ] C(J), ∀ x w, j(J,oj,cj,nj) (T x) w = f (j(I,oi,ci,ni) x w) := by
  let : T2Space (SchwartzBruhat Γ) := schwartzBruhat_t2_of_stages
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman I) := (schwartzBergman_frechet I oi ci ni).2.2.1
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman J) := (schwartzBergman_frechet J oj cj nj).2.2.1
  exact completed_tensor_map_right (fun (a : SchwartzBruhat Γ) w ↦ a w) f (j(I,oi,ci,ni)) (j(J,oj,cj,nj))
    (existsUnique_relativeCauchyRealization m hm hsurj I oi ci ni).exists.choose_spec
    (existsUnique_relativeCauchyRealization m hm hsurj J oj cj nj).exists.choose_spec

end ChartScalarLift
section ScalarChartSplit

open Filter
open scoped ENNReal Topology NumberField.AdeleRing

local notation "rightInterval" => Ioi (0 : ℝ)
local notation "leftInterval" => Iio (1 : ℝ)
local notation "overlapInterval" => Ioo (0 : ℝ) 1
local notation "rightHalf" => Complex.re ⁻¹' rightInterval
local notation "leftHalf" => Complex.re ⁻¹' leftInterval
local notation "overlap" => Complex.re ⁻¹' overlapInterval
local notation "B⁺" => SchwartzBergman rightInterval
local notation "B⁻" => SchwartzBergman leftInterval
local notation "B⁰" => SchwartzBergman overlapInterval

private theorem sLocalZetaPair_first_component_attained_cutoff (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (t : ℝ)
    (htail : ∀ x ∉ Icc (0 : ℝ) 1, θ =ᶠ[𝓝 x] (fun _ ↦ 0) ∨
      (θ =ᶠ[𝓝 x] (fun _ ↦ 1) ∧ t * x ≤ 0)) :
    (fun x ↦ Real.exp (t * x) * θ x).HasTemperateGrowth := by
  let h (x : ℝ) := Real.exp (t * x) * θ x
  have hd : ContDiff ℝ (⊤ : ℕ∞) h := ((contDiff_const.mul contDiff_id).exp).mul hθ
  refine ⟨hd, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    (hd.continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  refine ⟨0, max C (|t| ^ n), fun x ↦ ?_⟩
  simp only [pow_zero, mul_one]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  apply le_trans _ (le_max_right _ _)
  rcases htail x hx with hzero | ⟨hone, htx⟩
  · have hh : h =ᶠ[𝓝 x] (fun _ ↦ 0) := hzero.mono fun y hy ↦ by simp [h, hy]
    rw [hh.iteratedDeriv_eq n]
    change ‖iteratedDeriv n (0 : ℝ → ℝ) x‖ ≤ _
    rw [iteratedDeriv_const_zero, norm_zero]
    positivity
  · have hh : h =ᶠ[𝓝 x] (fun y ↦ Real.exp (t*y)) := hone.mono fun y hy ↦ by simp [h, hy]
    rw [hh.iteratedDeriv_eq n, iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr htx)

private theorem sLocalCech_cutoff_map (I : Set ℝ) (hne : I.Nonempty) (k : ℝ → ℝ)
    (hk : ∀ a : I, ∃ d : overlapInterval,
      (fun x ↦ Real.exp (((a : ℝ) - d) * x) * k x).HasTemperateGrowth) :
    ∃ T : PositiveRealExponentialDecay overlapInterval →L[ℂ] PositiveRealExponentialDecay I,
      ∀ (f : PositiveRealExponentialDecay overlapInterval) x,
        (T f).val x = (k x : ℂ) * f.val x := by
  choose d hd using hk
  let w (a : I) (x : ℝ) := ((Real.exp (((a : ℝ) - d a) * x) * k x : ℝ) : ℂ)
  have hw (a : I) : (w a).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (hd a)
  let E := PositiveRealExponentialDecay overlapInterval
  let U (a : I) : E →L[ℂ] SchwartzMap ℝ ℂ :=
    (SchwartzMap.smulLeftCLM ℂ (w a)).comp
      ⟨logExponentialDecayTwist overlapInterval (d a),
        (continuous_apply (d a)).comp (positiveRealExponentialDecay_isEmbedding overlapInterval
          (Set.nonempty_Ioo.mpr zero_lt_one)).continuous⟩
  have hU (a : I) (f : E) (x : ℝ) :
      U a f x = (Real.exp ((a : ℝ) * x) : ℂ) * ((k x : ℂ) * f.val x) := by
    change SchwartzMap.smulLeftCLM ℂ (w a) (logExponentialDecayTwist overlapInterval (d a) f) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply (hw a), smul_eq_mul,
      show logExponentialDecayTwist overlapInterval (d a) f x = _ from
        logExponentialDecayTwist_apply overlapInterval (d a) f x]
    dsimp only [w]
    push_cast
    rw [show (a.val : ℂ) * x = ((a.val : ℂ) - d a) * x + d a * x by ring, Complex.exp_add]
    ring
  have hmem (f : E) : (fun x ↦ (k x : ℂ) * f.val x) ∈ logExponentialDecaySubmodule I :=
    (Submodule.mem_iInf _).mpr fun a ↦ ⟨U a f, funext (hU a f)⟩
  let T : E →ₗ[ℂ] PositiveRealExponentialDecay I :=
    { toFun := fun f ↦ ⟨_, hmem f⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun x ↦ mul_add _ _ _)
      map_smul' := fun c f ↦ Subtype.ext (funext fun x ↦ mul_left_comm _ _ _) }
  refine ⟨⟨T, ?_⟩, fun _ _ ↦ rfl⟩
  apply (positiveRealExponentialDecay_isEmbedding I hne).continuous_iff.mpr
  apply continuous_pi
  intro a
  refine (U a).continuous.congr (fun f ↦ SchwartzMap.ext fun x ↦ ?_)
  exact (hU a f x).trans (logExponentialDecayTwist_apply I a (T f) x).symm

private theorem sLocalCechBergman_split :
    ∃ (A : B⁰ →L[ℂ] B⁺) (B : B⁰ →L[ℂ] B⁻), ∀ f,
      EqOn f.val (fun z ↦ (A f).val z + (B f).val z) overlap := by
  let hne := Set.nonempty_Ioo.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  let M := positiveRealFourierMellin overlapInterval isOpen_Ioo ordConnected_Ioo hne
  let θ := Real.smoothTransition
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := Real.smoothTransition.contDiff
  have hneg (x : ℝ) (hx : x < 0) : θ =ᶠ[𝓝 x] (fun _ ↦ 0) :=
    (eventually_lt_nhds hx).mono fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
  have hpos (x : ℝ) (hx : 1 < x) : θ =ᶠ[𝓝 x] (fun _ ↦ 1) :=
    (eventually_gt_nhds hx).mono fun _ hy ↦ Real.smoothTransition.one_of_one_le hy.le
  obtain ⟨r, hr⟩ := sLocalCech_cutoff_map rightInterval nonempty_Ioi (fun x ↦ 1 - θ x) (by
    intro a
    let d := min a.val (1 / 2)
    have hd : d ∈ overlapInterval := ⟨lt_min a.property (by norm_num),
      (min_le_right ..).trans_lt (by norm_num)⟩
    refine ⟨⟨d, hd⟩, sLocalZetaPair_first_component_attained_cutoff _ (contDiff_const.sub hθ) _ ?_⟩
    intro x hx
    rcases not_and_or.mp hx with h | h
    · have h' := lt_of_not_ge h
      exact Or.inr ⟨(hneg x h').mono (fun y hy ↦ by simp [hy]),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (min_le_left ..)) h'.le⟩
    · exact Or.inl ((hpos x (lt_of_not_ge h)).mono fun y hy ↦ by simp [hy]))
  obtain ⟨l, hl⟩ := sLocalCech_cutoff_map leftInterval nonempty_Iio θ (by
    intro a
    let d := max a.val (1 / 2)
    have hd : d ∈ overlapInterval := ⟨lt_of_lt_of_le (by norm_num) (le_max_right ..),
      max_lt a.property (by norm_num)⟩
    refine ⟨⟨d, hd⟩, sLocalZetaPair_first_component_attained_cutoff _ hθ _ ?_⟩
    intro x hx
    rcases not_and_or.mp hx with h | h
    · exact Or.inl (hneg x (lt_of_not_ge h))
    · have h' := lt_of_not_ge h
      exact Or.inr ⟨hpos x h', mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_max_left ..)) (zero_le_one.trans h'.le)⟩)
  let U := positiveRealFourierMellin rightInterval isOpen_Ioi ordConnected_Ioi nonempty_Ioi
  let V := positiveRealFourierMellin leftInterval isOpen_Iio ordConnected_Iio nonempty_Iio
  refine ⟨U.toContinuousLinearMap.comp (r.comp M.symm.toContinuousLinearMap),
    V.toContinuousLinearMap.comp (l.comp M.symm.toContinuousLinearMap), fun b z hz ↦ ?_⟩
  let p := M.symm b
  have hM := positiveRealFourierMellin_apply overlapInterval isOpen_Ioo ordConnected_Ioo hne p z hz
  change (M p).val z = _ at hM
  rw [M.apply_symm_apply b] at hM
  have hs := (hasMellin_add (positiveRealExponentialDecay_mellinConvergent rightInterval (r p) z hz.1)
    (positiveRealExponentialDecay_mellinConvergent leftInterval (l p) z hz.2)).2
  have hsum (x : ℝ) : p.val x = (r p).val x + (l p).val x := by
    rw [hr, hl]
    push_cast
    ring
  exact hM.trans ((congrArg (fun f ↦ mellin f z) (funext fun t ↦ hsum (Real.log t))).trans
    (hs.trans (congrArg₂ (· + ·) (positiveRealFourierMellin_apply _ _ _ _ (r p) z hz.1).symm
      (positiveRealFourierMellin_apply _ _ _ _ (l p) z hz.2).symm)))

end ScalarChartSplit
section ReflectedSplitting

private theorem reflected_multiplier {P N D : Type*}
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N] [Group D]
    (p : P →L[ℂ] (D → SchwartzBergman I₊)) (n : N →L[ℂ] (D → SchwartzBergman I₋))
    (J : P ≃L[ℂ] N) (hJ : ∀ x w z, z.re ∈ I₋ → (n (J x) w).val z = (p x w⁻¹).val (1-z))
    (ρ : D → ℂ → ℂ) (M : P →L[ℂ] P)
    (hM : ∀ x w, EqOn (p (M x) w).val (fun z ↦ ρ w z*(p x w).val z) (Complex.re ⁻¹' I₊)) :
    ∃ V : N →L[ℂ] N, ∀ x w z, z.re ∈ I₋ → (n (V x) w).val z = ρ w⁻¹ (1-z)*(n x w).val z := by
  let V := J.toContinuousLinearMap.comp (M.comp J.symm.toContinuousLinearMap)
  refine ⟨V,fun x w z hz ↦ ?_⟩
  have hp : (1-z).re ∈ I₊ := by simpa only [Complex.sub_re,Complex.one_re,mem_Ioi] using sub_pos.mpr hz
  have hx := hJ (J.symm x) w z hz
  rw [J.apply_symm_apply] at hx
  exact (hJ (M (J.symm x)) w z hz).trans ((hM _ _ hp).trans (congrArg (ρ w⁻¹ (1-z)*·) hx.symm))

private theorem rightInverse_of_chart_split {P N O D : Type*}
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [AddCommGroup O] [Module ℂ O] [TopologicalSpace O] [Group D]
    (p : P →L[ℂ] (D → SchwartzBergman I₊)) (n : N →L[ℂ] (D → SchwartzBergman I₋))
    (e : O →L[ℂ] (D → SchwartzBergman I₀)) (he : Injective e)
    (ρ : D → ℂ → ℂ) (hρ : ∀ (w : D) (z : ℂ), z.re ∈ I₀ → ρ w z * ρ w⁻¹ (1-z) = 1)
    (T : P × N →L[ℂ] O) (hT : ∀ q w z, z.re ∈ I₀ →
      (e (T q) w).val z = (p q.1 w).val z - ρ w z*(n q.2 w).val z)
    (A : O →L[ℂ] P) (B : O →L[ℂ] N)
    (hcut : ∀ x w z, z.re ∈ I₀ → (e x w).val z = (p (A x) w).val z + (n (B x) w).val z)
    (V : N →L[ℂ] N)
    (hV : ∀ x w z, z.re ∈ I₋ → (n (V x) w).val z = ρ w⁻¹ (1-z)*(n x w).val z) :
    ∃ R : O →L[ℂ] (P × N), RightInverse R T := by
  let R := A.prod (-(V.comp B))
  refine ⟨R, fun x ↦ he (funext fun w ↦ relativeBergman_ext fun z hz ↦ ?_)⟩
  have h := hT (R x) w z hz
  change (e (T (R x)) w).val z = (p (A x) w).val z - ρ w z*(n (-(V (B x))) w).val z at h
  rw [map_neg] at h
  change _ = (p (A x) w).val z - ρ w z * (-((n (V (B x)) w).val z)) at h
  rw [h,hV _ _ _ hz.2,mul_neg,← mul_assoc,hρ _ _ hz,one_mul,sub_neg_eq_add]
  exact (hcut _ _ _ hz).symm

private theorem split_relative_chart_of_witnesses {P N O D : Type*}
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [AddCommGroup O] [Module ℂ O] [TopologicalSpace O] [Group D]
    (p : P →L[ℂ] (D → SchwartzBergman I₊)) (n : N →L[ℂ] (D → SchwartzBergman I₋))
    (e : O →L[ℂ] (D → SchwartzBergman I₀)) (he : Injective e)
    (ρ : D → ℂ → ℂ) (hρ : ∀ (w : D) (z : ℂ), z.re ∈ I₀ → ρ w z * ρ w⁻¹ (1-z) = 1)
    (T : P × N →L[ℂ] O) (hT : ∀ q w z, z.re ∈ I₀ →
      (e (T q) w).val z = (p q.1 w).val z - ρ w z*(n q.2 w).val z)
    (hJ : ∃ J : P ≃L[ℂ] N, ∀ x w z, z.re ∈ I₋ → (n (J x) w).val z = (p x w⁻¹).val (1-z))
    (hM : ∃ M : P →L[ℂ] P, ∀ x w, EqOn (p (M x) w).val
      (fun z ↦ ρ w z * (p x w).val z) (Complex.re ⁻¹' I₊))
    (hA : ∀ f : SchwartzBergman I₀ →L[ℂ] SchwartzBergman I₊, ∃ A : O →L[ℂ] P,
      ∀ x w, p (A x) w = f (e x w))
    (hB : ∀ f : SchwartzBergman I₀ →L[ℂ] SchwartzBergman I₋, ∃ B : O →L[ℂ] N,
      ∀ x w, n (B x) w = f (e x w)) : ∃ R : O →L[ℂ] P × N, RightInverse R T := by
  obtain ⟨a,b,hcut⟩ := sLocalCechBergman_split
  obtain ⟨A,ha⟩ := hA a
  obtain ⟨B,hb⟩ := hB b
  obtain ⟨J,hJ⟩ := hJ
  obtain ⟨M,hM⟩ := hM
  obtain ⟨V,hV⟩ := reflected_multiplier p n J hJ ρ M hM
  refine rightInverse_of_chart_split p n e he ρ hρ T hT A B ?_ V hV
  intro x w z hz
  rw [ha,hb]
  exact hcut (e x w) hz

end ReflectedSplitting

/-- Paper: Theorem 6.1.2.1, p. 285. The overlap difference admits a
continuous linear right inverse on the full character-valued overlap chart. -/
theorem sLocalRelativeCech_rightInverse :
    ∃ R : chart(I₀) →L[ℂ] pairs, RightInverse R (sLocalRelativeCechDifference τ hτ) := by
  let : PolynormableSpace ℂ chart(I₋) := polynormableSpace_completion
  let : IsTopologicalAddGroup chart(I₋) := PolynormableSpace.isTopologicalAddGroup ℂ _
  exact split_relative_chart_of_witnesses (P := chart(I₊)) (N := chart(I₋)) (O := chart(I₀)) (D := Ω)
    coord₊ coord₋ coord₀ ((relativeChart_coordinates_properties (G := Jₛ) mₛ modₛ surjₛ I₀ isOpen_Ioo
      ordConnected_Ioo (nonempty_Ioo.mpr zero_lt_one) τ hτ).1) (fun w z ↦ ρ(w,z))
    (fun w z hz ↦ (congrArg (fun χ : PontryaginDual Jₛ ↦ ρ(w,z) * sLocalRhoFactor (F := F) (S := S) (twist(χ,1-z)))
      (normSectionCharacter_inv τ hτ w)).trans (decayFourier_rho_mul_reflect (S := S) liftχ(w) z hz))
    (sLocalRelativeCechDifference τ hτ) (existsUnique_sLocalRelativeCechDifference τ hτ).exists.choose_spec
    (relativeChartReflection (F := F) (S := S)) (sLocalRelativeRho_multiplier τ hτ I₊ I₊ isOpen_Ioi
      ordConnected_Ioi nonempty_Ioi isOpen_Ioi ordConnected_Ioi nonempty_Ioi Subset.rfl Subset.rfl)
    (relativeChart_scalar_map (G := Jₛ) mₛ modₛ surjₛ (I := I₀) (J := I₊) isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.mpr zero_lt_one)
      isOpen_Ioi ordConnected_Ioi nonempty_Ioi)
    (relativeChart_scalar_map (G := Jₛ) mₛ modₛ surjₛ (I := I₀) (J := I₋) isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.mpr zero_lt_one)
      isOpen_Iio ordConnected_Iio nonempty_Iio)

/-- Paper: Theorem 6.1.2.1, p. 285. Changing the second chart to positive
weights inverts its character and reflects its exponent. In those coordinates
the overlap difference evaluates the second input at the inverted character and 1 − s. -/
theorem sLocalRelativeCech_positiveCharts :
    ∃ J : chart(I₊) ≃L[ℂ] chart(I₋),
      (∀ (c : chart(I₊)) (ω : Ω) (s : ℂ), s.re ∈ I₋ →
        (coord₋ (J c) ω).val s = (coord₊ c ω⁻¹).val (1 - s)) ∧
      ∀ (a c : chart(I₊)) (ω : Ω) (s : ℂ), s.re ∈ I₀ →
        (coord₀ (sLocalRelativeCechDifference τ hτ (a, J c)) ω).val s =
          (coord₊ a ω).val s - ρ(ω, s) * (coord₊ c ω⁻¹).val (1 - s) := by
  refine (relativeChartReflection (F := F) (S := S)).elim fun J hJ ↦ ?_
  refine ⟨J, hJ, fun a c ω s hs ↦ ?_⟩
  have he := (existsUnique_sLocalRelativeCechDifference τ hτ).exists.choose_spec (a, J c) ω s hs
  exact he.trans (congrArg (fun v : ℂ ↦ (coord₊ a ω).val s - ρ(ω, s) * v) (hJ c ω s hs.2))

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec4

local notation "decay(" B ")" => ModulatedExponentialDecay mₛ B
local notation "Mellin(" B ", " f ", " χ ", " s ", " hs ")" =>
  modulatedFourierMellin mₛ B modₛ (sLocalQuotientTamagawaMeasure F S) (f)
    ⟨twist(χ, s), by
      change quasiCharacterAbscissa _ _ _ (twist(χ, s)) ∈ B
      rw [quasiCharacterAbscissa_of_unitary_twist _ _ _ _ (χ) (s) (fun _ ↦ rfl)]
      exact hs⟩

section ConjugateChartSequence

private theorem conjugate_relativeChart_sequence {X A B C D : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
    (e : A ≃L[ℂ] B) (m : C ≃L[ℂ] D) (v : X →L[ℂ] A) (u : X →L[ℂ] B)
    (d : B →L[ℂ] D) (hv : ∀ x, e (v x) = u x)
    (hemb : IsClosedEmbedding u) (hexact : Exact u d)
    (hsection : ∃ R : D →L[ℂ] B, RightInverse R d) :
    ∃ a : A →L[ℂ] C, (∀ p, m (a p) = d (e p)) ∧ IsClosedEmbedding v ∧ Exact v a ∧
      ∃ R : C →L[ℂ] A, RightInverse R a := by
  let a := m.symm.toContinuousLinearMap.comp (d.comp e.toContinuousLinearMap)
  have ha (p : A) : m (a p) = d (e p) := m.apply_symm_apply _
  have hcomp : e ∘ v = u := funext hv
  refine ⟨a, ha, e.toHomeomorph.isClosedEmbedding.of_comp_iff.mp (hcomp.symm ▸ hemb), ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      have hz : d (e p) = 0 := (ha p).symm.trans ((congrArg m hp).trans (map_zero m))
      obtain ⟨x, hx⟩ := (hexact (e p)).mp hz
      exact ⟨x, e.injective ((hv x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      apply m.injective
      exact (ha _).trans ((congrArg d (hv x)).trans
        ((hexact.apply_apply_eq_zero x).trans (map_zero m).symm))
  · obtain ⟨R, hR⟩ := hsection
    refine ⟨e.symm.toContinuousLinearMap.comp (R.comp m.toContinuousLinearMap), fun x ↦ m.injective ?_⟩
    exact (ha _).trans ((congrArg d (e.apply_symm_apply (R (m x)))).trans (hR (m x)))

end ConjugateChartSequence

private theorem conjugate_sequence_via_product {X A P N B O : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup O] [Module ℂ O] [TopologicalSpace O]
    (E : A ≃L[ℂ] P) (J : P ≃L[ℂ] N) (M : B ≃L[ℂ] O)
    (V : X →L[ℂ] (A × A)) (U : X →L[ℂ] (P × N)) (Δ : (P × N) →L[ℂ] O)
    (hv : ∀ x, U x = (E (V x).1, J (E (V x).2)))
    (hu : IsClosedEmbedding U) (he : Exact U Δ) (hr : ∃ R : O →L[ℂ] (P × N), RightInverse R Δ)
    {Q : ((A × A) →L[ℂ] B) → Prop}
    (hq : ∀ D : (A × A) →L[ℂ] B, (∀ p, M (D p) = Δ (E p.1, J (E p.2))) → Q D) :
    ∃ D : (A × A) →L[ℂ] B, Q D ∧ IsClosedEmbedding V ∧ Exact V D ∧
      ∃ R : B →L[ℂ] (A × A), RightInverse R D := by
  let e := E.prodCongr (E.trans J)
  exact (conjugate_relativeChart_sequence e M V U Δ (fun x ↦ (hv x).symm) hu he hr).imp
    fun D h ↦ ⟨hq D h.1, h.2⟩

private theorem transport_split_graph {X A P N B O : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup O] [Module ℂ O] [TopologicalSpace O]
    (U : X →L[ℂ] P × N) (Δ : (P × N) →L[ℂ] O)
    (PS : (A ≃L[ℂ] P) → Prop) (NS : (P ≃L[ℂ] N) → Prop) (OS : (B ≃L[ℂ] O) → Prop)
    (VS : (X →L[ℂ] A × A) → Prop) (US : (X →L[ℂ] P × N) → Prop)
    (DS : ((A × A) →L[ℂ] B) → Prop)
    {pinj oinj : Prop}
    (hm : ∃ E : A ≃L[ℂ] P, pinj ∧ PS E ∧ ∃ J : P ≃L[ℂ] N, NS J ∧
      ∃ V : X →L[ℂ] A × A, VS V ∧ ∃ u : X →L[ℂ] P × N, US u ∧ Injective u ∧
        ∀ x, u x = (E (V x).1, J (E (V x).2)))
    (ho : ∃ M : B ≃L[ℂ] O, oinj ∧ OS M) (hu : ∀ u, US u → u = U)
    (hE : IsClosedEmbedding U) (he : Exact U Δ)
    (hr : ∃ R : O →L[ℂ] (P × N), RightInverse R Δ)
    (hD : ∀ (E : A ≃L[ℂ] P), PS E → ∀ M : B ≃L[ℂ] O, OS M → ∀ J : P ≃L[ℂ] N, NS J →
      ∀ D : (A × A) →L[ℂ] B, (∀ p, M (D p) = Δ (E p.1, J (E p.2))) → DS D) :
    ∃ (V : X →L[ℂ] A × A) (D : (A × A) →L[ℂ] B), VS V ∧ DS D ∧
      IsClosedEmbedding V ∧ Exact V D ∧ ∃ R : B →L[ℂ] (A × A), RightInverse R D := by
  obtain ⟨E, _, hP, J, hN, V, hV, u, hU, _, hv⟩ := hm
  obtain ⟨M, _, hO⟩ := ho
  obtain rfl := hu u hU
  refine ⟨V, ?_⟩
  exact (conjugate_sequence_via_product E J M V u Δ hv hE he hr (hD E hP M hO J hN)).imp
    fun D h ↦ ⟨hV, h⟩

local notation "PositiveMellin(" E ")" =>
  ∀ (f : decay(I₊)) (ω : Ω) (s : ℂ) (hs : s.re ∈ I₊),
    (coord₊ ((E) f) ω).val s = Mellin(I₊, f, liftχ(ω), s, hs)
local notation "ReflectedCharts(" J ")" =>
  ∀ (c : chart(I₊)) (ω : Ω) (s : ℂ), s.re ∈ I₋ →
    (coord₋ ((J) c) ω).val s = (coord₊ c ω⁻¹).val (1 - s)
local notation "ThetaOnFunctions(" V ")" =>
  ∀ (f : tests) (g : Jₛ),
    ((V) (Submodule.Quotient.mk f)).1.val g = sLocalAdelicThetaOnClasses F S f g ∧
    ((V) (Submodule.Quotient.mk f)).2.val g = sLocalAdelicThetaOnClasses F S (sAdeleSchwartzFourier f) g
local notation "RelativeZetaOnTests(" U ")" =>
  ∀ (f : tests) (ω : Ω),
    (coord₊ ((U) (Submodule.Quotient.mk f)).1 ω, coord₋ ((U) (Submodule.Quotient.mk f)).2 ω) =
      sLocalZetaPair liftχ(ω) (Submodule.Quotient.mk f)

local notation "MellinCoordinates(" B ", " j ", " E ")" =>
  ∀ (f : decay(B)) (ω : Ω) (s : ℂ) (hs : s.re ∈ B),
    ((j) ((E) f) ω).val s = Mellin(B, f, liftχ(ω), s, hs)

private theorem relativeCech_mellin_formula
    (E : decay(I₊) ≃L[ℂ] chart(I₊)) (hE : MellinCoordinates(I₊, coord₊, E))
    (M : decay(I₀) ≃L[ℂ] chart(I₀)) (hM : MellinCoordinates(I₀, coord₀, M))
    (J : chart(I₊) ≃L[ℂ] chart(I₋))
    (hJ : ∀ (c : chart(I₊)) (ω : Ω) (s : ℂ), s.re ∈ I₋ →
      (coord₋ (J c) ω).val s = (coord₊ c ω⁻¹).val (1 - s))
    (D : decay(I₊) × decay(I₊) →L[ℂ] decay(I₀))
    (hD : ∀ p, M (D p) = sLocalRelativeCechDifference τ hτ (E p.1, J (E p.2)))
    (p : decay(I₊) × decay(I₊)) (ω : Ω) (s : ℂ) (hs : s.re ∈ I₀) :
    Mellin(I₀, D p, liftχ(ω), s, hs) = Mellin(I₊, p.1, liftχ(ω), s, hs.1) -
      ρ(ω, s) * Mellin(I₊, p.2, liftχ(ω)⁻¹, 1 - s, sub_pos.mpr hs.2) := by
  have hp : (1 - s).re ∈ I₊ := sub_pos.mpr hs.2
  have hinv : Mellin(I₊, p.2, liftχ(ω⁻¹), 1 - s, hp) = Mellin(I₊, p.2, liftχ(ω)⁻¹, 1 - s, hp) :=
    congrArg (fun χ : PontryaginDual Jₛ ↦ Mellin(I₊, p.2, χ, 1 - s, hp)) (normSectionCharacter_inv τ hτ ω)
  let ev (c : chart(I₀)) := (coord₀ c ω).val s
  have h := (existsUnique_sLocalRelativeCechDifference τ hτ).exists.choose_spec (E p.1, J (E p.2)) ω s hs
  calc
    _ = ev (M (D p)) := (hM (D p) ω s hs).symm
    _ = ev (sLocalRelativeCechDifference τ hτ (E p.1, J (E p.2))) := congrArg ev (hD p)
    _ = (coord₊ (E p.1) ω).val s - ρ(ω, s) * (coord₋ (J (E p.2)) ω).val s := h
    _ = _ := congrArg₂ (fun x y : ℂ ↦ x - ρ(ω, s) * y) (hE p.1 ω s hs.1)
      ((hJ (E p.2) ω s hs.2).trans ((hE p.2 ω⁻¹ (1 - s) hp).trans hinv))

/-- Paper: Theorem 6.1.2.1, p. 285. Under Fourier–Mellin transformation the
split sequence acts on weighted Schwartz–Bruhat functions on J. In positive
weights its first arrow takes a representative to its theta function and the
theta function of its additive Fourier transform. -/
theorem sLocalRelativeCech_onFunctions :
    ∃ (V : Θₛ →L[ℂ] decay(I₊) × decay(I₊)) (D : decay(I₊) × decay(I₊) →L[ℂ] decay(I₀)),
      (∀ (f : tests) (g : Jₛ), let p := V (Submodule.Quotient.mk f)
        p.1.val g = sLocalAdelicThetaOnClasses F S f g ∧
        p.2.val g = sLocalAdelicThetaOnClasses F S (sAdeleSchwartzFourier f) g) ∧
      (∀ (p : decay(I₊) × decay(I₊)) (ω : Ω) (s : ℂ) (hs : s.re ∈ I₀),
        Mellin(I₀, D p, liftχ(ω), s, hs) = Mellin(I₊, p.1, liftχ(ω), s, hs.1) -
          ρ(ω, s) * Mellin(I₊, p.2, liftχ(ω)⁻¹, 1 - s, sub_pos.mpr hs.2)) ∧
      IsClosedEmbedding V ∧ Exact V D ∧
      ∃ R : decay(I₀) →L[ℂ] decay(I₊) × decay(I₊), RightInverse R D := by
  exact transport_split_graph (X := Θₛ) (A := decay(I₊)) (B := decay(I₀))
    (P := chart(I₊)) (N := chart(I₋)) (O := chart(I₀))
    (sLocalRelativeZetaPair (F := F) (S := S) τ hτ) (sLocalRelativeCechDifference (F := F) (S := S) τ hτ)
    (fun E ↦ PositiveMellin(E)) (fun J ↦ ReflectedCharts(J))
    (fun M ↦ MellinCoordinates(I₀, coord₀, M)) (fun V ↦ ThetaOnFunctions(V))
    (fun U ↦ RelativeZetaOnTests(U))
    (fun D ↦ ∀ (p : decay(I₊) × decay(I₊)) (ω : Ω) (s : ℂ) (hs : s.re ∈ I₀),
      Mellin(I₀, D p, liftχ(ω), s, hs) = Mellin(I₊, p.1, liftχ(ω), s, hs.1) -
        ρ(ω, s) * Mellin(I₊, p.2, liftχ(ω)⁻¹, 1 - s, sub_pos.mpr hs.2))
    (relativeZetaPair_model τ hτ)
    (relativeMellinEquiv τ hτ I₀ isOpen_Ioo ordConnected_Ioo (nonempty_Ioo.mpr zero_lt_one))
    (fun _ h ↦ (existsUnique_sLocalRelativeZetaPair (F := F) (S := S) τ hτ).unique h
      (existsUnique_sLocalRelativeZetaPair (F := F) (S := S) τ hτ).exists.choose_spec)
    (sLocalRelativeZetaPair_isClosedEmbedding (F := F) (S := S) τ hτ) (sLocalRelativeCech_exact (F := F) (S := S) τ hτ)
    (sLocalRelativeCech_rightInverse (F := F) (S := S) τ hτ) (relativeCech_mellin_formula τ hτ)

end RiemannMasullo
