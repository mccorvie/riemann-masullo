module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec4
public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec1a
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import RiemannMasullo.Ch02_AdelicTheta.Sec2a
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Gaussian

/-! # Prescribing the principal part at two real places -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter MeasureTheory NumberField
open scoped Asymptotics NNReal Topology

set_option quotPrecheck false

attribute [local instance] instMeasurableSpaceCompletion_riemannMasullo

variable {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]

-- Number the two real places as in the example. The finite part of S is empty.
variable (v : Fin 2 ≃ InfinitePlace F)

local notation "Aₛ" => SAdeleRing F ∅
local notation "Test" => SchwartzBruhat (Multiplicative Aₛ)
local notation "xcoord(" i ", " x ")" =>
  InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal (v i)) ((x).1 (v i))
local notation "testValue(" p ", " q ", " x ")" =>
  ((p) + (q) * (xcoord(0, x) : ℂ) ^ 2) *
    (Real.exp (-Real.pi * (xcoord(0, x) ^ 2 + xcoord(1, x) ^ 2)) : ℂ)

open scoped TensorProduct in
/-- Paper: Example 4.4.1.7, p. 221. Multiplying the two-place Gaussian by a
constant plus a multiple of the first coordinate squared gives an S-adelic Schwartz–Bruhat test. -/
theorem realQuadraticGaussianTest_mem (p q : ℂ) :
    (fun x : Multiplicative Aₛ ↦ testValue(p, q, x.toAdd)) ∈
      schwartzBruhatSubmodule (Multiplicative Aₛ) := by
  classical
  let e : Aₛ ≃ₜ ℝ × ℝ := (Homeomorph.prodUnique _ _).trans
    ((Homeomorph.piCongrLeft (Y := InfinitePlace.Completion) v).symm.trans
      ((Homeomorph.piCongrRight fun i ↦
        (InfinitePlace.Completion.isometryEquivRealOfIsReal
          (IsTotallyReal.isReal (v i))).toHomeomorph).trans (Homeomorph.finTwoArrow (X := ℝ))))
  let coordinates : Multiplicative Aₛ ≃ₜ* (Multiplicative ℝ × Multiplicative ℝ) :=
    ContinuousMulEquiv.mk' e fun x y ↦
      Prod.ext (map_add (InfinitePlace.Completion.ringEquivRealOfIsReal
        (IsTotallyReal.isReal (v 0))) (x.toAdd.1 (v 0)) (y.toAdd.1 (v 0)))
        (map_add (InfinitePlace.Completion.ringEquivRealOfIsReal
          (IsTotallyReal.isReal (v 1))) (x.toAdd.1 (v 1)) (y.toAdd.1 (v 1)))
  let E := Multiplicative ℝ
  let : T2Space E := inferInstanceAs (T2Space ℝ)
  let : LocallyCompactSpace E := inferInstanceAs (LocallyCompactSpace ℝ)
  let : SecondCountableTopology E := inferInstanceAs (SecondCountableTopology ℝ)
  let : T2Space (Multiplicative Aₛ) := coordinates.toHomeomorph.isEmbedding.t2Space
  let : LocallyCompactSpace (Multiplicative Aₛ) :=
    coordinates.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let b := (SchwartzMap.gaussian Real.pi Real.pi_pos : SchwartzMap ℝ ℝ).postcompCLM
    Complex.ofRealCLM
  let P (t : ℝ) := p + q * (t : ℂ) ^ 2
  have hP : P.HasTemperateGrowth := by dsimp only [P]; fun_prop
  let a := SchwartzMap.smulLeftCLM ℂ P b
  obtain ⟨T, hT⟩ := realSchwartzBruhat_equiv
  obtain ⟨K, hK⟩ := schwartzBruhat_kernel_equiv (G := E) (H := E)
  let f : SchwartzBruhat (E × E) := K (UniformSpace.Completion.coe' (α := InductiveTensor
    (SchwartzBruhat E) (SchwartzBruhat E)) (T a ⊗ₜ[ℂ] T b))
  have hf : (f : E × E → ℂ) ∘ coordinates =
      fun x : Multiplicative Aₛ ↦ testValue(p, q, x.toAdd) := by
    funext x
    change f (Multiplicative.ofAdd (xcoord(0, x.toAdd)),
      Multiplicative.ofAdd (xcoord(1, x.toAdd))) = _
    rw [show f _ = T a (Multiplicative.ofAdd (xcoord(0, x.toAdd))) *
        T b (Multiplicative.ofAdd (xcoord(1, x.toAdd))) from hK _ _ _ _, hT, hT]
    simp only [a, SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul, b,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, SchwartzMap.gaussian_apply,
      Real.norm_eq_abs, sq_abs, P, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  rw [← hf]
  exact schwartzBruhat_mem_comp_equiv coordinates f.property

/-- Paper: Example 4.4.1.7, p. 221. The test with first-coordinate multiplier
p + qx₁² includes the original Gaussian at (p, q) = (1, 0). -/
def realQuadraticGaussianTest (p q : ℂ) : Test :=
  ⟨fun x ↦ testValue(p, q, x.toAdd), realQuadraticGaussianTest_mem v p q⟩

/-- Paper: Example 4.4.1.7, p. 221. The value of the modified test in the two
real coordinates is (p + qx₁²) exp(−π(x₁² + x₂²)). -/
theorem realQuadraticGaussianTest_apply (p q : ℂ) (x : Aₛ) :
    realQuadraticGaussianTest v p q (Multiplicative.ofAdd x) = testValue(p, q, x) := by
  rfl

local notation "g" => realQuadraticGaussianTest v 1 0
local notation "cₛ" => quasiCharacterNormTwist (G := SIdeleQuotient F ∅)
  (sIdeleQuotientNorm F ∅)
  (isProperMap_sIdeleQuotientNorm F ∅).continuous 1
local notation "G(" s ")" => sLocalIdelicZFunction g (cₛ s)
local notation "a₂" => sLocalZLaurentCoeff g 1 (-2)
local notation "a₁" => sLocalZLaurentCoeff g 1 (-1)
local notation "L(" i ", " n ", " s ")" =>
  localIdelicZetaIntegral (infiniteLocalMultiplicativeTamagawaMeasure F (v i))
    (fun y ↦ (‖y‖ : ℂ) ^ (n : ℕ) * infiniteStandardGaussian (v i) 1 (Multiplicative.ofAdd y))
    (sLocalInfiniteRestriction (v i) (cₛ s))

local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "localModule(" w ")" => ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
  (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ)
local notation "localTwist(" w ", " s ")" =>
  quasiCharacterNormTwist (localModule(w)) (continuous_infiniteLocalModule w)
    ((circleToComplex).comp (1 : PontryaginDual (InfinitePlace.Completion w)ˣ)) s
local notation "localZ(" i ", " s ")" =>
  infiniteLocalIdelicZFunction (v i) (infiniteStandardGaussian (v i) 1)
    (sLocalInfiniteRestriction (v i) (cₛ s))

private theorem realQuadraticLocalTwist (w : InfinitePlace F) (s : ℂ) :
    sLocalInfiniteRestriction (S := ∅) w (cₛ s) = localTwist(w, s) := by
  ext u
  change _ = (((1 : PontryaginDual w.Completionˣ) u : Circle) : ℂ) *
    (((localModule(w) u : ℝ≥0) : ℝ) : ℂ) ^ s
  rw [PontryaginDual.one_apply, Circle.coe_one, one_mul]
  exact sLocalInfiniteRestriction_normTwist (S := ∅) w s u

private theorem realQuadraticGaussian_local_eq_integral (i : Fin 2) (s : ℂ) (hs : 0 < s.re) :
    localZ(i, s) = L(i, 0, s) := by
  rw [realQuadraticLocalTwist, infiniteLocalIdelicZFunction_eq_integral (v i) _ 1 hs]
  simp only [pow_zero, one_mul]

/-- Paper: Example 4.4.1.7, p. 221. At each of the two places the Gaussian
integral is a fixed positive multiple of π⁻ˢᐟ² Γ(s/2) on the convergence half-plane. -/
theorem realQuadraticGaussian_real_integral (i : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 0 < s.re →
      L(i, 0, s) = (C : ℂ) * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  refine ⟨1, zero_lt_one, fun s hs ↦ ?_⟩
  rw [← realQuadraticGaussian_local_eq_integral v i s hs, realQuadraticLocalTwist,
    infiniteLocalIdelicZFunction_standardGaussian (v i) 1 s hs,
    infiniteLocalEulerFactor_real_norm (v i) (IsTotallyReal.isReal (v i)), Complex.Gammaℝ_def,
    Complex.ofReal_one, one_mul]

/-- Paper: Example 4.4.1.7, p. 221. The zeta function of the original Gaussian
on the positive half-plane is the product of the two real integrals. -/
theorem realQuadraticGaussian_zeta_product (s : ℂ) (hs : 0 < s.re) :
    G(s) = L(0, 0, s) * L(1, 0, s) := by
  classical
  have he : G(s) = sLocalIdelicZetaIntegral g (cₛ s) :=
    sLocalIdelicZFunction_eq_integral g ⟨1, s, hs, rfl⟩
  rw [he]
  let V := ↥(∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
  let : IsEmpty V := ⟨fun w ↦ Finset.notMem_empty _ w.2⟩
  let fArch (w : InfinitePlace F) := infiniteStandardGaussian w 1
  rw [sLocalIdelicZetaIntegral_pureTensor (cₛ s) ⟨1, s, hs, rfl⟩ g fArch
    (fun w ↦ (Finset.notMem_empty _ w.2).elim)]
  · rw [Finset.prod_of_isEmpty (ι := V), mul_one, ← Equiv.prod_comp v, Fin.prod_univ_two]
    simp only [fArch, pow_zero, one_mul]
  · intro x
    rw [Finset.prod_of_isEmpty (ι := V), mul_one, ← Equiv.prod_comp v, Fin.prod_univ_two,
      realQuadraticGaussianTest_apply]
    change testValue(1, 0, x) =
      infiniteStandardGaussianValue (v 0) 1 (x.1 (v 0)) *
      infiniteStandardGaussianValue (v 1) 1 (x.1 (v 1))
    simp only [infiniteStandardGaussianValue, IsTotallyReal.isReal, dite_true,
      PontryaginDual.one_apply, ite_true, one_mul, zero_mul, add_zero, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2
    ring

private theorem realQuadraticGaussian_local_meromorphic (i : Fin 2) :
    Meromorphic (fun s ↦ localZ(i, s)) := by
  intro s
  simp only [realQuadraticLocalTwist]
  exact ((infiniteLocalIdelicZFunction_existsUnique (v i)
    (infiniteStandardGaussian (v i) 1)).exists.choose_spec 1).1.meromorphicOn s (Set.mem_univ s)

/-- Paper: Example 4.4.1.7, p. 221. Each of the two real Gaussian factors
contributes a simple pole at the same point s = 0. -/
theorem realQuadraticGaussian_real_order (i : Fin 2) :
    meromorphicOrderAt (fun s ↦ infiniteLocalIdelicZFunction (v i) (infiniteStandardGaussian (v i) 1)
      (sLocalInfiniteRestriction (v i) (cₛ s))) 0 = -1 := by
  have hZ := infiniteLocalIdelicZFunction_standardGaussian_meromorphic (v i) 1
  simp only [infiniteLocalEulerFactor_real_norm (v i) (IsTotallyReal.isReal (v i))] at hZ
  have he : (fun s ↦ localZ(i, s)) =ᶠ[𝓝[≠] 0] Complex.Gammaℝ := by
    simpa only [realQuadraticLocalTwist] using
      (eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mp hZ 0)
  have h₂ : Complex.Gammaℝ 2 ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have ha₂ : AnalyticAt ℂ Complex.Gammaℝ 2 := by
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt (2 : ℂ)).inv (inv_ne_zero h₂)
    rwa [show (fun s ↦ (Complex.Gammaℝ s)⁻¹)⁻¹ = Complex.Gammaℝ from
      funext fun s ↦ inv_inv (Complex.Gammaℝ s)] at h
  have ha : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 2)) 0 :=
    ha₂.fun_comp_of_eq (f := fun s : ℂ ↦ s + 2) (analyticAt_id.add analyticAt_const) (zero_add _)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change meromorphicOrderAt (fun s ↦ localZ(i, s)) 0 = ((-1 : ℤ) : WithTop ℤ)
  refine (meromorphicOrderAt_eq_int_iff (realQuadraticGaussian_local_meromorphic v i 0)).mpr
    ⟨fun s ↦ 2 * (Real.pi : ℂ) * Complex.Gammaℝ (s + 2), analyticAt_const.mul ha, ?_, ?_⟩
  · simpa only [zero_add] using mul_ne_zero (mul_ne_zero two_ne_zero hpi) h₂
  · filter_upwards [he, self_mem_nhdsWithin] with s hs hs₀
    have hne : s ≠ 0 := hs₀
    rw [hs, Complex.Gammaℝ_add_two hne, sub_zero, zpow_neg_one, smul_eq_mul]
    field_simp

private theorem realQuadraticGaussian_meromorphic : Meromorphic (fun s ↦ G(s)) :=
  fun s ↦ (sLocalIdelicZFunction_meromorphic g 1).meromorphicOn s (Set.mem_univ s)

/-- Paper: Example 4.4.1.7, p. 221. The zeta function of the two-place
Gaussian has a double pole at zero. -/
theorem realQuadraticGaussian_order : meromorphicOrderAt (fun s ↦ G(s)) 0 = -2 := by
  let f : ℂ → ℂ := fun s ↦ G(s)
  let h : ℂ → ℂ := fun s ↦ localZ(0, s) * localZ(1, s)
  have mh : Meromorphic h :=
    (realQuadraticGaussian_local_meromorphic v 0).mul (realQuadraticGaussian_local_meromorphic v 1)
  have hnear : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have h₁ : meromorphicOrderAt (f - h) 1 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with s hs
      change G(s) - localZ(0, s) * localZ(1, s) = 0
      rw [realQuadraticGaussian_zeta_product v s hs, realQuadraticGaussian_local_eq_integral v 0 s hs,
        realQuadraticGaussian_local_eq_integral v 1 s hs, sub_self])
  have hm : MeromorphicOn (f - h) Set.univ :=
    ((realQuadraticGaussian_meromorphic v).sub mh).meromorphicOn
  have h₀ := hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) (Set.mem_univ (0 : ℂ)) h₁
  have he : f =ᶠ[𝓝[≠] 0] h :=
    (meromorphicOrderAt_eq_top_iff.mp h₀).mono fun s hs ↦ sub_eq_zero.mp hs
  change meromorphicOrderAt f 0 = -2
  rw [meromorphicOrderAt_congr he, show meromorphicOrderAt h 0 = _ from
    meromorphicOrderAt_mul (realQuadraticGaussian_local_meromorphic v 0 0)
      (realQuadraticGaussian_local_meromorphic v 1 0),
    realQuadraticGaussian_real_order v 0, realQuadraticGaussian_real_order v 1]
  decide

/-- Cauchy’s formula identifies the residue of an analytic function divided by a power of the coordinate. -/
private theorem residue_of_analytic_quotient {Z h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (n : ℕ)
    (he : Z =ᶠ[𝓝[≠] 0] fun s ↦ h s / s ^ (n + 1)) :
    complexResidue Z 0 = iteratedDeriv n h 0 / (n.factorial : ℂ) := by
  obtain ⟨R, hR, hball⟩ := hh.exists_ball_analyticOnNhd
  obtain ⟨δ, hδ, hEq⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp he
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hδ)] with r hr
  have hd : DifferentiableOn ℂ h (Metric.closedBall 0 r) := fun s hs ↦
    (hball s (Metric.closedBall_subset_ball (hr.2.trans_le (min_le_left _ _)) hs)).differentiableWithinAt
  have hintegral := hd.circleIntegral_one_div_sub_center_pow_smul hr.1 n
  change iteratedDeriv n h 0 / (n.factorial : ℂ) =
    circleIntegral Z 0 r / (2 * (Real.pi : ℂ) * Complex.I)
  have hcongr : circleIntegral Z 0 r =
      circleIntegral (fun s ↦ (1 / (s - 0) ^ (n + 1)) • h s) 0 r := by
    apply circleIntegral.integral_congr hr.1.le
    intro s hs
    have hn : ‖s‖ = r := mem_sphere_zero_iff_norm.mp hs
    have hs₀ : s ≠ 0 := by rintro rfl; rw [norm_zero] at hn; exact hr.1.ne hn
    have hsδ : s ∈ Metric.ball 0 δ := by
      rw [mem_ball_zero_iff, hn]
      exact hr.2.trans_le (min_le_right _ _)
    simpa only [sub_zero, smul_eq_mul, one_div, div_eq_inv_mul, mul_one] using hEq ⟨hsδ, hs₀⟩
  rw [hcongr, hintegral, smul_eq_mul]
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- After clearing the double pole, the two polar coefficients are the value and first derivative. -/
private theorem realQuadraticGaussian_clearedPole :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 ≠ 0 ∧ h 0 = a₂ ∧ deriv h 0 = a₁ ∧
      (fun s ↦ G(s)) =ᶠ[𝓝[≠] 0] (fun s ↦ h s / s ^ 2) := by
  have ho : meromorphicOrderAt (fun s ↦ G(s)) 0 = ((-2 : ℤ) : WithTop ℤ) :=
    realQuadraticGaussian_order v
  obtain ⟨h, hh, hh₀, he⟩ :=
    (meromorphicOrderAt_eq_int_iff (realQuadraticGaussian_meromorphic v 0)).mp ho
  have hG : (fun s ↦ G(s)) =ᶠ[𝓝[≠] 0] (fun s ↦ h s / s ^ 2) := by
    filter_upwards [he] with s hs
    simpa only [sub_zero, zpow_neg, zpow_ofNat, smul_eq_mul, div_eq_inv_mul] using hs
  have h₂ : (fun s ↦ G(s) / s ^ ((-2 : ℤ) + 1)) =ᶠ[𝓝[≠] 0]
      (fun s ↦ h s / s ^ ((0 : ℕ) + 1)) := by
    filter_upwards [hG, self_mem_nhdsWithin] with s hs hs₀
    have hn : s ≠ 0 := hs₀
    change G(s) / s ^ ((-2 : ℤ) + 1) = h s / s ^ ((0 : ℕ) + 1)
    rw [hs, show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one, zero_add, pow_one]
    field_simp
  have h₁ : (fun s ↦ G(s) / s ^ ((-1 : ℤ) + 1)) =ᶠ[𝓝[≠] 0]
      (fun s ↦ h s / s ^ ((1 : ℕ) + 1)) := by
    filter_upwards [hG] with s hs
    simpa only [neg_add_cancel, zpow_zero, div_one] using hs
  refine ⟨h, hh, hh₀, ?_, ?_, hG⟩
  · rw [sLocalZLaurentCoeff]
    simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
      (residue_of_analytic_quotient hh 0 h₂).symm
  · rw [sLocalZLaurentCoeff]
    simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] using
      (residue_of_analytic_quotient hh 1 h₁).symm

/-- Paper: Example 4.4.1.7, p. 221. The coefficient of 1/s² in G is nonzero. -/
theorem realQuadraticGaussian_leading_ne_zero : a₂ ≠ 0 := by
  obtain ⟨h, -, hh₀, h₂, -, -⟩ := realQuadraticGaussian_clearedPole v
  exact h₂ ▸ hh₀

/-- Paper: Example 4.4.1.7, p. 221. Removing the terms of degrees −2 and −1
from G leaves a bounded remainder near zero. -/
theorem realQuadraticGaussian_expansion :
    (fun s : ℂ ↦ G(s) - (a₂ / s ^ 2 + a₁ / s)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) := by
  obtain ⟨h, hh, -, h₂, h₁, he⟩ := realQuadraticGaussian_clearedPole v
  let k := dslope (dslope h 0) 0
  have hk : AnalyticAt ℂ k 0 := (hh.dslope 0).dslope 0
  have hr : k =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) :=
    (hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  refine hr.congr' ?_ EventuallyEq.rfl
  filter_upwards [he, self_mem_nhdsWithin] with s hs hs₀
  have hn : s ≠ 0 := hs₀
  change k s = G(s) - (a₂ / s ^ 2 + a₁ / s)
  rw [← h₂, ← h₁, hs, ← dslope_same h 0]
  have hd₁ := sub_smul_dslope h 0 s
  have hd₂ : (s - 0) • k s = dslope h 0 s - dslope h 0 0 := sub_smul_dslope (dslope h 0) 0 s
  simp only [sub_zero, smul_eq_mul] at hd₁ hd₂
  field_simp
  linear_combination hd₁ + s * hd₂

/-- Paper: Example 4.4.1.7, p. 221. Multiplication by p₀ + p₁s changes the
ordered coefficients to p₀a₋₂ and p₀a₋₁ + p₁a₋₂. -/
theorem realQuadraticGaussian_linear_expansion (p₀ p₁ : ℂ) :
    (fun s : ℂ ↦ (p₀ + p₁ * s) * G(s) -
      (p₀ * a₂ / s ^ 2 + (p₀ * a₁ + p₁ * a₂) / s)) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) := by
  let P (s : ℂ) := p₀ + p₁ * s
  have hP : ContinuousAt P 0 := (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  have hbounded : P =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) :=
    (hP.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  have hm := hbounded.mul (realQuadraticGaussian_expansion v)
  simp only [mul_one] at hm
  have hc : (fun _ : ℂ ↦ p₁ * a₁) =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) :=
    Asymptotics.isBigO_const_const _ one_ne_zero _
  refine (hm.add hc).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s ≠ 0 := hs
  dsimp only [P]
  field_simp
  ring

/-- Paper: Example 4.4.1.7, p. 221. The displayed choices of p₀ and p₁ solve
the two coefficient equations in their stated order. -/
theorem realQuadraticGaussian_coefficient_choice (A B : ℂ) :
    let p₀ := A / a₂
    let p₁ := (B - p₀ * a₁) / a₂
    (p₀ * a₂, p₀ * a₁ + p₁ * a₂) = (A, B) := by
  have hn := realQuadraticGaussian_leading_ne_zero v
  dsimp only
  rw [div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
  congr 1
  abel

/-- The norm character lies in the chart of the trivial unitary character. -/
private theorem realQuadraticGaussian_norm_chart (s : ℂ) :
    let u : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    cₛ s = quasiCharacterNormTwist (sIdeleQuotientNorm F ∅)
      (isProperMap_sIdeleQuotientNorm F ∅).continuous
      (u.comp (1 : PontryaginDual (SIdeleQuotient F ∅))) s := rfl

private theorem realQuadraticGaussian_integral_shift (i : Fin 2) (s : ℂ) :
    L(i, 2, s) = L(i, 0, s + 2) := by
  have hchar (t : ℂ) (u : (v i).Completionˣ) :
      sLocalInfiniteRestriction (v i) (cₛ t) u = (‖(u : (v i).Completion)‖ : ℂ) ^ t := by
    have h := sLocalInfiniteRestriction_normTwist (S := ∅) (v i) t u
    change sLocalInfiniteRestriction (v i) (cₛ t) u =
      (((localModule(v i) u : ℝ≥0) : ℝ) : ℂ) ^ t at h
    simpa [InfinitePlace.mult, IsTotallyReal.isReal] using h
  unfold localIdelicZetaIntegral
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hn : (‖(u : (v i).Completion)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr u.ne_zero)
  simp only [hchar, pow_zero, one_mul, Complex.cpow_add s 2 hn, Complex.cpow_two]
  ring

/-- Paper: Example 4.4.1.7, p. 221. Multiplication by x₁² changes the first
real integral by the ratio π⁻¹ Γ(s/2 + 1)/Γ(s/2). -/
theorem realQuadraticGaussian_first_factor_ratio (s : ℂ) (hs : 0 < s.re) :
    L(0, 2, s) / L(0, 0, s) =
      (Real.pi : ℂ)⁻¹ * Complex.Gamma (s / 2 + 1) / Complex.Gamma (s / 2) := by
  obtain ⟨C, hC, h⟩ := realQuadraticGaussian_real_integral v 0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs₂ : 0 < (s + 2).re := by
    rw [Complex.add_re]
    norm_num
    positivity
  rw [realQuadraticGaussian_integral_shift v, h _ hs₂, h _ hs,
    show -(s + 2) / 2 = -s / 2 + (-1) by ring,
    Complex.cpow_add _ _ hpi, Complex.cpow_neg_one, show (s + 2) / 2 = s / 2 + 1 by ring]
  have hk : (C : ℂ) * (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne') (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
  rw [← mul_assoc (C : ℂ) ((Real.pi : ℂ) ^ (-s / 2)), mul_assoc ((C : ℂ) * (Real.pi : ℂ) ^ (-s / 2)),
    mul_div_mul_left _ _ hk]

/-- Paper: Example 4.4.1.7, p. 221. The gamma ratio simplifies to s/(2π)
wherever the quotient of gamma values is defined. -/
theorem realQuadraticGaussian_gamma_ratio (s : ℂ) (hs : Complex.Gamma (s / 2) ≠ 0) :
    (Real.pi : ℂ)⁻¹ * Complex.Gamma (s / 2 + 1) / Complex.Gamma (s / 2) =
      s / (2 * Real.pi) := by
  have hn : s / 2 ≠ 0 := fun h ↦ hs (h.symm ▸ Complex.Gamma_zero)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.Gamma_add_one _ hn, ← mul_assoc, mul_div_cancel_right₀ _ hs]
  field_simp

/-- At a real place, the square of the real coordinate equals the square of the norm. -/
private theorem realQuadraticGaussian_coord_sq (w : InfinitePlace F) (hw : w.IsReal)
    (x : w.Completion) :
    (InfinitePlace.Completion.ringEquivRealOfIsReal hw x : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let j := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
  have hn : |e x| = ‖x‖ := j.isometry.norm_map_of_map_zero (map_zero e) x
  change (e x : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← sq_abs (e x), hn]

/-- Pull the squared coordinate multiplier back from the real Schwartz line. -/
private theorem realQuadraticGaussian_sq_test (w : InfinitePlace F) (hw : w.IsReal) :
    ∃ f : SchwartzBruhat (Multiplicative w.Completion), ∀ x : w.Completion,
      f (Multiplicative.ofAdd x) = (‖x‖ : ℂ) ^ 2 *
        infiniteStandardGaussian w 1 (Multiplicative.ofAdd x) := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  let j := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
  let c : Multiplicative w.Completion ≃ₜ* Multiplicative ℝ :=
    { toMulEquiv := e.toAddEquiv.toMultiplicative
      continuous_toFun := j.continuous
      continuous_invFun := j.symm.continuous }
  obtain ⟨E, hE⟩ := schwartzBruhat_realCoordinate_equiv c
  let g₀ := infiniteStandardGaussian w 1
  have hsq : (fun x : ℝ ↦ (x : ℂ) ^ 2).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.pow 2
  refine ⟨E (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ 2) (E.symm g₀)), fun x ↦ ?_⟩
  have hx := hE (E.symm g₀) (Multiplicative.ofAdd x)
  rw [E.apply_symm_apply] at hx
  rw [hE, SchwartzMap.smulLeftCLM_apply_apply hsq, smul_eq_mul, ← hx]
  change (e x : ℂ) ^ 2 * _ = (‖x‖ : ℂ) ^ 2 * _
  rw [realQuadraticGaussian_coord_sq w hw]

/-- The trivial-character local test is the ordinary Gaussian in the real coordinate. -/
private theorem realQuadraticGaussian_local_apply (w : InfinitePlace F) (x : w.Completion) :
    infiniteStandardGaussian w 1 (Multiplicative.ofAdd x) =
      (Real.exp (-Real.pi * (InfinitePlace.Completion.ringEquivRealOfIsReal
        (IsTotallyReal.isReal w) x) ^ 2) : ℂ) := by
  change infiniteStandardGaussianValue w 1 x = _
  simp only [infiniteStandardGaussianValue, IsTotallyReal.isReal w, dite_true,
    PontryaginDual.one_apply, ite_true, one_mul]

/-- Paper: Example 4.4.1.7, p. 221. The transform for x₁²g uses the modified
first real integral and the same second real integral as G. -/
theorem realQuadraticGaussian_sq_zeta_product (s : ℂ) (hs : 0 < s.re) :
    sLocalIdelicZFunction (realQuadraticGaussianTest v 0 1) (cₛ s) =
      L(0, 2, s) * L(1, 0, s) := by
  classical
  obtain ⟨g₂, hg₂⟩ := realQuadraticGaussian_sq_test (v 0) (IsTotallyReal.isReal (v 0))
  let fArch (w : InfinitePlace F) : SchwartzBruhat (Multiplicative w.Completion) :=
    if h : w = v 0 then h.symm ▸ g₂ else infiniteStandardGaussian w 1
  have ha₀ : fArch (v 0) = g₂ := by simp only [fArch, dite_eq_left rfl]
  have ha₁ : fArch (v 1) = infiniteStandardGaussian (v 1) 1 := by
    exact dite_eq_right (v.injective.ne (by decide : (1 : Fin 2) ≠ 0))
  let fFin (w : (∅ : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))) :
      SchwartzBruhat (Multiplicative (w.val.adicCompletion F)) :=
    (Finset.notMem_empty _ w.property).elim
  have hprod := sLocalIdelicZetaIntegral_pureTensor (cₛ s)
    ⟨1, s, hs, realQuadraticGaussian_norm_chart s⟩ (realQuadraticGaussianTest v 0 1)
    fArch fFin (fun x ↦ by
      rw [← v.prod_comp (fun w ↦ fArch w (Multiplicative.ofAdd (x.1 w))), Fin.prod_univ_two,
        ha₀, ha₁, hg₂, ← realQuadraticGaussian_coord_sq (v 0) (IsTotallyReal.isReal (v 0)),
        realQuadraticGaussianTest_apply, realQuadraticGaussian_local_apply,
        realQuadraticGaussian_local_apply]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul, zero_add]
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring)
  rw [sLocalIdelicZFunction_eq_integral _ ⟨1, s, hs, realQuadraticGaussian_norm_chart s⟩,
    hprod, ← v.prod_comp, Fin.prod_univ_two, ha₀, ha₁]
  simp only [hg₂, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- On the half-plane of convergence the test multiplier becomes the affine Mellin multiplier. -/
private theorem realQuadraticGaussian_multiplier_zeta_of_re_pos (p₀ p₁ s : ℂ) (hs : 0 < s.re) :
    sLocalIdelicZFunction (realQuadraticGaussianTest v p₀ (2 * Real.pi * p₁)) (cₛ s) =
      (p₀ + p₁ * s) * G(s) := by
  let q : ℂ := 2 * Real.pi * p₁
  let f := realQuadraticGaussianTest v p₀ q
  let g₂ := realQuadraticGaussianTest v 0 1
  have hf : f = p₀ • g + q • g₂ := by
    apply SchwartzBruhat.ext
    intro x
    change f (Multiplicative.ofAdd x.toAdd) =
      p₀ * g (Multiplicative.ofAdd x.toAdd) + q * g₂ (Multiplicative.ofAdd x.toAdd)
    simp (config := { congrConsts := false }) only [f, g₂, realQuadraticGaussianTest_apply]
    ring
  have hΓ : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.div_ofNat_re]
    positivity)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨C, hC, hL⟩ := realQuadraticGaussian_real_integral v 0
  have hL₀ : L(0, 0, s) ≠ 0 := by
    rw [hL _ hs]
    exact mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne') (Complex.cpow_ne_zero_iff.mpr (Or.inl hπ))) hΓ
  have hsq : sLocalIdelicZFunction g₂ (cₛ s) = (s / (2 * Real.pi)) * G(s) := by
    have hr := (realQuadraticGaussian_first_factor_ratio v s hs).trans
      (realQuadraticGaussian_gamma_ratio s hΓ)
    rw [realQuadraticGaussian_sq_zeta_product v s hs, realQuadraticGaussian_zeta_product v s hs,
      ← hr, ← mul_assoc, div_mul_cancel₀ _ hL₀]
  obtain ⟨Z, hZ⟩ := sLocalIdelicZetaIntegral_tempered (cₛ s)
    ⟨1, s, hs, realQuadraticGaussian_norm_chart s⟩
  have hZeval (u : Test) : Z u = sLocalIdelicZFunction u (cₛ s) :=
    (hZ u).trans (sLocalIdelicZFunction_eq_integral u
      ⟨1, s, hs, realQuadraticGaussian_norm_chart s⟩).symm
  change sLocalIdelicZFunction f (cₛ s) = _
  rw [← hZeval f, hf, map_add, map_smul, map_smul, hZeval, hZeval, smul_eq_mul, smul_eq_mul, hsq]
  generalize G(s) = z
  dsimp only [q]
  field_simp

/-- Paper: Example 4.4.1.7, p. 221. Multiplying the test by p₀ + 2πp₁x₁²
realizes multiplication of G by p₀ + p₁s as a meromorphic identity. -/
theorem realQuadraticGaussian_multiplier_zeta (p₀ p₁ : ℂ) :
    (fun s ↦ sLocalIdelicZFunction (realQuadraticGaussianTest v p₀ (2 * Real.pi * p₁)) (cₛ s))
      =ᶠ[codiscrete ℂ] (fun s ↦ (p₀ + p₁ * s) * G(s)) := by
  let f := realQuadraticGaussianTest v p₀ (2 * Real.pi * p₁)
  let Z (u : Test) (s : ℂ) := sLocalIdelicZFunction u (cₛ s)
  let H (s : ℂ) := (p₀ + p₁ * s) * G(s)
  have hZ (u : Test) : MeromorphicOn (Z u) Set.univ := by
    simpa only [Z, realQuadraticGaussian_norm_chart] using
      (sLocalIdelicZFunction_meromorphic u 1).meromorphicOn
  have hpoly : AnalyticOnNhd ℂ (fun s : ℂ ↦ p₀ + p₁ * s) Set.univ := by fun_prop
  have hdiff : MeromorphicOn (Z f - H) Set.univ :=
    (hZ f).sub (hpoly.meromorphicOn.mul (hZ g))
  have htop : meromorphicOrderAt (Z f - H) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hn : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact (hn.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦
      sub_eq_zero.mpr (realQuadraticGaussian_multiplier_zeta_of_re_pos v p₀ p₁ z hz)
  refine eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr fun s ↦ ?_
  have hs := hdiff.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) (Set.mem_univ s) htop
  exact (meromorphicOrderAt_eq_top_iff.mp hs).mono fun z hz ↦ sub_eq_zero.mp hz

/-- Paper: Example 4.4.1.7, p. 221. The indicated Schwartz–Bruhat test has
the prescribed principal part A/s² + B/s at zero. -/
theorem realQuadraticGaussian_prescribed_principalPart (A B : ℂ) :
    let p₀ := A / a₂
    let p₁ := (B - p₀ * a₁) / a₂
    let f := realQuadraticGaussianTest v p₀ (2 * Real.pi * p₁)
    (fun s : ℂ ↦ sLocalIdelicZFunction f (cₛ s) - (A / s ^ 2 + B / s))
      =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) := by
  let p₀ := A / a₂
  let p₁ := (B - p₀ * a₁) / a₂
  have hchoice : (p₀ * a₂, p₀ * a₁ + p₁ * a₂) = (A, B) :=
    realQuadraticGaussian_coefficient_choice v A B
  obtain ⟨hA, hB⟩ := Prod.mk.inj hchoice
  have h := realQuadraticGaussian_linear_expansion v p₀ p₁
  rw [hA, hB] at h
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [nhdsNE_le_codiscrete 0 (realQuadraticGaussian_multiplier_zeta v p₀ p₁)] with s hs
  exact congrArg (fun z : ℂ ↦ z - (A / s ^ 2 + B / s)) hs.symm

/-- Paper: Example 4.4.1.7, p. 221. When A = 0 the Mellin multiplier and the
modified test vanish at their respective origins. The coefficient of 1/s is still arbitrary. -/
theorem realQuadraticGaussian_prescribed_simplePart (B : ℂ) :
    let p₀ := (0 : ℂ) / a₂
    let p₁ := (B - p₀ * a₁) / a₂
    let f := realQuadraticGaussianTest v p₀ (2 * Real.pi * p₁)
    (fun s : ℂ ↦ p₀ + p₁ * s) 0 = 0 ∧ f (Multiplicative.ofAdd 0) = 0 ∧
      (fun s : ℂ ↦ sLocalIdelicZFunction f (cₛ s) - B / s)
        =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) := by
  intro p₀ p₁ f
  have hp₀ : p₀ = 0 := zero_div _
  refine ⟨by simp only [hp₀, mul_zero, add_zero], ?_, ?_⟩
  · change realQuadraticGaussianTest v p₀ (2 * Real.pi * p₁) (Multiplicative.ofAdd 0) = 0
    rw [realQuadraticGaussianTest_apply, hp₀]
    have hcoord : xcoord(0, (0 : Aₛ)) = 0 :=
      map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal (v 0)))
    simp only [hcoord, Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero, zero_mul]
  · have h := realQuadraticGaussian_prescribed_principalPart v 0 B
    change (fun s : ℂ ↦ sLocalIdelicZFunction f (cₛ s) - ((0 : ℂ) / s ^ 2 + B / s))
      =O[𝓝[≠] 0] (fun _ ↦ (1 : ℂ)) at h
    exact h.congr_left fun s ↦ by rw [zero_div, zero_add]

end RiemannMasullo
