module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2b
public import RiemannMasullo.Ch04_ThetaZSpaces.Sec4

import RiemannMasullo.Ch04_ThetaZSpaces.Sec1
import RiemannMasullo.Ch03_IdelicZeta.Sec4
import RiemannMasullo.Ch04_ThetaZSpaces.Sec2
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
import RiemannMasullo.ForMathlib.Analysis.Normed.Field.ProperSpace
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.ChangeOfVariables
import Mathlib.Analysis.Normed.Field.ProperSpace
import all RiemannMasullo.Ch07_PeriodicSchauderBases.Sec3b

import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.SeparatingDual
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.StrongBidual
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Third Structure Theorem: strong duals and eigendistributions

Masullo, §4.5, p. 226. The finite set in the S-local notation lists only
the finite places. The archimedean places are included in every S-local space.
-/

@[expose] public noncomputable section

open Function IsDedekindDomain NumberField Set Topology
open scoped NNReal NumberField.AdeleRing

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "ℬ(" R ")" => SchwartzBruhat (Multiplicative R)
local notation "Aₛ" => SAdeleRing F S
local notation "Jₛ" => SIdeleQuotient F S
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "m𝔽" => ideleClassNorm F
local notation "Kₛ" => LinearMap.ker (sLocalAdelicTheta F S)
local notation "K𝔽" => LinearMap.ker (adelicThetaLinearMap F)
local notation "Kₛω(" ω ")" => LinearMap.ker (sLocalHomogeneousAdelicTheta F S ω)
local notation "K𝔽ω(" ω ")" => LinearMap.ker (homogeneousAdelicThetaLinearMap F ω)
local notation "D(" V ")" => StrongDual ℂ V
local notation "pull(" K ")" =>
  ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ (Submodule.mkQL K)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ (isProperMap_sIdeleQuotientNorm F S).continuous
    ((circleToComplex).comp χ)
local notation "restricts(" c ", " m ", " ω ")" =>
  (normOneRestriction m c = (circleToComplex).comp ω)
local notation "zeroAdele" => Multiplicative.ofAdd (0 : 𝔸[F])

/-- Point-separating functionals on a Montel space span its strong dual densely,
since every separating strong-bidual functional is evaluation at a vector. -/
private theorem dense_span_of_separating_strongDual
    {E I : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [MontelSpace ℂ E] [PolynormableSpace ℂ (StrongDual ℂ E)] (T : I → StrongDual ℂ E)
    (hsep : ∀ x : E, (∀ i, T i x = 0) → x = 0) :
    Dense (Submodule.span ℂ (Set.range T) : Set (StrongDual ℂ E)) := by
  let D := StrongDual ℂ E
  let : Module ℝ D := Module.restrictScalars ℝ ℂ D
  let : IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D
  let : LocallyConvexSpace ℝ D := (PolynormableSpace.withSeminorms ℂ D).toLocallyConvexSpace
  let V := (Submodule.span ℂ (Set.range T)).topologicalClosure
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro l
  by_contra hl
  obtain ⟨φ, hφ, hv⟩ := exists_dual_eq_zero_on_submodule_of_notMem V
    (Submodule.span ℂ (Set.range T)).isClosed_topologicalClosure hl
  obtain ⟨x, rfl⟩ := surjective_strongBidual_eval φ
  have hx : x = 0 := hsep x (fun i ↦ hv (T i)
    ((Submodule.span ℂ (Set.range T)).le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i))))
  exact hφ (by change l x = 0; rw [hx, map_zero])

section Eigendistributions

/-- Paper: Definition 4.5.1.1(1), p. 226.
The S-local weight space pulls the weight on S-idele classes back to the S-ideles
acting on Schwartz–Bruhat tests. The submodule carries its strong-dual subspace topology. -/
def sLocalEigendistributions (c : QuasiCharacter Jₛ) : Submodule ℂ D(ℬ(Aₛ)) :=
  schwartzBruhatEigendistributions
    (c.comp ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩ : QuasiCharacter Aₛˣ)

/-- Paper: Definition 4.5.1.1(1), p. 226.
Membership is the weight equation after translating a test by an S-idele. -/
theorem mem_sLocalEigendistributions (c : QuasiCharacter Jₛ) (T : D(ℬ(Aₛ))) :
    T ∈ sLocalEigendistributions c ↔ ∀ (u : Aₛˣ) (f : ℬ(Aₛ)),
      T (schwartzBruhatUnitTranslate u f) = c (QuotientGroup.mk u) * T f := by
  exact Iff.rfl

/-- Paper: Definition 4.5.1.1(1), p. 226.
The S-local weight subspace is closed for the strong topology. -/
theorem sLocalEigendistributions_isClosed (c : QuasiCharacter Jₛ) :
    IsClosed (sLocalEigendistributions c : Set D(ℬ(Aₛ))) :=
  schwartzBruhatEigendistributions_isClosed _

/-- Paper: Definition 4.5.1.1(2), p. 226.
The global weight subspace of §3.4 is closed for the strong topology. -/
theorem adelicEigendistributions_isClosed (c : QuasiCharacter C𝔽) :
    IsClosed (adelicEigendistributions c : Set D(ℬ(𝔸[F]))) :=
  schwartzBruhatEigendistributions_isClosed _

end Eigendistributions

local notation "unitMass(" v ")" =>
  ((finiteLocalMultiplicativeTamagawaMeasure F v) (HeightOneSpectrum.adicCompletionIntegers F v).units).toReal
local notation "unitMassProduct" => (↑(∏ v : S, unitMass(v.val)) : ℂ)
local notation "sqrtDiscr" => (Real.sqrt ((NumberField.discr F).natAbs : ℝ) : ℂ)

section SLocal

private theorem sLocalNormalizedEigendistribution_mass_ne_zero :
    (↑(∏ v : S, unitMass(v.val)) : ℂ) ≠ 0 := by
  classical
  apply Complex.ofReal_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro v hv
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, ENNReal.toReal_ne_zero]
  refine ⟨ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top, ENNReal.inv_ne_top.mpr ?_⟩
  refine (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (pow_pos ?_ _))).ne'
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.val).trans' zero_lt_one

private theorem sLocalNormalizedEigendistribution_chart (c : QuasiCharacter Jₛ) :
    ∃ (χ : PontryaginDual Jₛ) (s : ℂ), chartₛ(χ) s = c := by
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  have hne : ∃ g, mₛ g ≠ 1 := by
    obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F S
    obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
    exact ⟨τ t, (hτ t).trans_ne ht⟩
  let a := quasiCharacterAbscissa mₛ (isProperMap_sIdeleQuotientNorm F S) hne c
  let d := quasiCharacterNormTwist mₛ (isProperMap_sIdeleQuotientNorm F S).continuous c (-(a : ℂ))
  have hrad (g : Jₛ) : (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ (a : ℂ) = (‖c g‖ : ℂ) := by
    rw [← Complex.ofReal_cpow (NNReal.coe_nonneg _) a,
      norm_quasiCharacter_eq_rpow_abscissa mₛ (isProperMap_sIdeleQuotientNorm F S) hne]
  have hd (g : Jₛ) : d g = c g / (‖c g‖ : ℂ) := by
    change c g * _ ^ (-(a : ℂ)) = _
    rw [Complex.cpow_neg, hrad, div_eq_mul_inv]
  have hn (g : Jₛ) : ‖c g‖ ≠ 0 := norm_ne_zero_iff.mpr ((Group.isUnit g).map c).ne_zero
  let χ : PontryaginDual Jₛ :=
    { toFun := fun g ↦ ⟨d g, mem_sphere_zero_iff_norm.mpr (by
        rw [hd, norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (hn g)])⟩
      map_one' := Subtype.ext d.map_one
      map_mul' x y := Subtype.ext (d.map_mul x y)
      continuous_toFun := d.continuous.subtype_mk _ }
  refine ⟨χ, (a : ℂ), ?_⟩
  ·
    ext1 g
    change d g * (((mₛ g : ℝ≥0) : ℝ) : ℂ) ^ (a : ℂ) = c g
    rw [hd, hrad, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hn g))]


private theorem sLocalNormalizedEigendistribution_combine {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (Z : E →L[ℂ] ℂ) (I N : E → ℂ) (a : ℂ)
    (hZ : ∀ f, Z f = I f) (hN : ∀ f, N f = I f / a) :
    ∃ L : E →L[ℂ] ℂ, ∀ f, L f = N f := by
  refine ⟨a⁻¹ • Z, fun f ↦ ?_⟩
  change a⁻¹ * Z f = N f
  rw [hN f, ← hZ f, div_eq_mul_inv, mul_comm]

private theorem sLocalNormalizedEigendistribution_base (χ : PontryaginDual Jₛ) {z : ℂ} (hz : 0 < z.re) :
    ∃ L : ℬ(Aₛ) →L[ℂ] ℂ, ∀ f, L f = sLocalNormalizedZFunction f (chartₛ(χ) z) := by
  let d := chartₛ(χ) z
  have hd : ∃ (ψ : PontryaginDual Jₛ) (t : ℂ), 0 < t.re ∧ d = chartₛ(ψ) t := ⟨χ, z, hz, rfl⟩
  have h := sLocalIdelicZetaIntegral_tempered d hd
  have hz' : z ∈ Complex.re ⁻¹' Set.Ioi 0 := hz
  with_reducible_and_instances
    exact sLocalNormalizedEigendistribution_combine (E := ℬ(Aₛ)) h.choose (fun f ↦ sLocalIdelicZetaIntegral f d)
      (fun f ↦ sLocalNormalizedZFunction f d) (sLocalHeckeL d) h.choose_spec
      (fun f ↦ sLocalNormalizedZFunction_eq_div (F := F) (S := S) f χ hz')
private theorem sLocalNormalizedEigendistribution_taylor {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hz : z ∈ Metric.ball c r) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c) (f z) := by
  obtain ⟨r', hr', hr'₀, hzr'⟩ : ∃ r' < r, 0 < r' ∧ z ∈ Metric.ball c r' := by
    obtain ⟨r', h₁, h₂⟩ := exists_between (Metric.mem_ball'.mp hz)
    exact ⟨r', h₂, Metric.pos_of_mem_ball h₁, Metric.mem_ball'.mpr h₁⟩
  lift r' to NNReal using hr'₀.le
  have hz' : z - c ∈ Metric.eball 0 r' := by
    rw [Metric.eball_coe]
    simpa only [mem_ball_iff_norm, sub_zero] using hzr'
  grw [← hr'] at hf
  have H := hf.hasFPowerSeriesOnBall hr'₀ |>.hasSum_iteratedFDeriv hz'
  simp only [add_sub_cancel] at H
  convert H with n
  simpa only [iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, mul_one, Finset.prod_const,
    Finset.card_fin]
    using ((iteratedFDeriv ℂ n f c).map_smul_univ (fun _ ↦ z - c) (fun _ ↦ 1)).symm


/-- A pointwise holomorphic family of functionals on a barrelled space consists of continuous
linear functionals throughout a connected open set if it does so in a neighborhood of one point. -/
private theorem sLocalNormalizedEigendistribution_continuation
    {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [BarrelledSpace ℂ E] (Φ : E → ℂ → ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hΦ : ∀ f, AnalyticOnNhd ℂ (Φ f) U)
    {b : ℂ} (hb : b ∈ U) (hbase : ∀ᶠ z in 𝓝 b, ∃ L : E →L[ℂ] ℂ, ∀ f, L f = Φ f z)
    {z : ℂ} (hz : z ∈ U) : ∃ L : E →L[ℂ] ℂ, ∀ f, L f = Φ f z := by
  classical
  let P := {z : ℂ | ∃ L : E →L[ℂ] ℂ, ∀ f, L f = Φ f z}
  let V := interior P ∩ U
  have hV : IsOpen V := isOpen_interior.inter hU
  have analyticDeriv (f : E) {x : ℂ} (hx : x ∈ U) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n (Φ f)) x := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hΦ f x hx
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  -- Difference quotients recover the Taylor coefficients wherever the evaluations are continuous.
  have hcoeff (n : ℕ) : ∀ y ∈ V, ∃ L : E →L[ℂ] ℂ, ∀ f, L f = iteratedDeriv n (Φ f) y := by
    induction n with
    | zero => exact fun y hy ↦ by simp only [iteratedDeriv_zero]; exact (interior_subset hy.1 : y ∈ P)
    | succ n ih =>
      intro x hx
      let A (y : ℂ) : E →L[ℂ] ℂ := if hy : y ∈ V then (ih y hy).choose else 0
      have hA {y : ℂ} (hy : y ∈ V) (f : E) : A y f = iteratedDeriv n (Φ f) y := by
        simpa only [A, dite_eq_left hy] using (ih y hy).choose_spec f
      let D (y : ℂ) := (y - x)⁻¹ • (A y - A x)
      have hlim : Filter.Tendsto (fun y f ↦ D y f) (𝓝[≠] x) (𝓝 fun f ↦ iteratedDeriv (n + 1) (Φ f) x) := by
        refine tendsto_pi_nhds.mpr fun f ↦ ?_
        have hd := analyticDeriv f hx.2 n
        rw [iteratedDeriv_succ]
        refine hd.differentiableAt.hasDerivAt.tendsto_slope.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hx)] with y hy
        simp only [D, smul_apply, sub_apply, hA hy, hA hx, slope, vsub_eq_sub]
      exact ⟨continuousLinearMapOfTendsto D hlim, fun _ ↦ rfl⟩
  -- The Taylor series propagates continuity across every ball contained in the domain.
  have hball (y : ℂ) (hy : y ∈ V) {r : ℝ} (hr : Metric.ball y r ⊆ U) : Metric.ball y r ⊆ P := by
    choose A hA using fun n ↦ hcoeff n y hy
    intro x hx
    let T (s : Finset ℕ) : E →L[ℂ] ℂ := ∑ n ∈ s, (n.factorial : ℂ)⁻¹ • (x - y) ^ n • A n
    have hlim : Filter.Tendsto (fun s f ↦ T s f) Filter.atTop (𝓝 fun f ↦ Φ f x) := by
      refine tendsto_pi_nhds.mpr fun f ↦ ?_
      have h := sLocalNormalizedEigendistribution_taylor ((hΦ f).differentiableOn.mono hr) hx
      simp only [T, sum_apply, smul_apply, hA]
      exact h
    exact ⟨continuousLinearMapOfTendsto T hlim, fun _ ↦ rfl⟩
  apply interior_subset (s := P)
  suffices h : U ⊆ V from (h hz).1
  refine hconn.subset_of_closure_inter_subset hV ⟨b, hb, mem_interior_iff_mem_nhds.mpr hbase, hb⟩ ?_
  rintro x ⟨hx, hxU⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
  have hballU : Metric.ball y (r / 2) ⊆ U := (Metric.ball_subset_ball' (by
    rw [dist_comm y x]; linarith : r / 2 + dist y x ≤ r)).trans hsub
  exact ⟨interior_maximal (hball y hy hballU) Metric.isOpen_ball hxy, hxU⟩

private theorem sLocalNormalizedEigendistribution_chart_continuous (χ : PontryaginDual Jₛ) (s : ℂ) :
    ∃ L : ℬ(Aₛ) →L[ℂ] ℂ, ∀ f, L f = sLocalNormalizedZFunction f (chartₛ(χ) s) := by
  let : BarrelledSpace ℂ ℬ(Aₛ) := (sAdeleSchwartz_montel (F := F) S).1
  have hpos : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact sLocalNormalizedEigendistribution_continuation
    (fun f : ℬ(Aₛ) ↦ fun z ↦ sLocalNormalizedZFunction f (chartₛ(χ) z))
    isOpen_univ isPreconnected_univ (fun f ↦ sLocalNormalizedZFunction_entire f χ)
    (b := 1) (mem_univ _) (hpos.mono fun _ ↦ sLocalNormalizedEigendistribution_base χ) (mem_univ s)


private theorem sLocalNormalizedEigendistribution_unique {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (m : ℂ) (hm : m ≠ 0)
    (L : E →L[ℂ] ℂ) (N : E → ℂ) (hL : ∀ f, L f = N f) :
    ∃! T : E →L[ℂ] ℂ, ∀ f, m * T f = N f := by
  refine ⟨m⁻¹ • L, ?_, ?_⟩
  · intro f
    change m * (m⁻¹ * L f) = N f
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul, hL f]
  · intro T hT
    apply ContinuousLinearMap.ext
    intro f
    apply mul_left_cancel₀ hm
    change m * T f = m * (m⁻¹ * L f)
    rw [hT f, ← mul_assoc, mul_inv_cancel₀ hm, one_mul, hL f]

private theorem sLocalNormalizedEigendistribution_unique' {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (m : ℂ) (hm : m ≠ 0)
    (N : E → ℂ) (h : ∃ L : E →L[ℂ] ℂ, ∀ f, L f = N f) :
    ∃! T : E →L[ℂ] ℂ, ∀ f, m * T f = N f := by
  obtain ⟨L, hL⟩ := h
  exact sLocalNormalizedEigendistribution_unique m hm L N hL

private theorem sLocalNormalizedEigendistribution_propagate {E C I J : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (Z : E → C → ℂ)
    (chart : I → J → C) (hchart : ∀ c, ∃ i j, chart i j = c)
    (hZ : ∀ i j, ∃ L : E →L[ℂ] ℂ, ∀ f, L f = Z f (chart i j)) (c : C) :
    ∃ L : E →L[ℂ] ℂ, ∀ f, L f = Z f c := by
  obtain ⟨i, j, rfl⟩ := hchart c
  exact hZ i j

/-- The raw S-local generator pairs to one with the tensor of unscaled Gaussians.
Its finite unit-mass multiple supplies the normalized zeta value in the local eigenline proof. -/
theorem existsUnique_sLocalNormalizedEigendistribution_prev (c : QuasiCharacter Jₛ) :
    ∃! T : D(ℬ(Aₛ)), ∀ f : ℬ(Aₛ),
      (↑(∏ v : S, unitMass(v.val)) : ℂ) * T f = sLocalNormalizedZFunction f c := by
  let Z : ℬ(Aₛ) → QuasiCharacter Jₛ → ℂ := fun f d ↦ sLocalNormalizedZFunction f d
  let chart : PontryaginDual Jₛ → ℂ → QuasiCharacter Jₛ := fun χ z ↦ chartₛ(χ) z
  have hc : ∀ d, ∃ χ z, chart χ z = d := sLocalNormalizedEigendistribution_chart (F := F) (S := S)
  have hz : ∀ χ z, ∃ L : ℬ(Aₛ) →L[ℂ] ℂ, ∀ f, L f = Z f (chart χ z) :=
    sLocalNormalizedEigendistribution_chart_continuous (F := F) (S := S)
  have h : ∃ L : ℬ(Aₛ) →L[ℂ] ℂ, ∀ f, L f = Z f c := by
    with_reducible_and_instances
      exact sLocalNormalizedEigendistribution_propagate (E := ℬ(Aₛ)) Z chart hc hz c
  have hm := sLocalNormalizedEigendistribution_mass_ne_zero (F := F) (S := S)
  with_reducible_and_instances
    exact sLocalNormalizedEigendistribution_unique' (E := ℬ(Aₛ)) _ hm (fun f ↦ Z f c) h

/-- The generator on the unscaled finite tests supplies the eigenline and kernel
calculations in this section. -/
def sLocalNormalizedEigendistribution_prev (c : QuasiCharacter Jₛ) : D(ℬ(Aₛ)) :=
  (existsUnique_sLocalNormalizedEigendistribution_prev c).exists.choose

/-- Paper: Theorem 4.5.1.2(1), p. 227.
There is a unique continuous functional giving the normalized S-local zeta value on every test. -/
theorem existsUnique_sLocalNormalizedEigendistribution (c : QuasiCharacter Jₛ) :
    ∃! T : D(ℬ(Aₛ)), ∀ f, T f = sLocalNormalizedZFunction f c := by
  obtain ⟨χ, s, rfl⟩ := sLocalNormalizedEigendistribution_chart c
  obtain ⟨T, hT⟩ := sLocalNormalizedEigendistribution_chart_continuous χ s
  exact ⟨T, hT, fun U hU ↦ ContinuousLinearMap.ext fun f ↦ (hU f).trans (hT f).symm⟩

/-- Paper: Theorem 4.5.1.2(1), p. 227. The continued normalized zeta functional is the
generator pairing to one with the tensor of the local standard Gaussians. -/
def sLocalNormalizedEigendistribution (c : QuasiCharacter Jₛ) : D(ℬ(Aₛ)) :=
  (existsUnique_sLocalNormalizedEigendistribution c).exists.choose

local notation "Δₛ" => sLocalNormalizedEigendistribution (F := F) (S := S)

/-- Paper: Theorem 4.5.1.2(1), p. 227. The generator evaluates every test
at its continued normalized S-local zeta value. -/
theorem sLocalNormalizedZFunction_eq_eigendistribution (c : QuasiCharacter Jₛ) (f : ℬ(Aₛ)) :
    sLocalNormalizedZFunction f c = (Δₛ c) f :=
  ((existsUnique_sLocalNormalizedEigendistribution c).exists.choose_spec f).symm

private theorem sLocalNormalizedEigendistribution_eq_smul_prev (c : QuasiCharacter Jₛ) :
    Δₛ c = unitMassProduct • sLocalNormalizedEigendistribution_prev c := by
  exact ContinuousLinearMap.ext fun f ↦
    ((sLocalNormalizedZFunction_eq_eigendistribution c f).symm.trans
      ((existsUnique_sLocalNormalizedEigendistribution_prev c).exists.choose_spec f).symm)

private theorem sLocalNormalizedEigendistribution_gaussian_arch
    (χ : PontryaginDual Jₛ) (w : InfinitePlace F) (η : PontryaginDual w.Completionˣ)
    (hη : (circleToComplex).comp η = sLocalInfiniteRestriction w ((circleToComplex).comp χ)) :
    letI : MeasurableSpace w.Completion := borel _
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, 0 < z.re →
      localIdelicZetaIntegral (infiniteLocalMultiplicativeTamagawaMeasure F w)
        (fun x ↦ infiniteStandardGaussian w η (Multiplicative.ofAdd x))
        (sLocalInfiniteRestriction w (chartₛ(χ) z)) =
          infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (chartₛ(χ) z)) := by
  let : MeasurableSpace w.Completion := borel _
  let twist := quasiCharacterNormTwist _ (continuous_infiniteLocalModule w) ((circleToComplex).comp η)
  have he (z : ℂ) : sLocalInfiniteRestriction w (chartₛ(χ) z) = twist z := by
    ext1 g
    have hn := sLocalInfiniteRestriction_normTwist (S := S) w z g
    change (1 : ℂ) * _ = _ at hn
    rw [one_mul] at hn
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hη.symm g) hn
  obtain ⟨D, -, hD, hZ⟩ := infiniteEigendistribution_normalized w η
  filter_upwards [hZ] with z hz hpos
  rw [he, ← infiniteLocalIdelicZFunction_eq_integral w _ η hpos, hz,
    ((hD z (D z)).mp rfl).2, mul_one]

/-- Along a norm-twist chart, restricting to a finite place yields a norm twist of a
unitary character. -/
theorem sLocalNormalizedEigendistribution_gaussian_finChart
    (χ : PontryaginDual Jₛ) (v : S) :
    ∃ η : PontryaginDual (v.val.adicCompletion F)ˣ, ∀ z,
      sLocalFiniteRestriction v (chartₛ(χ) z) =
        quasiCharacterNormTwist _ (continuous_finiteLocalModule v.val) ((circleToComplex).comp η) z := by
  let h := sLocalFiniteInsertion_properties v
  let i : (v.val.adicCompletion F)ˣ →ₜ* Jₛ :=
    ⟨{ toFun := fun g ↦ QuotientGroup.mk ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
          ((v : S) → v.val.adicCompletion F)).symm (1, ContinuousMulEquiv.piUnits.symm
            (@Pi.mulSingle _ _ _ (Classical.decEq _) v g))),
       map_one' := h.1, map_mul' := h.2.1 }, h.2.2⟩
  refine ⟨χ.comp i, fun z ↦ ContinuousMonoidHom.ext fun g ↦ ?_⟩
  have hn := sLocalFiniteRestriction_norm v g
  change ((1 : PontryaginDual Jₛ) (i g) : ℂ) *
    (((mₛ (i g) : ℝ≥0) : ℝ) : ℂ) ^ (1 : ℂ) = _ at hn
  simp only [PontryaginDual.one_apply, Circle.coe_one, one_mul, Complex.cpow_one] at hn
  exact congrArg (fun t : ℂ ↦ (χ (i g) : ℂ) * t ^ z) hn

/-- The unscaled finite factor of the Chapter 5 theta tensor is fixed on a norm chart.
Chapter 8 §2 and the local integral calculation below use this form. -/
theorem sLocalNormalizedEigendistribution_gaussian_finTest_prev
    (v : HeightOneSpectrum (𝓞 F)) (η : PontryaginDual (v.adicCompletion F)ˣ) (s z : ℂ) :
    let twist := quasiCharacterNormTwist _ (continuous_finiteLocalModule v) ((circleToComplex).comp η)
    finiteStandardGaussian_prev v (twist s) = finiteStandardGaussian_prev v (twist z) := by
  intro twist
  let U := (v.adicCompletionIntegers F).units
  have hu (u : (v.adicCompletion F)ˣ) (h : u ∈ U) : twist s u = twist z u := by
    have hn := Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp h)
    change (η u : ℂ) * (‖u.val‖ : ℂ) ^ s = (η u : ℂ) * (‖u.val‖ : ℂ) ^ z
    simp [hn]
  have h1 : (∀ u ∈ U, twist s u = 1) ↔ ∀ u ∈ U, twist z u = 1 :=
    forall₂_congr fun u h ↦ by rw [hu u h]
  apply Subtype.ext
  funext x
  change finiteStandardGaussianValue_prev v (twist s) x.toAdd = finiteStandardGaussianValue_prev v (twist z) x.toAdd
  rw [finiteStandardGaussianValue_prev, finiteStandardGaussianValue_prev]
  by_cases h0 : ∀ u ∈ U, twist s u = 1
  · rw [ite_eq_left h0, ite_eq_left (h1.mp h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt h1.mpr h0)]
    by_cases hx : x.toAdd ∈ Units.val '' (U : Set (v.adicCompletion F)ˣ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      obtain ⟨u, hu', he⟩ := hx
      rw [← he, dite_eq_left u.ne_zero, dite_eq_left u.ne_zero, Units.mk0_val, hu u hu']
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- Paper: Definition 3.4.3.2, p. 131. The finite Gaussian is constant on a norm chart. -/
theorem sLocalNormalizedEigendistribution_gaussian_finTest
    (v : HeightOneSpectrum (𝓞 F)) (η : PontryaginDual (v.adicCompletion F)ˣ) (s z : ℂ) :
    let twist := quasiCharacterNormTwist _ (continuous_finiteLocalModule v) ((circleToComplex).comp η)
    finiteStandardGaussian v (twist s) = finiteStandardGaussian v (twist z) :=
  congrArg ((unitMass(v) : ℂ)⁻¹ • ·)
    (sLocalNormalizedEigendistribution_gaussian_finTest_prev v η s z)

private theorem sLocalNormalizedEigendistribution_gaussian_fin
    (χ : PontryaginDual Jₛ) (v : S) (s z : ℂ) (hz : 0 < z.re)
    (hL : finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ) z)) ≠ 0) :
    letI : MeasurableSpace (v.val.adicCompletion F)ˣ := borel _
    localIdelicZetaIntegral (finiteLocalMultiplicativeTamagawaMeasure F v.val)
      (fun x ↦ finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))
        (Multiplicative.ofAdd x)) (sLocalFiniteRestriction v (chartₛ(χ) z)) =
      unitMass(v.val) * finiteLocalEulerFactor v.val (sLocalFiniteRestriction v (chartₛ(χ) z)) := by
  obtain ⟨η, he⟩ := sLocalNormalizedEigendistribution_gaussian_finChart χ v
  let twist := quasiCharacterNormTwist _ (continuous_finiteLocalModule v.val) ((circleToComplex).comp η)
  have hne : twist z ≠ 1 := by
    intro h
    apply hL
    rw [(he z).trans h]
    simp [finiteLocalEulerFactor]
  obtain ⟨D, -, hD, hZ⟩ := finiteEigendistribution_normalized_prev v.val η
  rw [he s, he z, sLocalNormalizedEigendistribution_gaussian_finTest_prev v.val η s z,
    ← finiteLocalIdelicZFunction_eq_integral v.val _ η hz, hZ z hne,
    ((hD z (D z)).mp rfl).2, mul_one]

/-- Along a norm-twist chart, the S-local Hecke L-function is nonzero on a codiscrete set. -/
theorem sLocalNormalizedEigendistribution_gaussian_heckeL_ne_zero (χ : PontryaginDual Jₛ) :
    ∀ᶠ z : ℂ in Filter.codiscrete ℂ, sLocalHeckeL (chartₛ(χ) z) ≠ 0 := by
  filter_upwards [sLocalRhoFactor_mul_dual χ, sLocalRhoFactor_eq_epsilon_mul χ] with z hprod hρ
  let c := chartₛ(χ) z
  have hr : sLocalRhoFactor c ≠ 0 := left_ne_zero_of_mul
    (hprod.trans_ne ((Group.isUnit (QuotientGroup.mk (-1 : Aₛˣ) : Jₛ)).map c).ne_zero)
  intro h
  apply hr
  exact hρ.trans (by rw [show sLocalHeckeL c = 0 from h, zero_div, mul_zero])

/-- On the tensor of the unscaled finite tests of Chapter 5 §2 with archimedean
Gaussians, the normalized zeta value is the product of the finite unit masses.
Chapters 8 §§2–3 use this evaluation. -/
theorem sLocalNormalizedZFunction_unscaledGaussian (χ : PontryaginDual Jₛ) (s : ℂ)
    (χArch : (w : InfinitePlace F) → PontryaginDual w.Completionˣ)
    (hχ : ∀ w, (circleToComplex).comp (χArch w) =
      sLocalInfiniteRestriction w ((circleToComplex).comp χ))
    (f : ℬ(Aₛ))
    (hf : ∀ x : Aₛ, f (Multiplicative.ofAdd x) =
      (∏ w, infiniteStandardGaussian w (χArch w) (Multiplicative.ofAdd (x.1 w))) *
        ∏ v : S, finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))
          (Multiplicative.ofAdd (x.2 v))) :
    sLocalNormalizedZFunction f (chartₛ(χ) s) = unitMassProduct := by
  classical
  let M : ℂ := ↑(∏ v : S, unitMass(v.val))
  let Z (z : ℂ) := sLocalNormalizedZFunction f (chartₛ(χ) z)
  have ha : AnalyticOnNhd ℂ Z univ := sLocalNormalizedZFunction_entire f χ
  have hpos : ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 < z.re := nhdsWithin_le_nhds
    ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (show (1 : ℂ) ∈ Complex.re ⁻¹' Ioi 0 by simp))
  have harch := Filter.eventually_all.mpr (fun w ↦
    sLocalNormalizedEigendistribution_gaussian_arch χ w (χArch w) (hχ w))
  -- On the convergence half-plane the zeta integral factors, and the Euler factors cancel.
  have hZ : ∀ᶠ z in 𝓝[≠] (1 : ℂ), Z z = M := by
    filter_upwards [hpos, nhdsNE_le_codiscrete _ harch,
      nhdsNE_le_codiscrete _ (sLocalNormalizedEigendistribution_gaussian_heckeL_ne_zero χ)] with z hz hA hL
    let c := chartₛ(χ) z
    have hF : ∏ v : S, finiteLocalEulerFactor v.val (sLocalFiniteRestriction v c) ≠ 0 :=
      right_ne_zero_of_mul hL
    change sLocalNormalizedZFunction f c = M
    rw [sLocalNormalizedZFunction_eq_div f χ hz, div_eq_iff hL,
      sLocalIdelicZetaIntegral_pureTensor c ⟨χ, z, hz, rfl⟩ f
        (fun w ↦ infiniteStandardGaussian w (χArch w))
        (fun v ↦ finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))) hf]
    rw [Finset.prod_congr (s₁ := Finset.univ) rfl (fun w _ ↦ hA w hz),
      Finset.prod_congr (s₁ := Finset.univ) rfl (fun v _ ↦
        sLocalNormalizedEigendistribution_gaussian_fin χ v s z hz
          (Finset.prod_ne_zero_iff.mp hF v (Finset.mem_univ v)))]
    simp only [M, Complex.ofReal_prod, Finset.prod_mul_distrib, sLocalHeckeL]
    exact mul_left_comm _ _ _
  -- Continue this constant value along the whole norm chart.
  have hAll : Z = fun _ ↦ M := ha.eq_of_frequently_eq (z₀ := 1) analyticOnNhd_const hZ.frequently
  exact congrFun hAll s

/-- Paper: Theorem 4.5.1.2(1), p. 227.
The normalized S-local generator takes the value one on the pure tensor of the
local standard Gaussians with the inverse unit mass at each finite place. -/
theorem sLocalNormalizedEigendistribution_gaussian (χ : PontryaginDual Jₛ) (s : ℂ)
    (χArch : (w : InfinitePlace F) → PontryaginDual w.Completionˣ)
    (hχ : ∀ w, (circleToComplex).comp (χArch w) =
      sLocalInfiniteRestriction w ((circleToComplex).comp χ))
    (f : ℬ(Aₛ))
    (hf : ∀ x : Aₛ, f (Multiplicative.ofAdd x) =
      (∏ w, infiniteStandardGaussian w (χArch w) (Multiplicative.ofAdd (x.1 w))) *
        ∏ v : S, finiteStandardGaussian v.val (sLocalFiniteRestriction v (chartₛ(χ) s))
          (Multiplicative.ofAdd (x.2 v))) :
    (Δₛ (chartₛ(χ) s)) f = 1 := by
  classical
  let M : ℂ := unitMassProduct
  have hM : M ≠ 0 := sLocalNormalizedEigendistribution_mass_ne_zero
  have hscaled (x : Aₛ) : (M • f) (Multiplicative.ofAdd x) =
      (∏ w, infiniteStandardGaussian w (χArch w) (Multiplicative.ofAdd (x.1 w))) *
        ∏ v : S, finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))
          (Multiplicative.ofAdd (x.2 v)) := by
    change M * f (Multiplicative.ofAdd x) = _
    rw [hf]
    change M * (_ * ∏ v : S, (unitMass(v.val) : ℂ)⁻¹ *
      finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))
        (Multiplicative.ofAdd (x.2 v))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← Complex.ofReal_prod,
      mul_left_comm M, ← mul_assoc M, mul_inv_cancel₀ hM, one_mul]
  have he := sLocalNormalizedZFunction_unscaledGaussian χ s χArch hχ (M • f) hscaled
  rw [sLocalNormalizedZFunction_eq_eigendistribution, map_smul, smul_eq_mul] at he
  exact mul_left_cancel₀ hM (he.trans (mul_one M).symm)

/-- The unscaled local Gaussian factors give the tensor identity used in the
eigenline classification in this file. -/
private theorem sLocalNormalizedEigendistribution_apply_pureTensor_prev (χ : PontryaginDual Jₛ) (s : ℂ)
    (χArch : (w : InfinitePlace F) → PontryaginDual w.Completionˣ)
    (hχ : ∀ w, (circleToComplex).comp (χArch w) =
      sLocalInfiniteRestriction w ((circleToComplex).comp χ))
    (TArch : (w : InfinitePlace F) → D(ℬ(w.Completion)))
    (TFin : (v : S) → D(ℬ(v.val.adicCompletion F)))
    (hArch : ∀ w, TArch w ∈
      schwartzBruhatEigendistributions (sLocalInfiniteRestriction w (chartₛ(χ) s)) ∧
      TArch w (infiniteStandardGaussian w (χArch w)) = 1)
    (hFin : ∀ v, TFin v ∈
      schwartzBruhatEigendistributions (sLocalFiniteRestriction v (chartₛ(χ) s)) ∧
      TFin v (finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))) = 1)
    (f : ℬ(Aₛ)) (fArch : (w : InfinitePlace F) → ℬ(w.Completion))
    (fFin : (v : S) → ℬ(v.val.adicCompletion F))
    (hf : ∀ x : Aₛ, f (Multiplicative.ofAdd x) =
      (∏ w, fArch w (Multiplicative.ofAdd (x.1 w))) *
        ∏ v : S, fFin v (Multiplicative.ofAdd (x.2 v))) :
    sLocalNormalizedEigendistribution_prev (chartₛ(χ) s) f =
      (∏ w, TArch w (fArch w)) * ∏ v : S, TFin v (fFin v) := by
  classical
  let (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
  let (v : S) : MeasurableSpace (v.val.adicCompletion F)ˣ := borel _
  choose η hη using fun v : S ↦ sLocalNormalizedEigendistribution_gaussian_finChart χ v
  choose DA hDAh hDA hZA using fun w ↦ infiniteEigendistribution_normalized w (χArch w)
  choose DB hDBh hDB hZB using fun v : S ↦ finiteEigendistribution_normalized_prev v.val (η v)
  have heA (w : InfinitePlace F) (z : ℂ) :
      sLocalInfiniteRestriction w (chartₛ(χ) z) =
        quasiCharacterNormTwist _ (continuous_infiniteLocalModule w)
          ((circleToComplex).comp (χArch w)) z := by
    ext1 g
    have hn := sLocalInfiniteRestriction_normTwist (S := S) w z g
    change (1 : ℂ) * _ = _ at hn
    rw [one_mul] at hn
    exact congrArg₂ (· * ·) (DFunLike.congr_fun (hχ w).symm g) hn
  have hTA (w : InfinitePlace F) : TArch w = DA w s := by
    apply (hDA w s _).mpr
    exact (congrArg (fun c ↦ TArch w ∈ schwartzBruhatEigendistributions c ∧
      TArch w (infiniteStandardGaussian w (χArch w)) = 1) (heA w s)).mp (hArch w)
  have hTB (v : S) : TFin v = DB v s := by
    apply (hDB v s _).mpr
    exact (congrArg (fun c ↦ TFin v ∈ schwartzBruhatEigendistributions c ∧
      TFin v (finiteStandardGaussian_prev v.val c) = 1) (hη v s)).mp (hFin v)
  let M : ℂ := ↑(∏ v : S, unitMass(v.val))
  let Z (z : ℂ) := sLocalNormalizedZFunction f (chartₛ(χ) z)
  let A (z : ℂ) := ∏ w, DA w z (fArch w)
  let B (z : ℂ) := ∏ v : S, DB v z (fFin v)
  have ha : AnalyticOnNhd ℂ Z univ := sLocalNormalizedZFunction_entire f χ
  have hpa : AnalyticOnNhd ℂ A univ := Finset.univ.analyticOnNhd_fun_prod fun w _ ↦
    analytic_eval_normalized (hDAh w) (fArch w)
  have hpb : AnalyticOnNhd ℂ B univ := Finset.univ.analyticOnNhd_fun_prod fun v _ ↦
    analytic_eval_normalized (hDBh v) (fFin v)
  have hpos : ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 < z.re := nhdsWithin_le_nhds
    ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds
      (show (1 : ℂ) ∈ Complex.re ⁻¹' Ioi 0 by simp))
  have harch := Filter.eventually_all.mpr hZA
  have hZ : ∀ᶠ z in 𝓝[≠] (1 : ℂ), Z z = M * (A z * B z) := by
    filter_upwards [hpos, nhdsNE_le_codiscrete _ harch,
      nhdsNE_le_codiscrete _ (sLocalNormalizedEigendistribution_gaussian_heckeL_ne_zero χ)]
      with z hz hA hL
    let c := chartₛ(χ) z
    have hF : ∏ v : S, finiteLocalEulerFactor v.val (sLocalFiniteRestriction v c) ≠ 0 :=
      right_ne_zero_of_mul hL
    have eA (w : InfinitePlace F) :
        localIdelicZetaIntegral (infiniteLocalMultiplicativeTamagawaMeasure F w)
          (fun x ↦ fArch w (Multiplicative.ofAdd x)) (sLocalInfiniteRestriction w c) =
            infiniteLocalEulerFactor w (sLocalInfiniteRestriction w c) * DA w z (fArch w) := by
      rw [heA, ← infiniteLocalIdelicZFunction_eq_integral w _ (χArch w) hz]
      exact hA w (fArch w)
    have eB (v : S) :
        localIdelicZetaIntegral (finiteLocalMultiplicativeTamagawaMeasure F v.val)
          (fun x ↦ fFin v (Multiplicative.ofAdd x)) (sLocalFiniteRestriction v c) =
            unitMass(v.val) * finiteLocalEulerFactor v.val (sLocalFiniteRestriction v c) *
              DB v z (fFin v) := by
      have hne : quasiCharacterNormTwist _ (continuous_finiteLocalModule v.val)
          ((circleToComplex).comp (η v)) z ≠ 1 := by
        intro h
        have hn := Finset.prod_ne_zero_iff.mp hF v (Finset.mem_univ v)
        apply hn
        rw [(hη v z).trans h]
        simp [finiteLocalEulerFactor]
      rw [hη, ← finiteLocalIdelicZFunction_eq_integral v.val _ (η v) hz]
      exact hZB v z hne (fFin v)
    change sLocalNormalizedZFunction f c = M * (A z * B z)
    rw [sLocalNormalizedZFunction_eq_div f χ hz, div_eq_iff hL,
      sLocalIdelicZetaIntegral_pureTensor c ⟨χ, z, hz, rfl⟩ f fArch fFin hf,
      Finset.prod_congr (s₁ := Finset.univ) rfl (fun w _ ↦ eA w),
      Finset.prod_congr (s₁ := Finset.univ) rfl (fun v _ ↦ eB v)]
    simp only [M, A, B, Complex.ofReal_prod, Finset.prod_mul_distrib, sLocalHeckeL]
    ring
  have hAll : Z = fun z ↦ M * (A z * B z) :=
    ha.eq_of_frequently_eq (analyticOnNhd_const.mul (hpa.mul hpb)) hZ.frequently
  have hM : M ≠ 0 := sLocalNormalizedEigendistribution_mass_ne_zero (F := F) (S := S)
  have hspec : M * sLocalNormalizedEigendistribution_prev (chartₛ(χ) s) f = Z s :=
    (existsUnique_sLocalNormalizedEigendistribution_prev (chartₛ(χ) s)).exists.choose_spec f
  have he := mul_left_cancel₀ hM (hspec.trans (congrFun hAll s))
  exact he.trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun w _ ↦ congrArg (fun T ↦ T (fArch w)) (hTA w).symm)
    (Finset.prod_congr rfl fun v _ ↦ congrArg (fun T ↦ T (fFin v)) (hTB v).symm))

/-- Paper: Theorem 4.5.1.2(1), p. 227.
On a pure tensor the S-local generator is the product of the local Gaussian-normalized
eigendistributions. The restrictions of the weight specify the local eigen equations. -/
theorem sLocalNormalizedEigendistribution_apply_pureTensor (χ : PontryaginDual Jₛ) (s : ℂ)
    (χArch : (w : InfinitePlace F) → PontryaginDual w.Completionˣ)
    (hχ : ∀ w, (circleToComplex).comp (χArch w) =
      sLocalInfiniteRestriction w ((circleToComplex).comp χ))
    (TArch : (w : InfinitePlace F) → D(ℬ(w.Completion)))
    (TFin : (v : S) → D(ℬ(v.val.adicCompletion F)))
    (hArch : ∀ w, TArch w ∈
      schwartzBruhatEigendistributions (sLocalInfiniteRestriction w (chartₛ(χ) s)) ∧
      TArch w (infiniteStandardGaussian w (χArch w)) = 1)
    (hFin : ∀ v, TFin v ∈
      schwartzBruhatEigendistributions (sLocalFiniteRestriction v (chartₛ(χ) s)) ∧
      TFin v (finiteStandardGaussian v.val (sLocalFiniteRestriction v (chartₛ(χ) s))) = 1)
    (f : ℬ(Aₛ)) (fArch : (w : InfinitePlace F) → ℬ(w.Completion))
    (fFin : (v : S) → ℬ(v.val.adicCompletion F))
    (hf : ∀ x : Aₛ, f (Multiplicative.ofAdd x) =
      (∏ w, fArch w (Multiplicative.ofAdd (x.1 w))) *
        ∏ v : S, fFin v (Multiplicative.ofAdd (x.2 v))) :
    (Δₛ (chartₛ(χ) s)) f =
      (∏ w, TArch w (fArch w)) * ∏ v : S, TFin v (fFin v) := by
  let U (v : S) : D(ℬ(v.val.adicCompletion F)) := (unitMass(v.val) : ℂ)⁻¹ • TFin v
  have hU (v : S) : U v ∈
      schwartzBruhatEigendistributions (sLocalFiniteRestriction v (chartₛ(χ) s)) ∧
      U v (finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))) = 1 := by
    refine ⟨(schwartzBruhatEigendistributions _).smul_mem _ (hFin v).1, ?_⟩
    have hv := (hFin v).2
    change TFin v ((unitMass(v.val) : ℂ)⁻¹ • finiteStandardGaussian_prev v.val _) = 1 at hv
    rw [map_smul] at hv
    exact hv
  rw [sLocalNormalizedEigendistribution_eq_smul_prev]
  change unitMassProduct * sLocalNormalizedEigendistribution_prev (chartₛ(χ) s) f = _
  rw [sLocalNormalizedEigendistribution_apply_pureTensor_prev χ s χArch hχ TArch U hArch hU
    f fArch fFin hf]
  change unitMassProduct * (_ * ∏ v : S, (unitMass(v.val) : ℂ)⁻¹ * TFin v (fFin v)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← Complex.ofReal_prod,
    mul_left_comm unitMassProduct, ← mul_assoc unitMassProduct,
    mul_inv_cancel₀ sLocalNormalizedEigendistribution_mass_ne_zero, one_mul]

section

/-- The pure S-local test built from the placewise tests. -/
private theorem sLocalEigendistributions_test
    (a : (w : InfinitePlace F) → ℬ(w.Completion)) (b : (v : S) → ℬ(v.val.adicCompletion F)) :
    ∃ f : ℬ(Aₛ), ∀ x : Aₛ, f (Multiplicative.ofAdd x) =
      (∏ w, a w (Multiplicative.ofAdd (x.1 w))) * ∏ v, b v (Multiplicative.ofAdd (x.2 v)) := by
  let (w : InfinitePlace F) : SecondCountableTopology (Multiplicative w.Completion) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  obtain ⟨g, hg⟩ := schwartzBruhat_pi_test (fun w : InfinitePlace F ↦ Multiplicative w.Completion) a
  obtain ⟨e, he⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  exact ⟨_, fun x ↦ (he g b x).trans (congrArg (· * _) (hg (fun w ↦ Multiplicative.ofAdd (x.1 w))))⟩

/-- A pointwise continuous map from a Fréchet space into a strict LF-space of functions
factors continuously through a stage, when the inclusion into functions is continuous. -/
private theorem sLocalEigendistributions_continuous_of_eval
    {E V X : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (hE : IsFrechetTVS E) (hV : IsStrictLFSpace V)
    (j : V →L[ℂ] (X → ℂ)) (hj : Injective j) (L : E →ₗ[ℂ] V)
    (hL : Continuous (j ∘ L)) : Continuous L := by
  obtain ⟨_, stages, hmono, hfrechet, hcov, _⟩ := hV
  let inc (k : ℕ) : stages k →L[ℂ] j.range :=
    (j.rangeRestrict).comp (stages k).subtypeL
  let u : E →L[ℂ] j.range := ⟨j.rangeRestrict.toLinearMap.comp L, hL.subtype_mk _⟩
  obtain ⟨k, v, hv⟩ := frechet_factorization hfrechet inc
    (fun k _ _ h ↦ Subtype.ext (hj (congrArg Subtype.val h)))
    (fun k _ ⟨t, ht⟩ ↦ ⟨⟨t.val, hmono (Nat.le_succ k) t.property⟩, ht⟩)
    (fun ⟨_, t, ht⟩ ↦ (hcov t).imp fun k hk ↦ ⟨⟨t, hk⟩, Subtype.ext ht⟩) hE u
  exact (continuous_subtype_val.comp v.continuous).congr fun x ↦
    hj (congrArg Subtype.val (DFunLike.congr_fun hv x))

/-- Varying a single factor of a product test is continuous. Point evaluations are
continuous on elementary stages, and the S-local test space is strict LF. -/
private theorem sLocalEigendistributions_slice
    {G H : Type*} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    (hH : IsStrictLFSpace (SchwartzBruhat H)) (p : H → G) (b : H → ℂ)
    (f : SchwartzBruhat G → SchwartzBruhat H) (hf : ∀ k x, f k x = k (p x) * b x) :
    ∃ L : SchwartzBruhat G →L[ℂ] SchwartzBruhat H, ∀ k, L k = f k := by
  let L : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H :=
    { toFun := f
      map_add' := fun k l ↦ Subtype.ext (funext fun x ↦ by
        change f (k + l) x = f k x + f l x
        simp only [hf]; exact add_mul _ _ _)
      map_smul' := fun z k ↦ Subtype.ext (funext fun x ↦ by
        change f (z • k) x = z * f k x
        simp only [hf]; exact mul_assoc _ _ _) }
  let j : SchwartzBruhat H →L[ℂ] (H → ℂ) :=
    ⟨(schwartzBruhatSubmodule H).subtype, continuous_pi continuous_schwartzBruhat_eval⟩
  have hj : Injective j := Subtype.val_injective
  refine ⟨⟨L, ?_⟩, fun _ ↦ rfl⟩
  apply (withGeneratingSeminorms_spec _ Subtype.val).continuous_of_continuous_comp L
  rintro ⟨q, hq⟩
  apply (withGeneratingSeminorms_spec _ Subtype.val).continuous_seminorm ⟨q.comp L, ?_⟩
  intro a e
  have hi : Continuous (show SchwartzBruhatStage e →ₗ[ℂ] SchwartzBruhat G from
      schwartzBruhatStageInclusion a e) :=
    (withGeneratingSeminorms_spec _ _).continuous_of_continuous_comp (schwartzBruhatStageInclusion a e :
      SchwartzBruhatStage e →ₗ[ℂ] SchwartzBruhat G) (fun r ↦ r.2 a e)
  have hc := sLocalEigendistributions_continuous_of_eval (E := SchwartzBruhatStage e)
    elementarySchwartz_isFrechet hH j hj (L.comp (schwartzBruhatStageInclusion a e)) (by
      apply continuous_pi
      intro x
      exact (((continuous_schwartzBruhat_eval (p x)).comp hi).mul_const (b x)).congr
        fun s ↦ (hf _ x).symm)
  exact ((withGeneratingSeminorms_spec _ Subtype.val).continuous_seminorm ⟨q, hq⟩).comp hc

-- The finite induction and the normalization identity also occur in Ch03_IdelicZeta/Sec4.
private theorem sLocalEigendistributions_replace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} (T : (∀ i, E i) → ℂ) (D : ∀ i, E i → ℂ) (b : ∀ i, E i)
    (h : ∀ i a, T a = D i (a i) * T (Function.update a i (b i))) (a : ∀ i, E i) :
    T a = (∏ i, D i (a i)) * T b := by
  let w (s : Finset ι) : ∀ j, E j := fun j ↦ if j ∈ s then a j else b j
  have eq (s : Finset ι) : T (w s) = (∏ i ∈ s, D i (a i)) * T b := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have he : Function.update (w (insert i s)) i (b i) = w s := by
        funext j
        by_cases hj : j = i
        · subst j; simp [w, hi]
        · simp [w, hj]
      rw [h i (w (insert i s)), he, ih, Finset.prod_insert hi, mul_assoc]
      simp [w]
  simpa [w] using eq Finset.univ

private theorem sLocalEigendistributions_local_eval {E : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (W : Submodule ℂ (StrongDual ℂ E))
    (d L : StrongDual ℂ E) (b : E) (hd : ∀ T, T = d ↔ T ∈ W ∧ T b = 1)
    (hL : L ∈ W) (k : E) : L k = d k * L b := by
  have hb := (hd d).mp rfl
  have eq : L + (1 - L b) • d = d := (hd _).mpr ⟨W.add_mem hL (W.smul_mem _ hb.1), by
    change L b + (1 - L b) * d b = 1
    rw [hb.2, mul_one]; ring⟩
  have h := DFunLike.congr_fun eq k
  change L k + (1 - L b) * d k = d k at h
  linear_combination h

/-- Split off each local factor of a homogeneous functional. The function `b`
collects the test factors at the other places and is fixed by these local units. -/
private theorem sLocalEigendistributions_factor
    {ι R : Type*} [Fintype ι] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (K : ι → Type*) [∀ i, CommRing (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsTopologicalRing (K i)] (hR : IsStrictLFSpace ℬ(R))
    (p : R → ∀ i, K i) (b : R → ℂ) (ins : ∀ i, (K i)ˣ → Rˣ)
    (hp : ∀ i u x, p ((ins i u).inv * x) i = u.inv * p x i)
    (hq : ∀ i u x j, j ≠ i → p ((ins i u).inv * x) j = p x j)
    (hb : ∀ i u x, b ((ins i u).inv * x) = b x)
    (P : (∀ i, ℬ(K i)) → ℬ(R)) (hP : ∀ a x, P a (Multiplicative.ofAdd x) =
      (∏ i, a i (Multiplicative.ofAdd (p x i))) * b x)
    (c : Rˣ → ℂ) (T : D(ℬ(R))) (hT : ∀ u f, T (schwartzBruhatUnitTranslate u f) = c u * T f)
    (d : ∀ i, D(ℬ(K i))) (g : ∀ i, ℬ(K i))
    (hd : ∀ i (L : D(ℬ(K i))), (∀ u f, L (schwartzBruhatUnitTranslate u f) = c (ins i u) * L f) →
      ∀ k, L k = d i k * L (g i)) (a : ∀ i, ℬ(K i)) :
    T (P a) = (∏ i, d i (a i)) * T (P g) := by
  classical
  apply sLocalEigendistributions_replace (fun a ↦ T (P a)) (fun i ↦ d i) g _ a
  intro i q
  let rest (x : R) := (∏ j ∈ Finset.univ.erase i, q j (Multiplicative.ofAdd (p x j))) * b x
  let f (k : ℬ(K i)) := P (Function.update q i k)
  have hf (k : ℬ(K i)) (x : Multiplicative R) : f k x =
      k (Multiplicative.ofAdd (p x.toAdd i)) * rest x.toAdd := by
    rw [show f k x = _ from hP (Function.update q i k) x.toAdd,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj ↦ congrArg (fun t : ℬ(K j) ↦ t _)
      (Function.update_of_ne (Finset.ne_of_mem_erase hj) k q)
  obtain ⟨J, hJ⟩ := sLocalEigendistributions_slice hR _ _ f hf
  have hval (k : ℬ(K i)) (x : R) := (congrArg (fun t : ℬ(R) ↦ t (Multiplicative.ofAdd x))
    (hJ k)).trans (hf k (Multiplicative.ofAdd x))
  have he (u : (K i)ˣ) (k : ℬ(K i)) :
      J (schwartzBruhatUnitTranslate u k) = schwartzBruhatUnitTranslate (ins i u) (J k) := by
    apply Subtype.ext
    funext x
    change J (schwartzBruhatUnitTranslate u k) x = J k (Multiplicative.ofAdd ((ins i u).inv * x.toAdd))
    refine (hval _ x.toAdd).trans (Eq.trans ?_ (hval k _).symm)
    change k (Multiplicative.ofAdd (u.inv * p x.toAdd i)) * rest x.toAdd =
      k (Multiplicative.ofAdd (p ((ins i u).inv * x.toAdd) i)) * rest ((ins i u).inv * x.toAdd)
    rw [hp]
    apply congrArg (_ * ·)
    dsimp only [rest]
    rw [hb]
    apply congrArg (· * _)
    exact Finset.prod_congr rfl fun j hj ↦ congrArg (fun t ↦ q j (Multiplicative.ofAdd t))
      (hq i u x.toAdd j (Finset.ne_of_mem_erase hj)).symm
  have h := hd i (T.comp J) (fun u k ↦ (congrArg T (he u k)).trans (hT _ _)) (q i)
  change T (J (q i)) = d i (q i) * T (J (g i)) at h
  simpa only [hJ, f, Function.update_eq_self] using h

/-- Equality of continuous functionals on pure tests implies equality on all tests.
Use the uniqueness of the convergent zeta integral applied to its translate by U − V. -/
private theorem sLocalEigendistributions_ext (U V : D(ℬ(Aₛ)))
    (h : ∀ (f : ℬ(Aₛ)) (a : (w : InfinitePlace F) → ℬ(w.Completion))
      (b : (v : S) → ℬ(v.val.adicCompletion F)),
      (∀ x : Aₛ, f (Multiplicative.ofAdd x) = (∏ w, a w (Multiplicative.ofAdd (x.1 w))) *
        ∏ v, b v (Multiplicative.ofAdd (x.2 v))) → U f = V f) : U = V := by
  let c := chartₛ((1 : PontryaginDual Jₛ)) 1
  have hc : ∃ (χ : PontryaginDual Jₛ) (z : ℂ), 0 < z.re ∧ c = chartₛ(χ) z :=
    ⟨1, 1, by norm_num, rfl⟩
  obtain ⟨Z, hZ⟩ := sLocalIdelicZetaIntegral_tempered c hc
  ext1 f
  have eq := sLocalIdelicZetaIntegral_eq_of_pureTensor c hc (U - V + Z)
    (fun k a b hk ↦ by
      change U k - V k + Z k = _
      rw [h k a b hk, sub_self, zero_add, hZ]) f
  change U f - V f + Z f = _ at eq
  exact sub_eq_zero.mp (add_right_cancel (eq.trans ((hZ f).symm.trans (zero_add _).symm)))

/-- Haar invariance gives the weight on the convergence half-plane. Analytic continuation
of the normalized zeta value gives the same equation at every point of the chart. -/
private theorem sLocalEigendistributions_generator_mem (χ : PontryaginDual Jₛ) (s : ℂ) :
    sLocalNormalizedEigendistribution_prev (chartₛ(χ) s) ∈ sLocalEigendistributions (chartₛ(χ) s) := by
  intro u f
  let t := schwartzBruhatUnitTranslate u f
  let q := (QuotientGroup.mk u : Jₛ)
  let N (f : ℬ(Aₛ)) (z : ℂ) := sLocalNormalizedZFunction f (chartₛ(χ) z)
  let C (z : ℂ) := chartₛ(χ) z q
  have hC : AnalyticOnNhd ℂ C univ := by
    let r : ℂ := (((mₛ q : ℝ≥0) : ℝ) : ℂ)
    have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (mₛ q).ne_zero)
    intro z _
    exact analyticAt_const.mul ((differentiable_id.const_cpow (Or.inl hr)).analyticAt z)
  have hpos : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), 0 < z.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))
  have he : N t = fun z ↦ C z * N f z := by
    apply (sLocalNormalizedZFunction_entire t χ).eq_of_frequently_eq (z₀ := 1)
      (hC.mul (sLocalNormalizedZFunction_entire f χ))
    apply Filter.Eventually.frequently
    filter_upwards [hpos] with z hz
    have hc : ∃ (ψ : PontryaginDual Jₛ) (v : ℂ), 0 < v.re ∧ chartₛ(χ) z = chartₛ(ψ) v :=
      ⟨χ, z, hz, rfl⟩
    have hZ := ((sLocalZetaPair_mk χ t).1 hz).symm.trans
      (((sLocalZetaPair_translate χ u f).1 hz).trans (congrArg (C z * ·) ((sLocalZetaPair_mk χ f).1 hz)))
    change sLocalIdelicZFunction t (chartₛ(χ) z) = C z * sLocalIdelicZFunction f (chartₛ(χ) z) at hZ
    rw [sLocalIdelicZFunction_eq_integral t hc, sLocalIdelicZFunction_eq_integral f hc] at hZ
    exact (sLocalNormalizedZFunction_eq_div t χ hz).trans ((congrArg (· / _) hZ).trans
      ((mul_div_assoc _ _ _).trans (congrArg (C z * ·) (sLocalNormalizedZFunction_eq_div f χ hz).symm)))
  let c := chartₛ(χ) s
  let D := sLocalNormalizedEigendistribution_prev c
  let M : ℂ := ↑(∏ v : S, unitMass(v.val))
  have spec (h : ℬ(Aₛ)) : M * D h = N h s :=
    (existsUnique_sLocalNormalizedEigendistribution_prev c).exists.choose_spec h
  change D t = C s * D f
  apply mul_left_cancel₀ (sLocalNormalizedEigendistribution_mass_ne_zero (F := F) (S := S))
  exact (spec t).trans ((congrFun he s).trans ((congrArg (C s * ·) (spec f).symm).trans (mul_left_comm _ _ _)))

local notation "archUnit(" w "," u ")" =>
  (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((j : S) → HeightOneSpectrum.adicCompletion F j.val)).symm
    (ContinuousMulEquiv.piUnits.symm (@Pi.mulSingle _ _ _ (Classical.decEq _) w u), 1)
local notation "finUnit(" v "," u ")" =>
  (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((j : S) → HeightOneSpectrum.adicCompletion F j.val)).symm
    (1, ContinuousMulEquiv.piUnits.symm (@Pi.mulSingle _ _ _ (Classical.decEq _) v u))

private theorem sLocalEigendistributions_arch_data (χ : PontryaginDual Jₛ) (s : ℂ) (w : InfinitePlace F) :
    ∃ (η : PontryaginDual w.Completionˣ) (d : D(ℬ(w.Completion))),
      (circleToComplex).comp η = sLocalInfiniteRestriction w ((circleToComplex).comp χ) ∧
      ∀ L, L = d ↔ L ∈ schwartzBruhatEigendistributions (sLocalInfiniteRestriction w (chartₛ(χ) s)) ∧
        L (infiniteStandardGaussian w η) = 1 := by
  let h := sLocalInfiniteInsertion_properties (S := S) w
  let j : w.Completionˣ →ₜ* Jₛ :=
    ⟨{ toFun := fun u ↦ QuotientGroup.mk (archUnit(w,u)), map_one' := h.1, map_mul' := h.2.1 }, h.2.2⟩
  let η := χ.comp j
  have he : sLocalInfiniteRestriction w (chartₛ(χ) s) = quasiCharacterNormTwist _
      (continuous_infiniteLocalModule w) ((circleToComplex).comp η) s := by
    ext1 u
    have hn := sLocalInfiniteRestriction_normTwist (S := S) w s u
    change (1 : ℂ) * _ ^ s = _ at hn
    rw [one_mul] at hn
    exact congrArg ((η u : ℂ) * ·) hn
  obtain ⟨D, _, hD, _⟩ := infiniteEigendistribution_normalized w η
  exact ⟨η, D s, rfl, he ▸ hD s⟩

private theorem sLocalEigendistributions_fin_data (χ : PontryaginDual Jₛ) (s : ℂ) (v : S) :
    ∃ d : D(ℬ(v.val.adicCompletion F)), ∀ L, L = d ↔
      L ∈ schwartzBruhatEigendistributions (sLocalFiniteRestriction v (chartₛ(χ) s)) ∧
        L (finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v (chartₛ(χ) s))) = 1 := by
  obtain ⟨η, he⟩ := sLocalNormalizedEigendistribution_gaussian_finChart χ v
  obtain ⟨D, _, hD, _⟩ := finiteEigendistribution_normalized_prev v.val η
  rw [he s]
  exact ⟨D s, hD s⟩

private theorem sLocalEigendistributions_chart_span (χ : PontryaginDual Jₛ) (s : ℂ) :
    sLocalEigendistributions (chartₛ(χ) s) ≤
      Submodule.span ℂ {sLocalNormalizedEigendistribution_prev (chartₛ(χ) s)} := by
  classical
  let c := chartₛ(χ) s
  choose η D hη hD using sLocalEigendistributions_arch_data (F := F) (S := S) χ s
  choose E hE using sLocalEigendistributions_fin_data (F := F) (S := S) χ s
  let g := fun w ↦ infiniteStandardGaussian w (η w)
  let h := fun v : S ↦ finiteStandardGaussian_prev v.val (sLocalFiniteRestriction v c)
  choose P hP using fun (a : (w : InfinitePlace F) → ℬ(w.Completion)) (b : (v : S) → ℬ(v.val.adicCompletion F)) ↦
    sLocalEigendistributions_test a b
  intro T hT
  have ht := (mem_sLocalEigendistributions c T).mp hT
  refine Submodule.mem_span_singleton.mpr ⟨T (P g h), ?_⟩
  apply sLocalEigendistributions_ext
  intro f a b hf
  have e : P a b = f := Subtype.ext (funext fun x ↦ (hP a b x.toAdd).trans (hf x.toAdd).symm)
  have harch : T (P a b) = (∏ w, D w (a w)) * T (P g b) := by
    refine sLocalEigendistributions_factor (fun w : InfinitePlace F ↦ w.Completion)
      (sAdeleSchwartz_strictLF F S) Prod.fst (fun x ↦ ∏ v, b v (Multiplicative.ofAdd (x.2 v)))
      (fun w u ↦ archUnit(w,u)) ?_ ?_ ?_ (fun a ↦ P a b) (fun a ↦ hP a b) _ T ht D g ?_ a
    · intro w u x
      change (Pi.mulSingle (M := fun w : InfinitePlace F ↦ w.Completionˣ) w u w).inv * x.1 w = _
      rw [Pi.mulSingle_eq_same]
    · intro w u x j hj
      change (Pi.mulSingle (M := fun w : InfinitePlace F ↦ w.Completionˣ) w u j).inv * x.1 j = _
      rw [Pi.mulSingle_eq_of_ne hj]; exact one_mul _
    · intro w u x
      exact Finset.prod_congr rfl fun v _ ↦ congrArg (fun t ↦ b v (Multiplicative.ofAdd t)) (one_mul _)
    · intro w L hL
      exact sLocalEigendistributions_local_eval _ (D w) L (g w) (hD w) hL
  have hfin : T (P g b) = (∏ v, E v (b v)) * T (P g h) := by
    let : DecidableEq S := Classical.decEq _
    refine sLocalEigendistributions_factor (fun v : S ↦ v.val.adicCompletion F)
      (sAdeleSchwartz_strictLF F S) Prod.snd (fun x ↦ ∏ w, g w (Multiplicative.ofAdd (x.1 w)))
      (fun v u ↦ finUnit(v,u)) ?_ ?_ ?_ (P g) (fun a x ↦ (hP g a x).trans (mul_comm _ _))
      _ T ht E h ?_ b
    · intro v u x
      change (Pi.mulSingle (M := fun j : S ↦ (j.val.adicCompletion F)ˣ) v u v).inv * x.2 v = _
      rw [Pi.mulSingle_eq_same]
    · intro v u x j hj
      change (Pi.mulSingle (M := fun j : S ↦ (j.val.adicCompletion F)ˣ) v u j).inv * x.2 j = _
      rw [Pi.mulSingle_eq_of_ne hj]; exact one_mul _
    · intro v u x
      exact Finset.prod_congr rfl fun w _ ↦ congrArg (fun t ↦ g w (Multiplicative.ofAdd t)) (one_mul _)
    · intro v L hL
      exact sLocalEigendistributions_local_eval _ (E v) L (h v) (hE v) hL
  change T (P g h) * sLocalNormalizedEigendistribution_prev c f = T f
  rw [sLocalNormalizedEigendistribution_apply_pureTensor_prev χ s η hη D E
    (fun w ↦ (hD w _).mp rfl) (fun v ↦ (hE v _).mp rfl) f a b hf, ← e, harch, hfin]
  ring

end

/-- Paper: Theorem 4.5.1.2(1), p. 227.
The normalized S-local distribution spans the eigenspace of its weight. -/
theorem sLocalEigendistributions_eq_span (c : QuasiCharacter Jₛ) :
    sLocalEigendistributions c =
      Submodule.span ℂ {Δₛ c} := by
  rw [sLocalNormalizedEigendistribution_eq_smul_prev, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr sLocalNormalizedEigendistribution_mass_ne_zero)]
  obtain ⟨χ, s, rfl⟩ := sLocalNormalizedEigendistribution_chart c
  exact le_antisymm (sLocalEigendistributions_chart_span χ s)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (sLocalEigendistributions_generator_mem χ s)))

/-- On a Montel space, pointwise holomorphy of a family in the complete strong dual
implies strong holomorphy, since every bidual functional is an evaluation. -/
private theorem sLocalNormalizedEigendistribution_holomorphic_pointwise
    {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [MontelSpace ℂ E] [CompleteSpace (StrongDual ℂ E)]
    [PolynormableSpace ℂ (StrongDual ℂ E)]
    (T : ℂ → StrongDual ℂ E)
    (hT : ∀ x : E, DifferentiableOn ℂ (fun z ↦ T z x) univ) :
    VectorHolomorphicOn T univ := by
  have : @QuasiCompleteSpace ℂ (StrongDual ℂ E) _
      (IsTopologicalAddGroup.rightUniformSpace _) _ _ := by
    convert (inferInstance : QuasiCompleteSpace ℂ (StrongDual ℂ E)) using 1
    exact IsUniformAddGroup.rightUniformSpace_eq
  apply WeaklyHolomorphicOn.vectorHolomorphicOn isOpen_univ isConnected_univ
  intro φ
  obtain ⟨x, rfl⟩ := surjective_strongBidual_eval (E := E) φ
  exact hT x

/-- Paper: Theorem 4.5.1.2(1), p. 227.
The normalized S-local distributions form a holomorphic family on each norm chart. -/
theorem sLocalNormalizedEigendistribution_holomorphic (χ : PontryaginDual Jₛ) :
    VectorHolomorphicOn (fun s ↦ Δₛ (chartₛ(χ) s)) univ := by
  let : UniformSpace ℬ(Aₛ) := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup ℬ(Aₛ) := isUniformAddGroup_of_addCommGroup
  let : T2Space ℬ(Aₛ) := (sAdeleSchwartz_nuclear.{_, 0} F S).1
  let : PolynormableSpace ℂ ℬ(Aₛ) := (sAdeleSchwartz_nuclear.{_, 0} F S).2.1
  let : MontelSpace ℂ ℬ(Aₛ) := (sAdeleSchwartz_montel F S).2
  let : CompleteSpace D(ℬ(Aₛ)) := sAdeleSchwartz_strongDual_complete F S
  let : PolynormableSpace ℂ D(ℬ(Aₛ)) := (sAdeleSchwartz_strongDual_nuclear.{_, 0} F S).2.1
  apply sLocalNormalizedEigendistribution_holomorphic_pointwise
  intro f
  have he (z : ℂ) : (Δₛ (chartₛ(χ) z)) f = sLocalNormalizedZFunction f (chartₛ(χ) z) :=
    (sLocalNormalizedZFunction_eq_eigendistribution _ f).symm
  simpa only [he] using (sLocalNormalizedZFunction_entire f χ).differentiableOn

/-- Zero theta gives zero normalized zeta values on the convergence half-plane,
and analytic continuation gives zero values on the entire norm chart. -/
private theorem sLocalEigendistribution_descends_normalized_kernel (c : QuasiCharacter Jₛ) :
    Kₛ ≤ (sLocalNormalizedEigendistribution_prev c).ker := by
  intro f hf
  obtain ⟨χ, s, rfl⟩ := sLocalNormalizedEigendistribution_chart (F := F) (S := S) c
  have hθ (g : Jₛ) : sLocalAdelicThetaOnClasses F S f g = 0 := by
    induction g using QuotientGroup.induction_on with | H x => ?_
    exact (sLocalAdelicThetaOnClasses_mk F S f x).trans
      (DFunLike.congr_fun (LinearMap.mem_ker.mp hf) x)
  have hz : (fun z ↦ sLocalNormalizedZFunction f (chartₛ(χ) z)) = fun _ ↦ 0 := by
    apply (sLocalNormalizedZFunction_entire f χ).eq_of_frequently_eq
      (z₀ := (1 : ℂ)) analyticOnNhd_const
    have hpos : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), 0 < z.re := nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (by simp))
    apply Filter.Eventually.frequently
    filter_upwards [hpos] with z hz
    rw [sLocalNormalizedZFunction_eq_div f χ hz,
      ← sLocalThetaMellinIntegral_eq_zeta f ⟨χ, z, hz, rfl⟩]
    simp [sLocalThetaMellinIntegral, hθ]
  have h := (existsUnique_sLocalNormalizedEigendistribution_prev (chartₛ(χ) s)).exists.choose_spec f
  rw [congrFun hz s] at h
  exact (mul_eq_zero.mp h).resolve_left sLocalNormalizedEigendistribution_mass_ne_zero

/-- A functional in the line generated by a kernel-annihilating functional has
one continuous quotient lift, uniquely determined on representatives. -/
private theorem sLocalEigendistribution_descends_of_span
    {M : Type*} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    (K : Submodule ℂ M) (W : Submodule ℂ (StrongDual ℂ M)) (N : StrongDual ℂ M)
    (hW : W = Submodule.span ℂ {N}) (hN : K ≤ N.ker)
    (T : StrongDual ℂ M) (hT : T ∈ W) :
    ∃! U : StrongDual ℂ (M ⧸ K), pull(K) U = T := by
  have hker : K ≤ T.ker := by
    rw [hW, Submodule.mem_span_singleton] at hT
    obtain ⟨a, rfl⟩ := hT
    intro f hf
    change a * N f = 0
    rw [show N f = 0 from hN hf, mul_zero]
  refine ⟨K.liftQL T hker, ?_, ?_⟩
  · ext f
    rfl
  · intro U hU
    ext x
    obtain ⟨f, rfl⟩ := K.mkQ_surjective x
    exact congrArg (fun D : StrongDual ℂ M ↦ D f) hU

/-- Paper: Theorem 4.5.1.2(2), pp. 227–229.
Each S-local eigendistribution has a unique continuous descent to the theta space.
On quotient representatives, its descended weight equation follows the same convention
as Definition 4.5.1.1. -/
theorem sLocalEigendistribution_descends (c : QuasiCharacter Jₛ) (T : D(ℬ(Aₛ)))
    (hT : T ∈ sLocalEigendistributions c) :
    ∃! U : D(SLocalAdelicThetaSpace F S), pull(Kₛ) U = T := by
  exact sLocalEigendistribution_descends_of_span (Kₛ) (sLocalEigendistributions c)
    (Δₛ c) (sLocalEigendistributions_eq_span c)
    (fun f hf ↦ by
      rw [sLocalNormalizedEigendistribution_eq_smul_prev]
      change unitMassProduct * _ = 0
      rw [sLocalEigendistribution_descends_normalized_kernel c hf, mul_zero]) T hT

/-- The eigen equation passes to the quotient by equivariance on representatives. -/
private theorem eigendistribution_descends_weight_of_representatives
    {E H G : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (K : Submodule ℂ E) (π : H → G) (hπ : Surjective π)
    (ρ : G → (E ⧸ K) → (E ⧸ K)) (t : H → E → E)
    (hρ : ∀ u f, ρ (π u) (Submodule.Quotient.mk f) = Submodule.Quotient.mk (t u f))
    (c : G → ℂ) (T : StrongDual ℂ E) (U : StrongDual ℂ (E ⧸ K))
    (hT : ∀ u f, T (t u f) = c (π u) * T f) (hU : pull(K) U = T)
    (g : G) (x : E ⧸ K) : U (ρ g x) = c g * U x := by
  obtain ⟨u, rfl⟩ := hπ g
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective K x
  have h (k : E) : U (Submodule.Quotient.mk k) = T k := DFunLike.congr_fun hU k
  rw [hρ u f, h, h, hT]

/-- Paper: Theorem 4.5.1.2(2), p. 227.
The descent of a weight eigenfunctional has the same weight on every class of the quotient group. -/
theorem sLocalEigendistribution_descends_weight (c : QuasiCharacter Jₛ)
    (T : D(ℬ(Aₛ))) (hT : T ∈ sLocalEigendistributions c)
    (U : D(SLocalAdelicThetaSpace F S)) (hU : pull(Kₛ) U = T) (g : Jₛ) (x : SLocalAdelicThetaSpace F S) :
    U ((existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose g x) = c g * U x := by
  let ρ := (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose
  have hρ := (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose_spec.2
  with_reducible_and_instances
    exact eigendistribution_descends_weight_of_representatives (E := ℬ(Aₛ)) (Kₛ)
      QuotientGroup.mk QuotientGroup.mk_surjective (fun g x ↦ ρ g x) schwartzBruhatUnitTranslate
      hρ c T U ((mem_sLocalEigendistributions c T).mp hT) hU g x

/-- Paper: Equation (4.5.1.12), p. 229.
The normalized S-local eigendistribution annihilates the theta kernel. -/
theorem sLocalThetaKernel_le_eigendistribution (c : QuasiCharacter Jₛ) :
    Kₛ ≤ (Δₛ c).ker := by
  have annihilates {M : Type _} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
      (K : Submodule ℂ M) (W : Submodule ℂ (StrongDual ℂ M)) (T : StrongDual ℂ M)
      (hW : W = Submodule.span ℂ {T})
      (hd : ∀ D ∈ W, ∃! U : StrongDual ℂ (M ⧸ K), pull(K) U = D) : K ≤ T.ker := by
    have hT : T ∈ W := hW ▸ Submodule.subset_span (Set.mem_singleton T)
    obtain ⟨U, rfl⟩ := (hd T hT).exists
    intro f hf
    change U (Submodule.Quotient.mk f) = 0
    exact (congrArg U ((Submodule.Quotient.mk_eq_zero K).mpr hf)).trans (map_zero U)
  with_reducible_and_instances
    exact annihilates (M := ℬ(Aₛ)) (Kₛ) (sLocalEigendistributions (F := F) (S := S) c)
      (Δₛ c)
      (sLocalEigendistributions_eq_span (F := F) (S := S) c)
      (sLocalEigendistribution_descends (F := F) (S := S) c)

/-- Paper: Theorem 4.5.1.2(2), p. 227.
The generator on the S-local theta quotient is the continuous descent of the
normalized eigendistribution. -/
def sLocalThetaEigendistribution (c : QuasiCharacter Jₛ) : D(SLocalAdelicThetaSpace F S) :=
  (Kₛ).liftQL (Δₛ c) (sLocalThetaKernel_le_eigendistribution c)

/-- Paper: Theorem 4.5.1.2(2), p. 227.
The descended generator evaluates on a theta class by acting on its Schwartz–Bruhat
representative. -/
theorem sLocalThetaEigendistribution_mk (c : QuasiCharacter Jₛ) (f : ℬ(Aₛ)) :
    sLocalThetaEigendistribution c ((Kₛ).mkQL f) = (Δₛ c) f := by
  rfl

/-- Paper: Theorem 4.5.1.2(2), p. 227.
The eigenspace in the S-local theta dual is the line through the descended generator.
The weight condition is tested after pullback to Schwartz–Bruhat functions. -/
theorem sLocalThetaEigendistributions_eq_span (c : QuasiCharacter Jₛ) :
    (sLocalEigendistributions c).comap (pull(Kₛ)).toLinearMap =
      Submodule.span ℂ {sLocalThetaEigendistribution c} := by
  -- Pullback along the quotient map is injective and sends the descended generator to
  -- the generator of the eigenline upstairs.
  have quotientLine {M : Type _} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
      (K : Submodule ℂ M) (W : Submodule ℂ (StrongDual ℂ M))
      (T : StrongDual ℂ M) (U : StrongDual ℂ (M ⧸ K)) (hW : W = Submodule.span ℂ {T})
      (hU : ∀ f, U (K.mkQL f) = T f) :
      W.comap (pull(K)).toLinearMap = Submodule.span ℂ {U} := by
    let L := (pull(K)).toLinearMap
    have hinj : Injective L := by
      intro a b h
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨f, rfl⟩ := K.mkQ_surjective x
      exact congrArg (fun t : StrongDual ℂ M ↦ t f) h
    have he : L U = T := ContinuousLinearMap.ext hU
    have hm : (Submodule.span ℂ {U}).map L = W := by
      rw [Submodule.map_span, Set.image_singleton, he, hW]
    exact (congrArg (fun p : Submodule ℂ (StrongDual ℂ M) ↦ p.comap L) hm.symm).trans
      (Submodule.comap_map_eq_of_injective hinj _)
  exact quotientLine (M := ℬ(Aₛ)) (Kₛ) (sLocalEigendistributions (F := F) (S := S) c)
    (Δₛ c)
    (sLocalThetaEigendistribution (F := F) (S := S) c)
    (sLocalEigendistributions_eq_span (F := F) (S := S) c)
    (sLocalThetaEigendistribution_mk (F := F) (S := S) c)

/-- Paper: Theorem 4.5.1.2(2), p. 227.
The normalized S-local family in the strong dual of the theta quotient is holomorphic. -/
theorem sLocalThetaEigendistribution_holomorphic (χ : PontryaginDual Jₛ) :
    VectorHolomorphicOn (fun s ↦ sLocalThetaEigendistribution (chartₛ(χ) s)) univ := by
  let : T2Space (SLocalAdelicThetaSpace F S) := sLocalAdelicThetaSpace_t2_iff_isClosed.mpr
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : PolynormableSpace ℂ (SLocalAdelicThetaSpace F S) := sLocalAdelicThetaSpace_polynormable
  let : IsTopologicalAddGroup (SLocalAdelicThetaSpace F S) :=
    PolynormableSpace.isTopologicalAddGroup ℂ _
  let : ContinuousSMul ℂ (SLocalAdelicThetaSpace F S) := PolynormableSpace.continuousSMul ℂ _
  let : UniformSpace (SLocalAdelicThetaSpace F S) := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup (SLocalAdelicThetaSpace F S) := isUniformAddGroup_of_addCommGroup
  let : MontelSpace ℂ (SLocalAdelicThetaSpace F S) := sLocalAdelicThetaSpace_montel
  let : CompleteSpace D(SLocalAdelicThetaSpace F S) := sLocalAdelicThetaSpace_strongDual_complete
  let : PolynormableSpace ℂ D(SLocalAdelicThetaSpace F S) :=
    (sLocalAdelicThetaSpace_strongDual_nuclear.{_, 0} (F := F) (S := S)).2.1
  apply sLocalNormalizedEigendistribution_holomorphic_pointwise
  intro x
  obtain ⟨f, rfl⟩ := (Kₛ).mkQ_surjective x
  have he (z : ℂ) : sLocalThetaEigendistribution (chartₛ(χ) z) ((Kₛ).mkQ f) =
      sLocalNormalizedZFunction f (chartₛ(χ) z) :=
    (sLocalNormalizedZFunction_eq_eigendistribution _ f).symm
  simpa only [he] using (sLocalNormalizedZFunction_entire f χ).differentiableOn

end SLocal

local notation "Δₛ" => sLocalNormalizedEigendistribution (F := F) (S := S)

section Global

/-- Two norm charts for the same quasi-character have the same norm-one
restriction, and hence the same standard Gaussian. -/
private theorem existsUnique_adelicNormalizedEigendistribution_gaussian
    (χ ψ : PontryaginDual C𝔽) (s t : ℂ)
    (h : ideleClassNormTwist χ s = ideleClassNormTwist ψ t) :
    adelicStandardGaussian_prev χ = adelicStandardGaussian_prev ψ := by
  apply adelicStandardGaussian_eq_of_restriction_prev
  ext g
  have he := DFunLike.congr_fun h g.val
  change (χ g.val : ℂ) * (((m𝔽 g.val : ℝ≥0) : ℝ) : ℂ) ^ s =
    (ψ g.val : ℂ) * (((m𝔽 g.val : ℝ≥0) : ℝ) : ℂ) ^ t at he
  change (χ g.val : ℂ) * (((m𝔽 g.val : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ) =
    (ψ g.val : ℂ) * (((m𝔽 g.val : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ)
  simp only [Complex.cpow_zero, mul_one]
  have hg : m𝔽 g.val = 1 := g.property
  rw [hg] at he
  simpa using he

/-- The generator for the unscaled adelic Gaussian supplies the global
eigenline and kernel calculations in this section. -/
theorem existsUnique_adelicNormalizedEigendistribution_prev (c : QuasiCharacter C𝔽) :
    ∃! T : D(ℬ(𝔸[F])), T ∈ adelicEigendistributions c ∧
      ∀ (χ : PontryaginDual C𝔽) (s : ℂ), ideleClassNormTwist χ s = c →
        T (adelicStandardGaussian_prev χ) = 1 := by
  obtain ⟨χ, s, rfl⟩ := exists_ideleClassNormTwist c
  let D := (adelicEigendistribution_normalized_prev (F := F) χ).choose
  have hD := (adelicEigendistribution_normalized_prev (F := F) χ).choose_spec.2.1 s
  have hd := (hD (D s)).mp rfl
  refine ⟨D s, ⟨hd.1, ?_⟩, ?_⟩
  · intro ψ t he
    rw [existsUnique_adelicNormalizedEigendistribution_gaussian ψ χ t s he]
    exact hd.2
  · intro T hT
    exact (hD T).mpr ⟨hT.1, hT.2 χ s rfl⟩

/-- The generator for the unscaled tensor supplies the convergent integral
and kernel calculations in this section. -/
def adelicNormalizedEigendistribution_prev (c : QuasiCharacter C𝔽) : D(ℬ(𝔸[F])) :=
  (existsUnique_adelicNormalizedEigendistribution_prev c).exists.choose

/-- Paper: Theorem 4.5.1.3(1), p. 230. The global generator pairs to one with the
restricted tensor of the local standard Gaussians. -/
def adelicNormalizedEigendistribution (c : QuasiCharacter C𝔽) : D(ℬ(𝔸[F])) :=
  sqrtDiscr⁻¹ • adelicNormalizedEigendistribution_prev c

local notation "Δ𝔽" => adelicNormalizedEigendistribution (F := F)

local notation "finiteMassProduct" =>
  (∏ᶠ v : HeightOneSpectrum (𝓞 F), (unitMass(v) : ℂ))

/-- Paper: Theorem 4.5.1.3(1), p. 230. The global generator agrees with the
normalized generator of Theorem 3.4.3.3 on every norm chart. -/
theorem adelicNormalizedEigendistribution_eq_partI (χ : PontryaginDual C𝔽) (s : ℂ) :
    Δ𝔽 (ideleClassNormTwist χ s) = (adelicEigendistribution_normalized χ).choose s := by
  rw [adelicEigendistribution_normalized_eq_smul_prev, finiteGaussian_unitMassProduct]
  have h := (existsUnique_adelicNormalizedEigendistribution_prev
    (ideleClassNormTwist χ s)).exists.choose_spec
  exact congrArg (sqrtDiscr⁻¹ • ·)
    (((adelicEigendistribution_normalized_prev χ).choose_spec.2.1 s _).mpr ⟨h.1, h.2 χ s rfl⟩)

private theorem sqrtDiscr_ne_zero : sqrtDiscr ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)))).ne'

/-- Paper: Theorem 4.5.1.3(1), p. 230.
On every chart of its weight the unique generator pairs to one with the restricted
product of the mass-normalized Gaussians. -/
theorem existsUnique_adelicNormalizedEigendistribution (c : QuasiCharacter C𝔽) :
    ∃! T : D(ℬ(𝔸[F])), T ∈ adelicEigendistributions c ∧
      ∀ (χ : PontryaginDual C𝔽) (s : ℂ), ideleClassNormTwist χ s = c →
        T (adelicStandardGaussian χ) = 1 := by
  have hG (χ : PontryaginDual C𝔽) :
      adelicStandardGaussian χ = sqrtDiscr • adelicStandardGaussian_prev χ := by
    rw [adelicStandardGaussian_eq_smul_prev, finiteGaussian_unitMassProduct, inv_inv]
  let D := adelicNormalizedEigendistribution_prev c
  have hD := (existsUnique_adelicNormalizedEigendistribution_prev c).exists.choose_spec
  refine ⟨Δ𝔽 c, ⟨(adelicEigendistributions c).smul_mem _ hD.1, ?_⟩, ?_⟩
  · intro χ s hs
    rw [hG]
    change sqrtDiscr⁻¹ * D (sqrtDiscr • adelicStandardGaussian_prev χ) = 1
    rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ sqrtDiscr_ne_zero, one_mul]
    exact hD.2 χ s hs
  · intro T hT
    have hTD : sqrtDiscr • T = D :=
      (existsUnique_adelicNormalizedEigendistribution_prev c).unique
        ⟨(adelicEigendistributions c).smul_mem _ hT.1, fun χ s hs ↦ by
          simpa only [hG, map_smul, smul_apply] using hT.2 χ s hs⟩ hD
    change T = sqrtDiscr⁻¹ • D
    rw [← hTD, smul_smul, inv_mul_cancel₀ sqrtDiscr_ne_zero, one_smul]

/-- Paper: Theorem 4.5.1.3(1), p. 230.
The global normalized generator takes the value one on the Gaussian for its weight. -/
theorem adelicNormalizedEigendistribution_gaussian (χ : PontryaginDual C𝔽) (s : ℂ) :
    (Δ𝔽 (ideleClassNormTwist χ s)) (adelicStandardGaussian χ) = 1 := by
  rw [adelicStandardGaussian_eq_smul_prev]
  change sqrtDiscr⁻¹ * adelicNormalizedEigendistribution_prev _ (finiteMassProduct⁻¹ • _) = 1
  rw [finiteGaussian_unitMassProduct, inv_inv]
  rw [map_smul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ sqrtDiscr_ne_zero, one_mul]
  exact (existsUnique_adelicNormalizedEigendistribution_prev _).exists.choose_spec.2 χ s rfl

/-- Paper: Theorem 4.5.1.3(1), p. 231. On the half-plane of convergence the
global zeta integral is the completed Hecke L-function times the normalized generator. -/
theorem adelicNormalizedEigendistribution_integral (χ : PontryaginDual C𝔽) {z : ℂ}
    (hz : 1 < z.re) (f : ℬ(𝔸[F])) :
    globalIdelicZetaIntegral f (ideleClassNormTwist χ z) =
      completedHeckeL χ ⟨z, hz⟩ * adelicNormalizedEigendistribution (ideleClassNormTwist χ z) f := by
  let c := ideleClassNormTwist χ z
  have h := (existsUnique_adelicNormalizedEigendistribution_prev c).exists.choose_spec
  have he : adelicNormalizedEigendistribution_prev c = (adelicEigendistribution_normalized_prev χ).choose z :=
    ((adelicEigendistribution_normalized_prev χ).choose_spec.2.1 z _).mpr ⟨h.1, h.2 χ z rfl⟩
  rw [globalIntegral_normalized_ratio_prev χ hz f, gaussianCompletedHeckeL_eq_completedHeckeL_prev χ z hz]
  change _ * _ * _ = _ * (sqrtDiscr⁻¹ * adelicNormalizedEigendistribution_prev c f)
  rw [he, Nat.cast_natAbs, Int.cast_abs, Complex.ofReal_inv, mul_comm _ (completedHeckeL χ _), mul_assoc]

/-- At any finite place the normalized Gaussian is fixed along the global norm chart. -/
private theorem adelicTensor_finiteGaussian (χ : PontryaginDual C𝔽)
    (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) :
    finiteStandardGaussian v (finitePlaceRestriction F v (ideleClassNormTwist χ s)) =
      finiteStandardGaussian v (finitePlaceRestriction F v (ideleClassNormTwist χ 0)) := by
  let η := χ.comp ⟨IdeleClassGroup.ofAdicCompletion (𝓞 F) F v,
    continuous_ideleClass_ofAdicCompletion F v⟩
  have he (z : ℂ) : finitePlaceRestriction F v (ideleClassNormTwist χ z) =
      quasiCharacterNormTwist _ (continuous_finiteLocalModule v) ((circleToComplex).comp η) z := by
    ext1 u
    change _ * (((m𝔽 (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) : ℝ≥0) : ℝ) : ℂ) ^ z = _
    rw [ideleClassNorm_ofAdicCompletion]
    rfl
  rw [he s, he 0]
  exact sLocalNormalizedEigendistribution_gaussian_finTest v η s 0

open Classical in
/-- The tail of a restricted product of tests contributes the indicator of integrality off the stage. -/
private theorem adelicTensor_finprod_eq_stage (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : (v : HeightOneSpectrum (𝓞 F)) → ℬ(v.adicCompletion F))
    (hb : ∀ v ∉ S, ∀ y : v.adicCompletion F,
      b v (Multiplicative.ofAdd y) =
        (v.adicCompletionIntegers F : Set _).indicator (fun _ ↦ (1 : ℂ)) y)
    (x : 𝔸[F]) :
    (∏ᶠ v, b v (Multiplicative.ofAdd (x.2 v))) =
      (∏ v : S, b v.val (Multiplicative.ofAdd (x.2 v.val))) *
        (if ∀ v ∉ S, x.2 v ∈ v.adicCompletionIntegers F then 1 else 0) := by
  classical
  let B (v : HeightOneSpectrum (𝓞 F)) := b v (Multiplicative.ofAdd (x.2 v))
  by_cases hx : ∀ v ∉ S, x.2 v ∈ v.adicCompletionIntegers F
  · rw [ite_eq_left hx, mul_one, finprod_eq_prod_of_mulSupport_subset (s := S) B
      (mulSupport_subset_iff'.mpr fun v hv ↦ (hb v hv _).trans (indicator_of_mem (hx v hv) _)),
      Finset.prod_subtype S (fun _ ↦ Iff.rfl)]
  · have hB : B.HasFiniteMulSupport := by
      apply Filter.eventually_cofinite.mp
      filter_upwards [S.eventually_cofinite_notMem, x.2.property] with v hv hInt
      exact (hb v hv _).trans (indicator_of_mem hInt _)
    push Not at hx
    obtain ⟨v, hv, hInt⟩ := hx
    have h0 : B v = 0 := (hb v hv _).trans (indicator_of_notMem hInt _)
    rw [finprod_eq_zero B v h0 hB, ite_eq_right (fun h ↦ hInt (h v hv)), mul_zero]

/-- On a one-dimensional eigenline a normalized functional gives every evaluation up to
the scalar measured on the normalizing test. -/
private theorem adelicTensor_local_eval
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (W : Submodule ℂ (StrongDual ℂ E)) (hW : Module.rank ℂ W = 1)
    (D L : StrongDual ℂ E) (hD : D ∈ W) (hL : L ∈ W)
    (g : E) (hg : D g = 1) (k : E) : L k = D k * L g := by
  have hn : (⟨D, hD⟩ : W) ≠ 0 := by
    intro h
    have hz : D g = 0 := DFunLike.congr_fun (congrArg Subtype.val h) g
    exact one_ne_zero (hg.symm.trans hz)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one
    (Module.rank_eq_one_iff_finrank_eq_one.mp hW) hn (⟨L, hL⟩ : W)
  have he : a • D = L := congrArg Subtype.val ha
  rw [← he]
  change a * D k = D k * (a * D g)
  rw [hg, mul_one, mul_comm]

open Classical in
/-- Evaluate on an adelic tensor with a fixed finite stage. The tail integrality condition
is invariant under units inserted at the selected places. -/
private theorem adelicTensor_evaluate_stage (S : Finset (HeightOneSpectrum (𝓞 F)))
    (c : QuasiCharacter C𝔽) (T : D(ℬ(𝔸[F]))) (hT : T ∈ adelicEigendistributions c)
    (A : (w : InfinitePlace F) → D(ℬ(w.Completion)))
    (B : (v : S) → D(ℬ(v.val.adicCompletion F)))
    (g : (w : InfinitePlace F) → ℬ(w.Completion))
    (h : (v : S) → ℬ(v.val.adicCompletion F))
    (hA : ∀ w, A w ∈ schwartzBruhatEigendistributions (infinitePlaceRestriction F w c) ∧ A w (g w) = 1)
    (hB : ∀ v, B v ∈ schwartzBruhatEigendistributions (finitePlaceRestriction F v.val c) ∧ B v (h v) = 1)
    (P : ((w : InfinitePlace F) → ℬ(w.Completion)) →
      ((v : S) → ℬ(v.val.adicCompletion F)) → ℬ(𝔸[F]))
    (hP : ∀ a b (x : 𝔸[F]), P a b (Multiplicative.ofAdd x) =
      ((∏ w, a w (Multiplicative.ofAdd (x.1 w))) * ∏ v : S, b v (Multiplicative.ofAdd (x.2 v.val))) *
        (if ∀ v ∉ S, x.2 v ∈ v.adicCompletionIntegers F then 1 else 0))
    (a : (w : InfinitePlace F) → ℬ(w.Completion))
    (b : (v : S) → ℬ(v.val.adicCompletion F)) :
    T (P a b) = ((∏ w, A w (a w)) * ∏ v : S, B v (b v)) * T (P g h) := by
  classical
  let δ (x : 𝔸[F]) : ℂ := if ∀ v ∉ S, x.2 v ∈ v.adicCompletionIntegers F then 1 else 0
  have ht (u : 𝔸[F]ˣ) (f : ℬ(𝔸[F])) :
      T (schwartzBruhatUnitTranslate u f) = c (QuotientGroup.mk u) * T f := hT u f
  have hArch : T (P a b) = (∏ w, A w (a w)) * T (P g b) := by
    refine sLocalEigendistributions_factor (fun w : InfinitePlace F ↦ w.Completion)
      (adeleSchwartz_strictLF F).2 Prod.fst (fun x ↦ (∏ v : S, b v (Multiplicative.ofAdd (x.2 v.val))) * δ x)
      (fun w u ↦ IdeleGroup.ofCompletion (𝓞 F) F w u) ?_ ?_ ?_ (fun a ↦ P a b)
      (fun a x ↦ (hP a b x).trans (mul_assoc _ _ _)) _ T ht A g ?_ a
    · intro w u x
      change Pi.mulSingle (M := fun w : InfinitePlace F ↦ w.Completion) w u.inv w * x.1 w = _
      rw [Pi.mulSingle_eq_same]
    · intro w u x j hj
      change Pi.mulSingle (M := fun w : InfinitePlace F ↦ w.Completion) w u.inv j * x.1 j = _
      rw [Pi.mulSingle_eq_of_ne hj, one_mul]
    · intro w u x
      have he : ((IdeleGroup.ofCompletion (𝓞 F) F w u).inv * x).2 = x.2 := one_mul _
      exact congrArg (fun y : FiniteAdeleRing (𝓞 F) F ↦
        (∏ v : S, b v (Multiplicative.ofAdd (y v.val))) * δ (x.1, y)) he
    · intro w L hL k
      exact adelicTensor_local_eval _ (infiniteEigendistributions_rank w _) (A w) L (hA w).1
        hL (g w) (hA w).2 k
  have hFin : T (P g b) = (∏ v, B v (b v)) * T (P g h) := by
    refine sLocalEigendistributions_factor (fun v : S ↦ v.val.adicCompletion F)
      (adeleSchwartz_strictLF F).2 (fun x v ↦ x.2 v.val)
      (fun x ↦ (∏ w, g w (Multiplicative.ofAdd (x.1 w))) * δ x)
      (fun v ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v.val) ?_ ?_ ?_ (P g)
      (fun a x ↦ (hP g a x).trans ((congrArg (· * δ x) (mul_comm _ _)).trans (mul_assoc _ _ _)))
      _ T ht B h ?_ b
    · intro v u x
      change (FiniteAdeleRing.ofAdicCompletion F v.val u.inv) v.val * x.2 v.val = _
      exact congrArg (· * x.2 v.val)
        ((FiniteAdeleRing.ofAdicCompletion_apply_coe F v.val u.inv v.val).trans (Pi.mulSingle_eq_same _ _))
    · intro v u x j hj
      change (FiniteAdeleRing.ofAdicCompletion F v.val u.inv) j.val * x.2 j.val = _
      have he := (FiniteAdeleRing.ofAdicCompletion_apply_coe F v.val u.inv j.val).trans
        (Pi.mulSingle_eq_of_ne (Subtype.val_injective.ne hj) _)
      exact (congrArg (· * x.2 j.val) he).trans (one_mul _)
    · intro v u x
      let y := (IdeleGroup.ofAdicCompletion (𝓞 F) F v.val u).inv * x
      have hy₁ : y.1 = x.1 := one_mul _
      have hy₂ (j : HeightOneSpectrum (𝓞 F)) (hj : j ∉ S) : y.2 j = x.2 j := by
        change (FiniteAdeleRing.ofAdicCompletion F v.val u.inv) j * x.2 j = _
        have hne : j ≠ v.val := fun he ↦ hj (he.symm ▸ v.property)
        have he := (FiniteAdeleRing.ofAdicCompletion_apply_coe F v.val u.inv j).trans
          (Pi.mulSingle_eq_of_ne hne _)
        exact (congrArg (· * x.2 j) he).trans (one_mul _)
      have hyδ : δ y = δ x := if_congr (forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [hy₂ j hj])
        rfl rfl
      change (∏ w, g w (Multiplicative.ofAdd (y.1 w))) * δ y = _
      rw [hy₁, hyδ]
    · intro v L hL k
      exact adelicTensor_local_eval _ (finiteEigendistributions_rank v.val _) (B v) L (hB v).1
        hL (h v) (hB v).2 k
  rw [hArch, hFin, mul_assoc]

/-- Paper: Theorem 4.5.1.3(1), p. 230.
On a restricted tensor the global generator is the product of the local evaluations.
Away from finitely many places the normalizing test is the integer-ring indicator. -/
theorem adelicNormalizedEigendistribution_apply_pureTensor (χ : PontryaginDual C𝔽) (s : ℂ) :
    let c := ideleClassNormTwist χ s
    ∀ (TArch : (w : InfinitePlace F) → StrongDual ℂ ℬ(w.Completion))
      (TFin : (v : HeightOneSpectrum (𝓞 F)) → StrongDual ℂ ℬ(v.adicCompletion F)),
      (∀ w, TArch w ∈ schwartzBruhatEigendistributions (infinitePlaceRestriction F w c) ∧
        TArch w (infiniteStandardGaussian w (χ.comp
          ⟨IdeleClassGroup.ofCompletion (𝓞 F) F w, continuous_ideleClass_ofCompletion F w⟩)) = 1) →
      (∀ v, TFin v ∈ schwartzBruhatEigendistributions (finitePlaceRestriction F v c) ∧
        TFin v (finiteStandardGaussian v (finitePlaceRestriction F v c)) = 1) →
      ∀ (f : ℬ(𝔸[F])) (fArch : (w : InfinitePlace F) → ℬ(w.Completion))
        (fFin : (v : HeightOneSpectrum (𝓞 F)) → ℬ(v.adicCompletion F)),
        (∀ᶠ v in Filter.cofinite,
          fFin v = finiteStandardGaussian v (finitePlaceRestriction F v c)) →
        (∀ x : 𝔸[F], f (Multiplicative.ofAdd x) =
          (∏ w : InfinitePlace F, fArch w (Multiplicative.ofAdd (x.1 w))) *
            ∏ᶠ v : HeightOneSpectrum (𝓞 F), fFin v (Multiplicative.ofAdd (x.2 v))) →
        (Δ𝔽 c) f = (∏ w : InfinitePlace F, TArch w (fArch w)) *
          ∏ᶠ v : HeightOneSpectrum (𝓞 F), TFin v (fFin v) := by
  classical
  intro c TArch TFin hArch hFin f fArch fFin htail hf
  let V := HeightOneSpectrum (𝓞 F)
  let gArch (w : InfinitePlace F) := infiniteStandardGaussian w (χ.comp
    ⟨IdeleClassGroup.ofCompletion (𝓞 F) F w, continuous_ideleClass_ofCompletion F w⟩)
  let gFin (v : V) := finiteStandardGaussian v (finitePlaceRestriction F v (ideleClassNormTwist χ 0))
  obtain ⟨R, hR⟩ : ∃ R : Finset V, c ∈ unramifiedOutside F R :=
    mem_iUnion.mp ((iUnion_unramifiedOutside F).symm ▸ mem_univ c)
  have hmass : ∀ᶠ v : V in Filter.cofinite, (unitMass(v) : ℂ) = 1 := by
    rw [Filter.eventually_cofinite]
    apply (finiteLocalTamagawaMass_finite F).subset
    intro v hv he
    exact hv (by rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits, he,
      ENNReal.toReal_one, Complex.ofReal_one])
  let tailOK (v : V) (b : ℬ(v.adicCompletion F)) := ∀ y : v.adicCompletion F,
    b (Multiplicative.ofAdd y) =
      (v.adicCompletionIntegers F : Set _).indicator (fun _ ↦ (1 : ℂ)) y
  have htail' : ∀ᶠ v : V in Filter.cofinite,
      fFin v = finiteStandardGaussian v (finitePlaceRestriction F v c) ∧
        tailOK v (fFin v) ∧ tailOK v (gFin v) := by
    filter_upwards [htail, R.eventually_cofinite_notMem, hmass] with v hv hRout hm
    have hu (u : (v.adicCompletion F)ˣ) (hu : u ∈ (v.adicCompletionIntegers F).units) :
        finitePlaceRestriction F v c u = 1 :=
      (mem_unramifiedOutside_iff F R c).mp hR v hRout
        ((v.adicCompletionIntegers F).unitsEquivUnitsType ⟨u, hu⟩)
    have hG : tailOK v (finiteStandardGaussian v (finitePlaceRestriction F v c)) := by
      intro y
      change (unitMass(v) : ℂ)⁻¹ * finiteStandardGaussianValue_prev v (finitePlaceRestriction F v c) y = _
      rw [hm, inv_one, one_mul, finiteStandardGaussianValue_prev, ite_eq_left hu]
    refine ⟨hv, hv ▸ hG, ?_⟩
    change tailOK v (finiteStandardGaussian v (finitePlaceRestriction F v (ideleClassNormTwist χ 0)))
    rw [← adelicTensor_finiteGaussian χ v s]
    exact hG
  let bad := Filter.eventually_cofinite.mp htail'
  let S : Finset V := bad.toFinset
  have hS (v : V) (hv : v ∉ S) : fFin v = finiteStandardGaussian v (finitePlaceRestriction F v c) ∧
      tailOK v (fFin v) ∧ tailOK v (gFin v) := by
    by_contra h
    exact hv (bad.mem_toFinset.mpr h)
  choose p hp using fun (a : (w : InfinitePlace F) → ℬ(w.Completion))
      (b : (v : S) → ℬ(v.val.adicCompletion F)) ↦ sLocalEigendistributions_test a b
  let P a b := sAdeleSchwartzToGlobal F S (p a b)
  have hP (a : (w : InfinitePlace F) → ℬ(w.Completion))
      (b : (v : S) → ℬ(v.val.adicCompletion F)) (x : 𝔸[F]) :
      P a b (Multiplicative.ofAdd x) =
        ((∏ w, a w (Multiplicative.ofAdd (x.1 w))) * ∏ v : S, b v (Multiplicative.ofAdd (x.2 v.val))) *
          (if ∀ v ∉ S, x.2 v ∈ v.adicCompletionIntegers F then 1 else 0) := by
    have he := sAdeleSchwartzToGlobal_apply F S (p a b) x
    change P a b (Multiplicative.ofAdd x) = _ at he
    rw [he]
    split_ifs <;> simp only [hp, mul_one, mul_zero]
    rfl
  have hrestrict (k : ℬ(𝔸[F])) (a : (w : InfinitePlace F) → ℬ(w.Completion))
      (b : (v : V) → ℬ(v.adicCompletion F)) (hb : ∀ v ∉ S, tailOK v (b v))
      (hk : ∀ x : 𝔸[F], k (Multiplicative.ofAdd x) =
        (∏ w, a w (Multiplicative.ofAdd (x.1 w))) * ∏ᶠ v, b v (Multiplicative.ofAdd (x.2 v))) :
      k = P a (fun v ↦ b v.val) := by
    apply Subtype.ext
    funext x
    exact (hk x.toAdd).trans (by
      rw [adelicTensor_finprod_eq_stage S b hb, ← mul_assoc]
      exact (hP a (fun v ↦ b v.val) x.toAdd).symm)
  have hF := hrestrict f fArch fFin (fun v hv ↦ (hS v hv).2.1) hf
  have hG := hrestrict (adelicStandardGaussian χ) gArch gFin (fun v hv ↦ (hS v hv).2.2) (fun _ ↦ rfl)
  have hΔ : Δ𝔽 c ∈ adelicEigendistributions c :=
    (adelicEigendistributions c).smul_mem _ (existsUnique_adelicNormalizedEigendistribution_prev c).exists.choose_spec.1
  have hB (v : S) : TFin v.val ∈ schwartzBruhatEigendistributions (finitePlaceRestriction F v.val c) ∧
      TFin v.val (gFin v.val) = 1 := by
    refine ⟨(hFin v.val).1, ?_⟩
    change TFin v.val (finiteStandardGaussian v.val
      (finitePlaceRestriction F v.val (ideleClassNormTwist χ 0))) = 1
    rw [← adelicTensor_finiteGaussian χ v.val s]
    exact (hFin v.val).2
  have he := adelicTensor_evaluate_stage S c (Δ𝔽 c) hΔ TArch (fun v ↦ TFin v.val)
    gArch (fun v ↦ gFin v.val) hArch hB P hP fArch (fun v ↦ fFin v.val)
  have hprod : (∏ᶠ v : V, TFin v (fFin v)) = ∏ v : S, TFin v.val (fFin v.val) := by
    apply (finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_iff'.mpr ?_)).trans
      (Finset.prod_subtype S (fun _ ↦ Iff.rfl) _)
    intro v hv
    rw [(hS v hv).1, (hFin v).2]
  rw [hF, he, ← hG, adelicNormalizedEigendistribution_gaussian χ s, mul_one, hprod]

/-- The unscaled generator spans the eigenline used to construct global descents in this file. -/
private theorem adelicEigendistributions_eq_span_prev (c : QuasiCharacter C𝔽) :
    adelicEigendistributions c = Submodule.span ℂ {adelicNormalizedEigendistribution_prev c} := by
  have spans {V : Type _} {I : Type _} [AddCommGroup V] [Module ℂ V]
      (E : Submodule ℂ V) (T : V) (test : I → V → ℂ) (hzero : ∀ i, test i 0 = 0)
      (hr : Module.finrank ℂ E = 1) (hT : T ∈ E) (hn : ∀ i, test i T = 1)
      (unique : ∀ U ∈ E, (∀ i, test i U = 1) → U = T) : E = Submodule.span ℂ {T} := by
    apply eq_span_singleton_of_mem_of_finrank_eq_one hr hT
    intro hz
    -- If zero were normalized, there could be no tests, so every vector would qualify.
    have noTest (i : I) : False :=
      zero_ne_one (((hzero i).symm.trans (congrArg (test i) hz).symm).trans (hn i))
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hr
    obtain ⟨U, hU⟩ := exists_ne (0 : E)
    exact hU (Subtype.ext ((unique U U.property (fun i ↦ (noTest i).elim)).trans hz))
  let Charts := {p : PontryaginDual C𝔽 × ℂ // ideleClassNormTwist p.1 p.2 = c}
  have hT := (existsUnique_adelicNormalizedEigendistribution_prev (F := F) c).exists.choose_spec
  refine spans (V := D(ℬ(𝔸[F]))) (I := Charts) (adelicEigendistributions (F := F) c)
    (adelicNormalizedEigendistribution_prev (F := F) c)
    (fun (p : Charts) (U : D(ℬ(𝔸[F]))) ↦ U (adelicStandardGaussian_prev (F := F) p.val.1)) (fun _ ↦ rfl)
    (Module.rank_eq_one_iff_finrank_eq_one.mp (adelicEigendistributions_rank (F := F) c)) hT.1
    (fun p ↦ hT.2 p.val.1 p.val.2 p.property) ?_
  intro U hU hn
  exact (existsUnique_adelicNormalizedEigendistribution_prev (F := F) c).unique
    ⟨hU, fun χ s hc ↦ hn ⟨(χ, s), hc⟩⟩ hT

/-- Paper: Theorem 4.5.1.3(1), p. 230.
The restricted product of the normalized local functionals spans the global eigenline. -/
theorem adelicEigendistributions_eq_span (c : QuasiCharacter C𝔽) :
    adelicEigendistributions c = Submodule.span ℂ {Δ𝔽 c} := by
  rw [adelicNormalizedEigendistribution, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero sqrtDiscr_ne_zero))]
  exact adelicEigendistributions_eq_span_prev c

/-- The unscaled family used in the global kernel calculation is strongly holomorphic. -/
private theorem adelicNormalizedEigendistribution_holomorphic_prev (χ : PontryaginDual C𝔽) :
    VectorHolomorphicOn (fun s ↦ adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ s))
      univ := by
  let D := (adelicEigendistribution_normalized_prev χ).choose
  have h := (adelicEigendistribution_normalized_prev χ).choose_spec
  have he (s : ℂ) : adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ s) = D s := by
    have hs := (existsUnique_adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ s)).exists.choose_spec
    exact (h.2.1 s _).mpr ⟨hs.1, hs.2 χ s rfl⟩
  exact (congrArg (fun G : ℂ → D(ℬ(𝔸[F])) ↦ VectorHolomorphicOn G univ) (funext he)).mpr h.1

/-- Paper: Theorem 4.5.1.3(1), p. 230.
The normalized restricted products form a strongly holomorphic family on every chart. -/
theorem adelicNormalizedEigendistribution_holomorphic (χ : PontryaginDual C𝔽) :
    VectorHolomorphicOn (fun s ↦ Δ𝔽 (ideleClassNormTwist χ s)) univ := by
  apply (vectorHolomorphicOn_iff_tendsto isOpen_univ _).mpr
  intro z hz
  obtain ⟨v, hv⟩ := (vectorHolomorphicOn_iff_tendsto isOpen_univ _).mp
    (adelicNormalizedEigendistribution_holomorphic_prev χ) z hz
  refine ⟨sqrtDiscr⁻¹ • v, (hv.const_smul sqrtDiscr⁻¹).congr fun w ↦ ?_⟩
  simp only [adelicNormalizedEigendistribution]
  rw [← smul_sub, smul_comm]
/-- The Gaussian-normalized global family vanishes on zero theta tests on the
convergence half-plane, hence on every norm chart by analytic continuation. -/
private theorem adelicEigendistribution_descends_normalized_kernel (c : QuasiCharacter C𝔽) :
    K𝔽 ≤ (adelicNormalizedEigendistribution_prev c).ker := by
  intro f hf
  change adelicTheta f = 0 at hf
  obtain ⟨χ, s, rfl⟩ := exists_ideleClassNormTwist c
  let D := (adelicEigendistribution_normalized_prev (F := F) χ).choose
  have hD := (adelicEigendistribution_normalized_prev (F := F) χ).choose_spec
  have hz : (fun z ↦ D z f) = fun _ ↦ 0 := by
    apply (analytic_eval_normalized hD.1 f).eq_of_frequently_eq
      (z₀ := (2 : ℂ)) analyticOnNhd_const
    have hpos : ∀ᶠ z : ℂ in 𝓝[≠] (2 : ℂ), 1 < z.re := nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (by norm_num))
    apply Filter.Eventually.frequently
    filter_upwards [hpos] with z hz
    have hZ : globalIdelicZetaIntegral f (ideleClassNormTwist χ z) = 0 := by
      rw [← globalIdelicZFunction_eq_integral f (globalTwist_mem_rightHalf χ hz)]
      exact globalZ_eq_zero_of_theta_eq_zero f hf _
    exact (mul_eq_zero.mp ((globalIntegral_normalized_ratio_prev χ hz f).symm.trans hZ)).resolve_left
      (normalizedGaussian_ne_zero_prev χ z hz)
  have hs := (existsUnique_adelicNormalizedEigendistribution_prev
    (ideleClassNormTwist χ s)).exists.choose_spec
  have he : adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ s) = D s :=
    (hD.2.1 s _).mpr ⟨hs.1, hs.2 χ s rfl⟩
  change adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ s) f = 0
  rw [he]
  exact congrFun hz s

/-- Paper: Theorem 4.5.1.3(2), p. 230.
Each global eigendistribution descends uniquely to the theta quotient. The pullback
equation identifies the descended distribution and encodes its weight on representatives. -/
theorem adelicEigendistribution_descends (c : QuasiCharacter C𝔽) (T : D(ℬ(𝔸[F])))
    (hT : T ∈ adelicEigendistributions c) :
    ∃! U : D(GlobalAdelicThetaSpace F), pull(K𝔽) U = T := by
  exact sLocalEigendistribution_descends_of_span (K𝔽) (adelicEigendistributions c)
    (adelicNormalizedEigendistribution_prev c) (adelicEigendistributions_eq_span_prev c)
    (adelicEigendistribution_descends_normalized_kernel c) T hT

/-- Paper: Theorem 4.5.1.3(2), p. 230.
The descent of a weight eigenfunctional has the same weight on every class of the quotient group. -/
theorem adelicEigendistribution_descends_weight (c : QuasiCharacter C𝔽)
    (T : D(ℬ(𝔸[F]))) (hT : T ∈ adelicEigendistributions c)
    (U : D(GlobalAdelicThetaSpace F)) (hU : pull(K𝔽) U = T) (g : C𝔽) (x : GlobalAdelicThetaSpace F) :
    U ((existsUnique_globalThetaAction (F := F)).exists.choose g x) = c g * U x := by
  let ρ := (existsUnique_globalThetaAction (F := F)).exists.choose
  have hρ := (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2
  have ht (u : IdeleGroup (𝓞 F) F) (f : ℬ(𝔸[F])) :
      T (schwartzBruhatUnitTranslate u f) = c (QuotientGroup.mk u) * T f := hT u f
  with_reducible_and_instances
    exact eigendistribution_descends_weight_of_representatives (E := ℬ(𝔸[F])) (K𝔽)
      QuotientGroup.mk QuotientGroup.mk_surjective (fun g x ↦ ρ g x) schwartzBruhatUnitTranslate
      hρ c T U ht hU g x

/-- Paper: Theorem 4.5.1.3(2), p. 230.
The normalized adelic eigendistribution annihilates the global theta kernel,
so its descent is a continuous linear quotient lift. -/
theorem globalThetaKernel_le_eigendistribution (c : QuasiCharacter C𝔽) :
    K𝔽 ≤ (Δ𝔽 c).ker := by
  have annihilates {M : Type _} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
      (K : Submodule ℂ M) (T : StrongDual ℂ M)
      (h : ∃ U : StrongDual ℂ (M ⧸ K), pull(K) U = T) : K ≤ T.ker := by
    obtain ⟨U, rfl⟩ := h
    intro f hf
    change U (Submodule.Quotient.mk f) = 0
    exact (congrArg U ((Submodule.Quotient.mk_eq_zero K).mpr hf)).trans (map_zero U)
  exact annihilates (M := ℬ(𝔸[F])) (K𝔽) (Δ𝔽 c)
    (adelicEigendistribution_descends (F := F) c _
      ((adelicEigendistributions c).smul_mem _ (existsUnique_adelicNormalizedEigendistribution_prev c).exists.choose_spec.1)).exists

/-- Paper: Theorem 4.5.1.3(2), p. 230.
The generator on the global theta quotient is the continuous descent of the
normalized adelic eigendistribution. -/
def globalThetaEigendistribution (c : QuasiCharacter C𝔽) : D(GlobalAdelicThetaSpace F) :=
  Submodule.liftQL (σ := RingHom.id ℂ) (M := ℬ(𝔸[F])) (M₂ := ℂ) (K𝔽)
    (Δ𝔽 c) (globalThetaKernel_le_eigendistribution (F := F) c)

/-- Paper: Theorem 4.5.1.3(2), p. 230.
The descended global generator evaluates on a theta class by acting on its representative. -/
theorem globalThetaEigendistribution_mk (c : QuasiCharacter C𝔽) (f : ℬ(𝔸[F])) :
    globalThetaEigendistribution c ((K𝔽).mkQL f) = (Δ𝔽 c) f := by
  rfl

/-- Paper: Theorem 4.5.1.3(2), p. 230.
The eigenspace in the global theta dual is the line through the descended generator,
with the weight condition tested on the pullback. -/
theorem globalThetaEigendistributions_eq_span (c : QuasiCharacter C𝔽) :
    (adelicEigendistributions c).comap (pull(K𝔽)).toLinearMap =
      Submodule.span ℂ {globalThetaEigendistribution c} := by
  have quotientLine {M : Type _} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
      (K : Submodule ℂ M) (W : Submodule ℂ (StrongDual ℂ M))
      (T : StrongDual ℂ M) (U : StrongDual ℂ (M ⧸ K)) (hW : W = Submodule.span ℂ {T})
      (hU : ∀ f, U (K.mkQL f) = T f) :
      W.comap (pull(K)).toLinearMap = Submodule.span ℂ {U} := by
    let L := (pull(K)).toLinearMap
    have hinj : Injective L := by
      intro a b h
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨f, rfl⟩ := K.mkQ_surjective x
      exact congrArg (fun t : StrongDual ℂ M ↦ t f) h
    have he : L U = T := ContinuousLinearMap.ext hU
    have hm : (Submodule.span ℂ {U}).map L = W := by
      rw [Submodule.map_span, Set.image_singleton, he, hW]
    exact (congrArg (fun p : Submodule ℂ (StrongDual ℂ M) ↦ p.comap L) hm.symm).trans
      (Submodule.comap_map_eq_of_injective hinj _)
  exact quotientLine (M := ℬ(𝔸[F])) (K𝔽) (adelicEigendistributions (F := F) c)
    (Δ𝔽 c) (globalThetaEigendistribution (F := F) c)
    (adelicEigendistributions_eq_span (F := F) c) (globalThetaEigendistribution_mk (F := F) c)

/-- Paper: Theorem 4.5.1.3(2), p. 230.
The normalized global family in the strong dual of the theta quotient is holomorphic. -/
theorem globalThetaEigendistribution_holomorphic (χ : PontryaginDual C𝔽) :
    VectorHolomorphicOn (fun s ↦ globalThetaEigendistribution (ideleClassNormTwist χ s))
      univ := by
  have descend
      {E G : Type _} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
      [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
      [IsTopologicalAddGroup G] [ContinuousSMul ℂ G]
      (L : E →L[ℂ] G) (hL : IsEmbedding L) (hclosed : IsClosed (Set.range L))
      (f : ℂ → E) (hf : VectorHolomorphicOn (L ∘ f) univ) :
      VectorHolomorphicOn f univ := by
    rw [vectorHolomorphicOn_iff_tendsto isOpen_univ] at hf ⊢
    intro z hz
    obtain ⟨v, hv⟩ := hf z hz
    have hmem : v ∈ Set.range L := hclosed.mem_of_tendsto hv (Filter.Eventually.of_forall
      (fun w ↦ ⟨(w - z)⁻¹ • (f w - f z), by simp [map_smul, map_sub]⟩))
    obtain ⟨u, rfl⟩ := hmem
    refine ⟨u, hL.tendsto_nhds_iff.mpr ?_⟩
    simpa only [Function.comp_def, map_smul, map_sub] using hv
  let L := pull(K𝔽)
  apply descend L
    globalThetaQuotient_transpose_isEmbedding globalThetaQuotient_transpose_isClosed_range
  have he : L ∘ (fun s ↦ globalThetaEigendistribution (ideleClassNormTwist χ s)) =
      (fun s ↦ Δ𝔽 (ideleClassNormTwist χ s)) := by
    funext s
    ext f
    exact globalThetaEigendistribution_mk _ f
  rw [he]
  exact adelicNormalizedEigendistribution_holomorphic χ

/-- Vanishing normalized evaluations force the convergent Mellin integral to vanish
at exponent one, using nonvanishing of the Euler product off a discrete set. -/
private theorem sLocalThetaEigendistributions_dense_span_integral
    (f : ℬ(Aₛ)) (hf : ∀ c, sLocalNormalizedEigendistribution_prev (F := F) (S := S) c f = 0)
    (χ : PontryaginDual Jₛ) : sLocalIdelicZetaIntegral f (chartₛ(χ) 1) = 0 := by
  have hN (z : ℂ) : sLocalNormalizedZFunction f (chartₛ(χ) z) = 0 := by
    have h := (existsUnique_sLocalNormalizedEigendistribution_prev (chartₛ(χ) z)).exists.choose_spec f
    rw [show (existsUnique_sLocalNormalizedEigendistribution_prev (chartₛ(χ) z)).exists.choose f = 0
      from hf _] at h
    exact h.symm.trans (mul_zero _)
  have hpos : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), 0 < z.re := nhdsWithin_le_nhds
    ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (by norm_num))
  have hzero : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), sLocalIdelicZetaIntegral f (chartₛ(χ) z) = 0 := by
    filter_upwards [hpos, nhdsNE_le_codiscrete _
      (sLocalNormalizedEigendistribution_gaussian_heckeL_ne_zero χ)] with z hz hL
    have h := hN z
    rw [sLocalNormalizedZFunction_eq_div f χ hz, div_eq_zero_iff] at h
    exact h.resolve_right hL
  have hc := ((sLocalIdelicZetaIntegral_analyticOn f χ) (1 : ℂ) (by norm_num)).continuousAt
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hzero.mono fun z hz ↦ hz.symm))

/-- Character uniqueness applied to the convergent radial line separates theta
classes before any density theorem is used. -/
private theorem sLocalThetaEigendistributions_dense_span_separating
    (x : SLocalAdelicThetaSpace F S)
    (hx : ∀ c, sLocalThetaEigendistribution (F := F) (S := S) c x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := (Kₛ).mkQ_surjective x
  have hf (c : QuasiCharacter Jₛ) : sLocalNormalizedEigendistribution_prev c f = 0 := by
    have h := (sLocalThetaEigendistribution_mk c f).symm.trans (hx c)
    rw [sLocalNormalizedEigendistribution_eq_smul_prev] at h
    exact (mul_eq_zero.mp h).resolve_left sLocalNormalizedEigendistribution_mass_ne_zero
  let : MeasurableSpace Jₛ := borel _
  let : BorelSpace Jₛ := ⟨rfl⟩
  let : LocallyCompactSpace Aₛˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let μ := sLocalQuotientTamagawaMeasure F S
  let : μ.IsHaarMeasure := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).1
  let : μ.Regular := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).2.1
  let w := chartₛ((1 : PontryaginDual Jₛ)) 1
  have hθ : sLocalAdelicThetaOnClasses F S f = 0 := by
    refine eq_zero_of_weighted_integrals μ _ w
      (sLocalThetaMellinIntegral_integrable f w ⟨1, 1, by norm_num, rfl⟩) fun χ ↦ ?_
    have heval := sLocalThetaEigendistributions_dense_span_integral f hf χ
    have hr : ∃ (ψ : PontryaginDual Jₛ) (z : ℂ), 0 < z.re ∧ chartₛ(χ) 1 = chartₛ(ψ) z :=
      ⟨χ, 1, by norm_num, rfl⟩
    rw [← sLocalThetaMellinIntegral_eq_zeta f hr] at heval
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans heval
    change sLocalAdelicThetaOnClasses F S f g * (1 * _ ^ (1 : ℂ)) * (χ g : ℂ) =
      sLocalAdelicThetaOnClasses F S f g * ((χ g : ℂ) * _ ^ (1 : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact LinearMap.mem_ker.mpr (ContinuousMap.ext fun g ↦
    (sLocalAdelicThetaOnClasses_mk F S f g).symm.trans (DFunLike.congr_fun hθ _))

/-- Paper: Remark 4.5.1.4, p. 232.
The descended S-local eigendistributions span a strongly dense subspace of the theta dual. -/
theorem sLocalThetaEigendistributions_dense_span :
    Dense (Submodule.span ℂ (Set.range (sLocalThetaEigendistribution (F := F) (S := S))) :
      Set D(SLocalAdelicThetaSpace F S)) := by
  let E := SLocalAdelicThetaSpace F S
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : T2Space E := sLocalAdelicThetaSpace_t2_iff_isClosed.mpr sLocalAdelicTheta_ker_isClosed
  let : PolynormableSpace ℂ E := sLocalAdelicThetaSpace_polynormable
  let : MontelSpace ℂ E := sLocalAdelicThetaSpace_montel
  have hN : IsNuclearTVS.{0} (StrongDual ℂ E) :=
    sLocalAdelicThetaSpace_strongDual_nuclear (F := F) (S := S)
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hN.2.1
  with_reducible_and_instances
    exact dense_span_of_separating_strongDual
      (sLocalThetaEigendistribution (F := F) (S := S))
      sLocalThetaEigendistributions_dense_span_separating

end Global

local notation "Δ𝔽" => adelicNormalizedEigendistribution (F := F)

section PolarValues

local notation "Θ" => GlobalAdelicThetaSpace F
local notation "unitaryOne" => (1 : PontryaginDual C𝔽)
local notation "normWeight" => ideleClassNormTwist unitaryOne 1
local notation "ρ𝔽" => (existsUnique_globalThetaAction (F := F)).exists.choose
local notation "normℂ(" g ")" => (((m𝔽 g : ℝ≥0) : ℝ) : ℂ)

/-- Paper: Lemma 4.5.2.1, p. 232.
The theta kernel is contained in the common polar kernel from §2.2.4, so both
continuous polar functionals vanish on it. -/
theorem globalThetaKernel_le_adelePolarSubspace :
    K𝔽 ≤ LinearMap.ker (adelePolarValues (F := F)) := by
  intro f hf
  have hθ (g : C𝔽) : adelicTheta f g = 0 := DFunLike.congr_fun (LinearMap.mem_ker.1 hf) g
  obtain ⟨C, -, hsmall⟩ := adelicTheta_decay_small f 1
  set a := adeleSchwartzFourier f zeroAdele
  set b := f zeroAdele
  -- Every positive real is the norm of an idele class.
  have key (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) : ‖b - t⁻¹ • a‖ ≤ C * t := by
    let u : ℝ≥0ˣ := Units.mk0 ⟨t, ht.le⟩ fun h0 ↦ ht.ne' (congrArg Subtype.val h0)
    let g : C𝔽 := QuotientGroup.mk (canonicalIdeleNormSection F u)
    have hg : ((m𝔽 g : ℝ≥0) : ℝ) = t := by
      change ((ideleNorm F (canonicalIdeleNormSection F u) : ℝ≥0) : ℝ) = t
      rw [canonicalIdeleNormSection_rightInverse F u]
      rfl
    have h := hsmall g (by beta_reduce; rw [hg]; exact ht₁)
    beta_reduce at h
    rw [hθ, hg, pow_one] at h
    rwa [zero_sub, neg_add_eq_sub] at h
  have hid : Filter.Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun t : ℝ ↦ b - t⁻¹ • a) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hid.const_mul C)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact key t ht.1 ht.2.le
  have h2 : Filter.Tendsto (fun t : ℝ ↦ t • (b - t⁻¹ • a)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.smul hlim
  have h3 : Filter.Tendsto (fun t : ℝ ↦ t • (b - t⁻¹ • a)) (𝓝[>] 0) (𝓝 (-a)) := by
    have he : (fun t : ℝ ↦ t • b - a) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ t • (b - t⁻¹ • a) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
    refine Filter.Tendsto.congr' he ?_
    have hc : Filter.Tendsto (fun t : ℝ ↦ t • b - a) (𝓝 0) (𝓝 ((0 : ℝ) • b - a)) :=
      ((continuous_id.smul continuous_const).sub continuous_const).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  have ha : a = 0 := neg_eq_zero.mp (tendsto_nhds_unique h2 h3).symm
  have hb : b = 0 := by
    simp only [ha, smul_zero, sub_zero] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  rw [LinearMap.mem_ker, adelePolarValues_apply]
  exact Prod.ext hb ha

/-- Paper: Lemma 4.5.2.1, p. 232.
Evaluation at zero and Fourier evaluation at zero descend as a pair of
continuous linear functionals on the global theta quotient. -/
def globalThetaPolarValues : Θ →L[ℂ] ℂ × ℂ :=
  ⟨Submodule.liftQ (τ₁₂ := RingHom.id ℂ) (K𝔽) (adelePolarValues (F := F))
      (globalThetaKernel_le_adelePolarSubspace (F := F)),
    continuous_quot_lift _ (adelePolarValues_continuous (F := F))⟩

/-- Paper: Lemma 4.5.2.1, p. 232.
The two descended values on a theta class are the evaluations at zero of its
representative and of the Fourier transform of that representative. -/
theorem globalThetaPolarValues_mk (f : ℬ(𝔸[F])) :
    globalThetaPolarValues (F := F) ((K𝔽).mkQL f) =
      (f zeroAdele, adeleSchwartzFourier f zeroAdele) := by
  rfl

/-- Two continuous linear maps on a quotient module are equal when they agree on the classes
of all representatives. -/
private theorem globalThetaPolarValues_unique_aux {E G : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    (K : Submodule ℂ E) (P Q : (E ⧸ K) →L[ℂ] G) (h : ∀ f, P (K.mkQL f) = Q (K.mkQL f)) :
    P = Q := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := K.mkQ_surjective x
  exact h f

/-- Paper: Lemma 4.5.2.1, p. 232.
The evaluations on test representatives uniquely determine the descended pair. -/
theorem globalThetaPolarValues_unique (P : Θ →L[ℂ] ℂ × ℂ)
    (hP : ∀ f : ℬ(𝔸[F]), P ((K𝔽).mkQL f) = (f zeroAdele, adeleSchwartzFourier f zeroAdele)) :
    P = globalThetaPolarValues (F := F) := by
  exact globalThetaPolarValues_unique_aux _ P _ fun f ↦ (hP f).trans
    (globalThetaPolarValues_mk f).symm

/-- A functional component on a quotient scales by `c` under an action given on
representatives by `t`, when it does so on representatives. -/
private theorem globalThetaPolarValues_translate_aux {E H G : Type*} [AddCommGroup E]
    [Module ℂ E] [TopologicalSpace E] (K : Submodule ℂ E) (π : H → G) (hπ : Surjective π)
    (ρ : G → (E ⧸ K) → (E ⧸ K)) (t : H → E → E)
    (hρ : ∀ g f, ρ (π g) (Submodule.Quotient.mk f) = Submodule.Quotient.mk (t g f))
    (P : (E ⧸ K) →L[ℂ] ℂ × ℂ) (c : G → ℂ) (pr : ℂ × ℂ → ℂ)
    (hP : ∀ g f, pr (P (K.mkQL (t g f))) = c (π g) * pr (P (K.mkQL f))) (g : G) (x : E ⧸ K) :
    pr (P (ρ g x)) = c g * pr (P x) := by
  obtain ⟨g, rfl⟩ := hπ g
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective K x
  rw [hρ g f]
  exact hP g f

/-- On representatives, evaluation at zero is unchanged by unit translation. -/
private theorem globalThetaPolarValues_fst_translate_rep (g : IdeleGroup (𝓞 F) F)
    (f : ℬ(𝔸[F])) :
    (globalThetaPolarValues (F := F) ((K𝔽).mkQL (schwartzBruhatUnitTranslate g f))).1 =
      (fun _ : C𝔽 ↦ (1 : ℂ)) (QuotientGroup.mk g) *
        (globalThetaPolarValues (F := F) ((K𝔽).mkQL f)).1 := by
  refine (congrArg Prod.fst (globalThetaPolarValues_mk (F := F)
    (schwartzBruhatUnitTranslate g f))).trans (Eq.trans ?_ (congrArg (fun z ↦ (1 : ℂ) * z)
      (congrArg Prod.fst (globalThetaPolarValues_mk (F := F) f))).symm)
  change schwartzBruhatUnitTranslate g f zeroAdele = 1 * f zeroAdele
  rw [schwartzBruhatUnitTranslate_apply, mul_zero, one_mul]

/-- Paper: Lemma 4.5.2.1, p. 232.
Evaluation at zero on the global theta quotient has weight one. -/
theorem globalThetaPolarValues_fst_translate (g : C𝔽) (x : Θ) :
    (globalThetaPolarValues (F := F) (ρ𝔽 g x)).1 = (globalThetaPolarValues (F := F) x).1 := by
  have hρ := (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2
  have h := globalThetaPolarValues_translate_aux (E := ℬ(𝔸[F])) (K𝔽) QuotientGroup.mk
    QuotientGroup.mk_surjective (fun g x ↦ ρ𝔽 g x) schwartzBruhatUnitTranslate hρ
    (globalThetaPolarValues (F := F)) (fun _ ↦ 1) Prod.fst
    globalThetaPolarValues_fst_translate_rep g x
  with_reducible_and_instances exact h.trans (one_mul _)

open MeasureTheory in
/-- Integration against the additive Tamagawa measure scales by the idelic norm under
multiplication by an inverse idele. -/
private theorem adeleSchwartzFourier_zero_unitTranslate_integral (u : IdeleGroup (𝓞 F) F)
    (k : 𝔸[F] → ℂ) :
    ∫ x, k ((↑u⁻¹ : 𝔸[F]) * x) ∂additiveTamagawaMeasure F =
      (((ideleNorm F u).val : ℝ) : ℂ) * ∫ x, k x ∂additiveTamagawaMeasure F := by
  let : MeasurableSpace 𝔸[F] := borel _
  have : BorelSpace 𝔸[F] := ⟨rfl⟩
  have hH : (additiveTamagawaMeasure F).IsAddHaarMeasure :=
    (additiveTamagawaMeasure_existsUnique F).exists.choose_spec.1
  let d : 𝔸[F] ≃ₜ 𝔸[F] := Homeomorph.smul (u⁻¹ : IdeleGroup (𝓞 F) F)
  have hset (s : Set 𝔸[F]) :
      d ⁻¹' s = (fun a : 𝔸[F] ↦ (u : 𝔸[F]) * a) '' s := by
    ext y
    constructor
    · intro hy
      exact ⟨(↑u⁻¹ : 𝔸[F]) * y, hy, Units.mul_inv_cancel_left u y⟩
    · rintro ⟨a, ha, rfl⟩
      change (↑u⁻¹ : 𝔸[F]) * ((u : 𝔸[F]) * a) ∈ s
      rwa [Units.inv_mul_cancel_left]
  have hmap : (additiveTamagawaMeasure F).map d =
      ((ideleNorm F u).val : ENNReal) • additiveTamagawaMeasure F := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply d.continuous.measurable hs, hset s]
    exact adeleHaar_mul_image F (additiveTamagawaMeasure F) u s hs
  have h1 : ∫ x, k (d.toMeasurableEquiv x) ∂additiveTamagawaMeasure F =
      ∫ y, k y ∂((additiveTamagawaMeasure F).map d.toMeasurableEquiv) :=
    (integral_map_equiv d.toMeasurableEquiv k).symm
  have h2 : ((additiveTamagawaMeasure F).map d.toMeasurableEquiv) =
      ((ideleNorm F u).val : ENNReal) • additiveTamagawaMeasure F := hmap
  rw [h2, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul] at h1
  exact h1

/-- Fourier evaluation at zero scales by the idelic norm under unit translation. -/
theorem adeleSchwartzFourier_zero_unitTranslate (u : IdeleGroup (𝓞 F) F)
    (f : ℬ(𝔸[F])) :
    adeleSchwartzFourier (schwartzBruhatUnitTranslate u f) zeroAdele =
      (((ideleNorm F u).val : ℝ) : ℂ) * adeleSchwartzFourier f zeroAdele := by
  have hA := (adeleSchwartzFourier_apply_zero (schwartzBruhatUnitTranslate u f)).2
  have hB := (adeleSchwartzFourier_apply_zero f).2
  have hI := adeleSchwartzFourier_zero_unitTranslate_integral u
    (fun z : 𝔸[F] ↦ f (Multiplicative.ofAdd z))
  exact hA.trans (hI.trans (congrArg _ hB.symm))

/-- On representatives, Fourier evaluation at zero scales by the idelic norm under unit
translation. -/
private theorem globalThetaPolarValues_snd_translate_rep (g : IdeleGroup (𝓞 F) F)
    (f : ℬ(𝔸[F])) :
    (globalThetaPolarValues (F := F) ((K𝔽).mkQL (schwartzBruhatUnitTranslate g f))).2 =
      (fun g : C𝔽 ↦ normℂ(g)) (QuotientGroup.mk g) *
        (globalThetaPolarValues (F := F) ((K𝔽).mkQL f)).2 := by
  have hn : normℂ((QuotientGroup.mk g : C𝔽)) = (((ideleNorm F g).val : ℝ) : ℂ) := rfl
  refine (congrArg Prod.snd (globalThetaPolarValues_mk (F := F)
    (schwartzBruhatUnitTranslate g f))).trans (Eq.trans ?_ (congrArg (fun z ↦ normℂ((QuotientGroup.mk g : C𝔽)) * z)
      (congrArg Prod.snd (globalThetaPolarValues_mk (F := F) f))).symm)
  exact (adeleSchwartzFourier_zero_unitTranslate g f).trans (congrArg (· * _) hn.symm)

/-- Paper: Lemma 4.5.2.1, p. 232.
Fourier evaluation at zero on the global theta quotient has weight equal to the idelic norm. -/
theorem globalThetaPolarValues_snd_translate (g : C𝔽) (x : Θ) :
    (globalThetaPolarValues (F := F) (ρ𝔽 g x)).2 = normℂ(g) * (globalThetaPolarValues (F := F) x).2 := by
  have hρ := (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2
  have h := globalThetaPolarValues_translate_aux (E := ℬ(𝔸[F])) (K𝔽) QuotientGroup.mk
    QuotientGroup.mk_surjective (fun g x ↦ ρ𝔽 g x) schwartzBruhatUnitTranslate hρ
    (globalThetaPolarValues (F := F)) (fun g ↦ normℂ(g)) Prod.snd
    globalThetaPolarValues_snd_translate_rep g x
  with_reducible_and_instances exact h

/-- An invariant surjection to two scalars stays surjective on the fixed subspace,
by dividing the compact average by its nonzero Haar mass. -/
private theorem globalThetaPolarValues_surjective_on_trivial_isotype_aux
    {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [T2Space E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] (ρ : G →* (E →L[ℂ] E))
    (A : E →L[ℂ] E) (hA : IsPettisIsotypicAverageOn μ univ ρ 1 A)
    (P : E →L[ℂ] ℂ × ℂ) (hs : Surjective P) (hi : ∀ g x, P (ρ g x) = P x) :
    Surjective (fun x : actionIsotype ρ 1 ↦ P x.val) := by
  have hm : (μ.real univ : ℂ) ≠ 0 := by
    exact_mod_cast (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  have hP (x : E) : P (A x) = (μ.real univ : ℂ) • P x := by
    apply Prod.ext
    · have h := compactActionAverage_dual_apply μ ρ 1 A hA x
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp P)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        PontryaginDual.one_apply, Circle.coe_one, star_one, one_mul, hi,
        MeasureTheory.integral_const, Complex.real_smul, Prod.smul_fst, smul_eq_mul] using h
    · have h := compactActionAverage_dual_apply μ ρ 1 A hA x
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp P)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        PontryaginDual.one_apply, Circle.coe_one, star_one, one_mul, hi,
        MeasureTheory.integral_const, Complex.real_smul, Prod.smul_snd, smul_eq_mul] using h
  intro y
  obtain ⟨x, hx⟩ := hs ((μ.real univ : ℂ)⁻¹ • y)
  refine ⟨⟨A x, compactActionAverage_mem_isotype μ ρ 1 A hA x⟩, ?_⟩
  change P (A x) = y
  rw [hP, hx, smul_smul, mul_inv_cancel₀ hm, one_smul]

/-- Paper: Lemma 4.5.2.1, p. 232.
On the trivial norm-one isotype the two polar values can be prescribed independently.
Deviation: Independent prescription is the surjectivity assertion in (5.3.2.5)–(5.3.2.6), pp. 267–268. -/
theorem globalThetaPolarValues_surjective_on_trivial_isotype :
    Surjective (fun x : actionIsotype ((ρ𝔽).comp (m𝔽).ker.subtype) 1 ↦
      globalThetaPolarValues (F := F) x.val) := by
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : T2Space (m𝔽).ker := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace (m𝔽).ker := (ideleClassGroup_finiteness F).2.1
  let μ := normOneIdeleClassTamagawaMeasure F
  let : μ.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let : T2Space Θ := (globalAdelicThetaSpace_t2_iff_isClosed (F := F)).mpr adelicTheta_ker_isClosed
  let : PolynormableSpace ℂ Θ := globalAdelicThetaSpace_polynormable (F := F)
  let : Module ℝ Θ := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ Θ := IsScalarTower.restrictScalars ℝ ℂ _
  let : LocallyConvexSpace ℝ Θ := (PolynormableSpace.withSeminorms ℂ Θ).toLocallyConvexSpace
  let A := (existsUnique_globalThetaIsotypicAverage_prev (F := F) 1).exists.choose
  have hA := (existsUnique_globalThetaIsotypicAverage_prev (F := F) 1).exists.choose_spec
  have hs : Surjective (globalThetaPolarValues (F := F)) := by
    intro y
    obtain ⟨f, hf⟩ := adelePolarValues_surjective (F := F) y
    exact ⟨(K𝔽).mkQL f, hf⟩
  have hi (g : (m𝔽).ker) (x : Θ) :
      globalThetaPolarValues (F := F) (ρ𝔽 g.val x) = globalThetaPolarValues (F := F) x := by
    apply Prod.ext
    · exact globalThetaPolarValues_fst_translate g.val x
    · rw [globalThetaPolarValues_snd_translate]
      have hg : m𝔽 g.val = 1 := g.property
      simp [hg]
  with_reducible_and_instances
    exact globalThetaPolarValues_surjective_on_trivial_isotype_aux μ
      ((ρ𝔽).comp (m𝔽).ker.subtype) A hA (globalThetaPolarValues (F := F)) hs (by
        simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply] using hi)

/-- Paper: Lemma 4.5.2.1, p. 232.
Each polar coordinate vanishes identically on precisely the nontrivial norm-one isotypes.
The two indices select evaluation at zero and Fourier evaluation at zero, respectively. -/
theorem globalThetaPolarValues_vanish_on_isotype_iff (ω : PontryaginDual (m𝔽).ker) (i : Fin 2) :
    (∀ x : actionIsotype ((ρ𝔽).comp (m𝔽).ker.subtype) ω,
      (let p := globalThetaPolarValues (F := F) x.val
       ![p.1, p.2] i) = 0) ↔ ω ≠ 1 := by
  classical
  let P := globalThetaPolarValues (F := F)
  constructor
  · intro h hω
    subst ω
    obtain ⟨x, hx⟩ := globalThetaPolarValues_surjective_on_trivial_isotype (F := F) (1, 1)
    have hz := h x
    change ![(P x.val).1, (P x.val).2] i = 0 at hz
    change P x.val = (1, 1) at hx
    rw [hx] at hz
    fin_cases i <;> exact one_ne_zero hz
  · intro hω x
    have hn : ∃ k, ω k ≠ 1 := by
      by_contra h
      push Not at h
      exact hω (ContinuousMonoidHom.ext fun k ↦ h k)
    obtain ⟨k, hk⟩ := hn
    have hc : (ω k : ℂ) ≠ 1 := fun h ↦ hk (Circle.ext (h.trans Circle.coe_one.symm))
    have hi : P (ρ𝔽 k.val x.val) = P x.val := by
      apply Prod.ext
      · exact globalThetaPolarValues_fst_translate k.val x.val
      · change (globalThetaPolarValues (ρ𝔽 k.val x.val)).2 =
          (globalThetaPolarValues x.val).2
        rw [globalThetaPolarValues_snd_translate]
        have he : m𝔽 k.val = 1 := k.property
        simp [he]
    have hx := (mem_actionIsotype _ _ _).mp x.property k
    change ρ𝔽 k.val x.val = (ω k : ℂ) • x.val at hx
    rw [hx, map_smul] at hi
    have hz : ((ω k : ℂ) - 1) • P x.val = 0 := by
      rw [sub_smul, hi, one_smul, sub_self]
    change ![(P x.val).1, (P x.val).2] i = 0
    rw [(smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)]
    fin_cases i <;> rfl

/-- In an eventual factorization by a continuous multiplier, the residue is the residue
of the first factor times the multiplier at the pole. -/
private theorem globalThetaPolarValues_residue_mul {Z L D : ℂ → ℂ} {z b l : ℂ}
    (hZ : Filter.Tendsto (fun s ↦ (s - z) * Z s) (𝓝[≠] z) (𝓝 b))
    (hL : Filter.Tendsto (fun s ↦ (s - z) * L s) (𝓝[≠] z) (𝓝 l))
    (hD : ContinuousAt D z) (h : ∀ᶠ s in 𝓝[≠] z, Z s = L s * D s) :
    b = l * D z := by
  exact tendsto_nhds_unique_of_eventuallyEq hZ (hL.mul (hD.tendsto.mono_left nhdsWithin_le_nhds))
    (h.mono fun s hs ↦ by
      change (s - z) * Z s = (s - z) * L s * D s
      rw [hs, mul_assoc])

/-- Paper: Equation (4.5.2.3), p. 233.
The coefficients of the two descended generators are the values at zero of the
normalized trivial Gaussian and its Fourier transform. -/
theorem globalThetaPolarValues_eq_eigendistributions (x : Θ) :
    let a := (2 * (Real.pi : ℂ)) ^ InfinitePlace.nrComplexPlaces F
    globalThetaPolarValues (F := F) x =
      ((sqrtDiscr / a) * globalThetaEigendistribution (F := F) 1 x,
        (1 / a) * globalThetaEigendistribution (F := F) normWeight x) := by
  intro a
  obtain ⟨f, rfl⟩ := (K𝔽).mkQ_surjective x
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : CompactSpace (m𝔽).ker := (ideleClassGroup_finiteness F).2.1
  let μ := normOneIdeleClassTamagawaMeasure F
  let : μ.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let V : ℂ := (μ univ).toReal
  have hV : V ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  let L := (completedHeckeL_exists_continuation (F := F) unitaryOne).choose
  have hL := (completedHeckeL_exists_continuation (F := F) unitaryOne).choose_spec
  let D := (adelicEigendistribution_normalized (F := F) unitaryOne).choose
  have hD := (adelicEigendistribution_normalized (F := F) unitaryOne).choose_spec
  have ha := analytic_eval_normalized hD.1 f
  have he (z : ℂ) : ∀ᶠ s in 𝓝[≠] z,
      globalIdelicZFunction f (ideleClassNormTwist unitaryOne s) = L s * D s f :=
    nhdsNE_le_codiscrete _ (hD.2.2.mono fun s hs ↦ hs f)
  have hbase : ideleClassNormTwist (F := F) unitaryOne 0 =
      ideleClassNormTwist unitaryOne (-Complex.I * ((0 : ℝ) : ℂ)) := by
    simp
  have hL₀ : Filter.Tendsto (fun s ↦ s * L s) (𝓝[≠] 0) (𝓝 (-V * (sqrtDiscr / a))) := by
    have h := completedHeckeL_continuation_residue_zero unitaryOne L hL.1 hL.2 0 hbase
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at h
    convert h using 2
    ring
  have hL₁ : Filter.Tendsto (fun s ↦ (s - 1) * L s) (𝓝[≠] 1) (𝓝 (V * (1 / a))) := by
    have h := completedHeckeL_continuation_residue_one unitaryOne L hL.1 hL.2 0 hbase
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat] at h
    convert h using 2
    ring
  have hz := globalThetaPolarValues_residue_mul
    (z := 0) (by simpa only [sub_zero] using globalIdelicZFunction_residue_zero f)
    (by simpa only [sub_zero] using hL₀) (ha 0 (mem_univ _)).continuousAt (he 0)
  have ho := globalThetaPolarValues_residue_mul
    (globalIdelicZFunction_residue_one f) hL₁ (ha 1 (mem_univ _)).continuousAt (he 1)
  have h₀ : f zeroAdele = (sqrtDiscr / a) * D 0 f :=
    mul_left_cancel₀ (neg_ne_zero.mpr hV) (hz.trans (mul_assoc _ _ _))
  have h₁ : adeleSchwartzFourier f zeroAdele = (1 / a) * D 1 f :=
    mul_left_cancel₀ hV (ho.trans (mul_assoc _ _ _))
  have htw : ideleClassNormTwist (F := F) unitaryOne 0 = 1 := by
    ext1 g
    change (1 : ℂ) * normℂ(g) ^ (0 : ℂ) = 1
    rw [Complex.cpow_zero, mul_one]
  change globalThetaPolarValues (F := F) ((K𝔽).mkQL f) = _
  rw [globalThetaPolarValues_mk]
  apply Prod.ext
  · change f zeroAdele = (sqrtDiscr / a) * globalThetaEigendistribution (F := F) 1 ((K𝔽).mkQL f)
    rw [globalThetaEigendistribution_mk, ← htw, adelicNormalizedEigendistribution_eq_partI]
    exact h₀
  · change adeleSchwartzFourier f zeroAdele =
      (1 / a) * globalThetaEigendistribution (F := F) normWeight ((K𝔽).mkQL f)
    rw [globalThetaEigendistribution_mk, adelicNormalizedEigendistribution_eq_partI]
    exact h₁

/-- Paper: Remark 4.5.2.2, p. 233.
The putative orbit sum for evaluation at zero is summable exactly when the test
vanishes at zero, since each translated summand is the same value. -/
theorem summable_globalZeroEval_orbit_iff (f : ℬ(𝔸[F])) :
    Summable (fun a : Fˣ ↦ f (Multiplicative.ofAdd
      ((algebraMap F 𝔸[F]) ((a⁻¹ : Fˣ) : F) * 0))) ↔ f zeroAdele = 0 := by
  have : Infinite Fˣ := Infinite.of_injective
    (fun n : ℕ ↦ Units.mk0 ((n : F) + 1) (Nat.cast_add_one_ne_zero n))
    fun _ _ h ↦ Nat.cast_injective (add_right_cancel (congrArg Units.val h))
  simp only [mul_zero, summable_const_iff]

/-- Paper: Remark 4.5.2.2, p. 233.
Every principal translate has the same additive integral as the original test. -/
theorem globalFourierZeroEval_principalTranslate (a : Fˣ) (f : ℬ(𝔸[F])) :
    adeleSchwartzFourier (schwartzBruhatUnitTranslate (IdeleGroup.unitEmbedding (𝓞 F) F a) f)
      zeroAdele = adeleSchwartzFourier f zeroAdele := by
  rw [adeleSchwartzFourier_zero_unitTranslate]
  have h : ideleNorm F (IdeleGroup.unitEmbedding (𝓞 F) F a) = 1 :=
    MonoidHom.mem_ker.mp ((ideleNorm_spec F).2 ⟨a, rfl⟩)
  simp only [h, Units.val_one, NNReal.coe_one, Complex.ofReal_one, one_mul]

end PolarValues

section LocalGeneration

local notation "finiteModule(" v ")" =>
  (Units.map nnNormHom.toMonoidHom : (HeightOneSpectrum.adicCompletion F v)ˣ →* ℝ≥0ˣ)
local notation "infiniteModule(" w ")" =>
  ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w : (InfinitePlace.Completion w)ˣ →* ℝ≥0ˣ)

/-- Point-separating functionals on a Montel space span its strong dual densely,
since every separating strong-bidual functional is evaluation at a vector. -/
private theorem finiteEigendistributions_dense_span_of_separating
    {E I : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [MontelSpace ℂ E] [PolynormableSpace ℂ (StrongDual ℂ E)] (T : I → StrongDual ℂ E)
    (hsep : ∀ x : E, (∀ i, T i x = 0) → x = 0) :
    Dense (Submodule.span ℂ (Set.range T) : Set (StrongDual ℂ E)) := by
  let D := StrongDual ℂ E
  let : Module ℝ D := Module.restrictScalars ℝ ℂ D
  let : IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D
  let : LocallyConvexSpace ℝ D := (PolynormableSpace.withSeminorms ℂ D).toLocallyConvexSpace
  let V := (Submodule.span ℂ (Set.range T)).topologicalClosure
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro l
  by_contra hl
  obtain ⟨φ, hφ, hv⟩ := exists_dual_eq_zero_on_submodule_of_notMem V
    (Submodule.span ℂ (Set.range T)).isClosed_topologicalClosure hl
  obtain ⟨x, rfl⟩ := surjective_strongBidual_eval φ
  have hx : x = 0 := hsep x (fun i ↦ hv (T i)
    ((Submodule.span ℂ (Set.range T)).le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i))))
  exact hφ (by change l x = 0; rw [hx, map_zero])

/-- Convergent multiplicative integrals separate finite-place tests: character
uniqueness recovers the test off zero, and continuity recovers its value at zero. -/
private theorem finiteEigendistributions_dense_span_separating
    (v : HeightOneSpectrum (𝓞 F)) (f : ℬ(v.adicCompletion F))
    (hf : ∀ T : D(ℬ(v.adicCompletion F)),
      (∃ c : QuasiCharacter (v.adicCompletion F)ˣ, T ∈ schwartzBruhatEigendistributions c) →
        T f = 0) : f = 0 := by
  let K := v.adicCompletion F
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K _
  let : ProperSpace K := properSpace_adicCompletion v
  let : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : MeasurableSpace Kˣ := borel _
  let : BorelSpace Kˣ := ⟨rfl⟩
  let μ := finiteLocalMultiplicativeTamagawaMeasure F v
  let : μ.IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v
  let θ : C(Kˣ, ℂ) := ⟨fun u ↦ f (Multiplicative.ofAdd u.val),
    (schwartzBruhat_continuous f).comp (continuous_ofAdd.comp Units.continuous_val)⟩
  let w := quasiCharacterNormTwist (finiteModule(v)) (continuous_finiteLocalModule v)
    ((circleToComplex).comp (1 : PontryaginDual Kˣ)) 1
  have hθ : θ = 0 := by
    refine eq_zero_of_weighted_integrals μ θ w
      (finiteLocalIdelicZetaIntegral_integrable v f 1 (s := 1) (by norm_num)) fun χ ↦ ?_
    obtain ⟨D, hD, hDf⟩ := exists_finiteEigendistribution_eq_zetaIntegral v χ 1 (by norm_num)
    have hz := (hDf f).symm.trans (hf D ⟨_, hD⟩)
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans hz
    change f (Multiplicative.ofAdd g.val) * (1 * _ ^ (1 : ℂ)) * (χ g : ℂ) =
      f (Multiplicative.ofAdd g.val) * ((χ g : ℂ) * _ ^ (1 : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  have he : (fun x : K ↦ f (Multiplicative.ofAdd x)) = fun _ ↦ 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0 : K))
      ((schwartzBruhat_continuous f).comp continuous_ofAdd) continuous_const
    intro x hx
    exact DFunLike.congr_fun hθ (Units.mk0 x hx)
  apply Subtype.ext
  exact funext fun x ↦ congrFun he x.toAdd

/-- Paper: Proposition 4.5.3.1, p. 234.
At a finite place the eigendistributions span a strongly dense subspace of the dual.
The set of all eigenvectors gives the same span as the normalized generators of §3.4. -/
theorem finiteEigendistributions_dense_span_allWeights (v : HeightOneSpectrum (𝓞 F)) :
    Dense (Submodule.span ℂ {T : D(ℬ(v.adicCompletion F)) |
      ∃ c : QuasiCharacter (v.adicCompletion F)ˣ, T ∈ schwartzBruhatEigendistributions c} :
      Set D(ℬ(v.adicCompletion F))) := by
  let K := v.adicCompletion F
  let : ProperSpace K := properSpace_adicCompletion v
  let E := ℬ(K)
  let : T2Space E := schwartzBruhat_t2
  let : MontelSpace ℂ E := schwartzBruhat_montel
  let : PolynormableSpace ℂ (StrongDual ℂ E) :=
    (schwartzBruhat_strongDual_nuclear.{0,_} (G := Multiplicative K)).2.1
  let I := {T : StrongDual ℂ E // ∃ c : QuasiCharacter Kˣ,
    T ∈ schwartzBruhatEigendistributions c}
  have hi : Set.range (fun T : I ↦ T.val) =
      {T : StrongDual ℂ E | ∃ c : QuasiCharacter Kˣ,
        T ∈ schwartzBruhatEigendistributions c} := Subtype.range_coe_subtype
  rw [← hi]
  exact finiteEigendistributions_dense_span_of_separating (fun T : I ↦ T.val)
    (fun f hf ↦ finiteEigendistributions_dense_span_separating v f
      (fun T hT ↦ hf ⟨T, hT⟩))


/-- Paper: Proposition 4.5.3.1, p. 234.
At a finite place the eigenlines on every fixed positive real-part line span a strongly dense subspace. -/
theorem finiteEigendistributions_dense_span (v : HeightOneSpectrum (𝓞 F)) (σ : ℝ) (hσ : 0 < σ) :
    Dense (Submodule.span ℂ {T : D(ℬ(v.adicCompletion F)) |
      ∃ χ : PontryaginDual (v.adicCompletion F)ˣ, T ∈ schwartzBruhatEigendistributions
          (quasiCharacterNormTwist (finiteModule(v)) (continuous_finiteLocalModule v)
            ((circleToComplex).comp χ) σ)} :
        Set D(ℬ(v.adicCompletion F))) := by
  let K := v.adicCompletion F
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K _
  let : ProperSpace K := properSpace_adicCompletion v
  let : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : MeasurableSpace Kˣ := borel _
  let : BorelSpace Kˣ := ⟨rfl⟩
  let μ := finiteLocalMultiplicativeTamagawaMeasure F v
  let : μ.IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v
  let E := ℬ(K)
  let : T2Space E := schwartzBruhat_t2
  let : MontelSpace ℂ E := schwartzBruhat_montel
  let : PolynormableSpace ℂ (StrongDual ℂ E) :=
    (schwartzBruhat_strongDual_nuclear.{0,_} (G := Multiplicative K)).2.1
  let c (χ : PontryaginDual Kˣ) := quasiCharacterNormTwist (finiteModule(v))
    (continuous_finiteLocalModule v) ((circleToComplex).comp χ) (σ : ℂ)
  let I := {T : StrongDual ℂ E // ∃ χ : PontryaginDual Kˣ, T ∈ schwartzBruhatEigendistributions (c χ)}
  have hi : Set.range (fun T : I ↦ T.val) =
      {T : StrongDual ℂ E | ∃ χ : PontryaginDual Kˣ, T ∈ schwartzBruhatEigendistributions (c χ)} :=
    Subtype.range_coe_subtype
  change Dense (Submodule.span ℂ {T : StrongDual ℂ E |
    ∃ χ : PontryaginDual Kˣ, T ∈ schwartzBruhatEigendistributions (c χ)} : Set (StrongDual ℂ E))
  rw [← hi]
  apply finiteEigendistributions_dense_span_of_separating (fun T : I ↦ T.val)
  intro f hf
  let θ : C(Kˣ, ℂ) := ⟨fun u ↦ f (Multiplicative.ofAdd u.val),
    (schwartzBruhat_continuous f).comp (continuous_ofAdd.comp Units.continuous_val)⟩
  have hσ' : 0 < (σ : ℂ).re := hσ
  have hθ : θ = 0 := by
    refine eq_zero_of_weighted_integrals μ θ (c 1)
      (finiteLocalIdelicZetaIntegral_integrable v f 1 hσ') fun χ ↦ ?_
    obtain ⟨D, hD, hDf⟩ := exists_finiteEigendistribution_eq_zetaIntegral v χ (σ : ℂ) hσ'
    have hz := (hDf f).symm.trans (hf ⟨D, χ, hD⟩)
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans hz
    change f (Multiplicative.ofAdd g.val) * (1 * _ ^ (σ : ℂ)) * (χ g : ℂ) =
      f (Multiplicative.ofAdd g.val) * ((χ g : ℂ) * _ ^ (σ : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  have he : (fun x : K ↦ f (Multiplicative.ofAdd x)) = fun _ ↦ 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0 : K))
      ((schwartzBruhat_continuous f).comp continuous_ofAdd) continuous_const
    intro x hx
    exact DFunLike.congr_fun hθ (Units.mk0 x hx)
  apply Subtype.ext
  exact funext fun x ↦ congrFun he x.toAdd

/-- Point-separating functionals on a Montel space span its strong dual densely,
since every separating strong-bidual functional is evaluation at a vector. -/
private theorem infiniteEigendistributions_dense_span_of_separating
    {E I : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [MontelSpace ℂ E] [PolynormableSpace ℂ (StrongDual ℂ E)] (T : I → StrongDual ℂ E)
    (hsep : ∀ x : E, (∀ i, T i x = 0) → x = 0) :
    Dense (Submodule.span ℂ (Set.range T) : Set (StrongDual ℂ E)) := by
  let D := StrongDual ℂ E
  let : Module ℝ D := Module.restrictScalars ℝ ℂ D
  let : IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D
  let : LocallyConvexSpace ℝ D := (PolynormableSpace.withSeminorms ℂ D).toLocallyConvexSpace
  let V := (Submodule.span ℂ (Set.range T)).topologicalClosure
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro l
  by_contra hl
  obtain ⟨φ, hφ, hv⟩ := exists_dual_eq_zero_on_submodule_of_notMem V
    (Submodule.span ℂ (Set.range T)).isClosed_topologicalClosure hl
  obtain ⟨x, rfl⟩ := surjective_strongBidual_eval φ
  have hx : x = 0 := hsep x (fun i ↦ hv (T i)
    ((Submodule.span ℂ (Set.range T)).le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i))))
  exact hφ (by change l x = 0; rw [hx, map_zero])

/-- Vanishing on every infinite-place eigendistribution forces all convergent
Mellin integrals on the line of real part one to vanish. -/
private theorem infiniteEigendistributions_dense_span_zeta
    (w : InfinitePlace F) (f : ℬ(w.Completion))
    (hf : ∀ T : D(ℬ(w.Completion)),
      (∃ c : QuasiCharacter w.Completionˣ, T ∈ schwartzBruhatEigendistributions c) → T f = 0)
    (χ : PontryaginDual w.Completionˣ) :
    infiniteLocalIdelicZFunction w f
      (quasiCharacterNormTwist (infiniteModule(w)) (continuous_infiniteLocalModule w)
        ((circleToComplex).comp χ) 1) = 0 := by
  let D := (infiniteEigendistribution_normalized w χ).choose
  have hD := (infiniteEigendistribution_normalized w χ).choose_spec
  have hz (z : ℂ) : D z f = 0 := hf (D z) ⟨_, ((hD.2.1 z _).mp rfl).1⟩
  have he : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ),
      infiniteLocalIdelicZFunction w f
        (quasiCharacterNormTwist (infiniteModule(w)) (continuous_infiniteLocalModule w)
          ((circleToComplex).comp χ) z) = 0 := by
    filter_upwards [nhdsNE_le_codiscrete (1 : ℂ) hD.2.2] with z he
    exact (he f).trans (by rw [hz, mul_zero])
  have hNF := ((infiniteLocalIdelicZFunction_existsUnique w f).exists.choose_spec χ).1
    (Set.mem_univ (1 : ℂ))
  have hzero := ((hNF.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    analyticAt_const.meromorphicNFAt).mp he).eq_of_nhds
  exact hzero

/-- Character uniqueness recovers an infinite-place test off zero, and continuity
recovers its value at zero. -/
private theorem infiniteEigendistributions_dense_span_separating
    (w : InfinitePlace F) (f : ℬ(w.Completion))
    (hf : ∀ T : D(ℬ(w.Completion)),
      (∃ c : QuasiCharacter w.Completionˣ, T ∈ schwartzBruhatEigendistributions c) → T f = 0) :
    f = 0 := by
  let K := w.Completion
  have htwo : 1 < ‖(2 : K)‖ := by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) (2 : K), map_ofNat]
    norm_num
  let : NontriviallyNormedField K := ⟨⟨2, htwo⟩⟩
  let : SecondCountableTopology K :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : BorelSpace Kˣ := borelSpace_units_of_continuousInv₀ _
  let μ := infiniteLocalMultiplicativeTamagawaMeasure F w
  let : μ.IsHaarMeasure := infiniteLocalMultiplicativeTamagawaMeasure_haar F w
  let θ : C(Kˣ, ℂ) := ⟨fun u ↦ f (Multiplicative.ofAdd u.val),
    (schwartzBruhat_continuous f).comp (continuous_ofAdd.comp Units.continuous_val)⟩
  let c := quasiCharacterNormTwist (infiniteModule(w)) (continuous_infiniteLocalModule w)
    ((circleToComplex).comp (1 : PontryaginDual Kˣ)) 1
  have hθ : θ = 0 := by
    refine eq_zero_of_weighted_integrals μ θ c
      (infiniteLocalIdelicZetaIntegral_integrable w f 1 (s := 1) (by norm_num)) fun χ ↦ ?_
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans
      ((infiniteLocalIdelicZFunction_eq_integral w f χ (s := 1) (by norm_num)).symm.trans
        (infiniteEigendistributions_dense_span_zeta w f hf χ))
    change f (Multiplicative.ofAdd g.val) * (1 * _ ^ (1 : ℂ)) * (χ g : ℂ) =
      f (Multiplicative.ofAdd g.val) * ((χ g : ℂ) * _ ^ (1 : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  have he : (fun x : K ↦ f (Multiplicative.ofAdd x)) = fun _ ↦ 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0 : K))
      ((schwartzBruhat_continuous f).comp continuous_ofAdd) continuous_const
    intro x hx
    exact DFunLike.congr_fun hθ (Units.mk0 x hx)
  apply Subtype.ext
  exact funext fun x ↦ congrFun he x.toAdd

/-- Paper: Proposition 4.5.3.1, p. 234.
At an infinite place the eigendistributions span a strongly dense subspace of the dual.
The set of all eigenvectors gives the same span as the normalized generators of §3.4. -/
theorem infiniteEigendistributions_dense_span_allWeights (w : InfinitePlace F) :
    Dense (Submodule.span ℂ {T : D(ℬ(w.Completion)) |
      ∃ c : QuasiCharacter w.Completionˣ, T ∈ schwartzBruhatEigendistributions c} :
      Set D(ℬ(w.Completion))) := by
  let K := w.Completion
  let : SecondCountableTopology K :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let E := ℬ(K)
  let : T2Space E := schwartzBruhat_t2
  let : MontelSpace ℂ E := schwartzBruhat_montel
  let : PolynormableSpace ℂ (StrongDual ℂ E) :=
    (schwartzBruhat_strongDual_nuclear.{0,_} (G := Multiplicative K)).2.1
  let I := {T : StrongDual ℂ E // ∃ c : QuasiCharacter Kˣ,
    T ∈ schwartzBruhatEigendistributions c}
  have hi : Set.range (fun T : I ↦ T.val) =
      {T : StrongDual ℂ E | ∃ c : QuasiCharacter Kˣ,
        T ∈ schwartzBruhatEigendistributions c} := Subtype.range_coe_subtype
  rw [← hi]
  exact infiniteEigendistributions_dense_span_of_separating (fun T : I ↦ T.val)
    (fun f hf ↦ infiniteEigendistributions_dense_span_separating w f
      (fun T hT ↦ hf ⟨T, hT⟩))


/-- At a convergent weight the archimedean zeta functional vanishes on any test
annihilated by its eigendistribution line. -/
private theorem infiniteEigendistributions_fixedLine_zeta
    (w : InfinitePlace F) (f : ℬ(w.Completion)) (χ : PontryaginDual w.Completionˣ)
    {s : ℂ} (hs : 0 < s.re) :
    let c := quasiCharacterNormTwist (infiniteModule(w)) (continuous_infiniteLocalModule w)
      ((circleToComplex).comp χ)
    (∀ T ∈ schwartzBruhatEigendistributions (c s), T f = 0) →
      infiniteLocalIdelicZFunction w f (c s) = 0 := by
  intro c h
  obtain ⟨D, hDhol, hD, hZ⟩ := infiniteEigendistribution_normalized w χ
  let Z (u : ℬ(w.Completion)) (z : ℂ) := infiniteLocalIdelicZFunction w u (c z)
  let G := infiniteStandardGaussian w χ
  have hNF (u : ℬ(w.Completion)) : MeromorphicNFAt (Z u) s :=
    ((infiniteLocalIdelicZFunction_existsUnique w u).exists.choose_spec χ).1 (mem_univ s)
  have hG : AnalyticAt ℂ (Z G) s := by
    refine (meromorphicNFAt_iff_analyticAt_or.mp (hNF G)).resolve_right fun hz ↦ ?_
    exact infiniteLocalEulerFactor_twist_ne_zero w χ s hs
      ((infiniteLocalIdelicZFunction_standardGaussian w χ s hs).symm.trans hz.2.2)
  have hprod : AnalyticAt ℂ (fun z ↦ Z G z * D z f) s :=
    hG.mul (analytic_eval_normalized hDhol f s (mem_univ s))
  have he : Z f =ᶠ[𝓝[≠] s] fun z ↦ Z G z * D z f := by
    filter_upwards [nhdsNE_le_codiscrete s hZ] with z hz
    have hone := ((hD z _).mp rfl).2
    have hGz := hz G
    rw [hone, mul_one] at hGz
    exact (hz f).trans (congrArg (· * D z f) hGz.symm)
  have he' := ((hNF f).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hprod.meromorphicNFAt).mp he
  exact he'.eq_of_nhds.trans (by rw [h (D s) ((hD s _).mp rfl).1, mul_zero])

/-- Paper: Proposition 4.5.3.1, p. 234.
At an infinite place the eigenlines on every fixed positive real-part line span a strongly dense subspace. -/
theorem infiniteEigendistributions_dense_span (w : InfinitePlace F) (σ : ℝ) (hσ : 0 < σ) :
    Dense (Submodule.span ℂ {T : D(ℬ(w.Completion)) |
      ∃ χ : PontryaginDual (w.Completion)ˣ, T ∈ schwartzBruhatEigendistributions
          (quasiCharacterNormTwist (infiniteModule(w)) (continuous_infiniteLocalModule w)
            ((circleToComplex).comp χ) σ)} :
        Set D(ℬ(w.Completion))) := by
  let K := w.Completion
  have htwo : 1 < ‖(2 : K)‖ := by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) (2 : K), map_ofNat]
    norm_num
  let : NontriviallyNormedField K := ⟨⟨2, htwo⟩⟩
  let : SecondCountableTopology K :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : MeasurableSpace K := borel _
  let : BorelSpace K := ⟨rfl⟩
  let : BorelSpace Kˣ := borelSpace_units_of_continuousInv₀ _
  let μ := infiniteLocalMultiplicativeTamagawaMeasure F w
  let : μ.IsHaarMeasure := infiniteLocalMultiplicativeTamagawaMeasure_haar F w
  let E := ℬ(K)
  let : T2Space E := schwartzBruhat_t2
  let : MontelSpace ℂ E := schwartzBruhat_montel
  let : PolynormableSpace ℂ (StrongDual ℂ E) :=
    (schwartzBruhat_strongDual_nuclear.{0,_} (G := Multiplicative K)).2.1
  let c (χ : PontryaginDual Kˣ) := quasiCharacterNormTwist (infiniteModule(w))
    (continuous_infiniteLocalModule w) ((circleToComplex).comp χ) (σ : ℂ)
  let I := {T : StrongDual ℂ E // ∃ χ : PontryaginDual Kˣ, T ∈ schwartzBruhatEigendistributions (c χ)}
  have hi : Set.range (fun T : I ↦ T.val) =
      {T : StrongDual ℂ E | ∃ χ : PontryaginDual Kˣ, T ∈ schwartzBruhatEigendistributions (c χ)} :=
    Subtype.range_coe_subtype
  change Dense (Submodule.span ℂ {T : StrongDual ℂ E |
    ∃ χ : PontryaginDual Kˣ, T ∈ schwartzBruhatEigendistributions (c χ)} : Set (StrongDual ℂ E))
  rw [← hi]
  apply infiniteEigendistributions_dense_span_of_separating (fun T : I ↦ T.val)
  intro f hf
  let θ : C(Kˣ, ℂ) := ⟨fun u ↦ f (Multiplicative.ofAdd u.val),
    (schwartzBruhat_continuous f).comp (continuous_ofAdd.comp Units.continuous_val)⟩
  have hσ' : 0 < (σ : ℂ).re := hσ
  have hθ : θ = 0 := by
    refine eq_zero_of_weighted_integrals μ θ (c 1)
      (infiniteLocalIdelicZetaIntegral_integrable w f 1 hσ') fun χ ↦ ?_
    have hZzero := infiniteEigendistributions_fixedLine_zeta w f χ hσ'
      (fun T hT ↦ hf ⟨T, χ, hT⟩)
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans
      ((infiniteLocalIdelicZFunction_eq_integral w f χ hσ').symm.trans hZzero)
    change f (Multiplicative.ofAdd g.val) * (1 * _ ^ (σ : ℂ)) * (χ g : ℂ) =
      f (Multiplicative.ofAdd g.val) * ((χ g : ℂ) * _ ^ (σ : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  have he : (fun x : K ↦ f (Multiplicative.ofAdd x)) = fun _ ↦ 0 := by
    apply Continuous.ext_on (dense_compl_singleton (0 : K))
      ((schwartzBruhat_continuous f).comp continuous_ofAdd) continuous_const
    intro x hx
    exact DFunLike.congr_fun hθ (Units.mk0 x hx)
  apply Subtype.ext
  exact funext fun x ↦ congrFun he x.toAdd

/-- Normalized compact averaging on tests induces a projection on functionals with
prescribed weight. Both action conventions are recorded explicitly. -/
private theorem finiteEigendistributions_component_closedSpan_projection
    {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℂ E]
    [SeparatingDual ℂ E]
    (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
    (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2)
    (ω : PontryaginDual G) :
    ∃ P : E →L[ℂ] E,
      (∀ g x, P (ρ g x) = (ω g : ℂ) • P x) ∧
      (∀ g x, ρ g (P x) = (ω g : ℂ) • P x) ∧
      ∀ T : StrongDual ℂ E, (∀ g x, T (ρ g x) = (ω g : ℂ) * T x) → T.comp P = T := by
  let A (g : G) := star (ω g : ℂ) • ρ g
  have hA : Continuous (fun p : G × E ↦ A p.1 p.2) :=
    (show Continuous (fun p : G × E ↦ star (ω p.1 : ℂ)) from by fun_prop).smul hρ
  obtain ⟨P, hP, -⟩ := existsUnique_pettisIntegral_continuousFamily μ isCompact_univ
    (MeasureTheory.ae_of_all _ fun _ ↦ Set.mem_univ _) A hA
  have hp : IsPettisIsotypicAverageOn μ univ ρ ω P := by
    simpa only [IsPettisIsotypicAverageOn, MeasureTheory.Measure.restrict_univ, A, smul_apply] using hP
  have hleft (g : G) (x : E) : ρ g (P x) = (ω g : ℂ) • P x :=
    (mem_actionIsotype ρ ω _).mp (compactActionAverage_mem_isotype μ ρ ω P hp x) g
  have hcomm (g : G) (x : E) : P (ρ g x) = ρ g (P x) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro T
    rw [compactActionAverage_dual_apply μ ρ ω P hp]
    have h := compactActionAverage_dual_apply μ ρ ω P hp x (T.comp (ρ g))
    refine Eq.trans ?_ h.symm
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with k
    change star (ω k : ℂ) * T (ρ k (ρ g x)) = star (ω k : ℂ) * T (ρ g (ρ k x))
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm k g, map_mul, mul_apply_eq_comp]
  let m : ℂ := μ.real univ
  have hm : m ≠ 0 := by
    change (μ.real univ : ℂ) ≠ 0
    exact_mod_cast (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  refine ⟨m⁻¹ • P, ?_, ?_, ?_⟩
  · intro g x
    change m⁻¹ • P (ρ g x) = (ω g : ℂ) • (m⁻¹ • P x)
    rw [hcomm, hleft, smul_comm]
  · intro g x
    change ρ g (m⁻¹ • P x) = (ω g : ℂ) • (m⁻¹ • P x)
    rw [map_smul, hleft, smul_comm]
  · intro T hT
    ext x
    have hfix : T (P x) = m * T x := by
      rw [compactActionAverage_dual_apply μ ρ ω P hp]
      simp [hT, ← Circle.coe_inv_eq_conj, m, Complex.real_smul]
    change T (m⁻¹ • P x) = T x
    rw [map_smul, hfix, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

/-- A continuous projection carries a dense generating family to a dense family
in its closed fixed subspace. -/
private theorem finiteEigendistributions_component_closedSpan_image
    {D : Type*} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
    (A B : Set D) (R : Submodule ℂ D) (Q : D →L[ℂ] D)
    (hd : Dense (Submodule.span ℂ A : Set D)) (hR : IsClosed (R : Set D))
    (hB : B ⊆ R) (hQ : ∀ T ∈ A, Q T ∈ Submodule.span ℂ B)
    (hfix : ∀ T ∈ R, Q T = T) :
    closure (Submodule.span ℂ B : Set D) = R := by
  have hm : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap Q.toLinearMap :=
    Submodule.span_le.mpr hQ
  have hrange : Set.range Q ⊆ closure (Submodule.span ℂ B : Set D) :=
    (Q.continuous.range_subset_closure_image_dense hd).trans
      (closure_mono (by rintro _ ⟨T, hT, rfl⟩; exact hm hT))
  refine subset_antisymm (closure_minimal (Submodule.span_le.mpr hB) hR) ?_
  intro T hT
  exact (hfix T hT) ▸ hrange (Set.mem_range_self T)

/-- Applying the test projection to a dense eigenfamily selects exactly the
weights with the prescribed restriction to the subgroup. -/
private theorem eigendistributions_component_of_dense_family
    {H E I : Type*} [CommGroup H] [TopologicalSpace H]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (ρ : H →* (E →L[ℂ] E)) (N : Subgroup H) (η : PontryaginDual N)
    (P : E →L[ℂ] E)
    (hleft : ∀ (g : N) (x : E), ρ g.val (P x) = (η g : ℂ) • P x)
    (hfix : ∀ T : StrongDual ℂ E,
      (∀ (g : N) (x : E), T (ρ g.val x) = (η g : ℂ) * T x) → T.comp P = T)
    (c : I → QuasiCharacter H)
    (hd : Dense (Submodule.span ℂ {T : StrongDual ℂ E | ∃ i : I,
      ∀ (g : H) (x : E), T (ρ g x) = c i g * T x} : Set (StrongDual ℂ E))) :
    closure (Submodule.span ℂ {T : StrongDual ℂ E | ∃ i : I,
      (∀ g : N, c i g.val = (η g : ℂ)) ∧
      (∀ (g : H) (x : E), T (ρ g x) = c i g * T x)} : Set (StrongDual ℂ E)) =
      {T | ∀ (g : N) (x : E), T (ρ g.val x) = (η g : ℂ) * T x} := by
  classical
  let D := StrongDual ℂ E
  let Q : D →L[ℂ] D := ContinuousLinearMap.precomp ℂ P
  let R : Submodule ℂ D :=
    { carrier := {T | ∀ g : N, ∀ f : E, T (ρ g.val f) = (η g : ℂ) * T f}
      zero_mem' := by simp
      add_mem' := by
        intro T U hT hU g f
        change T (ρ g.val f) + U (ρ g.val f) = (η g : ℂ) * (T f + U f)
        rw [hT, hU, mul_add]
      smul_mem' := by
        intro a T hT g f
        change a * T (ρ g.val f) = (η g : ℂ) * (a * T f)
        rw [hT, mul_left_comm] }
  have hR : IsClosed (R : Set D) := by
    change IsClosed {T : D | ∀ g : N, ∀ f : E, T (ρ g.val f) = (η g : ℂ) * T f}
    simp only [ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun f ↦ isClosed_eq
      (continuous_eval_const (ρ g.val f)) (continuous_const.mul (continuous_eval_const f))
  let A := {T : D | ∃ i : I, ∀ g : H, ∀ x : E, T (ρ g x) = c i g * T x}
  let B := {T : D | ∃ i : I,
    (∀ g : N, c i g.val = (η g : ℂ)) ∧ (∀ g : H, ∀ x : E, T (ρ g x) = c i g * T x)}
  have hB : B ⊆ R := by
    rintro T ⟨i, hc, hT⟩ g f
    exact (hT g.val f).trans (congrArg (· * T f) (hc g))
  have hQ : ∀ T ∈ A, Q T ∈ Submodule.span ℂ B := by
    rintro T ⟨i, hT⟩
    by_cases hc : ∀ g : N, c i g.val = (η g : ℂ)
    · have he : Q T = T := hfix T (hB ⟨i, hc, hT⟩)
      rw [he]
      exact Submodule.subset_span ⟨i, hc, hT⟩
    · push Not at hc
      obtain ⟨g, hg⟩ := hc
      have he : Q T = 0 := by
        ext f
        have hv := hT g.val (P f)
        change T (ρ g.val (P f)) = c i g.val * T (P f) at hv
        rw [hleft, map_smul, smul_eq_mul] at hv
        have hz : (c i g.val - (η g : ℂ)) * T (P f) = 0 := by
          rw [sub_mul, ← hv, sub_self]
        exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hg)
      rw [he]
      exact Submodule.zero_mem _
  change closure (Submodule.span ℂ B : Set D) = (R : Set D)
  exact finiteEigendistributions_component_closedSpan_image A B R Q
    hd hR hB hQ (fun T hT ↦ hfix T hT)

/-- Applying the test projection to a dense eigenfamily selects exactly the
weights with the prescribed restriction to the subgroup. -/
private theorem finiteEigendistributions_component_closedSpan_eigenprojection
    {H E : Type*} [CommGroup H] [TopologicalSpace H]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (ρ : H →* (E →L[ℂ] E)) (N : Subgroup H) (η : PontryaginDual N)
    (P : E →L[ℂ] E)
    (hleft : ∀ (g : N) (x : E), ρ g.val (P x) = (η g : ℂ) • P x)
    (hfix : ∀ T : StrongDual ℂ E,
      (∀ (g : N) (x : E), T (ρ g.val x) = (η g : ℂ) * T x) → T.comp P = T)
    (hd : Dense (Submodule.span ℂ {T : StrongDual ℂ E | ∃ c : QuasiCharacter H,
      ∀ (g : H) (x : E), T (ρ g x) = c g * T x} : Set (StrongDual ℂ E))) :
    closure (Submodule.span ℂ {T : StrongDual ℂ E | ∃ c : QuasiCharacter H,
      (∀ g : N, c g.val = (η g : ℂ)) ∧
      (∀ (g : H) (x : E), T (ρ g x) = c g * T x)} : Set (StrongDual ℂ E)) =
      {T | ∀ (g : N) (x : E), T (ρ g.val x) = (η g : ℂ) * T x} := by
  exact eigendistributions_component_of_dense_family ρ N η P hleft hfix id hd


/-- The compact norm kernel acts on tests with a continuous isotypic projection. -/
private theorem finiteEigendistributions_component_closedSpan_projector
    (v : HeightOneSpectrum (𝓞 F))
    (ω : PontryaginDual (finiteModule(v)).ker) :
    ∃ (ρ : (v.adicCompletion F)ˣ →* (ℬ(v.adicCompletion F) →L[ℂ] ℬ(v.adicCompletion F)))
      (P : ℬ(v.adicCompletion F) →L[ℂ] ℬ(v.adicCompletion F)),
      (∀ g f, ρ g f = schwartzBruhatUnitTranslate g f) ∧
      (∀ (g : (finiteModule(v)).ker) (f : ℬ(v.adicCompletion F)),
        ρ g.val (P f) = (ω g : ℂ) • P f) ∧
      ∀ T : D(ℬ(v.adicCompletion F)),
        (∀ (g : (finiteModule(v)).ker) (f : ℬ(v.adicCompletion F)),
          T (ρ g.val f) = (ω g : ℂ) * T f) →
          T.comp P = T := by
  with_reducible_and_instances
    classical
    let K := v.adicCompletion F
    let H := Kˣ
    let E := ℬ(K)
    let N := (finiteModule(v)).ker
    let : ProperSpace K := properSpace_adicCompletion v
    have hp : IsProperMap (finiteModule(v)) := by
      simpa only [pow_one] using (isProperMap_units_nnNorm_pow (K := K) 1 one_ne_zero)
    have hc : IsCompact (N : Set H) := by
      simpa only [N, MonoidHom.coe_ker] using hp.isCompact_preimage (isCompact_singleton (x := (1 : ℝ≥0ˣ)))
    let : CompactSpace N := isCompact_iff_compactSpace.mp hc
    let : MeasurableSpace N := borel _
    let : BorelSpace N := ⟨rfl⟩
    let : T2Space E := schwartzBruhat_t2
    let : BarrelledSpace ℂ E := schwartzBruhat_barrelled
    let : CompleteSpace E := schwartzBruhat_complete
    let : Module ℝ E := Module.restrictScalars ℝ ℂ E
    let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
    let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
    let : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
    let ρ : H →* (E →L[ℂ] E) :=
      { toFun := fun g ↦ ⟨unitTranslateEnd g, by with_unfolding_all exact continuous_unitTranslate g⟩
        map_one' := by
          apply ContinuousLinearMap.ext
          intro f
          with_unfolding_all
            change unitTranslateEnd (1 : H) f = f
            rw [map_one]
            rfl
        map_mul' := fun g h ↦ by
          apply ContinuousLinearMap.ext
          intro f
          with_unfolding_all
            change unitTranslateEnd (g * h) f = unitTranslateEnd g (unitTranslateEnd h f)
            rw [map_mul]
            rfl }
    have hρ : Continuous (fun p : H × E ↦ ρ p.1 p.2) :=
      continuous_family_of_orbits (fun g ↦ ρ g)
        (fun f ↦ by with_unfolding_all exact
          (finiteTest_translate_locallyConstant v f).continuous)
    let ρN := ρ.comp N.subtype
    have hρN : Continuous (fun p : N × E ↦ ρN p.1 p.2) :=
      hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    let η : PontryaginDual N := ω
    let μ := MeasureTheory.Measure.haar (G := N)
    obtain ⟨P, -, hleft, hfix⟩ :=
      finiteEigendistributions_component_closedSpan_projection μ ρN hρN η
    with_unfolding_all exact ⟨ρ, P, fun _ _ ↦ rfl, hleft, hfix⟩

/-- Paper: Proposition 4.5.3.1, p. 234.
At a finite place the closed span of eigendistributions with prescribed norm-one
restriction is the corresponding homogeneous subspace of the strong dual.
The character specifies the action of the local norm kernel. -/
theorem finiteEigendistributions_component_closedSpan_allWeights (v : HeightOneSpectrum (𝓞 F))
    (ω : PontryaginDual (finiteModule(v)).ker) :
    closure (Submodule.span ℂ {T : D(ℬ(v.adicCompletion F)) |
      ∃ c : QuasiCharacter (v.adicCompletion F)ˣ,
        (∀ u : (finiteModule(v)).ker, c u.val = (ω u : ℂ)) ∧
          T ∈ schwartzBruhatEigendistributions c} : Set D(ℬ(v.adicCompletion F))) =
      {T | ∀ (u : (finiteModule(v)).ker) (f : ℬ(v.adicCompletion F)),
        T (schwartzBruhatUnitTranslate u.val f) = (ω u : ℂ) * T f} := by
  obtain ⟨ρ, P, hρ, hleft, hfix⟩ := finiteEigendistributions_component_closedSpan_projector v ω
  have hm (c : QuasiCharacter (v.adicCompletion F)ˣ) (T : D(ℬ(v.adicCompletion F))) :
      T ∈ schwartzBruhatEigendistributions c ↔
        ∀ g f, T (schwartzBruhatUnitTranslate g f) = c g * T f := Iff.rfl
  have hd := finiteEigendistributions_dense_span_allWeights v
  rw [show {T : D(ℬ(v.adicCompletion F)) | ∃ c : QuasiCharacter (v.adicCompletion F)ˣ,
    T ∈ schwartzBruhatEigendistributions c} =
      {T | ∃ c : QuasiCharacter (v.adicCompletion F)ˣ, ∀ g f, T (ρ g f) = c g * T f} by
    simp only [hm, hρ]] at hd
  simpa only [hm, hρ] using finiteEigendistributions_component_closedSpan_eigenprojection
    ρ _ ω P hleft hfix hd

/-- Paper: Proposition 4.5.3.1, p. 234.
Matching unitary twists on the prescribed line generate the whole subspace of the given compact type. -/
theorem finiteEigendistributions_component_closedSpan (v : HeightOneSpectrum (𝓞 F))
    (ω : PontryaginDual (finiteModule(v)).ker) (σ : ℝ) (hσ : 0 < σ) :
    closure (Submodule.span ℂ {T : D(ℬ(v.adicCompletion F)) |
      ∃ χ : PontryaginDual (v.adicCompletion F)ˣ,
        (∀ u : (finiteModule(v)).ker, χ u.val = ω u) ∧
          T ∈ schwartzBruhatEigendistributions
          (quasiCharacterNormTwist (finiteModule(v)) (continuous_finiteLocalModule v)
            ((circleToComplex).comp χ) σ)} : Set D(ℬ(v.adicCompletion F))) =
      {T | ∀ (u : (finiteModule(v)).ker) (f : ℬ(v.adicCompletion F)),
        T (schwartzBruhatUnitTranslate u.val f) = (ω u : ℂ) * T f} := by
  obtain ⟨ρ, P, hρ, hleft, hfix⟩ := finiteEigendistributions_component_closedSpan_projector v ω
  let c (χ : PontryaginDual (v.adicCompletion F)ˣ) :=
    quasiCharacterNormTwist (finiteModule(v)) (continuous_finiteLocalModule v)
      ((circleToComplex).comp χ) (σ : ℂ)
  have hc (χ : PontryaginDual (v.adicCompletion F)ˣ) :
      (∀ g : (finiteModule(v)).ker, c χ g.val = (ω g : ℂ)) ↔
        (∀ g : (finiteModule(v)).ker, χ g.val = ω g) := by
    constructor
    · intro h g
      apply Circle.ext
      exact (normOneRestriction_unitaryChart (finiteModule(v)) (continuous_finiteLocalModule v)
        χ σ g).symm.trans (h g)
    · intro h g
      exact (normOneRestriction_unitaryChart (finiteModule(v)) (continuous_finiteLocalModule v)
        χ σ g).trans (congrArg (fun x : Circle ↦ (x : ℂ)) (h g))
  have hm (c : QuasiCharacter (v.adicCompletion F)ˣ) (T : D(ℬ(v.adicCompletion F))) :
      T ∈ schwartzBruhatEigendistributions c ↔
        ∀ g f, T (schwartzBruhatUnitTranslate g f) = c g * T f := Iff.rfl
  have hd : Dense (Submodule.span ℂ {T : D(ℬ(v.adicCompletion F)) |
      ∃ χ : PontryaginDual (v.adicCompletion F)ˣ, ∀ g f, T (ρ g f) = c χ g * T f} :
        Set D(ℬ(v.adicCompletion F))) := by
    simpa only [hm, hρ, c] using finiteEigendistributions_dense_span v σ hσ
  simpa only [hm, hc, hρ, c] using eigendistributions_component_of_dense_family ρ _ ω P hleft hfix c hd

/-- A surjective continuous Schwartz parametrization transfers continuity of
linear-change-of-variables orbits to Schwartz–Bruhat tests. -/
private theorem infiniteEigendistributions_component_closedSpan_orbits_coordinates
    {R V G : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [NormedCommRing V] [NormedAlgebra ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace G] [WeaklyLocallyCompactSpace G]
    (M : R ≃+* V) (hM : Continuous M)
    (Φ : SchwartzMap V ℂ →L[ℂ] SchwartzBruhat (Multiplicative R)) (hsurj : Surjective Φ)
    (hΦ : ∀ f x, Φ f (Multiplicative.ofAdd x) = f (M x))
    (g : G → Rˣ) (hg : Continuous g) (f : SchwartzBruhat (Multiplicative R)) :
    Continuous fun t ↦ schwartzBruhatUnitTranslate (g t) f := by
  obtain ⟨φ, rfl⟩ := hsurj f
  let u (t : G) := Units.map M.toMonoidHom (g t)
  let A (t : G) : V ≃L[ℝ] V := mulUnitLinearEquiv (u t)⁻¹
  have hA : Continuous fun t ↦ (A t).toContinuousLinearMap :=
    (ContinuousLinearMap.mul ℝ V).continuous.comp (hM.comp (Units.continuous_coe_inv.comp hg))
  have hB : Continuous fun t ↦ (A t).symm.toContinuousLinearMap :=
    (ContinuousLinearMap.mul ℝ V).continuous.comp (hM.comp (Units.continuous_val.comp hg))
  let : MontelSpace ℂ (SchwartzMap V ℂ) := finiteDimensional_schwartz_montel
  refine (Φ.continuous.comp (continuous_schwartz_comp_family A hA hB φ)).congr ?_
  intro t
  apply Subtype.ext
  funext x
  refine (hΦ _ x.toAdd).trans ?_
  exact (congrArg φ (M.map_mul (g t).inv x.toAdd).symm).trans
    (hΦ φ ((g t).inv * x.toAdd)).symm

/-- Real and complex Schwartz coordinates give continuous unit-translation
orbits at every infinite place. -/
private theorem infiniteEigendistributions_component_closedSpan_orbits
    (w : InfinitePlace F) (f : ℬ(w.Completion)) :
    Continuous fun g : w.Completionˣ ↦ schwartzBruhatUnitTranslate g f := by
  by_cases hw : w.IsReal
  · obtain ⟨Φ, hΦ, hval⟩ := realSchwartzBruhat_surjective w hw
    exact infiniteEigendistributions_component_closedSpan_orbits_coordinates
      (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).continuous Φ hΦ hval
      id continuous_id f
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    obtain ⟨Φ, hΦ, hval⟩ := complexSchwartzBruhat_surjective w hc
    exact infiniteEigendistributions_component_closedSpan_orbits_coordinates
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc)
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).continuous Φ hΦ hval
      id continuous_id f

/-- Normalized compact averaging on tests induces a projection on functionals with
prescribed weight. Both action conventions are recorded explicitly. -/
private theorem infiniteEigendistributions_component_closedSpan_projection
    {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [QuasiCompleteSpace ℂ E]
    [SeparatingDual ℂ E]
    (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
    (ρ : G →* (E →L[ℂ] E)) (hρ : Continuous fun p : G × E ↦ ρ p.1 p.2)
    (ω : PontryaginDual G) :
    ∃ P : E →L[ℂ] E,
      (∀ g x, P (ρ g x) = (ω g : ℂ) • P x) ∧
      (∀ g x, ρ g (P x) = (ω g : ℂ) • P x) ∧
      ∀ T : StrongDual ℂ E, (∀ g x, T (ρ g x) = (ω g : ℂ) * T x) → T.comp P = T := by
  let A (g : G) := star (ω g : ℂ) • ρ g
  have hA : Continuous (fun p : G × E ↦ A p.1 p.2) :=
    (show Continuous (fun p : G × E ↦ star (ω p.1 : ℂ)) from by fun_prop).smul hρ
  obtain ⟨P, hP, -⟩ := existsUnique_pettisIntegral_continuousFamily μ isCompact_univ
    (MeasureTheory.ae_of_all _ fun _ ↦ Set.mem_univ _) A hA
  have hp : IsPettisIsotypicAverageOn μ univ ρ ω P := by
    simpa only [IsPettisIsotypicAverageOn, MeasureTheory.Measure.restrict_univ, A, smul_apply] using hP
  have hleft (g : G) (x : E) : ρ g (P x) = (ω g : ℂ) • P x :=
    (mem_actionIsotype ρ ω _).mp (compactActionAverage_mem_isotype μ ρ ω P hp x) g
  have hcomm (g : G) (x : E) : P (ρ g x) = ρ g (P x) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro T
    rw [compactActionAverage_dual_apply μ ρ ω P hp]
    have h := compactActionAverage_dual_apply μ ρ ω P hp x (T.comp (ρ g))
    refine Eq.trans ?_ h.symm
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with k
    change star (ω k : ℂ) * T (ρ k (ρ g x)) = star (ω k : ℂ) * T (ρ g (ρ k x))
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm k g, map_mul, mul_apply_eq_comp]
  let m : ℂ := μ.real univ
  have hm : m ≠ 0 := by
    change (μ.real univ : ℂ) ≠ 0
    exact_mod_cast (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  refine ⟨m⁻¹ • P, ?_, ?_, ?_⟩
  · intro g x
    change m⁻¹ • P (ρ g x) = (ω g : ℂ) • (m⁻¹ • P x)
    rw [hcomm, hleft, smul_comm]
  · intro g x
    change ρ g (m⁻¹ • P x) = (ω g : ℂ) • (m⁻¹ • P x)
    rw [map_smul, hleft, smul_comm]
  · intro T hT
    ext x
    have hfix : T (P x) = m * T x := by
      rw [compactActionAverage_dual_apply μ ρ ω P hp]
      simp [hT, ← Circle.coe_inv_eq_conj, m, Complex.real_smul]
    change T (m⁻¹ • P x) = T x
    rw [map_smul, hfix, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

/-- A continuous projection carries a dense generating family to a dense family
in its closed fixed subspace. -/
private theorem infiniteEigendistributions_component_closedSpan_image
    {D : Type*} [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
    (A B : Set D) (R : Submodule ℂ D) (Q : D →L[ℂ] D)
    (hd : Dense (Submodule.span ℂ A : Set D)) (hR : IsClosed (R : Set D))
    (hB : B ⊆ R) (hQ : ∀ T ∈ A, Q T ∈ Submodule.span ℂ B)
    (hfix : ∀ T ∈ R, Q T = T) :
    closure (Submodule.span ℂ B : Set D) = R := by
  have hm : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap Q.toLinearMap :=
    Submodule.span_le.mpr hQ
  have hrange : Set.range Q ⊆ closure (Submodule.span ℂ B : Set D) :=
    (Q.continuous.range_subset_closure_image_dense hd).trans
      (closure_mono (by rintro _ ⟨T, hT, rfl⟩; exact hm hT))
  refine subset_antisymm (closure_minimal (Submodule.span_le.mpr hB) hR) ?_
  intro T hT
  exact (hfix T hT) ▸ hrange (Set.mem_range_self T)

/-- Applying the test projection to a dense eigenfamily selects exactly the
weights with the prescribed restriction to the subgroup. -/
private theorem infiniteEigendistributions_component_closedSpan_eigenprojection
    {H E : Type*} [CommGroup H] [TopologicalSpace H]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (ρ : H →* (E →L[ℂ] E)) (N : Subgroup H) (η : PontryaginDual N)
    (P : E →L[ℂ] E)
    (hleft : ∀ (g : N) (x : E), ρ g.val (P x) = (η g : ℂ) • P x)
    (hfix : ∀ T : StrongDual ℂ E,
      (∀ (g : N) (x : E), T (ρ g.val x) = (η g : ℂ) * T x) → T.comp P = T)
    (hd : Dense (Submodule.span ℂ {T : StrongDual ℂ E | ∃ c : QuasiCharacter H,
      ∀ (g : H) (x : E), T (ρ g x) = c g * T x} : Set (StrongDual ℂ E))) :
    closure (Submodule.span ℂ {T : StrongDual ℂ E | ∃ c : QuasiCharacter H,
      (∀ g : N, c g.val = (η g : ℂ)) ∧
      (∀ (g : H) (x : E), T (ρ g x) = c g * T x)} : Set (StrongDual ℂ E)) =
      {T | ∀ (g : N) (x : E), T (ρ g.val x) = (η g : ℂ) * T x} := by
  classical
  let D := StrongDual ℂ E
  let Q : D →L[ℂ] D := ContinuousLinearMap.precomp ℂ P
  let R : Submodule ℂ D :=
    { carrier := {T | ∀ g : N, ∀ f : E, T (ρ g.val f) = (η g : ℂ) * T f}
      zero_mem' := by simp
      add_mem' := by
        intro T U hT hU g f
        change T (ρ g.val f) + U (ρ g.val f) = (η g : ℂ) * (T f + U f)
        rw [hT, hU, mul_add]
      smul_mem' := by
        intro a T hT g f
        change a * T (ρ g.val f) = (η g : ℂ) * (a * T f)
        rw [hT, mul_left_comm] }
  have hR : IsClosed (R : Set D) := by
    change IsClosed {T : D | ∀ g : N, ∀ f : E, T (ρ g.val f) = (η g : ℂ) * T f}
    simp only [ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun f ↦ isClosed_eq
      (continuous_eval_const (ρ g.val f)) (continuous_const.mul (continuous_eval_const f))
  let A := {T : D | ∃ c : QuasiCharacter H, ∀ g : H, ∀ x : E, T (ρ g x) = c g * T x}
  let B := {T : D | ∃ c : QuasiCharacter H,
    (∀ g : N, c g.val = (η g : ℂ)) ∧ (∀ g : H, ∀ x : E, T (ρ g x) = c g * T x)}
  have hB : B ⊆ R := by
    rintro T ⟨c, hc, hT⟩ g f
    exact (hT g.val f).trans (congrArg (· * T f) (hc g))
  have hQ : ∀ T ∈ A, Q T ∈ Submodule.span ℂ B := by
    rintro T ⟨c, hT⟩
    by_cases hc : ∀ g : N, c g.val = (η g : ℂ)
    · have he : Q T = T := hfix T (hB ⟨c, hc, hT⟩)
      rw [he]
      exact Submodule.subset_span ⟨c, hc, hT⟩
    · push Not at hc
      obtain ⟨g, hg⟩ := hc
      have he : Q T = 0 := by
        ext f
        have hv := hT g.val (P f)
        change T (ρ g.val (P f)) = c g.val * T (P f) at hv
        rw [hleft, map_smul, smul_eq_mul] at hv
        have hz : (c g.val - (η g : ℂ)) * T (P f) = 0 := by
          rw [sub_mul, ← hv, sub_self]
        exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hg)
      rw [he]
      exact Submodule.zero_mem _
  change closure (Submodule.span ℂ B : Set D) = (R : Set D)
  exact infiniteEigendistributions_component_closedSpan_image A B R Q
    hd hR hB hQ (fun T hT ↦ hfix T hT)


/-- The compact norm kernel acts on tests with a continuous isotypic projection. -/
private theorem infiniteEigendistributions_component_closedSpan_projector
    (w : InfinitePlace F)
    (ω : PontryaginDual (infiniteModule(w)).ker) :
    ∃ (ρ : (w.Completion)ˣ →* (ℬ(w.Completion) →L[ℂ] ℬ(w.Completion)))
      (P : ℬ(w.Completion) →L[ℂ] ℬ(w.Completion)),
      (∀ g f, ρ g f = schwartzBruhatUnitTranslate g f) ∧
      (∀ (g : (infiniteModule(w)).ker) (f : ℬ(w.Completion)),
        ρ g.val (P f) = (ω g : ℂ) • P f) ∧
      ∀ T : D(ℬ(w.Completion)),
        (∀ (g : (infiniteModule(w)).ker) (f : ℬ(w.Completion)),
          T (ρ g.val f) = (ω g : ℂ) * T f) →
          T.comp P = T := by
  with_reducible_and_instances
    classical
    let K := w.Completion
    let H := Kˣ
    let E := ℬ(K)
    let N := (infiniteModule(w)).ker
    have htwo : 1 < ‖(2 : K)‖ := by
      rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) (2 : K), map_ofNat]
      norm_num
    let : NontriviallyNormedField K := ⟨⟨2, htwo⟩⟩
    let : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    have hp : IsProperMap (infiniteModule(w)) := by
      exact isProperMap_units_nnNorm_pow (K := K) w.mult w.mult_ne_zero
    have hc : IsCompact (N : Set H) := by
      simpa only [N, MonoidHom.coe_ker] using hp.isCompact_preimage (isCompact_singleton (x := (1 : ℝ≥0ˣ)))
    let : CompactSpace N := isCompact_iff_compactSpace.mp hc
    let : MeasurableSpace N := borel _
    let : BorelSpace N := ⟨rfl⟩
    let : T2Space E := schwartzBruhat_t2
    let : BarrelledSpace ℂ E := schwartzBruhat_barrelled
    let : CompleteSpace E := schwartzBruhat_complete
    let : Module ℝ E := Module.restrictScalars ℝ ℂ E
    let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
    let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
    let : SeparatingDual ℂ E := polynormableSpace_separatingDual ℂ E
    let ρ : H →* (E →L[ℂ] E) :=
      { toFun := fun g ↦ ⟨unitTranslateEnd g, by with_unfolding_all exact continuous_unitTranslate g⟩
        map_one' := by
          apply ContinuousLinearMap.ext
          intro f
          with_unfolding_all
            change unitTranslateEnd (1 : H) f = f
            rw [map_one]
            rfl
        map_mul' := fun g h ↦ by
          apply ContinuousLinearMap.ext
          intro f
          with_unfolding_all
            change unitTranslateEnd (g * h) f = unitTranslateEnd g (unitTranslateEnd h f)
            rw [map_mul]
            rfl }
    have hρ : Continuous (fun p : H × E ↦ ρ p.1 p.2) :=
      continuous_family_of_orbits (fun g ↦ ρ g)
        (fun f ↦ by with_unfolding_all exact
          infiniteEigendistributions_component_closedSpan_orbits w f)
    let ρN := ρ.comp N.subtype
    have hρN : Continuous (fun p : N × E ↦ ρN p.1 p.2) :=
      hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    let η : PontryaginDual N := ω
    let μ := MeasureTheory.Measure.haar (G := N)
    obtain ⟨P, -, hleft, hfix⟩ :=
      infiniteEigendistributions_component_closedSpan_projection μ ρN hρN η
    with_unfolding_all exact ⟨ρ, P, fun _ _ ↦ rfl, hleft, hfix⟩

/-- Paper: Proposition 4.5.3.1, p. 234.
At an infinite place the closed span of eigendistributions with prescribed norm-one
restriction is the corresponding homogeneous subspace of the strong dual.
The character specifies the action of the local norm kernel. -/
theorem infiniteEigendistributions_component_closedSpan_allWeights (w : InfinitePlace F)
    (ω : PontryaginDual (infiniteModule(w)).ker) :
    closure (Submodule.span ℂ {T : D(ℬ(w.Completion)) |
      ∃ c : QuasiCharacter w.Completionˣ,
        (∀ u : (infiniteModule(w)).ker, c u.val = (ω u : ℂ)) ∧
          T ∈ schwartzBruhatEigendistributions c} : Set D(ℬ(w.Completion))) =
      {T | ∀ (u : (infiniteModule(w)).ker) (f : ℬ(w.Completion)),
        T (schwartzBruhatUnitTranslate u.val f) = (ω u : ℂ) * T f} := by
  obtain ⟨ρ, P, hρ, hleft, hfix⟩ := infiniteEigendistributions_component_closedSpan_projector w ω
  have hm (c : QuasiCharacter w.Completionˣ) (T : D(ℬ(w.Completion))) :
      T ∈ schwartzBruhatEigendistributions c ↔
        ∀ g f, T (schwartzBruhatUnitTranslate g f) = c g * T f := Iff.rfl
  have hd := infiniteEigendistributions_dense_span_allWeights w
  rw [show {T : D(ℬ(w.Completion)) | ∃ c : QuasiCharacter w.Completionˣ,
    T ∈ schwartzBruhatEigendistributions c} =
      {T | ∃ c : QuasiCharacter w.Completionˣ, ∀ g f, T (ρ g f) = c g * T f} by
    simp only [hm, hρ]] at hd
  simpa only [hm, hρ] using infiniteEigendistributions_component_closedSpan_eigenprojection
    ρ _ ω P hleft hfix hd

/-- Paper: Proposition 4.5.3.1, p. 234.
Matching unitary twists on the prescribed line generate the whole subspace of the given compact type. -/
theorem infiniteEigendistributions_component_closedSpan (w : InfinitePlace F)
    (ω : PontryaginDual (infiniteModule(w)).ker) (σ : ℝ) (hσ : 0 < σ) :
    closure (Submodule.span ℂ {T : D(ℬ(w.Completion)) |
      ∃ χ : PontryaginDual (w.Completion)ˣ,
        (∀ u : (infiniteModule(w)).ker, χ u.val = ω u) ∧
          T ∈ schwartzBruhatEigendistributions
          (quasiCharacterNormTwist (infiniteModule(w)) (continuous_infiniteLocalModule w)
            ((circleToComplex).comp χ) σ)} : Set D(ℬ(w.Completion))) =
      {T | ∀ (u : (infiniteModule(w)).ker) (f : ℬ(w.Completion)),
        T (schwartzBruhatUnitTranslate u.val f) = (ω u : ℂ) * T f} := by
  obtain ⟨ρ, P, hρ, hleft, hfix⟩ := infiniteEigendistributions_component_closedSpan_projector w ω
  let c (χ : PontryaginDual (w.Completion)ˣ) :=
    quasiCharacterNormTwist (infiniteModule(w)) (continuous_infiniteLocalModule w)
      ((circleToComplex).comp χ) (σ : ℂ)
  have hc (χ : PontryaginDual (w.Completion)ˣ) :
      (∀ g : (infiniteModule(w)).ker, c χ g.val = (ω g : ℂ)) ↔
        (∀ g : (infiniteModule(w)).ker, χ g.val = ω g) := by
    constructor
    · intro h g
      apply Circle.ext
      exact (normOneRestriction_unitaryChart (infiniteModule(w)) (continuous_infiniteLocalModule w)
        χ σ g).symm.trans (h g)
    · intro h g
      exact (normOneRestriction_unitaryChart (infiniteModule(w)) (continuous_infiniteLocalModule w)
        χ σ g).trans (congrArg (fun x : Circle ↦ (x : ℂ)) (h g))
  have hm (c : QuasiCharacter w.Completionˣ) (T : D(ℬ(w.Completion))) :
      T ∈ schwartzBruhatEigendistributions c ↔
        ∀ g f, T (schwartzBruhatUnitTranslate g f) = c g * T f := Iff.rfl
  have hd : Dense (Submodule.span ℂ {T : D(ℬ(w.Completion)) |
      ∃ χ : PontryaginDual (w.Completion)ˣ, ∀ g f, T (ρ g f) = c χ g * T f} :
        Set D(ℬ(w.Completion))) := by
    simpa only [hm, hρ, c] using infiniteEigendistributions_dense_span w σ hσ
  simpa only [hm, hc, hρ, c] using eigendistributions_component_of_dense_family ρ _ ω P hleft hfix c hd



end LocalGeneration

section StructureTheorem

/-- In a Montel space, a family with common kernel `K` generates the same strongly
closed subspace as the transpose of the quotient by `K`. -/
private theorem globalHomogeneousThetaTranspose_range_of_kernel
    {E I : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [MontelSpace ℂ E] [PolynormableSpace ℂ (StrongDual ℂ E)]
    (K : Submodule ℂ E) (T : I → StrongDual ℂ E)
    (hK : ∀ x, x ∈ K ↔ ∀ i, T i x = 0) :
    Set.range (ContinuousLinearMap.precomp
      (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ K.mkQL) =
      closure (Submodule.span ℂ (Set.range T) : Set (StrongDual ℂ E)) := by
  have hclosed : IsClosed (Set.range (ContinuousLinearMap.precomp
      (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ K.mkQL)) := isClosed_range_transpose_mkQL K
  rw [← hclosed.closure_eq]
  let D := StrongDual ℂ E
  let L : StrongDual ℂ (E ⧸ K) →L[ℂ] D := ContinuousLinearMap.precomp ℂ K.mkQL
  let W := Submodule.span ℂ (Set.range T)
  have hT (i : I) : T i ∈ L.toLinearMap.range := by
    refine ⟨K.liftQL (T i) (fun x hx ↦ (hK x).mp hx i), ?_⟩
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hW : W ≤ L.toLinearMap.range := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hT i)
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono hW)
  rintro _ ⟨l, rfl⟩
  by_contra hl
  let : Module ℝ D := Module.restrictScalars ℝ ℂ D
  let : IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D
  let : LocallyConvexSpace ℝ D := (PolynormableSpace.withSeminorms ℂ D).toLocallyConvexSpace
  obtain ⟨φ, hφ, hv⟩ := exists_dual_eq_zero_on_submodule_of_notMem W.topologicalClosure
    W.isClosed_topologicalClosure hl
  obtain ⟨x, rfl⟩ := surjective_strongBidual_eval φ
  have hx : x ∈ K := (hK x).mpr (fun i ↦ hv (T i)
    (W.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i))))
  have hq : K.mkQL x = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
  exact hφ (by change l (K.mkQL x) = 0; rw [hq, map_zero])

/-- Specialize the common-kernel criterion to the Montel space of adelic tests. -/
private theorem globalHomogeneousThetaTranspose_range_adelic {I : Type*}
    (K : Submodule ℂ ℬ(𝔸[F])) (T : I → D(ℬ(𝔸[F])))
    (hK : ∀ f, f ∈ K ↔ ∀ i, T i f = 0) :
    Set.range (pull(K)) = closure (Submodule.span ℂ (Set.range T) : Set D(ℬ(𝔸[F]))) := by
  let E := ℬ(𝔸[F])
  have hN : IsNuclearTVS.{0} E := (adeleSchwartz_nuclear (F := F)).2
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hN.2.1
  let : MontelSpace ℂ E := (adeleSchwartz_montel (F := F)).2.2
  have hD : IsNuclearTVS.{0} (StrongDual ℂ E) := (adeleSchwartz_strongDual_nuclear (F := F)).2
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hD.2.1
  with_reducible_and_instances
    exact globalHomogeneousThetaTranspose_range_of_kernel (E := E) K T hK

/-- In the convergence half-plane the global zeta function is the Gaussian zeta
factor times the globally normalized functional. -/
private theorem globalHomogeneousThetaTranspose_range_zeta
    (f : ℬ(𝔸[F])) (χ : PontryaginDual C𝔽) (z : ℂ) (hz : 1 < z.re) :
    globalIdelicZFunction f (ideleClassNormTwist χ z) = gaussianCompletedHeckeL_prev χ z *
      adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ z) f := by
  have he : adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ z) =
      (adelicEigendistribution_normalized_prev χ).choose z := by
    have hs := (existsUnique_adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ z)).exists.choose_spec
    exact ((adelicEigendistribution_normalized_prev χ).choose_spec.2.1 z _).mpr
      ⟨hs.1, hs.2 χ z rfl⟩
  rw [he, globalIdelicZFunction_eq_integral f (globalTwist_mem_rightHalf χ hz)]
  exact globalIntegral_normalized_ratio_prev χ hz f

/-- On a norm chart, the normalized functional vanishes on a test exactly when its
meromorphic zeta function vanishes identically. -/
private theorem globalHomogeneousThetaTranspose_range_chart_zero
    (f : ℬ(𝔸[F])) (χ : PontryaginDual C𝔽) :
    (∀ z, adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ z) f = 0) ↔
      ∀ z, globalIdelicZFunction f (ideleClassNormTwist χ z) = 0 := by
  constructor
  · intro hn
    have hz (z : ℂ) (hz : 1 < z.re) : globalIdelicZFunction f (ideleClassNormTwist χ z) = 0 := by
      rw [globalHomogeneousThetaTranspose_range_zeta f χ z hz, hn, mul_zero]
    exact fun z ↦ congrFun (eq_of_agree_rightHalf (globalIdelicZFunction_meromorphic f χ)
      (V := 0) (fun _ _ ↦ analyticAt_const.meromorphicNFAt) 1 hz) z
  · intro hz
    have hn (z : ℂ) (h : 1 < z.re) :
        adelicNormalizedEigendistribution_prev (ideleClassNormTwist χ z) f = 0 := by
      have he := (globalHomogeneousThetaTranspose_range_zeta f χ z h).symm.trans (hz z)
      exact (mul_eq_zero.mp he).resolve_left (normalizedGaussian_ne_zero_prev χ z h)
    have hpos : ∀ᶠ z : ℂ in 𝓝[≠] (2 : ℂ), 1 < z.re := nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (by norm_num))
    have ha := analytic_eval_normalized (adelicNormalizedEigendistribution_holomorphic_prev χ) f
    have hall := ha.eq_of_frequently_eq (z₀ := 2) analyticOnNhd_const
      (hpos.mono fun z hz ↦ hn z hz).frequently
    exact fun z ↦ congrFun hall z

/-- A split quotient has an embedded strong transpose; composing with an already
embedded transpose preserves this property. -/
private theorem globalHomogeneousThetaTranspose_isEmbedding_split
    {E X Y : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℂ X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (q : E →L[ℂ] X) (r : E →L[ℂ] Y) (S : Submodule ℂ X)
    (e : Y ≃L[ℂ] S) (P : X →L[ℂ] X) (c : ℂ) (hc : c ≠ 0)
    (hmem : ∀ x, P x ∈ S) (hfix : ∀ x : S, P x.val = c • x.val)
    (he : ∀ f, (e (r f) : X) = P (q f))
    (hq : IsEmbedding (fun l : StrongDual ℂ X ↦ l.comp q)) :
    IsEmbedding (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ r) := by
  let Q : X →L[ℂ] Y := e.symm.toContinuousLinearMap.comp (P.codRestrict S hmem)
  let J : Y →L[ℂ] X := c⁻¹ • (S.subtypeL.comp e.toContinuousLinearMap)
  have hQJ (y : Y) : Q (J y) = y := by
    apply e.injective
    apply Subtype.ext
    change (e (e.symm _)).val = (e y).val
    rw [e.apply_symm_apply]
    change P (c⁻¹ • (e y).val) = (e y).val
    rw [map_smul, hfix, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hQr (f : E) : Q (q f) = r f := by
    apply e.injective
    apply Subtype.ext
    exact (congrArg Subtype.val (e.apply_symm_apply _)).trans (he f).symm
  let A : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X := ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ Q
  let B : StrongDual ℂ X →L[ℂ] StrongDual ℂ Y := ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ J
  have hBA : (B : _ → _) ∘ A = id := by
    funext l
    ext y
    exact congrArg l (hQJ y)
  have hA : IsEmbedding A := IsEmbedding.of_comp A.continuous B.continuous
    (hBA ▸ IsEmbedding.id)
  have hr : (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ r : _ → _) =
      (ContinuousLinearMap.precomp (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ q : _ → _) ∘ A := by
    funext l
    ext f
    exact congrArg l (hQr f).symm
  rw [hr]
  exact hq.comp hA

/-- Bounded lifting for a quotient of a nuclear strict LF space gives a strong transpose embedding. -/
private theorem thetaTranspose_isEmbedding_of_strictLF {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (K : Submodule ℂ E)
    (hE : IsStrictLFSpace E) (hN : IsNuclearTVS.{0} E) (hK : IsClosed (K : Set E))
    (hQ : IsStrictLFSpace (E ⧸ K)) : IsEmbedding (fun l : StrongDual ℂ (E ⧸ K) ↦ l.comp K.mkQL) := by
  let := hN.1
  let := hQ.1
  obtain ⟨_, V, hV, hF, hex, ht⟩ := hE
  let j (n : ℕ) := (V n).subtypeL.codRestrict (V (n+1)) fun x ↦ hV n.le_succ x.property
  have hj (n : ℕ) : IsEmbedding (j n) :=
    IsEmbedding.of_comp (j n).continuous continuous_subtype_val IsEmbedding.subtypeVal
  have hlim : IsInjectiveLCLimit j (fun n ↦ (V n).subtypeL) := by
    refine ⟨fun _ ↦ Subtype.val_injective, fun _ ↦ rfl, fun x ↦ ?_, ht⟩
    obtain ⟨n, hn⟩ := hex x
    exact ⟨n, ⟨x, hn⟩, rfl⟩
  have hlift := (liftsBoundedSets_quotient_of_nuclear_strictLF hlim hj hF
    (fun n ↦ isNuclearTVS_submodule hN (V n)) K hK hQ (isNuclearTVS_quotient hN K)).1
  let R : StrongDual ℂ (E ⧸ K) →L[ℂ] StrongDual ℂ E := ContinuousLinearMap.precomp ℂ K.mkQL
  change IsEmbedding R
  constructor
  · apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
    refine le_antisymm (Filter.map_le_iff_le_comap.mp ?_) ?_
    · simpa only [Filter.Tendsto, map_zero] using R.continuous.tendsto 0
    · apply ContinuousLinearMap.hasBasis_nhds_zero.ge_iff.mpr
      rintro ⟨B, U⟩ ⟨hB, hU⟩
      obtain ⟨A, hA, hBA⟩ := hlift B hB
      refine Filter.mem_comap.mpr ⟨{l : StrongDual ℂ E | Set.MapsTo l A U},
        ContinuousLinearMap.eventually_nhds_zero_mapsTo hA hU, ?_⟩
      intro l hl b hb
      obtain ⟨a, ha, rfl⟩ := hBA hb
      exact hl ha
  · intro l m he
    ext x
    obtain ⟨a, rfl⟩ := K.mkQ_surjective x
    exact DFunLike.congr_fun he a

/-- The S-local quotient transpose is embedded by bounded lifting. -/
private theorem sLocalThetaTranspose_isEmbedding :
    IsEmbedding (fun l : D(SLocalAdelicThetaSpace F S) ↦ l.comp (Kₛ).mkQL) :=
  thetaTranspose_isEmbedding_of_strictLF _ (sAdeleSchwartz_strictLF F S)
    (sAdeleSchwartz_nuclear F S) sLocalAdelicTheta_ker_isClosed sLocalAdelicThetaSpace_strictLF

/-- Paper: Theorem 4.5.3.2(1), p. 235.
Pullback embeds the strong dual of the homogeneous quotient as a closed subspace. -/
theorem sLocalHomogeneousThetaTranspose_injective (ω : PontryaginDual (mₛ).ker) :
    IsClosedEmbedding (pull(Kₛω(ω))) := by
  let G := (mₛ).ker
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  let : T2Space Jₛ := inferInstanceAs (T2Space (_ ⧸ _))
  let : T2Space G := inferInstanceAs (T2Space ((mₛ).ker : Set Jₛ))
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let μ := sLocalNormOneQuotientMeasure F S
  let : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let X := SLocalAdelicThetaSpace F S
  let : T2Space X := (sLocalAdelicThetaSpace_t2_iff_isClosed (F := F) (S := S)).mpr
    sLocalAdelicTheta_ker_isClosed
  let : PolynormableSpace ℂ X := sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : Module ℝ X := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ _
  let : LocallyConvexSpace ℝ X := (PolynormableSpace.withSeminorms ℂ X).toLocallyConvexSpace
  let ρ := (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose
  let A := (existsUnique_sLocalThetaIsotypicAverage_prev (F := F) (S := S) ω).exists.choose
  have hA := (existsUnique_sLocalThetaIsotypicAverage_prev (F := F) (S := S) ω).exists.choose_spec
  obtain ⟨e, he⟩ := (sLocalThetaIsotypicAverage_equiv_prev (F := F) (S := S) ω).2
  have hm : (μ.real univ : ℂ) ≠ 0 := by
    exact_mod_cast (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  refine ⟨?_, isClosed_range_transpose_mkQL (Kₛω(ω))⟩
  with_reducible_and_instances
    exact globalHomogeneousThetaTranspose_isEmbedding_split
      (Kₛ).mkQL (Kₛω(ω)).mkQL (actionIsotype (ρ.comp (mₛ).ker.subtype) ω)
      e A (μ.real univ) hm
      (compactActionAverage_mem_isotype μ (ρ.comp (mₛ).ker.subtype) ω A hA)
      (fun x ↦ compactActionAverage_apply_isotype μ (ρ.comp (mₛ).ker.subtype) ω A hA x.property)
      (by simpa only [Submodule.mkQL_apply] using he)
      (sLocalThetaTranspose_isEmbedding (F := F) (S := S))

/-- S-local theta of a unit translate is theta at the inversely translated S-idele. -/
private theorem sLocalTheta_unitTranslate_apply (g x : Aₛˣ) (f : ℬ(Aₛ)) :
    sLocalAdelicTheta F S (schwartzBruhatUnitTranslate g f) x =
      sLocalAdelicTheta F S f (g⁻¹ * x) := by
  let d := (Units.map ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom).comp
    (Units.map (integralAdeleDiagonal F S).toMonoidHom)
  refine (sLocalAdelicTheta_apply F S (schwartzBruhatUnitTranslate g f) x).trans
    (Eq.trans ?_ (sLocalAdelicTheta_apply F S f (g⁻¹ * x)).symm)
  exact tsum_congr fun t ↦ congrArg (fun y ↦ f (Multiplicative.ofAdd y))
    (mul_left_comm g.inv (d t).val x.val)

/-- The S-local theta function on classes of a unit translate is the theta function on
classes at the inversely translated class. -/
private theorem sLocalThetaOnClasses_unitTranslate_apply (u : Aₛˣ) (f : ℬ(Aₛ)) (x : Jₛ) :
    sLocalAdelicThetaOnClasses F S (schwartzBruhatUnitTranslate u f) x =
      sLocalAdelicThetaOnClasses F S f ((QuotientGroup.mk u)⁻¹ * x) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 := sLocalAdelicThetaOnClasses_mk F S (schwartzBruhatUnitTranslate u f) x
  have h2 := sLocalAdelicThetaOnClasses_mk F S f (u⁻¹ * x)
  have h3 := sLocalTheta_unitTranslate_apply u x f
  have h4 : (QuotientGroup.mk (u⁻¹ * x) : Jₛ) = (QuotientGroup.mk u)⁻¹ * QuotientGroup.mk x := rfl
  with_reducible_and_instances
    exact (h1.trans (h3.trans h2.symm)).trans (congrArg (sLocalAdelicThetaOnClasses F S f) h4)

/-- The homogeneous S-local theta transform multiplies by `ω g` under a unit translate
representing `g`. -/
theorem sLocalHomogeneousTheta_unitTranslate (ω : PontryaginDual (mₛ).ker)
    (g : (mₛ).ker) (u : Aₛˣ) (hu : QuotientGroup.mk u = g.val) (f : ℬ(Aₛ)) :
    sLocalHomogeneousAdelicTheta F S ω (schwartzBruhatUnitTranslate u f) =
      (ω g : ℂ) • sLocalHomogeneousAdelicTheta F S ω f := by
  have := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  refine ContinuousMap.ext fun x ↦ ?_
  refine (sLocalHomogeneousAdelicTheta_apply ω _ x).trans (Eq.trans ?_
    ((sLocalHomogeneousAdelicTheta_homogeneous F S ω f g x).trans
      ((ContinuousMap.smul_apply (ω g : ℂ) (sLocalHomogeneousAdelicTheta F S ω f) x).trans
        (smul_eq_mul _ _)).symm))
  refine Eq.trans ?_ (sLocalHomogeneousAdelicTheta_apply ω f _).symm
  refine congrArg (MeasureTheory.integral _) (funext fun h ↦ ?_)
  refine congrArg (· * (ω h : ℂ)) ((sLocalThetaOnClasses_unitTranslate_apply u f _).trans ?_)
  rw [hu, mul_assoc]

/-- In a Montel space, a family with common kernel `K` generates the same strongly
closed subspace as the transpose of the quotient by `K`. -/
private theorem sLocalHomogeneousThetaTranspose_closure_range_of_kernel
    {E I : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [MontelSpace ℂ E] [PolynormableSpace ℂ (StrongDual ℂ E)]
    (K : Submodule ℂ E) (T : I → StrongDual ℂ E)
    (hK : ∀ x, x ∈ K ↔ ∀ i, T i x = 0) :
    closure (Set.range (ContinuousLinearMap.precomp
      (τ := RingHom.id ℂ) (ρ := RingHom.id ℂ) ℂ K.mkQL)) =
      closure (Submodule.span ℂ (Set.range T) : Set (StrongDual ℂ E)) := by
  let D := StrongDual ℂ E
  let L : StrongDual ℂ (E ⧸ K) →L[ℂ] D := ContinuousLinearMap.precomp ℂ K.mkQL
  let W := Submodule.span ℂ (Set.range T)
  have hT (i : I) : T i ∈ L.toLinearMap.range := by
    refine ⟨K.liftQL (T i) (fun x hx ↦ (hK x).mp hx i), ?_⟩
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have hW : W ≤ L.toLinearMap.range := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hT i)
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono hW)
  rintro _ ⟨l, rfl⟩
  by_contra hl
  let : Module ℝ D := Module.restrictScalars ℝ ℂ D
  let : IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D
  let : LocallyConvexSpace ℝ D := (PolynormableSpace.withSeminorms ℂ D).toLocallyConvexSpace
  obtain ⟨φ, hφ, hv⟩ := exists_dual_eq_zero_on_submodule_of_notMem W.topologicalClosure
    W.isClosed_topologicalClosure hl
  obtain ⟨x, rfl⟩ := surjective_strongBidual_eval φ
  have hx : x ∈ K := (hK x).mpr (fun i ↦ hv (T i)
    (W.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self i))))
  have hq : K.mkQL x = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
  exact hφ (by change l (K.mkQL x) = 0; rw [hq, map_zero])

/-- Norm twisting does not change the norm-one restriction. -/
private theorem sLocalHomogeneousThetaTranspose_closure_range_restriction
    (χ : PontryaginDual Jₛ) (s t : ℂ) :
    normOneRestriction mₛ (chartₛ(χ) s) = normOneRestriction mₛ (chartₛ(χ) t) := by
  ext u
  exact (normOneRestriction_unitaryChart mₛ (isProperMap_sIdeleQuotientNorm F S).continuous χ s u).trans
    (normOneRestriction_unitaryChart mₛ (isProperMap_sIdeleQuotientNorm F S).continuous χ t u).symm

/-- Along one norm chart, zero normalized evaluations imply zero convergent integrals
at every positive exponent, including the discrete exceptional Euler-factor points. -/
private theorem sLocalHomogeneousThetaTranspose_closure_range_integral
    (f : ℬ(Aₛ)) (χ : PontryaginDual Jₛ)
    (hf : ∀ z, sLocalNormalizedEigendistribution_prev (chartₛ(χ) z) f = 0)
    (a : ℂ) (ha : 0 < a.re) : sLocalIdelicZetaIntegral f (chartₛ(χ) a) = 0 := by
  have hN (z : ℂ) : sLocalNormalizedZFunction f (chartₛ(χ) z) = 0 := by
    have h := (existsUnique_sLocalNormalizedEigendistribution_prev (chartₛ(χ) z)).exists.choose_spec f
    rw [show (existsUnique_sLocalNormalizedEigendistribution_prev (chartₛ(χ) z)).exists.choose f = 0
      from hf z] at h
    exact h.symm.trans (mul_zero _)
  have hpos : ∀ᶠ z : ℂ in 𝓝[≠] a, 0 < z.re := nhdsWithin_le_nhds
    ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds ha)
  have hz : ∀ᶠ z : ℂ in 𝓝[≠] a, sLocalIdelicZetaIntegral f (chartₛ(χ) z) = 0 := by
    filter_upwards [hpos, nhdsNE_le_codiscrete _
      (sLocalNormalizedEigendistribution_gaussian_heckeL_ne_zero χ)] with z hz hL
    have h := hN z
    rw [sLocalNormalizedZFunction_eq_div f χ hz, div_eq_zero_iff] at h
    exact h.resolve_right hL
  have hc := ((sLocalIdelicZetaIntegral_analyticOn f χ) a ha).continuousAt
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hz.mono fun z hz ↦ hz.symm))

/-- The homogeneous theta kernel is the common kernel of the normalized
functionals in its norm-one character component. -/
private theorem sLocalHomogeneousThetaTranspose_closure_range_kernel
    (ω : PontryaginDual (mₛ).ker) (f : ℬ(Aₛ)) :
    f ∈ Kₛω(ω) ↔ ∀ c : {c : QuasiCharacter Jₛ // restricts(c, mₛ, ω)},
      sLocalNormalizedEigendistribution_prev c.val f = 0 := by
  constructor
  · intro hf c
    obtain ⟨χ, s, hs⟩ := sLocalNormalizedEigendistribution_chart (F := F) (S := S) c.val
    have hr (z : ℂ) : restricts(chartₛ(χ) z, mₛ, ω) :=
      (sLocalHomogeneousThetaTranspose_closure_range_restriction χ z s).trans
        ((congrArg (normOneRestriction mₛ) hs).trans c.property)
    have hZ (z : ℂ) (hz : 0 < z.re) : sLocalIdelicZFunction f (chartₛ(χ) z) = 0 :=
      (mem_sLocalHomogeneousAdelicTheta_ker_iff_prev ω f).mp hf
        ⟨chartₛ(χ) z, sLocalOrderBound_positive χ hz⟩ (fun u ↦ DFunLike.congr_fun (hr z) u)
    have hN (z : ℂ) (hz : 0 < z.re) : sLocalNormalizedZFunction f (chartₛ(χ) z) = 0 := by
      rw [sLocalNormalizedZFunction_eq_div f χ hz,
        ← sLocalIdelicZFunction_eq_integral f ⟨χ, z, hz, rfl⟩, hZ z hz, zero_div]
    have hpos : ∀ᶠ z : ℂ in 𝓝[≠] (1 : ℂ), 0 < z.re := nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds (by norm_num))
    have hAll := (sLocalNormalizedZFunction_entire f χ).eq_of_frequently_eq
      (z₀ := 1) analyticOnNhd_const (hpos.mono fun z hz ↦ hN z hz).frequently
    have hv : sLocalNormalizedZFunction f c.val = 0 := by
      rw [← hs]
      exact congrFun hAll s
    have h := (existsUnique_sLocalNormalizedEigendistribution_prev c.val).exists.choose_spec f
    exact (mul_eq_zero.mp (h.trans hv)).resolve_left sLocalNormalizedEigendistribution_mass_ne_zero
  · intro hf
    apply (mem_sLocalHomogeneousAdelicTheta_ker_iff_prev ω f).mpr
    intro c hc
    have hc' : restricts(c.val, mₛ, ω) := ContinuousMonoidHom.ext hc
    obtain ⟨χ, s, hs⟩ := sLocalNormalizedEigendistribution_chart (F := F) (S := S) c.val
    have hr (z : ℂ) : restricts(chartₛ(χ) z, mₛ, ω) :=
      (sLocalHomogeneousThetaTranspose_closure_range_restriction χ z s).trans
        ((congrArg (normOneRestriction mₛ) hs).trans hc')
    have hz (z : ℂ) (hz : 0 < z.re) : sLocalIdelicZFunction f (chartₛ(χ) z) = 0 := by
      rw [sLocalIdelicZFunction_eq_integral f ⟨χ, z, hz, rfl⟩]
      exact sLocalHomogeneousThetaTranspose_closure_range_integral f χ
        (fun t ↦ hf ⟨chartₛ(χ) t, hr t⟩) z hz
    have hAll := eq_of_agree_rightHalf (sLocalIdelicZFunction_meromorphic f χ)
      (V := 0) (fun _ _ ↦ analyticAt_const.meromorphicNFAt) 0 hz
    change sLocalIdelicZFunction f c.val = 0
    rw [← hs]
    exact congrFun hAll s

/-- Paper: Theorem 4.5.3.2(1), p. 235.
The homogeneous S-local theta transpose range is the closed
span of the normalized eigendistributions whose weights restrict to the given character.
The generators are expressed by their pullbacks to the test space. -/
theorem sLocalHomogeneousThetaTranspose_closure_range_allWeights (ω : PontryaginDual (mₛ).ker) :
    Set.range (pull(Kₛω(ω))) =
      closure (Submodule.span ℂ
        (Δₛ '' {c : QuasiCharacter Jₛ | restricts(c, mₛ, ω)}) :
          Set D(ℬ(Aₛ))) := by
  let E := ℬ(Aₛ)
  have hN : IsNuclearTVS.{0} E := sAdeleSchwartz_nuclear F S
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hN.2.1
  let : MontelSpace ℂ E := (sAdeleSchwartz_montel (F := F) S).2
  have hD : IsNuclearTVS.{0} (StrongDual ℂ E) := sAdeleSchwartz_strongDual_nuclear F S
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hD.2.1
  let I := {c : QuasiCharacter Jₛ // restricts(c, mₛ, ω)}
  have hi : Set.range (fun c : I ↦ Δₛ c.val) =
      Δₛ '' {c : QuasiCharacter Jₛ | restricts(c, mₛ, ω)} := by
    ext T
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.val, c.property, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  have hclosed : IsClosed (Set.range (pull(Kₛω(ω)))) := isClosed_range_transpose_mkQL (Kₛω(ω))
  rw [← hi, ← hclosed.closure_eq]
  with_reducible_and_instances
    exact sLocalHomogeneousThetaTranspose_closure_range_of_kernel (E := E) (Kₛω(ω))
      (fun c : I ↦ Δₛ c.val)
      (fun f ↦ (sLocalHomogeneousThetaTranspose_closure_range_kernel ω f).trans (forall_congr' fun c ↦ by
        rw [sLocalNormalizedEigendistribution_eq_smul_prev]
        exact (mul_eq_zero_iff_left sLocalNormalizedEigendistribution_mass_ne_zero).symm))

/-- A point on the fixed vertical line can absorb its imaginary exponent into the unitary character. -/
private theorem thetaTranspose_unitary_fixedLine {G : Type*} [CommGroup G] [TopologicalSpace G]
    (m : G →* ℝ≥0ˣ) (hm : Continuous m) (χ : PontryaginDual G) (z : ℂ) :
    let chart (ψ : PontryaginDual G) := quasiCharacterNormTwist m hm ((circleToComplex).comp ψ)
    ∃ ψ, chart ψ (z.re : ℂ) = chart χ z := by
  intro chart
  let d := chart χ ((z.im : ℂ) * Complex.I)
  have hp (g : G) : 0 < ((m g : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hd (g : G) : ‖d g‖ = 1 := by
    change ‖(χ g : ℂ) * _ ^ ((z.im : ℂ) * Complex.I)‖ = 1
    rw [norm_mul, Circle.norm_coe, Complex.norm_cpow_eq_rpow_re_of_pos (hp g)]
    simp
  let ψ : PontryaginDual G :=
    { toFun := fun g ↦ ⟨d g, mem_sphere_zero_iff_norm.mpr (hd g)⟩
      map_one' := Circle.ext d.map_one
      map_mul' := fun x y ↦ Circle.ext (d.map_mul x y)
      continuous_toFun := d.continuous.subtype_mk _ }
  refine ⟨ψ, ContinuousMonoidHom.ext fun g ↦ ?_⟩
  change ((χ g : ℂ) * _ ^ ((z.im : ℂ) * Complex.I)) * _ ^ (z.re : ℂ) = _
  rw [mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hp g).ne'),
    add_comm, Complex.re_add_im]
  rfl

/-- A scalar entire function vanishing on a vertical line vanishes on the plane. -/
private theorem thetaTranspose_eq_zero_of_verticalLine {a : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (h : ∀ z : ℂ, z.re = a → f z = 0) (z : ℂ) :
    f z = 0 := by
  let v (t : ℝ) := (a : ℂ) + (t : ℂ) * Complex.I
  have hv : Continuous v := by unfold v; fun_prop
  have h₀ : v 0 = (a : ℂ) := by simp [v]
  have ht : Filter.Tendsto v (𝓝[≠] (0 : ℝ)) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v
      (h₀ ▸ hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change v t ≠ (a : ℂ)
    exact fun he ↦ ht (by simpa [v] using congrArg Complex.im he)
  have hz : ∃ᶠ w in 𝓝[≠] (a : ℂ), f w = (0 : ℂ) :=
    ht.frequently (Filter.Frequently.of_forall fun t ↦ h (v t) (by simp [v]))
  exact congrFun (hf.eq_of_frequently_eq (z₀ := (a : ℂ)) analyticOnNhd_const hz) z

/-- For an entire eigenfamily on norm-twist charts, any fixed vertical line generates the
same strong closed span as the whole family, including when only a union of components is used. -/
private theorem thetaTranspose_closedSpan_fixedLine {E G : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [PolynormableSpace ℂ E] [T2Space E]
    [MontelSpace ℂ E] [PolynormableSpace ℂ (StrongDual ℂ E)]
    [CommGroup G] [TopologicalSpace G] (m : G →* ℝ≥0ˣ) (hm : Continuous m)
    (T : QuasiCharacter G → StrongDual ℂ E) (W : Set (QuasiCharacter G)) (σ : ℝ) :
    let chart (χ : PontryaginDual G) := quasiCharacterNormTwist m hm ((circleToComplex).comp χ)
    (∀ c, ∃ χ z, chart χ z = c) →
    (∀ χ z t, chart χ z ∈ W → chart χ t ∈ W) →
    (∀ χ f, AnalyticOnNhd ℂ (fun z ↦ T (chart χ z) f) univ) →
    closure (Submodule.span ℂ (T '' W) : Set (StrongDual ℂ E)) =
      closure (Submodule.span ℂ
        ((fun χ ↦ T (chart χ σ)) '' {χ | chart χ σ ∈ W}) : Set (StrongDual ℂ E)) := by
  intro chart hchart hW hT
  let D := StrongDual ℂ E
  let B := Submodule.span ℂ ((fun χ ↦ T (chart χ σ)) '' {χ | chart χ σ ∈ W})
  let : Module ℝ D := Module.restrictScalars ℝ ℂ D
  let : IsScalarTower ℝ ℂ D := IsScalarTower.restrictScalars ℝ ℂ D
  let : LocallyConvexSpace ℝ D := (PolynormableSpace.withSeminorms ℂ D).toLocallyConvexSpace
  refine subset_antisymm (closure_minimal ?_ B.isClosed_topologicalClosure)
    (closure_mono (Submodule.span_mono ?_))
  · change Submodule.span ℂ (T '' W) ≤ B.topologicalClosure
    apply Submodule.span_le.mpr
    rintro _ ⟨c, hc, rfl⟩
    by_contra hTc
    obtain ⟨φ, hφ, hB⟩ := exists_dual_eq_zero_on_submodule_of_notMem B.topologicalClosure
      B.isClosed_topologicalClosure hTc
    obtain ⟨f, rfl⟩ := surjective_strongBidual_eval φ
    obtain ⟨χ, z, rfl⟩ := hchart c
    apply hφ
    change T (chart χ z) f = 0
    apply thetaTranspose_eq_zero_of_verticalLine (hT χ f) (a := σ) _ z
    intro t ht
    obtain ⟨ψ, hψ⟩ := thetaTranspose_unitary_fixedLine m hm χ t
    change chart ψ (t.re : ℂ) = chart χ t at hψ
    rw [ht] at hψ
    have hψW : chart ψ σ ∈ W := hψ.symm ▸ hW χ z t hc
    rw [← hψ]
    exact hB _ (B.le_topologicalClosure (Submodule.subset_span ⟨ψ, hψW, rfl⟩))
  · rintro _ ⟨χ, hχ, rfl⟩
    exact ⟨chart χ σ, hχ, rfl⟩

/-- Paper: Theorem 4.5.3.2(1), p. 235.
The matching unitary twists on the prescribed line strongly generate the homogeneous transpose range. -/
theorem sLocalHomogeneousThetaTranspose_closure_range (ω : PontryaginDual (mₛ).ker) (σ : ℝ) (hσ : 0 < σ) :
    Set.range (pull(Kₛω(ω))) =
      closure (Submodule.span ℂ
        ((fun χ : PontryaginDual Jₛ ↦ Δₛ (chartₛ(χ) σ)) ''
          {χ | ∀ g : (mₛ).ker, χ g.val = ω g}) : Set D(ℬ(Aₛ))) := by
  -- Entire continuation gives the same closure at any real abscissa.
  rw [sLocalHomogeneousThetaTranspose_closure_range_allWeights]
  let E := ℬ(Aₛ)
  have hN : IsNuclearTVS.{0} E := sAdeleSchwartz_nuclear F S
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hN.2.1
  let : MontelSpace ℂ E := (sAdeleSchwartz_montel (F := F) S).2
  have hD : IsNuclearTVS.{0} (StrongDual ℂ E) := sAdeleSchwartz_strongDual_nuclear F S
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hD.2.1
  let W : Set (QuasiCharacter Jₛ) := {c : QuasiCharacter Jₛ | restricts(c, mₛ, ω)}
  have hW (χ : PontryaginDual Jₛ) (z t : ℂ) : chartₛ(χ) z ∈ W → chartₛ(χ) t ∈ W :=
    fun h ↦ (sLocalHomogeneousThetaTranspose_closure_range_restriction χ t z).trans h
  have hWσ : {χ : PontryaginDual Jₛ | chartₛ(χ) σ ∈ W} =
      {χ | ∀ g : (mₛ).ker, χ g.val = ω g} := by
    ext χ
    constructor
    · intro h g
      apply Circle.ext
      exact (normOneRestriction_unitaryChart mₛ (isProperMap_sIdeleQuotientNorm F S).continuous
        χ σ g).symm.trans (DFunLike.congr_fun h g)
    · intro h
      exact ContinuousMonoidHom.ext fun g ↦
        (normOneRestriction_unitaryChart mₛ (isProperMap_sIdeleQuotientNorm F S).continuous χ σ g).trans
          (congrArg (fun x : Circle ↦ (x : ℂ)) (h g))
  rw [← hWσ]
  with_reducible_and_instances
    exact thetaTranspose_closedSpan_fixedLine (E := E) mₛ (isProperMap_sIdeleQuotientNorm F S).continuous
      Δₛ W σ sLocalNormalizedEigendistribution_chart hW
      (fun χ f ↦ analytic_eval_normalized (sLocalNormalizedEigendistribution_holomorphic (F := F) (S := S) χ) f)

section

/-- A matching weight functional takes the same value before and after probability
averaging, because the character factors in the scalar integrand cancel. -/
private theorem thetaProbabilityAverage_apply_of_weight
    {G E : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (μ : MeasureTheory.Measure G) (hμ : μ.real univ ≠ 0)
    (ρ : G →* (E →L[ℂ] E)) (ω : PontryaginDual G) (P : E →L[ℂ] E)
    (hP : IsPettisIsotypicAverageOn ((μ univ)⁻¹ • μ) univ ρ ω P)
    (x : E) (T : StrongDual ℂ E) (hx : ∀ g, T (ρ g x) = (ω g : ℂ) * T x) :
    T (P x) = T x := by
  rw [compactActionAverage_dual_apply _ ρ ω P hP]
  have hcancel (g : G) : star (ω g : ℂ) * (ω g : ℂ) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe,
      Complex.ofReal_one]
  simp_rw [hx, ← mul_assoc, hcancel, one_mul]
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_const, ENNReal.toReal_inv]
  change (μ.real univ)⁻¹ • (μ.real univ • T x) = T x
  rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]

end

/-- Paper: Theorem 4.5.3.2(1), (4.5.3.3), p. 235.
The normalized quotient map, the probability average of the theta class, pulls the
restriction of a matching descended generator back to the generator on tests. -/
theorem sLocalHomogeneousThetaTranspose_normalized_generator (ω : PontryaginDual (mₛ).ker) (c : QuasiCharacter Jₛ)
    (hc : restricts(c, mₛ, ω)) (f : ℬ(Aₛ)) :
    let avg := (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) ω).exists.choose
    sLocalThetaEigendistribution c (avg ((Kₛ).mkQL f)) = (Δₛ c) f := by
  dsimp only
  rw [← sLocalThetaEigendistribution_mk c f]
  let G := (mₛ).ker
  let : MeasurableSpace G := borel _
  let : CompactSpace G := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage isCompact_singleton)
  let μ := sLocalNormOneQuotientMeasure F S
  let : μ.IsHaarMeasure := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let ρ := (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose
  let T := sLocalThetaEigendistribution c
  have hT : Δₛ c ∈ sLocalEigendistributions c := by
    rw [sLocalEigendistributions_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hpull : pull(Kₛ) T = Δₛ c :=
    ContinuousLinearMap.ext (sLocalThetaEigendistribution_mk c)
  have hχ (g : G) : c g.val = (ω g : ℂ) := DFunLike.congr_fun hc g
  have hμ := (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  with_reducible_and_instances
    exact thetaProbabilityAverage_apply_of_weight μ hμ (ρ.comp (mₛ).ker.subtype) ω _
      (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) ω).exists.choose_spec
      ((Kₛ).mkQL f) T (fun g ↦ by
        rw [MonoidHom.comp_apply, Subgroup.subtype_apply]
        exact (sLocalEigendistribution_descends_weight c (Δₛ c) hT T hpull g.val ((Kₛ).mkQL f)).trans
          (congrArg (· * T ((Kₛ).mkQL f)) (hχ g)))

/-- Paper: Theorem 4.5.3.2(1), p. 235.
With the full fibre measure the homogeneous theta map is the fibre mass times the
normalized quotient map, and it pulls the restricted descended generator back to the
fibre mass times the generator on tests. -/
theorem sLocalHomogeneousThetaTranspose_raw_generator (ω : PontryaginDual (mₛ).ker) (c : QuasiCharacter Jₛ)
    (hc : restricts(c, mₛ, ω)) (f : ℬ(Aₛ)) :
    let avg := (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) ω).exists.choose
    let m : ℂ := (sLocalNormOneQuotientMeasure F S).real univ
    sLocalThetaEigendistribution c (m • avg ((Kₛ).mkQL f)) = m * (Δₛ c) f := by
  intro avg m
  rw [map_smul, smul_eq_mul]
  exact congrArg (m * ·) (sLocalHomogeneousThetaTranspose_normalized_generator ω c hc f)

/-- Paper: Theorem 4.5.3.2(2), p. 235.
Pullback embeds the strong dual of the full quotient as a closed subspace. -/
theorem sLocalThetaTranspose_injective :
    IsClosedEmbedding (pull(Kₛ)) := by
  exact ⟨sLocalThetaTranspose_isEmbedding, isClosed_range_transpose_mkQL (Kₛ)⟩

/-- Paper: Theorem 4.5.3.2(2), p. 235.
The ordinary S-local theta transpose range is the closed span
of all normalized S-local eigendistributions pulled back from the theta quotient. -/
theorem sLocalThetaTranspose_closure_range_allWeights :
    Set.range (pull(Kₛ)) =
      closure (Submodule.span ℂ (Set.range Δₛ) :
        Set D(ℬ(Aₛ))) := by
  have hclosed : IsClosed (Set.range (pull(Kₛ))) := isClosed_range_transpose_mkQL (Kₛ)
  rw [← hclosed.closure_eq]
  have denseImage {X Y I : Type _} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
      [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] (L : X →L[ℂ] Y)
      (D : I → X) (G : I → Y) (hd : Dense (Submodule.span ℂ (range D) : Set X))
      (hG : ∀ i, L (D i) = G i) :
      closure (range L) = closure (Submodule.span ℂ (range G) : Set Y) := by
    have hs : L.toLinearMap '' range D = range G :=
      (Set.range_comp L.toLinearMap D).symm.trans (congrArg Set.range (funext hG))
    have hi := congrArg (fun p : Submodule ℂ Y ↦ (p : Set Y))
      ((Submodule.map_span L.toLinearMap (range D)).trans (congrArg (Submodule.span ℂ) hs))
    change L '' (Submodule.span ℂ (range D) : Set X) = _ at hi
    rw [← hi]
    exact le_antisymm (closure_minimal (L.continuous.range_subset_closure_image_dense hd) isClosed_closure)
      (closure_mono (Set.image_subset_range _ _))
  have pullEq {M : Type _} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
      (K : Submodule ℂ M) (U : StrongDual ℂ (M ⧸ K)) (T : StrongDual ℂ M)
      (h : ∀ f, U (K.mkQL f) = T f) : pull(K) U = T :=
    ContinuousLinearMap.ext h
  with_reducible_and_instances
    exact denseImage (X := D(SLocalAdelicThetaSpace F S)) (Y := D(ℬ(Aₛ))) (I := QuasiCharacter Jₛ)
      (pull(Kₛ)) (sLocalThetaEigendistribution (F := F) (S := S))
      Δₛ (sLocalThetaEigendistributions_dense_span (F := F) (S := S))
      (fun c ↦ pullEq (M := ℬ(Aₛ)) (Kₛ) _ _ (sLocalThetaEigendistribution_mk (F := F) (S := S) c))

/-- Paper: Theorem 4.5.3.2(2), p. 235.
The unitary twists on the prescribed line strongly generate the full transpose range. -/
theorem sLocalThetaTranspose_closure_range (σ : ℝ) (hσ : 0 < σ) :
    Set.range (pull(Kₛ)) =
      closure (Submodule.span ℂ (Set.range (fun χ : PontryaginDual Jₛ ↦
        Δₛ (chartₛ(χ) σ))) : Set D(ℬ(Aₛ))) := by
  -- Entire continuation gives the same closure at any real abscissa.
  rw [sLocalThetaTranspose_closure_range_allWeights]
  let E := ℬ(Aₛ)
  have hN : IsNuclearTVS.{0} E := sAdeleSchwartz_nuclear F S
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hN.2.1
  let : MontelSpace ℂ E := (sAdeleSchwartz_montel (F := F) S).2
  have hD : IsNuclearTVS.{0} (StrongDual ℂ E) := sAdeleSchwartz_strongDual_nuclear F S
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hD.2.1
  with_reducible_and_instances
    simpa only [Set.image_univ, Set.mem_univ, Set.ofPred_true] using
      thetaTranspose_closedSpan_fixedLine (E := E) mₛ (isProperMap_sIdeleQuotientNorm F S).continuous
        Δₛ univ σ sLocalNormalizedEigendistribution_chart (fun _ _ _ _ ↦ mem_univ _)
        (fun χ f ↦ analytic_eval_normalized (sLocalNormalizedEigendistribution_holomorphic χ) f)

/-- Paper: Remark 4.5.3.3, p. 237.
The S-local eigendistributions over all weights separate points of the S-local theta space. -/
theorem sLocalThetaEigendistributions_separate (x : SLocalAdelicThetaSpace F S)
    (hx : ∀ c : QuasiCharacter Jₛ, sLocalThetaEigendistribution c x = 0) : x = 0 := by
  have detect {E I : Type _} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [SeparatingDual ℂ E]
      (D : I → StrongDual ℂ E) (hd : Dense (Submodule.span ℂ (range D) : Set (StrongDual ℂ E)))
      (y : E) (hy : ∀ i, D i y = 0) : y = 0 := by
    let ev : StrongDual ℂ E →L[ℂ] ℂ :=
      { toFun := fun T ↦ T y
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_eval_const y }
    have hs : Submodule.span ℂ (range D) ≤ ev.ker :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hy i)
    exact SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
      (fun T ↦ closure_minimal hs ev.isClosed_ker (hd T))
  let : T2Space (SLocalAdelicThetaSpace F S) := (sLocalAdelicThetaSpace_t2_iff_isClosed (F := F) (S := S)).mpr
    (sLocalAdelicTheta_ker_isClosed (F := F) (S := S))
  let : PolynormableSpace ℂ (SLocalAdelicThetaSpace F S) :=
    sLocalAdelicThetaSpace_polynormable (F := F) (S := S)
  let : IsTopologicalAddGroup (SLocalAdelicThetaSpace F S) := PolynormableSpace.isTopologicalAddGroup ℂ _
  let : SeparatingDual ℂ (SLocalAdelicThetaSpace F S) := polynormableSpace_separatingDual ℂ _
  with_reducible_and_instances
    exact detect (E := SLocalAdelicThetaSpace F S) (I := QuasiCharacter Jₛ)
      (sLocalThetaEigendistribution (F := F) (S := S))
      (sLocalThetaEigendistributions_dense_span (F := F) (S := S)) x hx

/-- Removing the real power prescribed by the abscissa leaves a unitary character. -/
private theorem exists_unitary_normTwist_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (m : G →* ℝ≥0ˣ)
    (hp : IsProperMap m) (hne : ∃ g, m g ≠ 1) (c : QuasiCharacter G) :
    ∃ (χ : PontryaginDual G) (s : ℂ),
      c = quasiCharacterNormTwist m hp.continuous ((circleToComplex).comp χ) s := by
  let a := quasiCharacterAbscissa m hp hne c
  let d := quasiCharacterNormTwist m hp.continuous c (-(a : ℂ))
  have hrad (g : G) : (((m g : ℝ≥0) : ℝ) : ℂ) ^ (a : ℂ) = (‖c g‖ : ℂ) := by
    rw [← Complex.ofReal_cpow (NNReal.coe_nonneg _) a,
      norm_quasiCharacter_eq_rpow_abscissa m hp hne]
  have hd (g : G) : d g = c g / (‖c g‖ : ℂ) := by
    change c g * _ ^ (-(a : ℂ)) = _
    rw [Complex.cpow_neg, hrad, div_eq_mul_inv]
  have hn (g : G) : ‖c g‖ ≠ 0 := norm_ne_zero_iff.mpr ((Group.isUnit g).map c).ne_zero
  let χ : PontryaginDual G :=
    { toFun := fun g ↦ ⟨d g, mem_sphere_zero_iff_norm.mpr (by
        rw [hd, norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (hn g)])⟩
      map_one' := Subtype.ext d.map_one
      map_mul' x y := Subtype.ext (d.map_mul x y)
      continuous_toFun := d.continuous.subtype_mk _ }
  refine ⟨χ, (a : ℂ), ContinuousMonoidHom.ext fun g ↦ ?_⟩
  change c g = d g * (((m g : ℝ≥0) : ℝ) : ℂ) ^ (a : ℂ)
  rw [hd, hrad, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hn g))]

/-- Every S-local quasi-character lies on the norm-twist chart of a unitary character. -/
private theorem exists_sLocal_chart_eq (c : QuasiCharacter Jₛ) :
    ∃ (χ : PontryaginDual Jₛ) (s : ℂ), c = chartₛ(χ) s := by
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  have hne : ∃ g, mₛ g ≠ 1 := by
    obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F S
    obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
    exact ⟨τ t, (hτ t).trans_ne ht⟩
  exact exists_unitary_normTwist_eq mₛ (isProperMap_sIdeleQuotientNorm F S) hne c

/-- Evaluating a holomorphic family of continuous functionals at a point gives an entire
function. -/
private theorem differentiable_strongDual_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℂ M]
    {G : ℂ → StrongDual ℂ M} (hG : VectorHolomorphicOn G univ) (x : M) :
    Differentiable ℂ (fun z : ℂ ↦ G z x) := by
  let ev : StrongDual ℂ M →L[ℂ] ℂ :=
    ⟨⟨⟨fun T ↦ T x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, continuous_eval_const x⟩
  intro z
  have h := hG.hasFDerivAt (Filter.univ_mem : (univ : Set ℂ) ∈ 𝓝 z)
  have hj : HasFDerivAt (ev ∘ G) (ev.comp (fderiv ℂ G z)) z := by
    apply HasFDerivAt.of_isLittleOTVS
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub]
      using ev.isBigOTVS_comp.trans_isLittleOTVS h.isLittleOTVS
  exact hj.differentiableAt

/-- An entire function vanishing on a set with an accumulation point vanishes identically. -/
private theorem eq_zero_of_accumulation_of_differentiable {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    {A : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ closure (A \ {z₀})) (hA : ∀ w ∈ A, φ w = 0) (s : ℂ) :
    φ s = 0 := by
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, φ w = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact (mem_closure_iff_frequently.mp hz₀).mono fun w hw ↦ ⟨hA w hw.1, hw.2⟩
  exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z _ ↦ hφ.analyticAt z) isPreconnected_univ (mem_univ z₀) hfreq) (mem_univ s)

/-- Paper: Remark 4.5.3.3, p. 237.
The eigendistributions with weights in a set that has an accumulation point in every
norm chart separate points of ordinary theta space. -/
theorem sLocalThetaEigendistributions_separate_of_accumulation
    (W : Set (QuasiCharacter Jₛ))
    (hW : ∀ χ : PontryaginDual Jₛ, ∃ z : ℂ,
      z ∈ closure ((chartₛ(χ) ⁻¹' W) \ {z}))
    (x : SLocalAdelicThetaSpace F S)
    (hx : ∀ c ∈ W, sLocalThetaEigendistribution c x = 0) : x = 0 := by
  refine sLocalThetaEigendistributions_separate x fun c ↦ ?_
  refine (exists_sLocal_chart_eq (F := F) (S := S) c).elim fun χ hs ↦ hs.elim fun s hc ↦ ?_
  rw [hc]
  -- The values along a chart form an entire function whose zeros accumulate.
  have hφ := differentiable_strongDual_apply
    (sLocalThetaEigendistribution_holomorphic (F := F) (S := S) χ) x
  have hA : ∀ w ∈ chartₛ(χ) ⁻¹' W,
      sLocalThetaEigendistribution (F := F) (S := S) (chartₛ(χ) w) x = 0 :=
    fun w hw ↦ hx (chartₛ(χ) w) (Set.mem_preimage.mp hw)
  exact (hW χ).elim fun z₀ hz₀ ↦ eq_zero_of_accumulation_of_differentiable
    (φ := fun z : ℂ ↦ sLocalThetaEigendistribution (F := F) (S := S) (chartₛ(χ) z) x)
    (A := chartₛ(χ) ⁻¹' W) hφ hz₀ hA s

/-- A unitary norm chart covers every weight with the same compact restriction. -/
private theorem sLocalThetaEigendistributions_chart_covers
    (χ : PontryaginDual Jₛ) (c : QuasiCharacter Jₛ)
    (hc : normOneRestriction mₛ c = normOneRestriction mₛ ((circleToComplex).comp χ)) :
    ∃ z : ℂ, chartₛ(χ) z = c := by
  have := isClosed_sProjectedDiagonal (F := F) (S := S)
  obtain ⟨τ, hτ⟩ := sIdeleQuotientNorm_exists_section F S
  obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
  have hn : ∃ g, mₛ g ≠ 1 := ⟨τ t, (hτ t).trans_ne ht⟩
  have hpc := isProperMap_sIdeleQuotientNorm F S
  obtain ⟨e, he, -⟩ := quasiCharacter_planeComponent mₛ hpc hn hτ.surjective χ
  let c₀ := (circleToComplex).comp χ
  have hcc : c ∈ connectedComponent c₀ :=
    (mem_connectedComponent_iff_normOneRestriction mₛ hpc hn c₀ c).mpr hc
  obtain ⟨z, hz⟩ := e.surjective ⟨c, hcc⟩
  exact ⟨z, ContinuousMonoidHom.ext fun g ↦ (he z g).symm.trans
    (DFunLike.congr_fun (congrArg Subtype.val hz) g)⟩

/-- Paper: Remark 4.5.3.3, p. 237.
Vanishing on an accumulating parameter set in one chart kills its compact-character projection. -/
theorem sLocalThetaEigendistributions_isotypicAverage_eq_zero_of_accumulation (χ : PontryaginDual Jₛ)
    (ω : PontryaginDual (mₛ).ker) (hχ : ∀ g : (mₛ).ker, χ g.val = ω g)
    (W : Set ℂ) (hW : ∃ z : ℂ, z ∈ closure (W \ {z})) (x : SLocalAdelicThetaSpace F S)
    (hx : ∀ z ∈ W, sLocalThetaEigendistribution (chartₛ(χ) z) x = 0) :
    (existsUnique_sLocalThetaIsotypicAverage (F := F) (S := S) ω).exists.choose x = 0 := by
  have hφ := differentiable_strongDual_apply
    (sLocalThetaEigendistribution_holomorphic (F := F) (S := S) χ) x
  obtain ⟨z₀, hz₀⟩ := hW
  have hz (z : ℂ) : sLocalThetaEigendistribution (chartₛ(χ) z) x = 0 :=
    eq_zero_of_accumulation_of_differentiable hφ hz₀ hx z
  obtain ⟨f, rfl⟩ := (Kₛ).mkQ_surjective x
  have hker : f ∈ Kₛω(ω) := by
    apply (sLocalHomogeneousThetaTranspose_closure_range_kernel ω f).mpr
    intro c
    have hc : normOneRestriction mₛ c.val = normOneRestriction mₛ ((circleToComplex).comp χ) :=
      c.property.trans (ContinuousMonoidHom.ext fun g ↦
        (congrArg (fun a : Circle ↦ (a : ℂ)) (hχ g)).symm)
    obtain ⟨z, he⟩ := sLocalThetaEigendistributions_chart_covers χ c.val hc
    have h := (sLocalThetaEigendistribution_mk (chartₛ(χ) z) f).symm.trans (hz z)
    rw [he, sLocalNormalizedEigendistribution_eq_smul_prev] at h
    exact (mul_eq_zero.mp h).resolve_left sLocalNormalizedEigendistribution_mass_ne_zero
  obtain ⟨e, he⟩ := (sLocalThetaIsotypicAverage_equiv (F := F) (S := S) ω).2
  have hq : (Kₛω(ω)).mkQ f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hker
  with_reducible_and_instances
    exact (he f).symm.trans (congrArg Subtype.val ((congrArg e hq).trans (map_zero e)))

/-- Paper: Remark 4.5.3.3, p. 237.
An accumulating family in every component strongly generates the full quotient dual. -/
theorem sLocalThetaEigendistributions_dense_span_of_accumulation
    (W : Set (QuasiCharacter Jₛ))
    (hW : ∀ χ : PontryaginDual Jₛ, ∃ z : ℂ, z ∈ closure ((chartₛ(χ) ⁻¹' W) \ {z})) :
    Dense (Submodule.span ℂ (sLocalThetaEigendistribution '' W) :
      Set D(SLocalAdelicThetaSpace F S)) := by
  let E := SLocalAdelicThetaSpace F S
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : T2Space E := sLocalAdelicThetaSpace_t2_iff_isClosed.mpr sLocalAdelicTheta_ker_isClosed
  let : PolynormableSpace ℂ E := sLocalAdelicThetaSpace_polynormable
  let : MontelSpace ℂ E := sLocalAdelicThetaSpace_montel
  have hN : IsNuclearTVS.{0} (StrongDual ℂ E) :=
    sLocalAdelicThetaSpace_strongDual_nuclear (F := F) (S := S)
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hN.2.1
  let D (c : W) : StrongDual ℂ E := sLocalThetaEigendistribution c.val
  have hi : Set.range D = sLocalThetaEigendistribution '' W := by
    ext T
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.val, c.property, hc⟩, fun ⟨c, hc, he⟩ ↦ ⟨⟨c, hc⟩, he⟩⟩
  rw [← hi]
  with_reducible_and_instances
    exact dense_span_of_separating_strongDual D
      (fun x hx ↦ sLocalThetaEigendistributions_separate_of_accumulation W hW x
        (fun c hc ↦ hx ⟨c, hc⟩))

/-- Paper: Theorem 4.5.3.4(1), p. 238.
Pullback from the homogeneous global theta quotient is a topological embedding
for the strong dual topologies. -/
theorem globalHomogeneousThetaTranspose_isEmbedding (ω : PontryaginDual (m𝔽).ker) :
    IsEmbedding (pull(K𝔽ω(ω))) := by
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : T2Space (m𝔽).ker := (ideleClassGroup_finiteness F).2.2.1
  let : CompactSpace (m𝔽).ker := (ideleClassGroup_finiteness F).2.1
  let μ := normOneIdeleClassTamagawaMeasure F
  let : μ.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let X := GlobalAdelicThetaSpace F
  let : T2Space X := (globalAdelicThetaSpace_t2_iff_isClosed (F := F)).mpr adelicTheta_ker_isClosed
  let : PolynormableSpace ℂ X := globalAdelicThetaSpace_polynormable (F := F)
  let : Module ℝ X := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ _
  let : LocallyConvexSpace ℝ X := (PolynormableSpace.withSeminorms ℂ X).toLocallyConvexSpace
  let ρ := (existsUnique_globalThetaAction (F := F)).exists.choose
  let A := (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose
  have hA := (existsUnique_globalThetaIsotypicAverage_prev (F := F) ω).exists.choose_spec
  obtain ⟨e, he⟩ := (globalThetaIsotypicAverage_equiv_prev (F := F) ω).2
  have hm : (μ.real univ : ℂ) ≠ 0 := by
    exact_mod_cast (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  with_reducible_and_instances
    exact globalHomogeneousThetaTranspose_isEmbedding_split
      (K𝔽).mkQL (K𝔽ω(ω)).mkQL (actionIsotype (ρ.comp (m𝔽).ker.subtype) ω)
      e A (μ.real univ) hm
      (compactActionAverage_mem_isotype μ (ρ.comp (m𝔽).ker.subtype) ω A hA)
      (fun x ↦ compactActionAverage_apply_isotype μ (ρ.comp (m𝔽).ker.subtype) ω A hA x.property)
      (by simpa only [Submodule.mkQL_apply] using he)
      (globalThetaQuotient_transpose_isEmbedding (F := F))

/-- Norm twisting leaves the norm-one restriction of a global character unchanged. -/
private theorem globalHomogeneousThetaTranspose_range_restriction
    (χ : PontryaginDual C𝔽) (s t : ℂ) :
    normOneRestriction m𝔽 (ideleClassNormTwist χ s) =
      normOneRestriction m𝔽 (ideleClassNormTwist χ t) := by
  ext u
  exact (normOneRestriction_unitaryChart m𝔽 (isProperMap_ideleClassNorm F).continuous χ s u).trans
    (normOneRestriction_unitaryChart m𝔽 (isProperMap_ideleClassNorm F).continuous χ t u).symm

/-- The homogeneous global theta kernel is the common kernel of normalized
functionals whose norm-one restriction is the prescribed character. -/
private theorem globalHomogeneousThetaTranspose_range_kernel
    (ω : PontryaginDual (m𝔽).ker) (f : ℬ(𝔸[F])) :
    f ∈ K𝔽ω(ω) ↔ ∀ c : {c : QuasiCharacter C𝔽 // restricts(c, m𝔽, ω)},
      adelicNormalizedEigendistribution_prev c.val f = 0 := by
  constructor
  · intro hf c
    obtain ⟨χ, s, hs⟩ := exists_ideleClassNormTwist (F := F) c.val
    have hr (z : ℂ) : restricts(ideleClassNormTwist χ z, m𝔽, ω) :=
      (globalHomogeneousThetaTranspose_range_restriction χ z s).trans
        ((congrArg (normOneRestriction m𝔽) hs).trans c.property)
    have hz (z : ℂ) (hz : 1 < z.re) : globalIdelicZFunction f (ideleClassNormTwist χ z) = 0 :=
      (mem_homogeneousAdelicTheta_ker_iff_prev ω f).mp hf
        ⟨ideleClassNormTwist χ z, globalOrderBound_rightHalf χ hz⟩
        (fun u ↦ DFunLike.congr_fun (hr z) u)
    have hall := eq_of_agree_rightHalf (globalIdelicZFunction_meromorphic f χ)
      (V := 0) (fun _ _ ↦ analyticAt_const.meromorphicNFAt) 1 hz
    rw [← hs]
    exact (globalHomogeneousThetaTranspose_range_chart_zero f χ).mpr (fun z ↦ congrFun hall z) s
  · intro hf
    apply (mem_homogeneousAdelicTheta_ker_iff_prev ω f).mpr
    intro c hc
    have hc' : restricts(c.val, m𝔽, ω) := ContinuousMonoidHom.ext hc
    obtain ⟨χ, s, hs⟩ := exists_ideleClassNormTwist (F := F) c.val
    have hr (z : ℂ) : restricts(ideleClassNormTwist χ z, m𝔽, ω) :=
      (globalHomogeneousThetaTranspose_range_restriction χ z s).trans
        ((congrArg (normOneRestriction m𝔽) hs).trans hc')
    change globalIdelicZFunction f c.val = 0
    rw [← hs]
    exact (globalHomogeneousThetaTranspose_range_chart_zero f χ).mp
      (fun z ↦ hf ⟨ideleClassNormTwist χ z, hr z⟩) s

/-- Paper: Theorem 4.5.3.4(1), p. 238.
The range of the global homogeneous theta transpose is strongly generated by
the normalized eigendistributions whose weights restrict to the given character.
The generators are expressed by their pullbacks to the test space. -/
theorem globalHomogeneousThetaTranspose_range_allWeights (ω : PontryaginDual (m𝔽).ker) :
    Set.range (pull(K𝔽ω(ω))) =
      closure (Submodule.span ℂ
        (Δ𝔽 '' {c : QuasiCharacter C𝔽 | restricts(c, m𝔽, ω)}) :
          Set D(ℬ(𝔸[F]))) := by
  let I := {c : QuasiCharacter C𝔽 // restricts(c, m𝔽, ω)}
  have hi : Set.range (fun c : I ↦ Δ𝔽 c.val) =
      Δ𝔽 '' {c : QuasiCharacter C𝔽 | restricts(c, m𝔽, ω)} := by
    ext T
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.val, c.property, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  rw [← hi]
  exact globalHomogeneousThetaTranspose_range_adelic (K𝔽ω(ω))
    (fun c : I ↦ Δ𝔽 c.val)
    (fun f ↦ (globalHomogeneousThetaTranspose_range_kernel ω f).trans (forall_congr' fun c ↦
        (mul_eq_zero_iff_left (inv_ne_zero sqrtDiscr_ne_zero)).symm))

/-- The global chart is the norm twist used by the fixed-line argument. -/
private theorem globalThetaTranspose_chart_eq (χ : PontryaginDual C𝔽) (z : ℂ) :
    quasiCharacterNormTwist m𝔽 (isProperMap_ideleClassNorm F).continuous
      ((circleToComplex).comp χ) z = ideleClassNormTwist χ z :=
  ContinuousMonoidHom.ext fun _ ↦ rfl

/-- Paper: Theorem 4.5.3.4(1), p. 238.
The matching unitary twists on the prescribed line strongly generate the homogeneous transpose range. -/
theorem globalHomogeneousThetaTranspose_range (ω : PontryaginDual (m𝔽).ker) (σ : ℝ) (hσ : 1 < σ) :
    Set.range (pull(K𝔽ω(ω))) =
      closure (Submodule.span ℂ
        ((fun χ : PontryaginDual C𝔽 ↦ Δ𝔽 (ideleClassNormTwist χ σ)) ''
          {χ | ∀ g : (m𝔽).ker, χ g.val = ω g}) : Set D(ℬ(𝔸[F]))) := by
  -- Entire continuation gives the same closure at any real abscissa.
  rw [globalHomogeneousThetaTranspose_range_allWeights]
  let E := ℬ(𝔸[F])
  have hN : IsNuclearTVS.{0} E := (adeleSchwartz_nuclear (F := F)).2
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hN.2.1
  let : MontelSpace ℂ E := (adeleSchwartz_montel (F := F)).2.2
  have hD : IsNuclearTVS.{0} (StrongDual ℂ E) := (adeleSchwartz_strongDual_nuclear (F := F)).2
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hD.2.1
  let W : Set (QuasiCharacter C𝔽) := {c : QuasiCharacter C𝔽 | restricts(c, m𝔽, ω)}
  have hW (χ : PontryaginDual C𝔽) (z t : ℂ) : ideleClassNormTwist χ z ∈ W → ideleClassNormTwist χ t ∈ W :=
    fun h ↦ (globalHomogeneousThetaTranspose_range_restriction χ t z).trans h
  have hWσ : {χ : PontryaginDual C𝔽 | ideleClassNormTwist χ σ ∈ W} =
      {χ | ∀ g : (m𝔽).ker, χ g.val = ω g} := by
    ext χ
    constructor
    · intro h g
      apply Circle.ext
      exact (normOneRestriction_unitaryChart m𝔽 (isProperMap_ideleClassNorm F).continuous
        χ σ g).symm.trans (DFunLike.congr_fun h g)
    · intro h
      exact ContinuousMonoidHom.ext fun g ↦
        (normOneRestriction_unitaryChart m𝔽 (isProperMap_ideleClassNorm F).continuous χ σ g).trans
          (congrArg (fun x : Circle ↦ (x : ℂ)) (h g))
  rw [← hWσ]
  with_reducible_and_instances
    simpa only [globalThetaTranspose_chart_eq] using
      thetaTranspose_closedSpan_fixedLine (E := E) m𝔽 (isProperMap_ideleClassNorm F).continuous
        Δ𝔽 W σ
        (fun c ↦ by simpa only [globalThetaTranspose_chart_eq] using exists_ideleClassNormTwist c)
        (fun χ z t ↦ by simpa only [globalThetaTranspose_chart_eq] using hW χ z t)
        (fun χ f ↦ by simpa only [globalThetaTranspose_chart_eq] using
          analytic_eval_normalized (adelicNormalizedEigendistribution_holomorphic χ) f)

/-- Paper: Theorem 4.5.3.4(1), p. 238.
With the full fibre measure the homogeneous theta map is the fibre mass times the
normalized quotient map, and it pulls the restricted descended generator back to the
fibre mass times the generator on tests. -/
theorem globalHomogeneousThetaTranspose_raw_generator (ω : PontryaginDual (m𝔽).ker) (c : QuasiCharacter C𝔽)
    (hc : restricts(c, m𝔽, ω)) (f : ℬ(𝔸[F])) :
    let avg := (existsUnique_globalThetaIsotypicAverage (F := F) ω).exists.choose
    let m : ℂ := (normOneIdeleClassTamagawaMeasure F).real univ
    globalThetaEigendistribution c (m • avg ((K𝔽).mkQL f)) = m * (Δ𝔽 c) f := by
  intro avg m
  rw [map_smul, smul_eq_mul]
  refine congrArg (m * ·) ?_
  rw [← globalThetaEigendistribution_mk c f]
  let : MeasurableSpace C𝔽 := borel _
  let : CompactSpace (m𝔽).ker := (ideleClassGroup_finiteness F).2.1
  let μ := normOneIdeleClassTamagawaMeasure F
  let : μ.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let ρ := (existsUnique_globalThetaAction (F := F)).exists.choose
  let T := globalThetaEigendistribution c
  have hT : Δ𝔽 c ∈ adelicEigendistributions c := by
    rw [adelicEigendistributions_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hpull : pull(K𝔽) T = Δ𝔽 c :=
    ContinuousLinearMap.ext (globalThetaEigendistribution_mk c)
  have hχ (g : (m𝔽).ker) : c g.val = (ω g : ℂ) := DFunLike.congr_fun hc g
  have hμ := (MeasureTheory.measureReal_univ_pos (μ := μ)).ne'
  with_reducible_and_instances
    exact thetaProbabilityAverage_apply_of_weight μ hμ (ρ.comp (m𝔽).ker.subtype) ω avg
      (existsUnique_globalThetaIsotypicAverage (F := F) ω).exists.choose_spec
      ((K𝔽).mkQL f) T (fun g ↦ by
        rw [MonoidHom.comp_apply, Subgroup.subtype_apply]
        exact (adelicEigendistribution_descends_weight c (Δ𝔽 c) hT T hpull g.val ((K𝔽).mkQL f)).trans
          (congrArg (· * T ((K𝔽).mkQL f)) (hχ g)))

-- The global embedding in Theorem 4.5.3.4(2) is already stated as
-- `globalThetaQuotient_transpose_isEmbedding` in §4.2.

/-- Vanishing normalized evaluations force the global zeta integral to vanish at exponent
two: there it is the Gaussian factor times the normalized eigendistribution. -/
private theorem globalThetaTranspose_range_integral (f : ℬ(𝔸[F]))
    (hf : ∀ c, adelicNormalizedEigendistribution_prev (F := F) c f = 0) (χ : PontryaginDual C𝔽) :
    globalIdelicZetaIntegral f (ideleClassNormTwist χ 2) = 0 := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  rw [← globalIdelicZFunction_eq_integral f (globalTwist_mem_rightHalf χ h2),
    globalHomogeneousThetaTranspose_range_zeta f χ 2 h2, hf, mul_zero]

/-- Character uniqueness on the convergent line `Re s = 2` separates global theta classes. -/
private theorem globalThetaTranspose_range_separating (x : GlobalAdelicThetaSpace F)
    (hx : ∀ c, globalThetaEigendistribution (F := F) c x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := (K𝔽).mkQ_surjective x
  have hf (c : QuasiCharacter C𝔽) : adelicNormalizedEigendistribution_prev c f = 0 :=
    (mul_eq_zero.mp ((globalThetaEigendistribution_mk c f).symm.trans (hx c))).resolve_left
      (inv_ne_zero sqrtDiscr_ne_zero)
  let : MeasurableSpace C𝔽 := borel _
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let : T2Space C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let : LocallyCompactSpace C𝔽 := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.2.1
  let μ := ideleClassTamagawaMeasure F
  let : μ.IsHaarMeasure := (ideleClassTamagawaMeasure_isWeil F).1
  let : μ.Regular := (ideleClassTamagawaMeasure_isWeil F).2.1
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  let w := ideleClassNormTwist (1 : PontryaginDual C𝔽) 2
  have hθ : adelicTheta f = 0 := by
    refine eq_zero_of_weighted_integrals μ _ w
      (globalThetaMellinIntegral_integrable f w (globalTwist_mem_rightHalf 1 h2)) fun χ ↦ ?_
    have heval := globalThetaTranspose_range_integral f hf χ
    rw [(globalIdelicZetaIntegral_eq_thetaIntegral f _ (globalTwist_mem_rightHalf χ h2)).2]
      at heval
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans heval
    change adelicTheta f g * (1 * _ ^ (2 : ℂ)) * (χ g : ℂ) =
      adelicTheta f g * ((χ g : ℂ) * _ ^ (2 : ℂ))
    rw [one_mul, mul_right_comm, mul_assoc]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hθ)

/-- A continuous linear map with closed range that sends a family with dense span onto another
family has the closed span of the second family as its range. -/
private theorem globalThetaTranspose_range_of_dense {X Y I : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (L : X →L[ℂ] Y) (D : I → X) (G : I → Y)
    (hd : Dense (Submodule.span ℂ (Set.range D) : Set X)) (hG : ∀ i, L (D i) = G i)
    (hcl : IsClosed (Set.range L)) :
    Set.range L = closure (Submodule.span ℂ (Set.range G) : Set Y) := by
  have hs : L.toLinearMap '' Set.range D = Set.range G :=
    (Set.range_comp L.toLinearMap D).symm.trans (congrArg Set.range (funext hG))
  have hi := congrArg (fun p : Submodule ℂ Y ↦ (p : Set Y))
    ((Submodule.map_span L.toLinearMap (Set.range D)).trans (congrArg (Submodule.span ℂ) hs))
  change L '' (Submodule.span ℂ (Set.range D) : Set X) = _ at hi
  rw [← hi]
  exact le_antisymm (L.continuous.range_subset_closure_image_dense hd)
    (closure_minimal (Set.image_subset_range _ _) hcl)

/-- Paper: Theorem 4.5.3.4(2), p. 238.
The range of the ordinary global theta transpose is the strongly closed span of
all normalized adelic eigendistributions pulled back from the theta quotient. -/
theorem globalThetaTranspose_range_allWeights :
    Set.range (pull(K𝔽)) =
      closure (Submodule.span ℂ (Set.range Δ𝔽) :
        Set D(ℬ(𝔸[F]))) := by
  let E := GlobalAdelicThetaSpace F
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : T2Space E := globalAdelicThetaSpace_t2_iff_isClosed.mpr adelicTheta_ker_isClosed
  let : PolynormableSpace ℂ E := globalAdelicThetaSpace_polynormable
  let : MontelSpace ℂ E := globalAdelicThetaSpace_montel
  have hN : IsNuclearTVS.{0} (StrongDual ℂ E) := globalAdelicThetaSpace_strongDual_nuclear (F := F)
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hN.2.1
  have hd : Dense (Submodule.span ℂ (Set.range (globalThetaEigendistribution (F := F))) :
      Set (StrongDual ℂ E)) := by
    with_reducible_and_instances
      exact dense_span_of_separating_strongDual (globalThetaEigendistribution (F := F))
        globalThetaTranspose_range_separating
  exact globalThetaTranspose_range_of_dense (pull(K𝔽))
    (globalThetaEigendistribution (F := F)) Δ𝔽 hd
    (fun c ↦ ContinuousLinearMap.ext fun f ↦ globalThetaEigendistribution_mk c f)
    (globalThetaQuotient_transpose_isClosed_range (F := F))

/-- Paper: Theorem 4.5.3.4(2), p. 238.
The unitary twists on the prescribed line strongly generate the full transpose range. -/
theorem globalThetaTranspose_range (σ : ℝ) (hσ : 1 < σ) :
    Set.range (pull(K𝔽)) =
      closure (Submodule.span ℂ (Set.range (fun χ : PontryaginDual C𝔽 ↦
        Δ𝔽 (ideleClassNormTwist χ σ))) : Set D(ℬ(𝔸[F]))) := by
  -- Entire continuation gives the same closure at any real abscissa.
  rw [globalThetaTranspose_range_allWeights]
  let E := ℬ(𝔸[F])
  have hN : IsNuclearTVS.{0} E := (adeleSchwartz_nuclear (F := F)).2
  let : T2Space E := hN.1
  let : PolynormableSpace ℂ E := hN.2.1
  let : MontelSpace ℂ E := (adeleSchwartz_montel (F := F)).2.2
  have hD : IsNuclearTVS.{0} (StrongDual ℂ E) := (adeleSchwartz_strongDual_nuclear (F := F)).2
  let : PolynormableSpace ℂ (StrongDual ℂ E) := hD.2.1
  with_reducible_and_instances
    simpa only [globalThetaTranspose_chart_eq, Set.image_univ, Set.mem_univ, Set.ofPred_true] using
      thetaTranspose_closedSpan_fixedLine (E := E) m𝔽 (isProperMap_ideleClassNorm F).continuous
        Δ𝔽 univ σ
        (fun c ↦ by simpa only [globalThetaTranspose_chart_eq] using exists_ideleClassNormTwist c)
        (fun _ _ _ _ ↦ mem_univ _)
        (fun χ f ↦ by simpa only [globalThetaTranspose_chart_eq] using
          analytic_eval_normalized (adelicNormalizedEigendistribution_holomorphic χ) f)

end StructureTheorem

end RiemannMasullo
