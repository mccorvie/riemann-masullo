module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec3b
public import RiemannMasullo.Ch03_IdelicZeta.Sec3_Examples
import RiemannMasullo.ForMathlib.Analysis.Distribution.SchwartzSpace.Gaussian
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # A flat real test and the removal of a finite pole -/

@[expose] public noncomputable section

namespace RiemannMasullo

open Filter IsDedekindDomain MeasureTheory NumberField Polynomial Set
open scoped Classical NNReal Topology

section LogGaussian

/-- Paper: Example 4.3.3.5, p. 197. On the two real sign components take the Gaussian
in log |x| and extend it by zero at the origin. -/
def realLogGaussian (x : ℝ) : ℂ :=
  if x = 0 then 0 else (Real.exp (-(Real.log |x|) ^ 2) : ℂ)

/-- Paper: Example 4.3.3.5, p. 197. At x = ±exp(u), the representative of
weight b has value exp(bu − u²). -/
theorem realLogGaussian_weighted (b u : ℝ) (ε : Fin 2) :
    let x := (-1 : ℝ) ^ ε.val * Real.exp u
    (|x| ^ b : ℝ) * realLogGaussian x = (Real.exp (b * u - u ^ 2) : ℂ) := by
  dsimp only
  have ha : |(-1 : ℝ) ^ ε.val * Real.exp u| = Real.exp u := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos u)]
  have hx : (-1 : ℝ) ^ ε.val * Real.exp u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_ne_zero _)
  rw [realLogGaussian, ite_eq_right hx, ha, Real.log_exp, ← Real.exp_mul, ← Complex.ofReal_mul,
    ← Real.exp_add, mul_comm u b, sub_eq_add_neg]

/-- Paper: Example 4.3.3.5, p. 197. Completing the square centers the weighted
Gaussian at b/2. -/
theorem realLogGaussian_complete_square (b u : ℝ) :
    Real.exp (b * u - u ^ 2) = Real.exp (b ^ 2 / 4) * Real.exp (-(u - b / 2) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The completed square gives a translate and scalar multiple of the Schwartz Gaussian. -/
private theorem realLogGaussian_weighted_schwartz (b : ℝ) :
    ∃ g : SchwartzMap ℝ ℝ, ∀ u : ℝ, g u = Real.exp (b * u - u ^ 2) := by
  refine ⟨Real.exp (b ^ 2 / 4) •
    (SchwartzMap.gaussian (E := ℝ) 1 zero_lt_one).compSubConstCLM ℝ (b / 2), fun u ↦ ?_⟩
  rw [realLogGaussian_complete_square, smul_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.gaussian_apply, smul_eq_mul, neg_mul, one_mul, Real.norm_eq_abs, sq_abs]

/-- Paper: Example 4.3.3.5, p. 197. On either sign component every logarithmic
derivative of the weighted representative, including order zero, is Schwartz. -/
theorem realLogGaussian_weighted_deriv_schwartz (b : ℝ) (ε : Fin 2) (m : ℕ) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ u : ℝ, g u =
      iteratedDeriv m (fun t : ℝ ↦
        let x := (-1 : ℝ) ^ ε.val * Real.exp t
        (|x| ^ b : ℝ) * realLogGaussian x) u := by
  obtain ⟨g, hg⟩ := realLogGaussian_weighted_schwartz b
  have hbase : (⇑(g.postcompCLM Complex.ofRealCLM) : ℝ → ℂ) =
      (fun t : ℝ ↦
        let x := (-1 : ℝ) ^ ε.val * Real.exp t
        (|x| ^ b : ℝ) * realLogGaussian x) := by
    funext u
    rw [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, hg]
    exact (realLogGaussian_weighted b u ε).symm
  rw [← hbase]
  induction m with
  | zero => exact ⟨g.postcompCLM Complex.ofRealCLM, fun _ ↦ rfl⟩
  | succ m ih =>
      obtain ⟨gₘ, hgₘ⟩ := ih
      refine ⟨SchwartzMap.derivCLM ℂ ℂ gₘ, fun u ↦ ?_⟩
      rw [SchwartzMap.derivCLM_apply, funext hgₘ, iteratedDeriv_succ]

/-- Paper: Example 4.3.3.5, p. 197. The polynomials in the ordinary derivatives
start at one and satisfy Pₘ₊₁ = Pₘ′ − (2X + m)Pₘ. -/
def logGaussianDerivPolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 =>
    let P := logGaussianDerivPolynomial m
    derivative P - (2 * X + C (m : ℝ)) * P

/-- Paper: Example 4.3.3.5, p. 197. The initial derivative polynomial is one. -/
theorem logGaussianDerivPolynomial_zero : logGaussianDerivPolynomial 0 = 1 := by
  rfl

/-- Paper: Example 4.3.3.5, p. 197. The next derivative polynomial is obtained
by differentiating and subtracting (2X + m)Pₘ. -/
theorem logGaussianDerivPolynomial_succ (m : ℕ) :
    logGaussianDerivPolynomial (m + 1) =
      derivative (logGaussianDerivPolynomial m) - (2 * X + C (m : ℝ)) * logGaussianDerivPolynomial m := by
  rfl

/-- Differentiating the off-origin formula yields the next derivative polynomial. -/
private theorem realLogGaussian_hasDerivAt_formula (m : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt
      (fun y : ℝ ↦ (((y ^ m)⁻¹ * (logGaussianDerivPolynomial m).eval (Real.log y) *
        Real.exp (-(Real.log y) ^ 2) : ℝ) : ℂ))
      (((x ^ (m + 1))⁻¹ * (logGaussianDerivPolynomial (m + 1)).eval (Real.log x) *
        Real.exp (-(Real.log x) ^ 2) : ℝ) : ℂ) x := by
  let P := logGaussianDerivPolynomial m
  have hlog := Real.hasDerivAt_log hx
  have hpow : HasDerivAt (fun y : ℝ ↦ (y ^ m)⁻¹) (-(m : ℝ) * (x ^ (m + 1))⁻¹) x := by
    have he : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    simpa only [he, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast] using
      hasDerivAt_zpow (-(m : ℤ)) x (Or.inl hx)
  have hP := (P.hasDerivAt (Real.log x)).comp x hlog
  have hexp := (hlog.pow 2).neg.exp
  apply ((hpow.mul hP).mul hexp).ofReal_comp.congr_deriv
  rw [logGaussianDerivPolynomial_succ]
  simp only [P, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C, pow_succ x m, mul_inv_rev,
    Pi.mul_apply, Pi.neg_apply, Pi.pow_apply]
  apply congrArg Complex.ofReal
  ring

/-- Paper: Example 4.3.3.5, p. 197. Away from zero the m-th derivative is
x⁻ᵐ times Pₘ(log |x|) times the Gaussian. -/
theorem realLogGaussian_iteratedDeriv (m : ℕ) (x : ℝ) (hx : x ≠ 0) :
    let u := Real.log |x|
    iteratedDeriv m realLogGaussian x =
      (((x ^ m)⁻¹ * (logGaussianDerivPolynomial m).eval u * Real.exp (-u ^ 2) : ℝ) : ℂ) := by
  dsimp only
  simp only [Real.log_abs]
  induction m generalizing x with
  | zero =>
      simp [realLogGaussian, hx, Real.log_abs, logGaussianDerivPolynomial_zero]
  | succ m ih =>
      have he : iteratedDeriv m realLogGaussian =ᶠ[𝓝 x]
          fun y : ℝ ↦ (((y ^ m)⁻¹ * (logGaussianDerivPolynomial m).eval (Real.log y) *
            Real.exp (-(Real.log y) ^ 2) : ℝ) : ℂ) := by
        filter_upwards [eventually_ne_nhds hx] with y hy using ih y hy
      rw [iteratedDeriv_succ, he.deriv_eq]
      exact (realLogGaussian_hasDerivAt_formula m x hx).deriv

/-- In logarithmic coordinates, a polynomial factor preserves the weighted Schwartz decay. -/
private theorem realLogGaussian_polynomial_schwartz (P : Polynomial ℝ) (b : ℝ) :
    ∃ g : SchwartzMap ℝ ℝ, ∀ u : ℝ,
      g u = Real.exp (b * u) * P.eval u * Real.exp (-u ^ 2) := by
  have hP : (fun u : ℝ ↦ P.eval u).HasTemperateGrowth := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
        simpa only [Polynomial.eval_add] using hP.fun_add hQ
    | monomial n a =>
        simp only [Polynomial.eval_monomial]
        fun_prop
  obtain ⟨g, hg⟩ := realLogGaussian_weighted_schwartz b
  refine ⟨SchwartzMap.smulLeftCLM ℝ (fun u ↦ P.eval u) g, fun u ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul, hg, sub_eq_add_neg, Real.exp_add]
  ring

/-- Paper: Example 4.3.3.5, p. 197. As u tends to minus infinity the Gaussian
dominates Pₘ(u) times exp(−(N + m)u). -/
theorem logGaussianDerivPolynomial_decay (m : ℕ) (N : ℝ) (hN : 0 ≤ N) :
    Tendsto (fun u : ℝ ↦ Real.exp (-(N + m) * u) * (logGaussianDerivPolynomial m).eval u *
      Real.exp (-u ^ 2)) atBot (𝓝 0) := by
  obtain ⟨g, hg⟩ := realLogGaussian_polynomial_schwartz (logGaussianDerivPolynomial m) (-(N + m))
  exact (g.tendsto_cocompact.mono_left atBot_le_cocompact).congr hg

/-- An additive power weight shifts the exponential weight in log coordinates.
Taking the norm gives the same formula on both sign components. -/
private theorem realLogGaussian_weighted_iteratedDeriv_norm (m : ℕ) (b x : ℝ) (hx : x ≠ 0) :
    |x| ^ b * ‖iteratedDeriv m realLogGaussian x‖ =
      ‖Real.exp ((b - m) * Real.log |x|) * (logGaussianDerivPolynomial m).eval (Real.log |x|) *
        Real.exp (-(Real.log |x|) ^ 2)‖ := by
  have hweight : |x| ^ b * (|x| ^ m)⁻¹ = Real.exp ((b - m) * Real.log |x|) := by
    rw [mul_comm (b - (m : ℝ)), Real.exp_mul, Real.exp_log (abs_pos.mpr hx),
      Real.rpow_sub_natCast (abs_pos.mpr hx).ne', div_eq_mul_inv]
  rw [realLogGaussian_iteratedDeriv m x hx, Complex.norm_real]
  simp only [norm_mul, norm_inv, norm_pow, Real.norm_eq_abs x,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← hweight]
  ring

/-- Paper: Example 4.3.3.5, p. 197. Each ordinary derivative divided by |x|ᴺ
tends to zero at the origin through both signs. -/
theorem realLogGaussian_iteratedDeriv_div_tendsto (m : ℕ) (N : ℝ) (hN : 0 ≤ N) :
    Tendsto (fun x : ℝ ↦ iteratedDeriv m realLogGaussian x / (|x| ^ N : ℝ))
      (𝓝[≠] 0) (𝓝 0) := by
  have h := (logGaussianDerivPolynomial_decay m N hN).comp Real.tendsto_log_nhdsNE_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx₀ : x ≠ 0 := hx
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) N),
    div_eq_inv_mul, ← Real.rpow_neg (abs_nonneg x),
    realLogGaussian_weighted_iteratedDeriv_norm m (-N) x hx₀]
  simp only [Function.comp_apply, Real.log_abs, sub_eq_add_neg, neg_add]

/-- If the current derivative vanishes at zero, its slope there tends to zero as well. -/
private theorem realLogGaussian_iteratedDeriv_hasDerivAt_zero (m : ℕ)
    (hm : iteratedDeriv m realLogGaussian 0 = 0) :
    HasDerivAt (iteratedDeriv m realLogGaussian) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := realLogGaussian_iteratedDeriv_div_tendsto m 1 zero_le_one
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr fun x ↦ ?_
  simp only [norm_div, Complex.norm_real, Real.rpow_one, Real.norm_eq_abs, abs_abs,
    slope_def_module, sub_zero, hm, norm_smul, norm_inv]
  rw [div_eq_inv_mul]

/-- Paper: Example 4.3.3.5, p. 197. Every derivative of the extension has value zero at zero. -/
theorem realLogGaussian_iteratedDeriv_zero (m : ℕ) : iteratedDeriv m realLogGaussian 0 = 0 := by
  induction m with
  | zero => simp [realLogGaussian]
  | succ m ih =>
      rw [iteratedDeriv_succ]
      exact (realLogGaussian_iteratedDeriv_hasDerivAt_zero m ih).deriv

/-- Paper: Example 4.3.3.5, p. 197. The difference quotient of each extended
derivative at zero tends to zero. -/
theorem realLogGaussian_differenceQuotient (m : ℕ) :
    Tendsto (fun x : ℝ ↦ (iteratedDeriv m realLogGaussian x - iteratedDeriv m realLogGaussian 0) /
      (x : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  have h := (realLogGaussian_iteratedDeriv_hasDerivAt_zero m
    (realLogGaussian_iteratedDeriv_zero m)).tendsto_slope
  refine h.congr fun x ↦ ?_
  rw [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Paper: Example 4.3.3.5, p. 197. The zero extension belongs to the flat
subspace of the additive real Schwartz space. -/
theorem realLogGaussian_flat :
    ∃ f : SchwartzMap ℝ ℂ, (⇑f : ℝ → ℂ) = realLogGaussian ∧ f ∈ realSchwartzFlatAtOrigin := by
  refine ⟨⟨realLogGaussian, ?_, ?_⟩, rfl, ?_⟩
  · apply contDiff_of_differentiable_iteratedDeriv
    intro m _ x
    by_cases hx : x = 0
    · subst x
      exact (realLogGaussian_iteratedDeriv_hasDerivAt_zero m
        (realLogGaussian_iteratedDeriv_zero m)).differentiableAt
    · refine ((realLogGaussian_hasDerivAt_formula m x hx).congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [eventually_ne_nhds hx] with y hy
      simpa only [Real.log_abs] using realLogGaussian_iteratedDeriv m y hy
  · intro k m
    obtain ⟨g, hg⟩ := realLogGaussian_polynomial_schwartz (logGaussianDerivPolynomial m) (k - m)
    refine ⟨SchwartzMap.seminorm ℝ 0 0 g, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    by_cases hx : x = 0
    · simp only [hx, realLogGaussian_iteratedDeriv_zero, norm_zero, mul_zero]
      exact apply_nonneg _ _
    · rw [Real.norm_eq_abs, ← Real.rpow_natCast, realLogGaussian_weighted_iteratedDeriv_norm m _ x hx,
        ← hg]
      exact g.norm_le_seminorm ℝ _
  · exact (mem_realSchwartzFlatAtOrigin_iff _).mpr realLogGaussian_iteratedDeriv_zero

end LogGaussian

section RationalPrime

set_option quotPrecheck false

attribute [local instance] instMeasurableSpaceUnitsAdicCompletionSec4
  instMeasurableSpaceCompletion_riemannMasullo

variable (p : Nat.Primes)
local notation "v" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "S" => ({v} : Finset (HeightOneSpectrum (𝓞 ℚ)))
local notation "K" => HeightOneSpectrum.adicCompletion ℚ v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "Aₛ" => SAdeleRing ℚ S
local notation "w" => Rat.infinitePlace
local notation "cₛ" => quasiCharacterNormTwist (G := SIdeleQuotient ℚ S)
  (sIdeleQuotientNorm ℚ S)
  (isProperMap_sIdeleQuotientNorm ℚ S).continuous 1
local notation "cₚ" => quasiCharacterNormTwist (Units.map nnNormHom.toMonoidHom)
  (continuous_finiteLocalModule v) 1
local notation "Bₚ" => finiteStandardGaussian v 1
local notation "μₚ" => finiteLocalMultiplicativeTamagawaMeasure ℚ v
local notation "hₚ" => (ratPadicUnitMass p : ℂ)
local notation "shell(" j ")" => {u : Kˣ | ‖u.val‖ = (p.val : ℝ) ^ (-(j : ℤ))}
local notation "γℝ(" s ")" => (Real.pi : ℂ) ^ (-(s : ℂ) / 2) * Complex.Gamma (s / 2)

/-- Paper: Example 4.3.4.6, p. 207. Restrict the standard rational adelic Gaussian
to its real and p-adic factors. -/
def ratPrimeLocalGaussian : SchwartzBruhat (Multiplicative Aₛ) :=
  (sAdeleSchwartz_exists_zeroTailRestriction ℚ S (adelicStandardGaussian (F := ℚ) 1)).choose

/-- Paper: Example 4.3.4.6, p. 207. The S-local test is the real Gaussian times
the indicator of the p-adic integer ring. -/
theorem ratPrimeLocalGaussian_apply (x : Aₛ) :
    ratPrimeLocalGaussian p (Multiplicative.ofAdd x) =
      (Real.exp (-Real.pi * ‖x.1 w‖ ^ 2) : ℂ) *
        (O : Set K).indicator (fun _ ↦ (1 : ℂ)) (x.2 ⟨v, Finset.mem_singleton_self _⟩) := by
  let y : NumberField.AdeleRing (𝓞 ℚ) ℚ := (x.1,
    RestrictedProduct.mk (fun q ↦ if hq : q ∈ S then x.2 ⟨q, hq⟩ else 0) (by
      filter_upwards [Finset.eventually_cofinite_notMem S] with q hq
      rw [dite_eq_right hq]
      exact (q.adicCompletionIntegers ℚ).zero_mem))
  have hzero (q : HeightOneSpectrum (𝓞 ℚ)) (hq : q ∉ S) : y.2 q = 0 :=
    dite_eq_right hq
  have htail : finiteAdeleTailProjection ℚ S y.2 = 0 :=
    RestrictedProduct.ext _ _ fun q ↦ hzero q.val q.property
  have hcoord (q : S) : y.2 q.val = x.2 q := by
    change (if hq : q.val ∈ S then x.2 ⟨q.val, hq⟩ else 0) = x.2 q
    rw [dite_eq_left q.property]
  have hproj : adeleProjection ℚ S y = x := Prod.ext rfl (funext hcoord)
  have hs := (sAdeleSchwartz_exists_zeroTailRestriction ℚ S
    (adelicStandardGaussian (F := ℚ) 1)).choose_spec y htail
  rw [hproj] at hs
  change ratPrimeLocalGaussian p (Multiplicative.ofAdd x) = _ at hs
  rw [hs, normalizedAdelicGaussian_apply, Fintype.prod_subsingleton _ w]
  have hreal : infiniteStandardGaussian w 1 (Multiplicative.ofAdd (y.1 w)) =
      (Real.exp (-Real.pi * ‖x.1 w‖ ^ 2) : ℂ) := by
    change infiniteStandardGaussianValue w 1 (x.1 w) = _
    have hnorm :
        ‖InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace (x.1 w)‖ =
          ‖x.1 w‖ :=
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        Rat.isReal_infinitePlace).norm_map_of_map_zero
          (map_zero (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)) _
    rw [infiniteStandardGaussianValue, dite_eq_left Rat.isReal_infinitePlace]
    dsimp only
    split
    · rw [one_mul, ← hnorm, Real.norm_eq_abs, sq_abs]
    · rename_i h
      exact (h rfl).elim
  have hfin (q : HeightOneSpectrum (𝓞 ℚ)) (z : q.adicCompletion ℚ) :
      finiteStandardGaussian q (finitePlaceRestriction ℚ q (ideleClassNormTwist 1 0))
        (Multiplicative.ofAdd z) =
        (q.adicCompletionIntegers ℚ : Set (q.adicCompletion ℚ)).indicator (fun _ ↦ (1 : ℂ)) z := by
    have hc : finitePlaceRestriction ℚ q (ideleClassNormTwist 1 0) = 1 := by
      ext1 u
      change (1 : ℂ) * (_ ^ (0 : ℂ)) = 1
      rw [Complex.cpow_zero, mul_one]
    rw [hc]
    obtain ⟨r, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.surjective q
    exact ratPadic_integerBall_apply r z
  refine congrArg₂ (· * ·) hreal ?_
  rw [finprod_eq_single _ v]
  · rw [hfin, hcoord ⟨v, Finset.mem_singleton_self _⟩]
  · intro q hq
    rw [hfin, hzero q (by simpa only [Finset.mem_singleton] using hq),
      Set.indicator_of_mem (q.adicCompletionIntegers ℚ).zero_mem]

private theorem ratPrimeLocalGaussian_mem_integerUnits (u : Kˣ) :
    u ∈ ((O).units : Set Kˣ) ↔ ‖u.val‖ = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.trans
    Valued.toNormedField.norm_eq_one_iff.symm

private theorem ratPrimeLocalGaussian_prime_absNorm : (v).asIdeal.absNorm = p.val := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hg : Rat.HeightOneSpectrum.natGenerator v = p.val :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)
  have hspan : Ideal.span {(p.val : 𝓞 ℚ)} = (v).asIdeal := by
    apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
    change Ideal.map e.toRingHom _ = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hg]
    exact Rat.HeightOneSpectrum.span_natGenerator v
  rw [← hspan, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem ratPrimeLocalGaussian_shell_measurable (j : ℤ) : MeasurableSet shell(j) := by
  let : BorelSpace Kˣ := ⟨rfl⟩
  exact (isClosed_eq (continuous_norm.comp Units.continuous_val) continuous_const).measurableSet

private theorem ratPrimeLocalGaussian_finiteTwist_apply (s : ℂ) (u : Kˣ) :
    cₚ s u = (‖u.val‖ : ℂ) ^ s := by
  change (1 : ℂ) * (‖u.val‖ : ℂ) ^ s = _
  exact one_mul _

private theorem ratPrimeLocalGaussian_shell_mass (j : ℤ) : (μₚ).real shell(j) = ratPadicUnitMass p := by
  let : BorelSpace Kˣ := ⟨rfl⟩
  let : (μₚ).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v
  obtain ⟨b, hb⟩ :=
    (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let π : Kˣ := Units.mk0 (b : K) hb.ne_zero
  have hπ : ‖(π : Kˣ).val‖ = (p.val : ℝ)⁻¹ := by
    change ‖(b : K)‖ = _
    rw [norm_uniformizer_adicCompletion («K» := ℚ) v (b : K) hb,
      ratPrimeLocalGaussian_prime_absNorm]
  have hp : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hn : ‖(π ^ (-j)).val‖ = (p.val : ℝ) ^ j := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hπ, zpow_neg, inv_zpow, inv_inv]
  have he : shell(j) = (fun u : Kˣ ↦ π ^ (-j) * u) ⁻¹' (O).units := by
    ext u
    change ‖u.val‖ = (p.val : ℝ) ^ (-j) ↔ π ^ (-j) * u ∈ (O).units
    refine Iff.trans ?_ (ratPrimeLocalGaussian_mem_integerUnits p (π ^ (-j) * u)).symm
    rw [Units.val_mul, norm_mul, hn,
      ← eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero j hp), mul_one, ← zpow_neg]
  change ((μₚ) shell(j)).toReal = _
  rw [he, measure_preimage_mul]
  rfl

/-- Paper: Example 4.3.4.6, p. 207. The j-th integral shell contributes
hₚ p⁻ʲˢ to the local integral on the positive half-plane. -/
theorem ratPrimeLocalGaussian_shell_integral (j : ℕ) (s : ℂ) (hs : 0 < s.re) :
    (∫ u in shell(j), Bₚ (Multiplicative.ofAdd u.val) * cₚ s u ∂μₚ) =
      hₚ * (p.val : ℂ) ^ (-(j : ℂ) * s) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have he (u : Kˣ) (hu : u ∈ shell(j)) :
      Bₚ (Multiplicative.ofAdd u.val) * cₚ s u = (p.val : ℂ) ^ (-(j : ℂ) * s) := by
    change ‖u.val‖ = (p.val : ℝ) ^ (-(j : ℤ)) at hu
    have hO : u.val ∈ (O : Set K) := by
      change Valued.v u.val ≤ 1
      rw [← Valued.toNormedField.norm_le_one_iff, hu, zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_zpow₀ hp.le (by positivity))
    rw [ratPadic_integerBall_apply, indicator_of_mem hO, one_mul,
      ratPrimeLocalGaussian_finiteTwist_apply, hu, zpow_neg, zpow_natCast,
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity),
      ← Complex.cpow_neg, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← Complex.natCast_cpow_natCast_mul, ← neg_mul_eq_mul_neg, neg_mul]
  rw [setIntegral_congr_fun (ratPrimeLocalGaussian_shell_measurable p j) he,
    setIntegral_const, ratPrimeLocalGaussian_shell_mass, Complex.real_smul]

local notation "circleEmbedding" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "mₛ" => sIdeleQuotientNorm ℚ S
local notation "tₛ" => quasiCharacterNormTwist mₛ (isProperMap_sIdeleQuotientNorm ℚ S).continuous
  ((circleEmbedding).comp (1 : PontryaginDual (SIdeleQuotient ℚ S)))
local notation "m∞" => ((Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w :
  (w).Completionˣ →* ℝ≥0ˣ)
local notation "t∞" => quasiCharacterNormTwist m∞ (continuous_infiniteLocalModule w)
  ((circleEmbedding).comp (1 : PontryaginDual (w).Completionˣ))

private theorem ratPrimeLocalGaussian_global_chart (s : ℂ) : tₛ s = cₛ s := rfl

private theorem ratPrimeLocalGaussian_real_restriction (s : ℂ) :
    sLocalInfiniteRestriction w (cₛ s) = t∞ s := by
  ext1 u
  rw [← ratPrimeLocalGaussian_global_chart, sLocalInfiniteRestriction_normTwist]
  let a : ℂ := (((m∞ u).val : ℝ≥0) : ℝ)
  change a ^ s = (1 : ℂ) * a ^ s
  exact (one_mul _).symm

/-- Paper: Example 4.3.4.6, p. 207. The even Gaussian integral at the real
place is π⁻ˢᐟ² Γ(s/2) on its half-plane of convergence. -/
theorem ratPrimeLocalGaussian_real_integral (s : ℂ) (hs : 0 < s.re) :
    localIdelicZetaIntegral (infiniteLocalMultiplicativeTamagawaMeasure ℚ w)
      (fun x ↦ infiniteStandardGaussian w 1 (Multiplicative.ofAdd x))
      (sLocalInfiniteRestriction w (cₛ s)) = γℝ(s) := by
  rw [ratPrimeLocalGaussian_real_restriction]
  have h := infiniteLocalIdelicZFunction_standardGaussian w 1 s hs
  change infiniteLocalIdelicZFunction w (infiniteStandardGaussian w 1) (t∞ s) =
    infiniteLocalEulerFactor w (t∞ s) at h
  rw [infiniteLocalIdelicZFunction_eq_integral w (infiniteStandardGaussian w 1) 1
        (s := s) hs, infiniteLocalEulerFactor_real_norm w Rat.isReal_infinitePlace] at h
  exact h

local notation "vₚ" => (⟨v, Finset.mem_singleton_self _⟩ : S)

private theorem ratPrimeLocalGaussian_finiteRestriction (s : ℂ) :
    sLocalFiniteRestriction vₚ (cₛ s) = cₚ s := by
  apply ContinuousMonoidHom.ext
  intro u
  obtain ⟨y, hy⟩ : ∃ y : SIdeleQuotient ℚ S, ∀ c : QuasiCharacter (SIdeleQuotient ℚ S),
      sLocalFiniteRestriction vₚ c u = c y := ⟨_, fun _ ↦ rfl⟩
  have hn : sLocalFiniteRestriction vₚ (cₛ 1) u = (‖u.val‖ : ℂ) :=
    sLocalFiniteRestriction_norm vₚ u
  rw [hy] at hn ⊢
  let N : ℂ := (((sIdeleQuotientNorm ℚ S y : ℝ≥0) : ℝ) : ℂ)
  change (1 : ℂ) * N ^ (1 : ℂ) = _ at hn
  change (1 : ℂ) * N ^ s = (1 : ℂ) * (‖u.val‖ : ℂ) ^ s
  rw [one_mul, Complex.cpow_one] at hn
  rw [hn]

private theorem ratPrimeLocalGaussian_realValue (y : Rat.infinitePlace.Completion) :
    infiniteStandardGaussian w 1 (Multiplicative.ofAdd y) =
      (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ) := by
  let hw := Rat.isReal_infinitePlace
  let r := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  have hn : ‖r y‖ = ‖y‖ :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).isometry.norm_map_of_map_zero
      (map_zero r) y
  have hsq : r y ^ 2 = ‖y‖ ^ 2 := by
    rw [← hn, Real.norm_eq_abs, sq_abs]
  change infiniteStandardGaussianValue w 1 y = _
  simp only [infiniteStandardGaussianValue, hw, dite_true, PontryaginDual.one_apply,
    ite_true, one_mul]
  exact congrArg (fun z : ℝ ↦ (Real.exp (-Real.pi * z) : ℂ)) hsq

/-- Paper: Example 4.3.4.6, p. 207. The product formula for the S-idelic
integral has denominator 1 − p⁻ˢ. -/
theorem ratPrimeLocalGaussian_integral (s : ℂ) (hs : 0 < s.re) :
    sLocalIdelicZetaIntegral (ratPrimeLocalGaussian p) (cₛ s) =
      γℝ(s) * (hₚ / (1 - (p.val : ℂ) ^ (-s))) := by
  let : Subsingleton S := ⟨fun q r ↦ Subtype.ext
    ((Finset.mem_singleton.mp q.property).trans (Finset.mem_singleton.mp r.property).symm)⟩
  rw [sLocalIdelicZetaIntegral_pureTensor (cₛ s) ⟨1, s, hs, rfl⟩ (ratPrimeLocalGaussian p)
    (fun q ↦ infiniteStandardGaussian q 1) (fun q ↦ finiteStandardGaussian q.val 1)]
  · rw [Fintype.prod_subsingleton _ w, Fintype.prod_subsingleton _ vₚ,
      ratPrimeLocalGaussian_real_integral p s hs, ratPrimeLocalGaussian_finiteRestriction,
      ratPadic_integerBall_integral p s hs]
  · intro x
    rw [Fintype.prod_subsingleton _ w, Fintype.prod_subsingleton _ vₚ,
      ratPrimeLocalGaussian_realValue, ratPadic_integerBall_apply, ratPrimeLocalGaussian_apply]

private theorem ratPrimeLocalGaussian_meromorphic_gammaReal : Meromorphic Complex.Gammaℝ :=
  fun z ↦ (MeromorphicAt.inv_iff (f := Complex.Gammaℝ)).mp
    (Complex.differentiable_Gammaℝ_inv.analyticAt z).meromorphicAt

local notation "denominator(" s ")" => (1 - (p.val : ℂ) ^ (-(s : ℂ)))
local notation "finiteFactor(" s ")" => (hₚ / denominator(s))

private theorem ratPrimeLocalGaussian_denominator_analytic (s : ℂ) :
    AnalyticAt ℂ (fun z ↦ denominator(z)) s := by
  have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  exact analyticAt_const.sub ((differentiable_id.neg.const_cpow (Or.inl hp)).analyticAt s)

private theorem ratPrimeLocalGaussian_finiteFactor_meromorphic :
    Meromorphic (fun z ↦ finiteFactor(z)) :=
  fun z ↦ (MeromorphicAt.const _ z).div
    (ratPrimeLocalGaussian_denominator_analytic p z).meromorphicAt

private theorem meromorphic_eq_codiscrete_of_eqOn_rightHalf {f g : ℂ → ℂ}
    (hf : MeromorphicOn f univ) (hg : MeromorphicOn g univ)
    (h : ∀ z : ℂ, 0 < z.re → f z = g z) : f =ᶠ[codiscrete ℂ] g := by
  have hn : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have horder : meromorphicOrderAt (f - g) (1 : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr
      ((hn.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ sub_eq_zero.mpr (h z hz))
  apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
  intro z
  have hz := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ (1 : ℂ)) (mem_univ z) horder
  exact (meromorphicOrderAt_eq_top_iff.mp hz).mono fun _ he ↦ sub_eq_zero.mp he

/-- Paper: Example 4.3.4.6, p. 207. The product of the two local factors
gives the S-idelic zeta function as a meromorphic identity. -/
theorem ratPrimeLocalGaussian_zeta :
    (fun s ↦ sLocalIdelicZFunction (ratPrimeLocalGaussian p) (cₛ s)) =ᶠ[codiscrete ℂ]
      (fun s ↦ γℝ(s) * (hₚ / (1 - (p.val : ℂ) ^ (-s)))) := by
  refine meromorphic_eq_codiscrete_of_eqOn_rightHalf
    ((sLocalIdelicZFunction_meromorphic (ratPrimeLocalGaussian p) 1).meromorphicOn)
    (fun z _ ↦ (ratPrimeLocalGaussian_meromorphic_gammaReal z).mul
      (ratPrimeLocalGaussian_finiteFactor_meromorphic p z)) ?_
  intro s hs
  exact (sLocalIdelicZFunction_eq_integral _ ⟨1, s, hs, rfl⟩).trans
    (ratPrimeLocalGaussian_integral p s hs)

private theorem ratPrimeLocalGaussian_gammaReal_order :
    meromorphicOrderAt Complex.Gammaℝ 0 = -1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h₂ : Complex.Gammaℝ 2 ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hΓ : AnalyticAt ℂ Complex.Gammaℝ (2 : ℂ) := by
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt (2 : ℂ)).inv (inv_ne_zero h₂)
    change AnalyticAt ℂ (fun z ↦ ((Complex.Gammaℝ z)⁻¹)⁻¹) 2 at h
    simpa only [inv_inv] using h
  let g (z : ℂ) := (2 * Real.pi : ℂ) * Complex.Gammaℝ (z + 2)
  have hg : AnalyticAt ℂ g 0 := by
    have hshift : AnalyticAt ℂ (fun z : ℂ ↦ z + 2) 0 := analyticAt_id.add analyticAt_const
    exact analyticAt_const.mul (hΓ.comp_of_eq hshift (zero_add (2 : ℂ)))
  change meromorphicOrderAt Complex.Gammaℝ 0 = ((-1 : ℤ) : WithTop ℤ)
  refine (meromorphicOrderAt_eq_int_iff (ratPrimeLocalGaussian_meromorphic_gammaReal 0)).mpr
    ⟨g, hg, ?_, ?_⟩
  · simpa only [g, zero_add] using mul_ne_zero (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hπ) h₂
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with z hz
    have hz' : z ≠ 0 := hz
    change Complex.Gammaℝ z =
      (z - 0) ^ (-1 : ℤ) • ((2 * Real.pi : ℂ) * Complex.Gammaℝ (z + 2))
    rw [sub_zero, zpow_neg_one, smul_eq_mul, Complex.Gammaℝ_add_two hz']
    field_simp

/-- Paper: Example 4.3.4.6, p. 207. The real factor has a simple pole at zero. -/
theorem ratPrimeLocalGaussian_real_order :
    meromorphicOrderAt (fun s ↦ infiniteLocalIdelicZFunction w (infiniteStandardGaussian w 1)
      (sLocalInfiniteRestriction w (cₛ s))) 0 = -1 := by
  simp only [ratPrimeLocalGaussian_real_restriction]
  have he := infiniteLocalIdelicZFunction_standardGaussian_meromorphic w 1
  change (fun s ↦ infiniteLocalIdelicZFunction w (infiniteStandardGaussian w 1) (t∞ s))
    =ᶠ[codiscrete ℂ] (fun s ↦ infiniteLocalEulerFactor w (t∞ s)) at he
  simp only [infiniteLocalEulerFactor_real_norm w Rat.isReal_infinitePlace] at he
  rw [meromorphicOrderAt_congr (he.filter_mono (nhdsNE_le_codiscrete 0))]
  exact ratPrimeLocalGaussian_gammaReal_order

private theorem ratPrimeLocalGaussian_finiteFactor_order :
    meromorphicOrderAt (fun z ↦ finiteFactor(z)) 0 = -1 := by
  have hD := ratPrimeLocalGaussian_denominator_analytic p 0
  have hd : HasDerivAt (fun z ↦ denominator(z)) (Real.log p.val : ℂ) 0 := by
    simpa using ratPadic_denominator_hasDerivAt_period p 0
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hne : deriv (fun z ↦ denominator(z)) 0 ≠ 0 := by
    rw [hd.deriv]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hp).ne'
  have ho : meromorphicOrderAt (fun z ↦ denominator(z)) 0 = 1 := by
    rw [hD.meromorphicOrderAt_eq, hD.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) hne]
    rfl
  have hm : hₚ ≠ 0 := by simp [ratPadicUnitMass_eq_one]
  change meromorphicOrderAt ((fun _ : ℂ ↦ hₚ) / (fun z ↦ denominator(z))) 0 = -1
  rw [meromorphicOrderAt_div (MeromorphicAt.const _ _) hD.meromorphicAt,
    meromorphicOrderAt_const, ite_eq_right hm, ho]
  rfl

/-- Paper: Example 4.3.4.6, p. 207. The finite factor also has a simple pole at zero. -/
theorem ratPrimeLocalGaussian_finite_order :
    meromorphicOrderAt (fun s ↦ finiteLocalIdelicZFunction v Bₚ (cₚ s)) 0 = -1 := by
  have hmer : MeromorphicOn (fun s ↦ finiteLocalIdelicZFunction v Bₚ (cₚ s)) univ :=
    ((finiteLocalIdelicZFunction_existsUnique v Bₚ).exists.choose_spec
      (1 : PontryaginDual Kˣ)).1.meromorphicOn
  have he := meromorphic_eq_codiscrete_of_eqOn_rightHalf hmer
    (meromorphicOn_univ.mpr (ratPrimeLocalGaussian_finiteFactor_meromorphic p)) (fun z hz ↦
      (finiteLocalIdelicZFunction_eq_integral v Bₚ 1 hz).trans (ratPadic_integerBall_integral p z hz))
  rw [meromorphicOrderAt_congr (he.filter_mono (nhdsNE_le_codiscrete 0))]
  exact ratPrimeLocalGaussian_finiteFactor_order p

/-- Paper: Example 4.3.4.6, p. 207. The unmodified S-idelic zeta function
has a double pole at zero. -/
theorem ratPrimeLocalGaussian_order :
    meromorphicOrderAt (fun s ↦ sLocalIdelicZFunction (ratPrimeLocalGaussian p) (cₛ s)) 0 = -2 := by
  rw [meromorphicOrderAt_congr
    ((ratPrimeLocalGaussian_zeta p).filter_mono (nhdsNE_le_codiscrete 0))]
  change meromorphicOrderAt (Complex.Gammaℝ * (fun z ↦ finiteFactor(z))) 0 = -2
  rw [meromorphicOrderAt_mul (ratPrimeLocalGaussian_meromorphic_gammaReal 0)
    (ratPrimeLocalGaussian_finiteFactor_meromorphic p 0), ratPrimeLocalGaussian_gammaReal_order,
    ratPrimeLocalGaussian_finiteFactor_order]
  rfl

/-- Paper: Example 4.3.4.6, p. 207. Principal value sends the p-adic integer
indicator to the unit indicator, including its zero value off the units. -/
theorem ratPrimeLocalGaussian_principalValue_finite (x : K) :
    finitePlacePrincipalValue v Bₚ (Multiplicative.ofAdd x) =
      (Units.val '' (O).units).indicator (fun _ ↦ (1 : ℂ)) x := by
  let : BorelSpace Kˣ := ⟨rfl⟩
  obtain ⟨b, hb⟩ :=
    (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
  let π : Kˣ := Units.mk0 (b : K) hb.ne_zero
  rw [finitePlacePrincipalValue_spec v π hb]
  unfold finitePlacePrincipalValueFun
  let y : K := (↑π⁻¹ : K) * x
  have hU : MeasurableSet ((O).units : Set Kˣ) :=
    (Submonoid.isOpen_units (Valued.isOpen_valuationSubring K)).measurableSet
  have havg (u : Kˣ) (hu : u ∈ (O).units) :
      Bₚ (Multiplicative.ofAdd ((↑u⁻¹ : K) * y)) = Bₚ (Multiplicative.ofAdd y) := by
    have hn : ‖(↑u⁻¹ : K)‖ = 1 :=
      (ratPrimeLocalGaussian_mem_integerUnits p _).mp ((O).units.inv_mem hu)
    have hmem : (↑u⁻¹ : K) * y ∈ (O : Set K) ↔ y ∈ (O : Set K) := by
      change Valued.v ((↑u⁻¹ : K) * y) ≤ 1 ↔ Valued.v y ≤ 1
      rw [← Valued.toNormedField.norm_le_one_iff, ← Valued.toNormedField.norm_le_one_iff,
        norm_mul, hn, one_mul]
    rw [ratPadic_integerBall_apply, ratPadic_integerBall_apply]
    simp only [indicator, hmem]
  change Bₚ (Multiplicative.ofAdd x) - hₚ⁻¹ *
    (∫ u in (O).units, Bₚ (Multiplicative.ofAdd ((↑u⁻¹ : K) * y)) ∂μₚ) = _
  rw [setIntegral_congr_fun hU havg, setIntegral_const, Complex.real_smul]
  change Bₚ (Multiplicative.ofAdd x) - hₚ⁻¹ * (hₚ * Bₚ (Multiplicative.ofAdd y)) = _
  have hm : hₚ ≠ 0 := by simp [ratPadicUnitMass_eq_one]
  rw [inv_mul_cancel_left₀ hm]
  exact finitePlaceDifference_integerIndicator v π hb (ratPadic_integerBall_apply p) x

private theorem ratPrimeLocalGaussian_principalValue_integrand (s : ℂ) (u : Kˣ) :
    finitePlacePrincipalValue v Bₚ (Multiplicative.ofAdd u.val) * cₚ s u =
      ((O).units : Set Kˣ).indicator (fun _ ↦ (1 : ℂ)) u := by
  have hmem : u.val ∈ Units.val '' (O).units ↔ u ∈ ((O).units : Set Kˣ) :=
    ⟨fun ⟨t, ht, he⟩ ↦ (Units.ext he : t = u) ▸ ht, fun hu ↦ ⟨u, hu, rfl⟩⟩
  calc
    _ = (Units.val '' (O).units).indicator (fun _ ↦ (1 : ℂ)) u.val * cₚ s u :=
      congrArg (fun z : ℂ ↦ z * cₚ s u) (ratPrimeLocalGaussian_principalValue_finite p u.val)
    _ = _ := by
      by_cases hu : u ∈ ((O).units : Set Kˣ)
      · have hc : cₚ s u = 1 := by
          change (1 : ℂ) * (‖u.val‖ : ℂ) ^ s = 1
          rw [(ratPrimeLocalGaussian_mem_integerUnits p u).mp hu, Complex.ofReal_one,
            Complex.one_cpow, mul_one]
        rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, hc, mul_one]
      · rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu, zero_mul]

/-- Paper: Example 4.3.4.6, p. 207. After principal value only shell zero
contributes, and its integral is the mass of the units. -/
theorem ratPrimeLocalGaussian_principalValue_shell (j : ℤ) (s : ℂ) :
    (∫ u in shell(j), finitePlacePrincipalValue v Bₚ (Multiplicative.ofAdd u.val) * cₚ s u ∂μₚ) =
      if j = 0 then hₚ else 0 := by
  let : BorelSpace Kˣ := ⟨rfl⟩
  have hshell : MeasurableSet shell(j) :=
    (isClosed_eq (continuous_norm.comp Units.continuous_val) continuous_const).measurableSet
  by_cases hj : j = 0
  · subst j
    have he : shell(0) = ((O).units : Set Kˣ) := by
      ext u
      change ‖u.val‖ = (p.val : ℝ) ^ (-(0 : ℤ)) ↔ u ∈ ((O).units : Set Kˣ)
      rw [neg_zero, zpow_zero, ratPrimeLocalGaussian_mem_integerUnits]
    simp only [ite_true]
    calc
      _ = ∫ _ in shell(0), (1 : ℂ) ∂μₚ :=
        setIntegral_congr_fun hshell fun u hu ↦
          (ratPrimeLocalGaussian_principalValue_integrand p s u).trans
            (indicator_of_mem (he ▸ hu) _)
      _ = hₚ := by
        rw [he, setIntegral_const, Complex.real_smul, mul_one]
        rfl
  · have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    rw [ite_eq_right hj]
    calc
      _ = ∫ _ in shell(j), (0 : ℂ) ∂μₚ := by
        apply setIntegral_congr_fun hshell
        intro u hu
        have hne : u ∉ ((O).units : Set Kˣ) := by
          intro hm
          have hnorm := (ratPrimeLocalGaussian_mem_integerUnits p u).mp hm
          have hpow : (p.val : ℝ) ^ (-j) = 1 := hu.symm.trans hnorm
          exact hj (neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) hp.ne').mp hpow))
        exact (ratPrimeLocalGaussian_principalValue_integrand p s u).trans (indicator_of_notMem hne _)
      _ = 0 := integral_zero _ _

local notation "PVf" => sAdelePrincipalValue ℚ (Finset.Subset.refl S) (ratPrimeLocalGaussian p)

private theorem ratPrimeLocalGaussian_principalValue_finiteIntegral (s : ℂ) :
    localIdelicZetaIntegral μₚ
      (fun x ↦ finitePlacePrincipalValue v Bₚ (Multiplicative.ofAdd x)) (cₚ s) = hₚ := by
  have hzero := ratPrimeLocalGaussian_principalValue_shell p 0 s
  simp only [ite_true] at hzero
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μₚ) (s := shell(0)) ?_).symm.trans hzero
  intro u hu
  have hne : u ∉ ((O).units : Set Kˣ) := by
    intro hm
    apply hu
    change ‖u.val‖ = (p.val : ℝ) ^ (-(0 : ℤ))
    rw [neg_zero, zpow_zero]
    exact (ratPrimeLocalGaussian_mem_integerUnits p u).mp hm
  exact (ratPrimeLocalGaussian_principalValue_integrand p s u).trans (indicator_of_notMem hne _)

private theorem ratPrimeLocalGaussian_archTest :
    ∃ a : SchwartzBruhat (Multiplicative (InfiniteAdeleRing ℚ)),
      ∀ x : InfiniteAdeleRing ℚ,
        a (Multiplicative.ofAdd x) = infiniteStandardGaussian w 1 (Multiplicative.ofAdd (x w)) := by
  let : Unique (InfinitePlace ℚ) := uniqueOfSubsingleton w
  let d : Multiplicative (InfiniteAdeleRing ℚ) ≃ₜ* Multiplicative Rat.infinitePlace.Completion :=
    { (AddEquiv.piUnique (fun t : InfinitePlace ℚ ↦ t.Completion)).toMultiplicative with
      continuous_toFun := continuous_apply w
      continuous_invFun := (Homeomorph.piUnique (fun t : InfinitePlace ℚ ↦ t.Completion)).symm.continuous }
  let : LocallyCompactSpace (Multiplicative (InfiniteAdeleRing ℚ)) :=
    d.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : T2Space (Multiplicative (InfiniteAdeleRing ℚ)) := d.toHomeomorph.isEmbedding.t2Space
  obtain ⟨T, hT⟩ := exists_schwartzBruhat_comp_equivCLM d
  exact ⟨T (infiniteStandardGaussian w 1), fun x ↦ hT _ (Multiplicative.ofAdd x)⟩

open scoped TensorProduct in
/-- Paper: Example 4.3.4.6, p. 207. On the positive half-plane the modified
S-idelic integral is hₚ π⁻ˢᐟ² Γ(s/2). -/
theorem ratPrimeLocalGaussian_principalValue_integral (s : ℂ) (hs : 0 < s.re) :
    sLocalIdelicZetaIntegral PVf (cₛ s) = hₚ * γℝ(s) := by
  let : Subsingleton S := ⟨fun a b ↦ Subtype.ext
    ((Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm)⟩
  let A (t : InfinitePlace ℚ) := infiniteStandardGaussian t 1
  let b (t : S) := finiteStandardGaussian t.val 1
  let bPV (t : S) := finitePlacePrincipalValue t.val (b t)
  obtain ⟨a, ha⟩ := ratPrimeLocalGaussian_archTest
  let e := (sAdeleSchwartz_inductiveTensor_equiv ℚ S).choose
  have hpack : ratPrimeLocalGaussian p = e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] t, b t)) := by
    apply Subtype.ext
    funext x
    calc
      ratPrimeLocalGaussian p x = _ := ratPrimeLocalGaussian_apply p x.toAdd
      _ = a (Multiplicative.ofAdd x.toAdd.1) *
          ∏ t : S, b t (Multiplicative.ofAdd (x.toAdd.2 t)) := by
        rw [ha, ratPrimeLocalGaussian_realValue, Fintype.prod_subsingleton _ vₚ]
        exact congrArg (_ * ·) (ratPadic_integerBall_apply p (x.toAdd.2 vₚ)).symm
      _ = _ := ((sAdeleSchwartz_inductiveTensor_equiv ℚ S).choose_spec a b x.toAdd).symm
  have hpv (x : Aₛ) : PVf (Multiplicative.ofAdd x) =
      (∏ t : InfinitePlace ℚ, A t (Multiplicative.ofAdd (x.1 t))) *
        ∏ t : S, bPV t (Multiplicative.ofAdd (x.2 t)) := by
    rw [hpack, sAdelePrincipalValue_tmul (Finset.Subset.refl S) a b]
    let b' (t : S) := if t.val ∈ S then finitePlacePrincipalValue t.val (b t) else b t
    refine ((sAdeleSchwartz_inductiveTensor_equiv ℚ S).choose_spec a b' x).trans ?_
    apply congrArg₂ (· * ·)
    · exact (ha x.1).trans (Fintype.prod_subsingleton
        (fun t : InfinitePlace ℚ ↦ A t (Multiplicative.ofAdd (x.1 t))) w).symm
    · apply Finset.prod_congr rfl
      intro t _
      exact congrArg (fun g : SchwartzBruhat (Multiplicative (t.val.adicCompletion ℚ)) ↦
        g (Multiplicative.ofAdd (x.2 t))) (ite_eq_left t.property)
  calc
    _ = _ := sLocalIdelicZetaIntegral_pureTensor (cₛ s) ⟨1, s, hs, rfl⟩ PVf A bPV hpv
    _ = _ := by
      rw [Fintype.prod_subsingleton _ w, Fintype.prod_subsingleton _ vₚ]
      change localIdelicZetaIntegral (infiniteLocalMultiplicativeTamagawaMeasure ℚ w)
          (fun x ↦ infiniteStandardGaussian w 1 (Multiplicative.ofAdd x))
          (sLocalInfiniteRestriction w (cₛ s)) *
        localIdelicZetaIntegral μₚ
          (fun x ↦ finitePlacePrincipalValue v Bₚ (Multiplicative.ofAdd x))
          (sLocalFiniteRestriction vₚ (cₛ s)) = _
      rw [ratPrimeLocalGaussian_real_integral p s hs, ratPrimeLocalGaussian_finiteRestriction,
        ratPrimeLocalGaussian_principalValue_finiteIntegral, mul_comm]

/-- Paper: Example 4.3.4.6, p. 207. The transform after principal value is the
real gamma factor multiplied by the unit mass. -/
theorem ratPrimeLocalGaussian_principalValue_zeta :
    (fun s ↦ sLocalIdelicZFunction PVf (cₛ s)) =ᶠ[codiscrete ℂ] (fun s ↦ hₚ * γℝ(s)) := by
  let Z (s : ℂ) := sLocalIdelicZFunction PVf (cₛ s)
  let G (s : ℂ) := hₚ * Complex.Gammaℝ s
  have hZ : MeromorphicOn Z univ :=
    (sLocalIdelicZFunction_meromorphic PVf (1 : PontryaginDual (SIdeleQuotient ℚ S))).meromorphicOn
  have hG : MeromorphicOn G univ := fun z _ ↦
    analyticAt_const.meromorphicAt.mul (ratPrimeLocalGaussian_meromorphic_gammaReal z)
  have hnear : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have horder : meromorphicOrderAt (Z - G) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    refine (hnear.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ sub_eq_zero.mpr ?_
    exact (sLocalIdelicZFunction_eq_integral PVf ⟨1, z, hz, rfl⟩).trans
      (ratPrimeLocalGaussian_principalValue_integral p z hz)
  change Z =ᶠ[codiscrete ℂ] G
  apply eventuallyEq_codiscrete_iff_forall_eventuallyEq_nhdsNE.mpr
  intro z
  have hz := (hZ.sub hG).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ (1 : ℂ)) (mem_univ z) horder
  exact (meromorphicOrderAt_eq_top_iff.mp hz).mono fun _ he ↦ sub_eq_zero.mp he

/-- Paper: Example 4.3.4.6, p. 207. The modified zeta function has a simple pole at zero. -/
theorem ratPrimeLocalGaussian_principalValue_order :
    meromorphicOrderAt (fun s ↦ sLocalIdelicZFunction PVf (cₛ s)) 0 = -1 := by
  have he := nhdsNE_le_codiscrete (0 : ℂ) (ratPrimeLocalGaussian_principalValue_zeta p)
  rw [meromorphicOrderAt_congr he]
  change meromorphicOrderAt ((fun _ : ℂ ↦ hₚ) * Complex.Gammaℝ) 0 = -1
  have hh : hₚ ≠ 0 := by
    rw [ratPadicUnitMass_eq_one, Complex.ofReal_one]
    exact one_ne_zero
  rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const hh, ratPrimeLocalGaussian_gammaReal_order]

private theorem ratPrimeLocalGaussian_realEuler (s : ℂ) :
    infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (cₛ s)) = Complex.Gammaℝ s := by
  convert infiniteLocalEulerFactor_real_norm w Rat.isReal_infinitePlace s using 2
  apply ContinuousMonoidHom.ext
  intro u
  change _ = (((1 : PontryaginDual Rat.infinitePlace.Completionˣ) u : Circle) : ℂ) * _ ^ s
  rw [PontryaginDual.one_apply, Circle.coe_one, one_mul]
  exact sLocalInfiniteRestriction_normTwist («S» := S) w s u

/-- Paper: Example 4.3.4.6, p. 207. The archimedean pole-order bound for this
component at zero is one, the order attained after principal value. -/
theorem ratPrimeLocalGaussian_archimedean_bound :
    sLocalArchimedeanPoleMultiplicity (1 : PontryaginDual (SIdeleQuotient ℚ S)) 0 = 1 := by
  let : Unique (InfinitePlace ℚ) := uniqueOfSubsingleton w
  have he : (fun z ↦ infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (cₛ z))) =
      Complex.Gammaℝ := funext (ratPrimeLocalGaussian_realEuler p)
  have hp : meromorphicOrderAt
      (fun z ↦ infiniteLocalEulerFactor w (sLocalInfiniteRestriction w (cₛ z))) 0 < 0 := by
    rw [he, ratPrimeLocalGaussian_gammaReal_order]
    exact WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)
  rw [sLocalArchimedeanPoleMultiplicity, Finset.univ_unique, Finset.filter_singleton]
  change (if meromorphicOrderAt (fun z ↦ infiniteLocalEulerFactor w
    (sLocalInfiniteRestriction w (cₛ z))) 0 < 0 then ({w} : Finset (InfinitePlace ℚ)) else ∅).card = 1
  rw [ite_eq_left hp, Finset.card_singleton]

end RationalPrime

end RiemannMasullo
