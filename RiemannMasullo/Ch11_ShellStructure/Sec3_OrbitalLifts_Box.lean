module

public import RiemannMasullo.Ch11_ShellStructure.Sec3

/-! # Fourier-side box tests for the orbital lifts

Masullo, (11.3.1.3)–(11.3.1.4), p. 494 ("we are going to omit all of this").

A Paley–Wiener test of the box of size `X` is parametrized here by its S-adelic Fourier transform
`h`: `boxTestOfFourier S h` applies the S-adelic Fourier transform three times and inserts the
integer-ring indicators outside `S`, so the box condition becomes a support condition on `h`.
This file holds the definitions shared by the files `Sec3_OrbitalLifts_*` and their basic facts.

* `boxTestOfFourier_mem_polar_iff`: the test is polar exactly when `h` and its Fourier transform
  vanish at zero.
* `boxTestOfFourier_mem_absolutePWTests`: a polar test with `h` supported in the box lies in the
  absolute Paley–Wiener level.
* `homogeneousTheta_orbitalJet_eq_iteratedDeriv`: every orbital jet of the homogeneous theta
  function of a polar test is a fixed nonzero multiple of a derivative of its global Z-function
  on the zero line.
* `orbitalLift_stripBound`: on every half-twisted strip the polar homogeneous theta map is
  bounded on these tests by one continuous seminorm of `h`.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal Asymptotics

set_option quotPrecheck false

namespace RiemannMasullo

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

/-! ### Definitions -/

/-- Paper: (11.3.1.3), p. 494, and Definition 7.3.2.1(1), p. 351. The global test whose
S-adelic Fourier transform is `h`: apply the S-adelic Fourier transform three times (the fourth
power is the identity) and insert integer-ring indicators outside `S`.
Reconstruction: parametrize Paley–Wiener tests by their Fourier transforms, so that the box
condition becomes a support condition on `h`. -/
def boxTestOfFourier (S : Finset V) (h : B(S)) : ℬ𝔸 :=
  sAdeleSchwartzToGlobal F S
    (sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier h)))

/-- Paper: (11.3.1.3), p. 494, and Equation (3.3.1.1), p. 129. The S-idelic Mellin transform
of a Fourier-side test `h`, against `χ⁻¹ |·|^{1-w}`.
Reconstruction: by the global functional equation this is the S-local factor of the global
Z-function of `boxTestOfFourier S h` at `χ |·|^w`. -/
def sIdeleFourierMellin (S : Finset V) (χ : PontryaginDual C𝔽) (h : B(S)) (w : ℂ) : ℂ :=
  ∫ u : (SAdeleRing F S)ˣ, h (Multiplicative.ofAdd u.val) *
    ideleClassNormTwist χ⁻¹ (1 - w) (classOf (sIdeleInsertion F S u))
    ∂sMultiplicativeTamagawaMeasure F S

/-- Paper: (11.3.1.3), p. 494. A Fourier-side test supported in a compact subset of the
S-ideles.
Reconstruction: the support condition under which the S-idelic Mellin transform is entire. -/
def IsUnitSupported (S : Finset V) (h : B(S)) : Prop :=
  HasCompactSupport h ∧ tsupport h ⊆ {x | IsUnit (Multiplicative.toAdd x)}

/-- Paper: (11.3.1.3), p. 494. The fourth power of the S-adelic Fourier transform is the
identity. So the S-adelic test `FT³ h` inserted by `boxTestOfFourier S h` has S-adelic Fourier
transform `h`.
Reconstruction: S-adelic Fourier inversion, `FT (FT h) (x) = h (-x)`, applied twice. -/
theorem sAdeleSchwartzFourier_four {S : Finset V} (h : B(S)) :
    sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier
      (sAdeleSchwartzFourier h))) = h := by
  apply SchwartzBruhat.coe_injective
  funext x
  exact (sLocal_fourier_inversion (sAdeleSchwartzFourier (sAdeleSchwartzFourier h))
    x.toAdd).trans ((sLocal_fourier_inversion h (-x.toAdd)).trans
      (congrArg (fun y ↦ h (Multiplicative.ofAdd y)) (neg_neg x.toAdd)))

/-- The third power of the S-adelic Fourier transform agrees with the transform at zero. -/
private theorem orbitalLiftBox_fourier_three_zero {S : Finset V} (h : B(S)) :
    sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier h)) zeroₛ =
      sAdeleSchwartzFourier h zeroₛ := by
  have := sLocal_fourier_inversion (sAdeleSchwartzFourier h) 0
  simpa only [neg_zero] using this

/-- Paper: Definition 2.2.4.4, p. 91. The Fourier-side test is polar exactly when `h` and its
Fourier transform vanish at zero.
Reconstruction: Fourier inversion on the S-adeles and Theorem 2.2.3.2, p. 82. -/
theorem boxTestOfFourier_mem_polar_iff (S : Finset V) (h : B(S)) :
    boxTestOfFourier S h ∈ adelePolarSubspace F ↔
      h zeroₛ = 0 ∧ sAdeleSchwartzFourier h zeroₛ = 0 := by
  unfold boxTestOfFourier
  rw [sAdeleSchwartzToGlobal_mem_polarSubspace_iff, orbitalLiftBox_fourier_three_zero,
    sAdeleSchwartzFourier_four]
  exact and_comm

/-- The transition map from a stage to itself is the identity. -/
private theorem orbitalLiftBox_transition_self {S : Finset V} (f : B(S)) :
    sAdeleSchwartzTransition F (le_rfl (a := S)) f = f := by
  classical
  refine SchwartzBruhat.coe_injective (funext fun x ↦ ?_)
  change sAdeleSchwartzTransition F (le_rfl (a := S)) f x = f x
  rw [← show Multiplicative.ofAdd x.toAdd = x from rfl, sAdeleSchwartzTransition_apply,
    ite_eq_left (fun w hw ↦ (hw w.property).elim)]

/-- Paper: (11.3.1.3), p. 494, and Definition 7.3.2.1(1), p. 351. A polar Fourier-side test
with compact support in the box of size `X` lies in the absolute Paley–Wiener level `X`.
Reconstruction: Fourier inversion gives `FT(FT³ h) = h`. -/
theorem boxTestOfFourier_mem_absolutePWTests (S : Finset V) (h : B(S)) {X : ℝ}
    (hc : HasCompactSupport h)
    (hsupp : tsupport h ⊆ Multiplicative.toAdd ⁻¹' sLocalPWBox S X)
    (hpol : boxTestOfFourier S h ∈ adelePolarSubspace F) :
    (⟨boxTestOfFourier S h, hpol⟩ : P₀) ∈ primaryDivisorialAbsolutePWTests (F := F) S X := by
  let g := sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier h))
  have hg : g ∈ sLocalPWTests (S := S) le_rfl (sLocalPWBox S X) := by
    refine (mem_sLocalPWTests le_rfl _ g).mpr ⟨g, orbitalLiftBox_transition_self g, ?_⟩
    rw [sAdeleSchwartzFourier_four]
    exact ⟨hc, hsupp⟩
  exact Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨g, hg, rfl⟩)

/-- Paper: Definition 2.2.4.4, p. 91. The Fourier transform at zero is continuous on the
S-adelic tests.
Reconstruction: continuity of the Fourier transform and of evaluation. -/
theorem continuous_sAdeleSchwartzFourier_apply_zero (S : Finset V) :
    Continuous fun h : B(S) ↦ sAdeleSchwartzFourier h zeroₛ := by
  obtain ⟨T, hT⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  refine ((continuous_sAdeleSchwartz_eval (0 : SAdeleRing F S)).comp T.continuous).congr ?_
  intro h
  change T h zeroₛ = _
  rw [hT]

/-- Paper: (11.3.1.3), p. 494. A unit-supported test vanishes at zero.
Reconstruction: zero is not a unit of the S-adeles. -/
theorem IsUnitSupported.apply_zero {S : Finset V} {h : B(S)} (hh : IsUnitSupported S h) :
    h zeroₛ = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h0
  have hu : IsUnit (0 : SAdeleRing F S) := hh.2 h0
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h01 : (0 : SAdeleRing F S) = 1 := isUnit_zero_iff.mp hu
  have := congrArg (fun x : SAdeleRing F S ↦ x.1 w) h01
  exact zero_ne_one (α := w.Completion) this

/-- The exponential weight `|x| e^{xt}` on a unit window is dominated by the two outer
exponentials. -/
private theorem orbitalLiftBox_exp_bound (x s t : ℝ) (ht : s - 1 < t ∧ t < s + 1) :
    Real.exp (x * t) * |x| ≤ Real.exp (x * (s - 2)) + Real.exp (x * (s + 2)) := by
  have hx : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  apply (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  by_cases h : 0 ≤ x
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    rw [Real.exp_le_exp, abs_of_nonneg h]
    nlinarith [mul_nonneg h (sub_nonneg.mpr ht.2.le)]
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    rw [Real.exp_le_exp, abs_of_nonpos (le_of_not_ge h)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sub_nonneg.mpr ht.1.le)]

/-- A Mellin integral that converges at every twist may be differentiated under the integral;
the derivative is the log-norm moment. -/
private theorem orbitalLiftBox_mellin_deriv (χ : PontryaginDual C𝔽) (f : C𝔽 → ℂ)
    (hint : ∀ w : ℂ, Integrable (fun g ↦ f g * ideleClassNormTwist χ w g) μ𝔽)
    (z : ℂ) :
    Integrable (fun g ↦ f g * ideleClassNormTwist χ z g * (L g : ℂ)) μ𝔽 ∧
    HasDerivAt (fun w ↦ ∫ g, f g * ideleClassNormTwist χ w g ∂μ𝔽)
      (∫ g, f g * ideleClassNormTwist χ z g * (L g : ℂ) ∂μ𝔽) z := by
  let N (g : C𝔽) : ℝ := (ideleClassNorm F g).val
  let l (g : C𝔽) := Real.log (N g)
  let A (w : ℂ) (g : C𝔽) := f g * ideleClassNormTwist χ w g
  let B (w : ℂ) (g : C𝔽) := A w g * (l g : ℂ)
  have hN (g : C𝔽) : 0 < N g := NNReal.coe_pos.mpr (Units.zero_lt _)
  have hA (w : ℂ) (g : C𝔽) : ‖A w g‖ = ‖f g‖ * Real.exp (l g * w.re) := by
    change ‖f g * ((χ g : ℂ) * (N g : ℂ) ^ w)‖ = _
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hN g),
      Real.rpow_def_of_pos (hN g)]
  let U := Complex.re ⁻¹' Ioo (z.re - 1) (z.re + 1)
  have hU : U ∈ 𝓝 z :=
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds ⟨by linarith, by linarith⟩
  let D (g : C𝔽) := ‖A (z - 2) g‖ + ‖A (z + 2) g‖
  have hD : Integrable D μ𝔽 := (hint (z - 2)).norm.add (hint (z + 2)).norm
  have hb (g : C𝔽) (w : ℂ) (hw : w ∈ U) : ‖B w g‖ ≤ D g := by
    change ‖A w g * (l g : ℂ)‖ ≤ ‖A (z - 2) g‖ + ‖A (z + 2) g‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hA, hA, hA, ← mul_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using orbitalLiftBox_exp_bound (l g) z.re w.re hw
  have hl : Continuous l := (NNReal.continuous_coe.comp
    (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun g ↦ (hN g).ne')
  have hd (g : C𝔽) (w : ℂ) : HasDerivAt (fun v ↦ A v g) (B w g) w := by
    have hp := (Complex.hasStrictDerivAt_const_cpow (y := w)
      (Or.inl (Complex.ofReal_ne_zero.mpr (hN g).ne'))).hasDerivAt
    change HasDerivAt (fun v : ℂ ↦ f g * ((χ g : ℂ) * (N g : ℂ) ^ v))
      ((f g * ((χ g : ℂ) * (N g : ℂ) ^ w)) * (Real.log (N g) : ℂ)) w
    simpa only [← Complex.ofReal_log (hN g).le, mul_assoc] using
      (hp.const_mul (χ g : ℂ)).const_mul (f g)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (.of_forall fun w ↦ (hint w).aestronglyMeasurable) (hint z)
    ((hint z).aestronglyMeasurable.mul (Complex.continuous_ofReal.comp hl).aestronglyMeasurable)
    (.of_forall hb) hD (.of_forall fun g w _ ↦ hd g w)

/-- Every derivative of the Z-function of a polar test is the corresponding log-norm moment of
its theta function, and these moments converge absolutely. -/
private theorem orbitalLiftBox_mellin_moment (χ : PontryaginDual C𝔽) (f : P₀) (k : ℕ) :
    (∀ w, Integrable
      (fun g ↦ (adelicTheta f.val g * (L g : ℂ) ^ k) * ideleClassNormTwist χ w g) μ𝔽) ∧
    ∀ z, iteratedDeriv k (fun w ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ w)) z =
      ∫ g, (adelicTheta f.val g * (L g : ℂ) ^ k) * ideleClassNormTwist χ z g ∂μ𝔽 := by
  let a (n : ℕ) (g : C𝔽) := adelicTheta f.val g * (L g : ℂ) ^ n
  let m (n : ℕ) (w : ℂ) (g : C𝔽) := a n g * ideleClassNormTwist χ w g
  have e (n : ℕ) (w : ℂ) (g : C𝔽) : m n w g * (L g : ℂ) = m (n + 1) w g := by
    simp only [m, a, pow_succ]
    ring
  obtain ⟨hf, hF⟩ := (mem_adelePolarSubspace f.val).mp f.property
  have h (n : ℕ) : (∀ w, Integrable (m n w) μ𝔽) ∧
      iteratedDeriv n (fun w ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ w)) =
        fun w ↦ ∫ g, m n w g ∂μ𝔽 := by
    induction n with
    | zero =>
      simp only [iteratedDeriv_zero, m, a, pow_zero, mul_one]
      exact ⟨fun w ↦ globalThetaMellinIntegral_integrable_of_vanishing _ hf hF _,
        funext fun w ↦ congrFun (globalThetaMellinIntegral_eq_continuation_of_vanishing
          _ hf hF).symm (ideleClassNormTwist χ w)⟩
    | succ n ih =>
      have hd (w : ℂ) := orbitalLiftBox_mellin_deriv χ (a n) ih.1 w
      change ∀ w, Integrable (fun g ↦ m n w g * (L g : ℂ)) μ𝔽 ∧
        HasDerivAt (fun v ↦ ∫ g, m n v g ∂μ𝔽) (∫ g, m n w g * (L g : ℂ) ∂μ𝔽) w at hd
      simp only [e] at hd
      rw [iteratedDeriv_succ, ih.2]
      exact ⟨fun w ↦ (hd w).1, funext fun w ↦ (hd w).2.deriv⟩
  exact ⟨(h k).1, fun z ↦ congrFun (h k).2 z⟩

/-- Paper: (11.2.0.6), p. 485, and (11.3.1.3), p. 494. The norm-one idele classes have finite
nonzero Tamagawa volume. This volume is the constant relating the orbital jets of homogeneous
theta to the derivatives of the global Z-function.
Reconstruction: the norm-one class group is compact and its Tamagawa measure is a Haar
measure. -/
theorem normOneIdeleClassTamagawaMeasure_univ_toReal_ne_zero :
    ((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ) ≠ 0 := by
  let μ₁ := normOneIdeleClassTamagawaMeasure F
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : μ₁.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have h0 : μ₁ univ ≠ 0 := isOpen_univ.measure_ne_zero μ₁ univ_nonempty
  have ht : μ₁ univ ≠ ⊤ := measure_ne_top μ₁ univ
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos h0 ht).ne'

/-- Pairing homogeneous theta with a function that transforms by the character along the
norm-one classes is the norm-one mass times the pairing with theta. -/
private theorem orbitalLiftBox_homogeneous_pairing (χ : PontryaginDual C𝔽) (f : ℬ𝔸)
    (J : C𝔽 → ℂ) (hJ : ∀ (h : C₁) (g : C𝔽), J (h.val * g) = (χ h.val : ℂ) * J g)
    (hJc : Continuous J) (hint : Integrable (fun g ↦ adelicTheta f g * J g) μ𝔽) :
    ∫ g, homogeneousAdelicTheta (χ.comp res) f g * J g ∂μ𝔽 =
      ((normOneIdeleClassTamagawaMeasure F univ).toReal : ℂ) *
        ∫ g, adelicTheta f g * J g ∂μ𝔽 := by
  let μ₁ := normOneIdeleClassTamagawaMeasure F
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : μ₁.IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let G (g : C𝔽) := adelicTheta f g * J g
  have hG : Continuous G := (adelicTheta f).continuous.mul hJc
  have step (g : C𝔽) :
      homogeneousAdelicTheta (χ.comp res) f g * J g = ∫ h, G (h.val * g) ∂μ₁ := by
    change (∫ h, adelicTheta f (h.val * g) * ((χ.comp res) h : ℂ) ∂μ₁) * J g = _
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    change adelicTheta f (h.val * g) * (χ h.val : ℂ) * J g =
      adelicTheta f (h.val * g) * J (h.val * g)
    rw [hJ]
    ring
  have hmeas : AEStronglyMeasurable (uncurry fun (g : C𝔽) (h : C₁) ↦ G (h.val * g))
      ((ideleClassTamagawaMeasure F).prod μ₁) :=
    (hG.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).aestronglyMeasurable
  have hnorm (h : C₁) : ∫ g, ‖G (h.val * g)‖ ∂μ𝔽 = ∫ g, ‖G g‖ ∂μ𝔽 :=
    integral_mul_left_eq_self (fun x ↦ ‖G x‖) h.val
  have hprod : Integrable (uncurry fun (g : C𝔽) (h : C₁) ↦ G (h.val * g))
      ((ideleClassTamagawaMeasure F).prod μ₁) := by
    refine (integrable_prod_iff' hmeas).mpr ⟨.of_forall fun h ↦ hint.comp_mul_left h.val, ?_⟩
    simp only [uncurry_apply_pair, hnorm]
    exact integrable_const _
  rw [integral_congr_ae (.of_forall step), integral_integral_swap hprod]
  rw [integral_congr_ae (.of_forall fun h : C₁ ↦ integral_mul_left_eq_self G h.val),
    integral_const, Complex.real_smul]
  rfl

/-- Paper: (11.2.0.6), p. 485, and (10.2.1.5), p. 440. Every orbital jet of the homogeneous
theta function of a polar test is a fixed nonzero multiple of a derivative of its global
Z-function on the zero line.
Reconstruction: unfold the norm-one average and differentiate under the integral. -/
theorem homogeneousTheta_orbitalJet_eq_iteratedDeriv (χ : PontryaginDual C𝔽) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (f : P₀) (t : ℝ) (k : ℕ),
      ∫ g, homogeneousAdelicTheta (χ.comp res) f.val g * spectralZeroJet χ 0 t k g ∂μ𝔽 =
        c * iteratedDeriv k (fun w ↦ globalIdelicZFunction f.val (ideleClassNormTwist χ w))
          ((t : ℂ) * Complex.I) := by
  refine ⟨_, normOneIdeleClassTamagawaMeasure_univ_toReal_ne_zero (F := F), fun f t k ↦ ?_⟩
  have hjet (g : C𝔽) : spectralZeroJet χ 0 t k g =
      ideleClassNormTwist χ ((t : ℂ) * Complex.I) g * (L g : ℂ) ^ k := by
    change ideleClassNormTwist χ (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) g * (L g : ℂ) ^ k = _
    rw [Complex.ofReal_zero, zero_add]
  have hmom := orbitalLiftBox_mellin_moment χ f k
  have hJ (h : C₁) (g : C𝔽) :
      spectralZeroJet χ 0 t k (h.val * g) = (χ h.val : ℂ) * spectralZeroJet χ 0 t k g := by
    have hn : ideleClassNorm F h.val = 1 := h.property
    have hL : L (h.val * g) = L g := by
      change Real.log ((ideleClassNorm F (h.val * g)).val : ℝ) =
        Real.log ((ideleClassNorm F g).val : ℝ)
      rw [map_mul, hn, one_mul]
    have hχ : ideleClassNormTwist χ ((t : ℂ) * Complex.I) h.val = χ h.val := by
      change (χ h.val : ℂ) * (((ideleClassNorm F h.val).val : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) = _
      rw [hn]
      simp
    rw [hjet, hjet, map_mul, hL, hχ]
    ring
  have hc : Continuous (spectralZeroJet χ 0 t k) :=
    (ideleClassNormTwist χ _).continuous.mul
      ((Complex.continuous_ofReal.comp orbitalJet_logNorm_continuous).pow k)
  have hint : Integrable (fun g ↦ adelicTheta f.val g * spectralZeroJet χ 0 t k g) μ𝔽 :=
    (hmom.1 ((t : ℂ) * Complex.I)).congr (.of_forall fun g ↦ by dsimp only; rw [hjet]; ring)
  rw [orbitalLiftBox_homogeneous_pairing χ f.val _ hJ hc hint, hmom.2]
  congr 1
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [hjet]
  ring

/-- The weighted polar homogeneous theta map into a strip space, as a continuous linear map on
the polar tests: the weighted theta embedding followed by the isotypic average. -/
private theorem orbitalLiftBox_stripMap (ω : PontryaginDual C₁) {α s : ℝ} (hI : -α ≤ α)
    (hs : 0 ≤ s) :
    ∃ u : P₀ →ₗ[ℂ] CompactIntervalSobolev μ𝔽 L (-α) α s, Continuous u ∧
      ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽] modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val) := by
  obtain ⟨j, -, -, hj⟩ :=
    exists_globalHomogeneousThetaSobolevInclusion (F := F) (a := 1/2) hI hs ω
  let P := (existsUnique_globalThetaSobolevAverage (F := F) (a := 1/2) hI hs ω).exists.choose
  let J := globalThetaSobolevInclusion F (1/2) hI hs
  let q := ((LinearMap.ker (adelicThetaLinearMap F)).comap (adelePolarSubspace F).subtype).mkQ
  let u : P₀ →ₗ[ℂ] CompactIntervalSobolev μ𝔽 L (-α) α s :=
    (Submodule.subtype _).comp ((Submodule.subtype _).comp
      (P.toLinearMap.comp (J.toLinearMap.comp q)))
  refine ⟨u, ?_, fun b ↦ ?_⟩
  · exact continuous_subtype_val.comp (continuous_subtype_val.comp
      (P.continuous.comp (J.continuous.comp (Submodule.continuous_mkQ _))))
  · let x : globalPolarFreeThetaSubmodule (F := F) ω :=
      ⟨Submodule.Quotient.mk b.val, Submodule.mem_map.mpr ⟨b.val, b.property, rfl⟩⟩
    obtain ⟨h1, h2⟩ := hj b x rfl
    rw [h1] at h2
    exact h2

/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494, and (10.1.1.2), p. 434. On every half-twisted strip
the polar homogeneous theta map is bounded on Fourier-side tests by one continuous seminorm.
Reconstruction: continuity of the weighted theta embedding, of the isotypic projection, of the
insertion and of the Fourier transform. -/
theorem orbitalLift_stripBound (S : Finset V) (χ : PontryaginDual C𝔽) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) :
    ∃ u : P₀ →ₗ[ℂ] CompactIntervalSobolev μ𝔽 L (-α) α s,
      (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
        modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val)) ∧
      ∃ p : Seminorm ℂ B(S), Continuous p ∧
        ∀ (h : B(S)) (hp : boxTestOfFourier S h ∈ adelePolarSubspace F),
          ‖u ⟨boxTestOfFourier S h, hp⟩‖ ≤ p h := by
  obtain ⟨u, huc, hu⟩ := orbitalLiftBox_stripMap (F := F) (χ.comp res) (neg_le_self hα) hs
  obtain ⟨Q, hQc, hQ⟩ := Seminorm.exists_le_comp_of_isInducing
    (p := (normSeminorm ℂ (CompactIntervalSobolev μ𝔽 L (-α) α s)).comp u)
    (continuous_norm.comp huc) (f := (adelePolarSubspace F).subtype) IsInducing.subtypeVal
  obtain ⟨T, hT⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  let box : B(S) →ₗ[ℂ] ℬ𝔸 := (sAdeleSchwartzToGlobal F S).comp (T.comp (T.comp T)).toLinearMap
  have hbox (h : B(S)) : box h = boxTestOfFourier S h := by
    change sAdeleSchwartzToGlobal F S (T (T (T h))) = _
    rw [hT, hT, hT]
    rfl
  refine ⟨u, hu, Q.comp box, ?_, fun h hp ↦ ?_⟩
  · exact hQc.comp ((sAdeleSchwartzToGlobal_isEmbedding F S).continuous.comp
      (T.comp (T.comp T)).continuous)
  · have := hQ ⟨boxTestOfFourier S h, hp⟩
    change ‖u ⟨boxTestOfFourier S h, hp⟩‖ ≤ Q (boxTestOfFourier S h) at this
    change _ ≤ Q (box h)
    rw [hbox]
    exact this

end OrbitalLifts

end RiemannMasullo
