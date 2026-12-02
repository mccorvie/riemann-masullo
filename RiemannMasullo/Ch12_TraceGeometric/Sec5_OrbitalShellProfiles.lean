module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_AngularDiagonal
public import RiemannMasullo.Ch11_ShellStructure.Sec3_Indentation
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # Angular coefficients of the orbital samples on p. 495

A test of one angular type separates the geometric kernel on the sampled pairs into
a character of the norm-one class and a function of the norm. For a lift invariant
under simultaneous norm dilation, the dependence of every shell on the test is
therefore through the same one-dimensional integral.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleMeasurableSpaceSec1a instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "N𝔽" => (ideleNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "prin" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs))
local notation "stripKernel(" a ", " hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) a hα hs₀(hs)))
local notation "smooth(" a ", " hα ", " hs ", " φ ", " hK ", " U ")" =>
  dSequenceKernelSmoothening μ𝔽 U (globalStripGeometricKernel (F := F) a hα hs φ hK)
local notation "angle(" g ")" => (⟨π𝔽 (g : I𝔽), (g : N𝔽).property⟩ : C₁)
local notation "sampled(" τ ", " S ", " k ", " b ", " K ", " E ")" =>
  (∑' ξ : Fˣ, ∫ t, ∫ g in (E : Set N𝔽),
    divisorialKernelDifference S k (diagonalIndentationLift H𝔽 Measure.count b K)
      (τ t, prin ξ * g.val * τ t) ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar)

/-- Paper: (11.3.2.1), p. 495. The angular coefficient of a normalized-lift shell at one
character is its signed overlap, tested against the inverse character on norm-one ideles.
Reconstruction: the coefficient of the radial integral for the smoothened quotient kernel. -/
def orbitalShellAngularCoefficient (S : Finset V) (j : ℕ) (b : I𝔽 → ℝ)
    (E : Set N𝔽) (ω : PontryaginDual C₁) : ℂ :=
  ∑' ξ : Fˣ, ∫ g in E,
    divisorialKernelDifference S j (fun p ↦ (W(b) p : ℂ)) (1, prin ξ * g.val) *
      (ω angle(g) : ℂ)⁻¹ ∂normOneIdeleTamagawaMeasure F

/-- Paper: (11.3.2.1), p. 495. In the trivial angular type the coefficient of every shell
is a nonpositive real number. Each new packet only removes pairs, and the overlap of a
nonnegative indentation is nonnegative. -/
theorem orbitalShellAngularCoefficient_one_nonpos (S : Finset V) (j : ℕ) (b : I𝔽 → ℝ)
    (hb : ∀ x, 0 ≤ b x) (E : Set N𝔽) :
    ∃ r : ℝ, r ≤ 0 ∧ orbitalShellAngularCoefficient S j b E 1 = (r : ℂ) := by
  classical
  let old := divisorialStratum F (primaryDivisorialPlaces F S j)
  let new := divisorialStratum F (primaryDivisorialPlaces F S (j + 1))
  have hsub : new ⊆ old := fun y hy v hv ↦ hy v (primaryDivisorialPlaces_mono S (Nat.le_succ j) hv)
  let m (y : I𝔽) : ℝ := if y ∈ old ∧ y ∉ new then -W(b) (1, y) else 0
  have hm (y : I𝔽) : m y ≤ 0 := by
    have hpos : 0 ≤ W(b) (1, y) := integral_nonneg fun h ↦ mul_nonneg (hb _) (hb _)
    dsimp only [m]
    split_ifs <;> linarith
  have hdiff (y : I𝔽) :
      divisorialKernelDifference S j (fun p ↦ (W(b) p : ℂ)) (1, y) = (m y : ℂ) := by
    change ((divisorialIndicator _ y - divisorialIndicator _ y) * _) = _
    simp only [divisorialIndicator_eq_indicator]
    change (new.indicator (fun _ ↦ (1 : ℂ)) y - old.indicator (fun _ ↦ (1 : ℂ)) y) * _ = _
    by_cases hn : y ∈ new
    · simp [hn, hsub hn, m]
    · by_cases ho : y ∈ old <;> simp [hn, ho, m]
  refine ⟨∑' ξ : Fˣ, ∫ g in E, m (prin ξ * g.val) ∂normOneIdeleTamagawaMeasure F,
    tsum_nonpos (fun ξ ↦ integral_nonpos fun g ↦ hm _), ?_⟩
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro ξ
  calc
    _ = ∫ g in E, (m (prin ξ * g.val) : ℂ) ∂normOneIdeleTamagawaMeasure F :=
      integral_congr_ae (.of_forall fun g ↦ by
        simp only [hdiff, PontryaginDual.one_apply, Circle.coe_one, inv_one, mul_one])
    _ = _ := integral_ofReal

private theorem divisorialIndicator_normSection (τ : ℝ≥0ˣ →ₜ* I𝔽)
    (T : Finset V) (y : I𝔽) (t : ℝ≥0ˣ) :
    divisorialIndicator T (y * τ t) = divisorialIndicator T y := by
  have : ConnectedSpace ℝ≥0ˣ := (Real.expOrderIso.toHomeomorph.trans
    (Nonneg.unitsHomeomorphPos ℝ).symm).surjective.connectedSpace (by fun_prop)
  have hc : Continuous fun z ↦ y * τ z := continuous_const.mul τ.continuous
  let A := (fun z ↦ y * τ z) ⁻¹' divisorialStratum F T
  have hA : IsClopen A := (isClopen_divisorialStratum T).preimage hc
  have hm : y * τ t ∈ divisorialStratum F T ↔ y ∈ divisorialStratum F T := by
    have mem_all {z : ℝ≥0ˣ} (hz : z ∈ A) (w : ℝ≥0ˣ) : w ∈ A := by
      rw [hA.eq_univ ⟨z, hz⟩]
      exact mem_univ w
    have hone : 1 ∈ A ↔ y ∈ divisorialStratum F T := by simp [A]
    exact ⟨fun h ↦ hone.mp (mem_all h 1), fun h ↦ mem_all (hone.mpr h) t⟩
  rw [divisorialIndicator_eq_indicator]
  by_cases h : y ∈ divisorialStratum F T
  · simp [h, hm.mpr h]
  · simp [h, mt hm.mp h]

/-- Paper: (11.3.2.1), p. 495, with (12.2.2.2), p. 508. For a test of one angular type
and an overlap invariant under simultaneous norm dilation, the entire sampled shell equals
its angular coefficient times the integral of the smoothened geometric diagonal along the
chosen norm section. The coefficient is independent of the test within that type.
Reconstruction: use the normalized-lift weight and the smoothened quotient kernel. -/
theorem orbitalShell_smoothenedStrip_eq_coefficient_mul (τ : ℝ≥0ˣ →ₜ* I𝔽) (S : Finset V) (j : ℕ)
    (b : I𝔽 → ℝ) (hinv : ∀ (t : ℝ≥0ˣ) (x y : I𝔽),
      W(b) (x * τ t, y * τ t) = W(b) (x, y))
    (E : Set N𝔽) (ω : PontryaginDual C₁) (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) (U : ℕ → Set C𝔽) :
    let K := smooth(a, hα, hs, φ, hK, U)
    sampled(τ, S, j, b, K, E) = orbitalShellAngularCoefficient S j b E ω *
      ∫ t, K (π𝔽 (τ t), π𝔽 (τ t)) ∂positiveRealHaar := by
  intro K
  let c (ξ : Fˣ) (g : N𝔽) :=
    divisorialKernelDifference S j (fun p ↦ (W(b) p : ℂ)) (1, prin ξ * g.val) * (ω angle(g) : ℂ)⁻¹
  let D (t : ℝ≥0ˣ) := K (π𝔽 (τ t), π𝔽 (τ t))
  have hsamp (ξ : Fˣ) (t : ℝ≥0ˣ) (g : N𝔽) :
      divisorialKernelDifference S j (diagonalIndentationLift H𝔽 Measure.count b K)
        (τ t, prin ξ * g.val * τ t) = c ξ g * D t := by
    have hπ : π𝔽 (prin ξ) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨ξ, rfl⟩
    have hw := hinv t 1 (prin ξ * g.val)
    rw [one_mul] at hw
    have hand := smoothenedStripGeometricKernel_mulLeft_snd a hα hs φ hK U
      (π𝔽 g.val) g.property (ω angle(g) : ℂ) (Circle.coe_ne_zero _) (hφ angle(g))
      (π𝔽 (τ t)) (π𝔽 (τ t))
    unfold c D divisorialKernelDifference diagonalIndentationLift
    simp only [Prod.map_apply, map_mul, hπ, one_mul, divisorialIndicator_normSection, hw]
    change _ * (_ * K (_, π𝔽 g.val * π𝔽 (τ t))) = _
    change K (_, π𝔽 g.val * π𝔽 (τ t)) = _ at hand
    rw [hand]
    ring
  simp_rw [hsamp, integral_mul_const, integral_const_mul]
  exact tsum_mul_right

local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "traceFactor(" hα ", " hs ", " φ ", " hK ")" =>
  (-(hilbertTrace (H := spectralSobolevQuotient F (1 / 2) (hStrip(hα)) hs₀(hs₁(hs)))
    ⟨spectralConvolution (F := F) (1 / 2) (hStrip(hα)) hs₀(hs₁(hs)) φ,
      spectralStripConvolution_nuclear_of_projectiveKernel (F := F) hα hs₁(hs) φ hK⟩) /
    ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ))

/-- Paper: (11.3.2.1), p. 495, and (12.5.1.4), p. 520. For a test of one angular
type vanishing at norm one, each shell equals its angular coefficient times the negative
quotient trace divided by the norm-one volume. The latter factor is independent of
the lift, the continuous norm section and the measurable D′-sequence. -/
theorem orbitalShell_smoothenedStrip_eq_coefficient_mul_trace
    (τ : ℝ≥0ˣ →ₜ* I𝔽) (hτ : RightInverse τ (ideleNorm F))
    (S : Finset V) (j : ℕ) (b : I𝔽 → ℝ)
    (hinv : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y))
    (E : Set N𝔽) (ω : PontryaginDual C₁) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (hvan : ∀ u : C₁, φ.val u.val = 0) (hK : stripKernel((1 / 2), hα.le, hs₁(hs), φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hUm : ∀ n, MeasurableSet (U n)) :
    let K := smooth((1 / 2), hα.le, hs₁(hs), φ, hK, U)
    sampled(τ, S, j, b, K, E) = orbitalShellAngularCoefficient S j b E ω *
      traceFactor(hα.le, hs, φ, hK) := by
  intro K
  exact (orbitalShell_smoothenedStrip_eq_coefficient_mul τ S j b hinv E ω (1 / 2) hα.le _
    φ hφ hK U).trans (congrArg (orbitalShellAngularCoefficient S j b E ω * ·)
    (integral_normSection_smoothenedStripGeometricDiagonal_eq_trace hα hs φ hvan hK
      (fun t ↦ π𝔽 (τ t)) (QuotientGroup.continuous_mk.comp τ.continuous) hτ U hU hUm))

section PrimeProbes

local notation "nrm(" x ")" => (((ideleClassNorm F x).val : ℝ≥0) : ℝ)
local notation "placeClass(" v ", " u ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u

open Classical in
/-- The bump equals one at the prescribed integer and zero at all other natural
numbers. A nonpositive power of a residue size is outside its support. -/
private theorem orbitalProbe_zpow (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (B : ContDiffBump (p : ℝ)) (hB : B.rOut = 1 / 4) (n : ℤ) :
    B ((q : ℝ) ^ (-n)) = if ∃ m : ℕ, (m : ℤ) = -n ∧ q ^ m = p then 1 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨m, hm, he⟩ := h
    rw [← hm, zpow_natCast, ← Nat.cast_pow, he]
    exact B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)
  by_contra hn
  have hm := subset_tsupport _ hn
  rw [B.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le, hB] at hm
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hnneg : n < 0 := by
    by_contra! hpos
    have := zpow_le_one_of_nonpos₀ hq₁ (show -n ≤ 0 by omega)
    linarith [hm.1]
  let m := (-n).toNat
  have hmz : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have hz : (q : ℝ) ^ (-n) = ((q ^ m : ℕ) : ℝ) := by
    rw [← hmz, zpow_natCast, Nat.cast_pow]
  rw [hz] at hm
  apply h
  refine ⟨m, hmz, ?_⟩
  rcases lt_trichotomy (q ^ m) p with hlt | heq | hgt
  · have hle : ((q ^ m : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith [hm.1]
  · exact heq
  · have hle : (p : ℝ) + 1 ≤ (q ^ m : ℕ) := by exact_mod_cast hgt
    linarith [hm.2]

open Classical in
/-- Paper: §11.3.1.1(2), p. 494. A single compact radial test selects precisely
the powers of local uniformizers whose idelic norm is the specified integer. -/
theorem exists_radial_orbital_probe_at_powers (p : ℕ) (hp : 2 ≤ p) :
    ∃ φ : BruhatCompactSupport C𝔽, tsupport φ.val ⊆ {x | 1 < nrm(x)} ∧
      (∀ x y : C𝔽, ideleClassNorm F x = ideleClassNorm F y → φ.val x = φ.val y) ∧
      (∀ x, 0 ≤ (φ.val x).re ∧ (φ.val x).im = 0) ∧
      ∀ (v : V) (u : (v.adicCompletion F)ˣ) (_hu : Valued.v.IsUniformizer (u : v.adicCompletion F)),
        ∀ n : ℤ, φ.val (placeClass(v, u) ^ n) =
          if ∃ m : ℕ, (m : ℤ) = -n ∧ v.asIdeal.absNorm ^ m = p then 1 else 0 := by
  let B : ContDiffBump (p : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let test (t : ℝ) : ℂ := B (Real.exp t)
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have band {r : ℝ} (hr : B r ≠ 0) : (p : ℝ) - 1 / 4 ≤ r ∧ r ≤ p + 1 / 4 := by
    have h := subset_tsupport _ hr
    rw [B.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h
    change -(1 / 4 : ℝ) ≤ _ ∧ _ ≤ 1 / 4 at h
    constructor <;> linarith [h.1, h.2]
  have hcs : HasCompactSupport test := by
    apply HasCompactSupport.intro (isCompact_Icc (a := Real.log ((p : ℝ) - 1 / 4))
      (b := Real.log ((p : ℝ) + 1 / 4)))
    intro t ht
    by_contra hn
    obtain ⟨hl, hr⟩ := band (r := Real.exp t) (fun hz ↦ hn (by simp [test, hz]))
    apply ht
    exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (by linarith) hl,
      by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos t) hr⟩
  obtain ⟨φ, hφ⟩ := exists_normTest (F := F) test
    (Complex.ofRealCLM.contDiff.comp (B.contDiff.comp Real.contDiff_exp)) hcs
  have hval (x : C𝔽) : φ.val x = B (nrm(x)) := by
    rw [hφ]
    simp only [test, Real.exp_log (NNReal.coe_pos.mpr (Units.zero_lt _))]
  have hncont : Continuous fun x : C𝔽 ↦ nrm(x) := NNReal.continuous_coe.comp
    (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)
  refine ⟨φ, ?_, fun x y hxy ↦ by rw [hval, hval, hxy],
    fun x ↦ by rw [hval]; exact ⟨B.nonneg, rfl⟩, ?_⟩
  · have hs : tsupport φ.val ⊆ {x : C𝔽 | (p : ℝ) - 1 / 4 ≤ nrm(x)} :=
      closure_minimal (fun x hx ↦ (band (fun h ↦ hx ((hval x).trans (by simp [h])))).1)
        (isClosed_le continuous_const hncont)
    intro x hx
    have hl := hs hx
    change (p : ℝ) - 1 / 4 ≤ nrm(x) at hl
    change 1 < nrm(x)
    linarith
  · intro v u hu
    have hn (n : ℤ) : nrm(placeClass(v, u) ^ n) = (v.asIdeal.absNorm : ℝ) ^ (-n) := by
      rw [map_zpow, ideleClassNorm_ofAdicCompletion, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow,
        Units.coe_map]
      change ‖u.val‖ ^ n = _
      rw [norm_uniformizer_adicCompletion v _ hu, inv_zpow', zpow_neg]
    intro n
    rw [hval, hn, orbitalProbe_zpow p _ hp (HeightOneSpectrum.one_lt_absNorm v) B rfl]
    split_ifs <;> norm_num

open Classical in
/-- Paper: (11.3.2.1), p. 495. For each integer at least two, one compact radial test
supported strictly above norm one detects exactly those finite places whose residue size
has a power equal to that integer. Each detected place contributes exactly one to its
unweighted uniformizer sum, since positive powers of its residue size are distinct. -/
theorem exists_radial_orbital_probe (p : ℕ) (hp : 2 ≤ p) :
    ∃ φ : BruhatCompactSupport C𝔽, tsupport φ.val ⊆ {x | 1 < nrm(x)} ∧
      (∀ x y : C𝔽, ideleClassNorm F x = ideleClassNorm F y → φ.val x = φ.val y) ∧
      (∀ x, 0 ≤ (φ.val x).re ∧ (φ.val x).im = 0) ∧
      ∀ (v : V) (u : (v.adicCompletion F)ˣ) (_hu : Valued.v.IsUniformizer (u : v.adicCompletion F)),
        HasSum (fun n : ℤ ↦ φ.val (placeClass(v, u) ^ n))
          (if ∃ m : ℕ, v.asIdeal.absNorm ^ m = p then 1 else 0) := by
  obtain ⟨φ, hband, hrad, hreal, he⟩ := exists_radial_orbital_probe_at_powers (F := F) p hp
  refine ⟨φ, hband, hrad, hreal, fun v u hu ↦ ?_⟩
  by_cases hq : ∃ m : ℕ, v.asIdeal.absNorm ^ m = p
  · rw [ite_eq_left hq]
    obtain ⟨m, hm⟩ := hq
    apply (hasSum_ite_eq (-(m : ℤ)) (1 : ℂ)).congr_fun
    intro n
    rw [he v u hu]
    have hiff : (∃ i : ℕ, (i : ℤ) = -n ∧ v.asIdeal.absNorm ^ i = p) ↔ n = -(m : ℤ) := by
      constructor
      · rintro ⟨i, hi, heq⟩
        have := Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) (heq.trans hm.symm)
        omega
      · rintro rfl
        exact ⟨m, (neg_neg _).symm, hm⟩
    simp only [hiff]
  · rw [ite_eq_right hq]
    apply hasSum_zero.congr_fun
    intro n
    rw [he v u hu, ite_eq_right (fun ⟨m, _, hm⟩ ↦ hq ⟨m, hm⟩)]

local notation "unitMass(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v).real ((v).adicCompletionIntegers F).units
local notation "factor(" v ")" => (Real.log ((v).asIdeal.absNorm : ℝ) / unitMass(v) : ℂ)
local notation "orbital(" v ", " u ", " φ ")" =>
  factor(v) * ∑' n : ℤ, (φ : BruhatCompactSupport C𝔽).val (placeClass(v, u) ^ n)
local notation "radial(" φ ")" =>
  (∀ x y : C𝔽, ideleClassNorm F x = ideleClassNorm F y → (φ : BruhatCompactSupport C𝔽).val x = (φ : BruhatCompactSupport C𝔽).val y)
local notation "aboveOne(" φ ")" => (tsupport (φ : BruhatCompactSupport C𝔽).val ⊆ {x | 1 < nrm(x)})

private theorem primeOrbitalFactor_ne_zero (v : V) : factor(v) ≠ 0 := by
  have hq : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  apply div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos hq).ne')
  apply Complex.ofReal_ne_zero.mpr
  rw [Measure.real, finiteLocalMultiplicativeTamagawaMeasure_integerUnits, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact inv_ne_zero (Real.sqrt_pos.mpr (pow_pos (lt_trans zero_lt_one hq) _)).ne'

private theorem radialShell_rows_of_match (τ : ℝ≥0ˣ →ₜ* I𝔽) (S : Finset V) (j k : ℕ)
    (b : I𝔽 → ℝ) (hinv : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y))
    (E : Set N𝔽) (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (U : BruhatCompactSupport C𝔽 → ℕ → Set C𝔽) (P Q : BruhatCompactSupport C𝔽 → ℂ)
    (hall : ∀ φ : BruhatCompactSupport C𝔽, aboveOne(φ) → radial(φ) → ∀ hK : stripKernel(a, hα, hs, φ),
      let K := smooth(a, hα, hs, φ, hK, U φ)
      sampled(τ, S, j, b, K, E) = P φ ∧ sampled(τ, S, k, b, K, E) = Q φ)
    (φ : BruhatCompactSupport C𝔽) (hband : aboveOne(φ)) (hrad : radial(φ)) :
    ∃ d : ℂ, orbitalShellAngularCoefficient S j b E 1 * d = P φ ∧
      orbitalShellAngularCoefficient S k b E 1 * d = Q φ := by
  have hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) a hα hs₀(hs) φ
  have hφ (g : C₁) (y : C𝔽) : φ.val (g.val * y) = ((1 : PontryaginDual C₁) g : ℂ) * φ.val y := by
    simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul] using
      hrad (g.val * y) y (by rw [map_mul, MonoidHom.mem_ker.mp g.property, one_mul])
  have hm := hall φ hband hrad hK
  have hf (i : ℕ) := orbitalShell_smoothenedStrip_eq_coefficient_mul τ S i b hinv E 1 a hα hs φ hφ hK (U φ)
  exact ⟨_, (hf j).symm.trans hm.1, (hf k).symm.trans hm.2⟩

/-- Paper: (11.3.2.1), p. 495. At a fixed base, two shells of the smoothened strip
geometric kernel with a common dilation-invariant overlap cannot both realize the orbital
sums at two distinct residue sizes for every radial test supported above norm one.
The angular weights may vary throughout the fundamental domain. The test selects its own
geometric kernel and may even select its own sequence of averaging sets.
Reconstruction: this concerns the normalized-lift repair of the printed formula. -/
theorem not_orbitalShell_smoothenedStrip_eq_two_orbitals (τ : ℝ≥0ˣ →ₜ* I𝔽) (S : Finset V) (j k : ℕ)
    (b : I𝔽 → ℝ) (hinv : ∀ (t : ℝ≥0ˣ) (x y : I𝔽),
      W(b) (x * τ t, y * τ t) = W(b) (x, y))
    (E : Set N𝔽) (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (U : BruhatCompactSupport C𝔽 → ℕ → Set C𝔽) (v w : V)
    (hvw : v.asIdeal.absNorm ≠ w.asIdeal.absNorm)
    (u : (v.adicCompletion F)ˣ) (hu : Valued.v.IsUniformizer (u : v.adicCompletion F))
    (z : (w.adicCompletion F)ˣ) (hz : Valued.v.IsUniformizer (z : w.adicCompletion F)) :
    ¬ ∀ φ : BruhatCompactSupport C𝔽, aboveOne(φ) → radial(φ) → ∀ hK : stripKernel(a, hα, hs, φ),
      let K := smooth(a, hα, hs, φ, hK, U φ)
      sampled(τ, S, j, b, K, E) = orbital(v, u, φ) ∧ sampled(τ, S, k, b, K, E) = orbital(w, z, φ) := by
  intro hall
  have row := radialShell_rows_of_match τ S j k b hinv E a hα hs U
    (fun φ ↦ orbital(v, u, φ)) (fun φ ↦ orbital(w, z, φ)) hall
  obtain ⟨φ, hφ, hφr, _, hφv⟩ :=
    exists_radial_orbital_probe (F := F) _ (HeightOneSpectrum.one_lt_absNorm v)
  obtain ⟨ψ, hψ, hψr, _, hψw⟩ :=
    exists_radial_orbital_probe (F := F) _ (HeightOneSpectrum.one_lt_absNorm w)
  obtain ⟨d, hjd, hkd⟩ := row φ hφ hφr
  obtain ⟨e, hje, hke⟩ := row ψ hψ hψr
  rw [(hφv v u hu).tsum_eq, ite_eq_left ⟨1, pow_one _⟩, mul_one] at hjd
  rw [(hψw w z hz).tsum_eq, ite_eq_left ⟨1, pow_one _⟩, mul_one] at hke
  have hd := hjd.trans_ne (primeOrbitalFactor_ne_zero v)
  have he := hke.trans_ne (primeOrbitalFactor_ne_zero w)
  have noPower {a b : ℕ} (ha : 1 < a) (hab : a < b) : ¬ ∃ m : ℕ, b ^ m = a := by
    rintro ⟨m, rfl⟩
    cases m with
    | zero => simp at ha
    | succ m => exact (not_lt_of_ge (Nat.le_self_pow (by omega : m + 1 ≠ 0) b)) hab
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · rw [(hφv w z hz).tsum_eq, ite_eq_right (noPower (HeightOneSpectrum.one_lt_absNorm v) hlt),
      mul_zero] at hkd
    exact (mul_ne_zero (left_ne_zero_of_mul he) (right_ne_zero_of_mul hd)) hkd
  · rw [(hψw v u hu).tsum_eq, ite_eq_right (noPower (HeightOneSpectrum.one_lt_absNorm w) hgt),
      mul_zero] at hje
    exact (mul_ne_zero (left_ne_zero_of_mul hd) (right_ne_zero_of_mul he)) hje

local notation "packet(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "packetOrbital(" P ", " u ", " φ ")" =>
  (∑ v ∈ P, orbital(v, u v, φ))

private theorem orbitalPacket_nonempty (p : HeightOneSpectrum (𝓞 ℚ)) :
    packet(p).Nonempty := by
  have := p.isMaximal
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p.asIdeal
  let v : V := ⟨q, hq.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q⟩
  exact ⟨v, (finite_nuclearityPlacesAbove p).mem_toFinset.mpr (HeightOneSpectrum.ext hqp.over.symm)⟩

private theorem rationalPlace_absNorm (p : HeightOneSpectrum (𝓞 ℚ)) :
    p.asIdeal.absNorm = (Rat.HeightOneSpectrum.primesEquiv p).val := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  let n := Rat.HeightOneSpectrum.natGenerator p
  have he : p.asIdeal.map e = (Ideal.span {(n : 𝓞 ℚ)}).map e := by
    simpa [Ideal.map_span, e, n] using (Rat.HeightOneSpectrum.span_natGenerator p).symm
  have h := congrArg (Ideal.comap e) he
  simp only [Ideal.comap_map_of_bijective e e.bijective] at h
  rw [h, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  rfl

private theorem orbitalPacket_cardinalities_coprime {p q : HeightOneSpectrum (𝓞 ℚ)}
    (hpq : p ≠ q) {v w : V} (hv : v ∈ packet(p)) (hw : w ∈ packet(q)) :
    Nat.Coprime v.asIdeal.absNorm w.asIdeal.absNorm := by
  have over (r : HeightOneSpectrum (𝓞 ℚ)) (z : V) (hz : z ∈ packet(r)) :
      z.asIdeal.absNorm = (Rat.HeightOneSpectrum.primesEquiv r).val ^ z.asIdeal.inertiaDeg (𝓞 ℚ) := by
    have hz' := (finite_nuclearityPlacesAbove r).mem_toFinset.mp hz
    have : z.asIdeal.LiesOver r.asIdeal :=
      ⟨congrArg HeightOneSpectrum.asIdeal (show z.under (𝓞 ℚ) = r from hz').symm⟩
    rw [← Ideal.absNorm_pow_inertiaDeg r.asIdeal z.asIdeal, rationalPlace_absNorm]
  rw [over p v hv, over q w hw]
  have hne : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ (Rat.HeightOneSpectrum.primesEquiv q).val :=
    fun h ↦ hpq (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h))
  exact ((Nat.coprime_primes (Rat.HeightOneSpectrum.prime_natGenerator p)
    (Rat.HeightOneSpectrum.prime_natGenerator q)).mpr hne).pow _ _

/-- Each rational-prime packet has a common power of its residue sizes. Every positive
power of that common integer is attained at every place in the packet and nowhere else. -/
theorem exists_common_orbitalPacket_power (p : HeightOneSpectrum (𝓞 ℚ)) :
    packet(p).Nonempty ∧ ∃ N : ℕ, 1 < N ∧ ∀ (k : ℕ), k ≠ 0 → ∀ (q : HeightOneSpectrum (𝓞 ℚ)) (v : V),
      v ∈ packet(q) → ((∃ m : ℕ, v.asIdeal.absNorm ^ m = N ^ k) ↔ q = p) := by
  classical
  let f (v : V) := v.asIdeal.inertiaDeg (𝓞 ℚ)
  let D := ∏ v ∈ packet(p), f v
  let N := (Rat.HeightOneSpectrum.primesEquiv p).val ^ D
  have hD : 0 < D := Finset.prod_pos fun v _ ↦ Ideal.inertiaDeg_pos ..
  have hN : 1 < N := one_lt_pow₀ (Rat.HeightOneSpectrum.primesEquiv p).property.one_lt hD.ne'
  have covers (v : V) (hv : v ∈ packet(p)) : ∃ m : ℕ, v.asIdeal.absNorm ^ m = N := by
    have hh := (finite_nuclearityPlacesAbove p).mem_toFinset.mp hv
    have : v.asIdeal.LiesOver p.asIdeal :=
      ⟨congrArg HeightOneSpectrum.asIdeal (show v.under (𝓞 ℚ) = p from hh).symm⟩
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f hv
    refine ⟨m, ?_⟩
    rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal v.asIdeal, rationalPlace_absNorm, ← pow_mul]
    exact congrArg ((Rat.HeightOneSpectrum.primesEquiv p).val ^ ·) hm.symm
  obtain ⟨v₀, hv₀⟩ := orbitalPacket_nonempty (F := F) p
  obtain ⟨e, he⟩ := covers v₀ hv₀
  refine ⟨⟨v₀, hv₀⟩, N, hN, fun k hk q v hv ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    by_contra hqp
    have hn : m ≠ 0 := by
      rintro rfl
      exact (one_lt_pow₀ hN hk).ne (by simpa using hm)
    have hd : v.asIdeal.absNorm ∣ v₀.asIdeal.absNorm ^ (e * k) := by
      rw [pow_mul, he, ← hm]
      exact dvd_pow_self _ hn
    have cop := (orbitalPacket_cardinalities_coprime (Ne.symm hqp) hv₀ hv).pow_left (e * k)
    exact (HeightOneSpectrum.one_lt_absNorm v).ne' (Nat.eq_one_of_dvd_coprimes cop hd dvd_rfl)
  · rintro rfl
    obtain ⟨m, hm⟩ := covers v hv
    exact ⟨m * k, by rw [pow_mul, hm]⟩

open Classical in
/-- A compact radial probe for a rational prime has positive mass on that packet
and zero mass on every other packet, for every choice of local uniformizers. -/
private theorem exists_universal_packet_probe (p : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ (φ : BruhatCompactSupport C𝔽) (d : ℝ), 0 < d ∧ aboveOne(φ) ∧ radial(φ) ∧
      (∀ x, (φ.val x).im = 0) ∧
      (∀ (w : V) (z : (w.adicCompletion F)ˣ), Valued.v.IsUniformizer (z : w.adicCompletion F) →
        Summable fun n : ℤ ↦ φ.val (placeClass(w, z) ^ n)) ∧
      ∀ (q : HeightOneSpectrum (𝓞 ℚ)) (u : ∀ w : V, (w.adicCompletion F)ˣ),
        (∀ w ∈ packet(q), Valued.v.IsUniformizer (u w : w.adicCompletion F)) →
        packetOrbital(packet(q), u, φ) = if q = p then (d : ℂ) else 0 := by
  classical
  obtain ⟨v, hv⟩ := orbitalPacket_nonempty (F := F) p
  obtain ⟨φ, hband, hrad, hreal, hprobe⟩ := exists_radial_orbital_probe (F := F) _ (HeightOneSpectrum.one_lt_absNorm v)
  let r (w : V) : ℝ := if ∃ m : ℕ, w.asIdeal.absNorm ^ m = v.asIdeal.absNorm then
    Real.log (w.asIdeal.absNorm : ℝ) / unitMass(w) else 0
  have horb (w : V) (z : (w.adicCompletion F)ˣ) (hz : Valued.v.IsUniformizer (z : w.adicCompletion F)) :
      orbital(w, z, φ) = (r w : ℂ) := by
    rw [(hprobe w z hz).tsum_eq]
    dsimp only [r]
    split_ifs <;> simp
  have hfactor (w : V) : 0 < Real.log (w.asIdeal.absNorm : ℝ) / unitMass(w) := by
    apply div_pos (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w))
    have hm : unitMass(w) ≠ 0 := by
      intro hz
      exact primeOrbitalFactor_ne_zero w (by rw [hz]; simp)
    exact lt_of_le_of_ne ENNReal.toReal_nonneg hm.symm
  have hr (w : V) : 0 ≤ r w := by
    dsimp only [r]
    split_ifs
    · exact (hfactor w).le
    · exact le_rfl
  have hpos : 0 < ∑ w ∈ packet(p), r w := by
    apply Finset.sum_pos' (fun w _ ↦ hr w)
    refine ⟨v, hv, ?_⟩
    have hh : ∃ m : ℕ, v.asIdeal.absNorm ^ m = v.asIdeal.absNorm := ⟨1, pow_one _⟩
    simpa only [r, ite_eq_left hh] using hfactor v
  refine ⟨φ, _, hpos, hband, hrad, fun x ↦ (hreal x).2,
    fun w z hz ↦ (hprobe w z hz).summable, ?_⟩
  intro q u hu
  split_ifs with h
  · subst q
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun w hw ↦ horb w (u w) (hu w hw)
  · apply Finset.sum_eq_zero
    intro w hw
    rw [horb w (u w) (hu w hw)]
    have hnone : ¬ ∃ m : ℕ, w.asIdeal.absNorm ^ m = v.asIdeal.absNorm := by
      rintro ⟨m, hm⟩
      have hm₀ : m ≠ 0 := by
        rintro rfl
        exact (HeightOneSpectrum.one_lt_absNorm v).ne (by simpa using hm)
      have hd : w.asIdeal.absNorm ∣ v.asIdeal.absNorm := hm ▸ dvd_pow_self _ hm₀
      have := Nat.eq_one_of_dvd_coprimes (orbitalPacket_cardinalities_coprime (Ne.symm h) hv hw) hd dvd_rfl
      exact (HeightOneSpectrum.one_lt_absNorm w).ne' this
    simp [r, hnone]

open Classical in
/-- An orbital probe at the norm of any member of a prime packet is nonzero on that
packet and zero on every disjoint rational-prime packet. The terms of the first sum
have positive normalization and cannot cancel. -/
private theorem exists_radial_packet_probe (p q : HeightOneSpectrum (𝓞 ℚ)) (hpq : p ≠ q)
    (u : ∀ v : V, (v.adicCompletion F)ˣ)
    (hu : ∀ v ∈ packet(p) ∪ packet(q), Valued.v.IsUniformizer (u v : v.adicCompletion F)) :
    ∃ φ : BruhatCompactSupport C𝔽, aboveOne(φ) ∧ radial(φ) ∧
      (∀ x, (φ.val x).im = 0) ∧
      (∀ v ∈ packet(p) ∪ packet(q), Summable fun n : ℤ ↦ φ.val (placeClass(v, u v) ^ n)) ∧
      (∃ d : ℝ, 0 < d ∧ packetOrbital(packet(p), u, φ) = (d : ℂ)) ∧
      packetOrbital(packet(q), u, φ) = 0 := by
  obtain ⟨φ, d, hd, hband, hrad, hreal, hsum, hrow⟩ := exists_universal_packet_probe (F := F) p
  refine ⟨φ, hband, hrad, hreal, fun v hv ↦ hsum v _ (hu v hv), ⟨d, hd, ?_⟩, ?_⟩
  · simpa using hrow p u (fun v hv ↦ hu v (Finset.mem_union_left _ hv))
  · simpa only [ite_eq_right hpq.symm] using hrow q u (fun v hv ↦ hu v (Finset.mem_union_right _ hv))

open Classical in
/-- One real radial test gives strictly opposite signs for the two arithmetic packets.
It is the difference of two compact bumps above norm one. -/
private theorem exists_opposite_packet_test (p q : HeightOneSpectrum (𝓞 ℚ)) (hpq : p ≠ q)
    (u : ∀ v : V, (v.adicCompletion F)ˣ)
    (hu : ∀ v ∈ packet(p) ∪ packet(q), Valued.v.IsUniformizer (u v : v.adicCompletion F)) :
    ∃ φ : BruhatCompactSupport C𝔽, aboveOne(φ) ∧ radial(φ) ∧ (∀ x, (φ.val x).im = 0) ∧
      0 < (packetOrbital(packet(p), u, φ)).re ∧ (packetOrbital(packet(q), u, φ)).re < 0 := by
  obtain ⟨f, hf, hfr, hfi, hfs, ⟨d, hd, hpd⟩, hqf⟩ := exists_radial_packet_probe p q hpq u hu
  obtain ⟨g, hg, hgr, hgi, hgs, ⟨e, he, hqe⟩, hpg⟩ := exists_radial_packet_probe q p hpq.symm u
    (by simpa only [Finset.union_comm] using hu)
  let φ := f - g
  have hφ (x : C𝔽) : φ.val x = f.val x - g.val x := rfl
  have hsub (T : Finset V) (hT : T ⊆ packet(p) ∪ packet(q)) :
      packetOrbital(T, u, φ) = packetOrbital(T, u, f) - packetOrbital(T, u, g) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    have hs := hgs w (Finset.union_comm (packet(q)) (packet(p)) ▸ hT hw)
    simp_rw [hφ]
    rw [(hfs w (hT hw)).tsum_sub hs, mul_sub]
  refine ⟨φ, (tsupport_binop_subset (· - ·) (sub_zero (0 : ℂ)) f.val g.val).trans
    (union_subset hf hg), fun x y h ↦ by rw [hφ, hφ, hfr x y h, hgr x y h],
    fun x ↦ by rw [hφ, Complex.sub_im, hfi, hgi, sub_zero], ?_, ?_⟩
  · rw [hsub _ Finset.subset_union_left, hpd, hpg, sub_zero, Complex.ofReal_re]
    exact hd
  · rw [hsub _ Finset.subset_union_right, hqf, hqe, zero_sub, Complex.neg_re, Complex.ofReal_re]
    exact neg_neg_of_pos he

/-- Two nonpositive real multiples of a single complex number cannot have real parts
of opposite strict signs. -/
private theorem not_opposite_shell_re {r t : ℝ} (hr : r ≤ 0) (ht : t ≤ 0) (d : ℂ)
    (hpos : 0 < ((r : ℂ) * d).re) (hneg : ((t : ℂ) * d).re < 0) : False := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos hneg
  rcases le_total 0 d.re with hd | hd
  · exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg hr hd)
  · exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos ht hd)

open Classical in
/-- Paper: (11.3.2.1), p. 495. For two distinct rational-prime packets there is a single
real radial test, supported strictly above norm one, whose two arithmetic sums cannot
both be realized by the smoothened geometric shell samples. Even after the test is
chosen the two shells may use different nonnegative lifts, bases, indices and angular
domains. Both overlaps must be invariant under the chosen norm dilations and both shells
sample the same smoothened strip kernel.
Reconstruction: the lift is the one in (12.2.2.2), p. 508. The support includes arithmetic
samples, in contrast to the off-support vanishing range used on p. 520. -/
theorem exists_radial_test_not_two_invariant_orbitalShells
    (p q : HeightOneSpectrum (𝓞 ℚ)) (hpq : p ≠ q) (u : ∀ v : V, (v.adicCompletion F)ˣ)
    (hu : ∀ v ∈ packet(p) ∪ packet(q), Valued.v.IsUniformizer (u v : v.adicCompletion F)) :
    ∃ φ : BruhatCompactSupport C𝔽, aboveOne(φ) ∧ radial(φ) ∧ (∀ x, (φ.val x).im = 0) ∧
      ∀ (τ : ℝ≥0ˣ →ₜ* I𝔽) (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (hK : stripKernel(a, hα, hs, φ))
        (U : ℕ → Set C𝔽) (S T : Finset V) (j k : ℕ) (b c : I𝔽 → ℝ)
        (_hb : ∀ x, 0 ≤ b x) (_hc : ∀ x, 0 ≤ c x)
        (_hbτ : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y))
        (_hcτ : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(c) (x * τ t, y * τ t) = W(c) (x, y))
        (E D : Set N𝔽),
        let K := smooth(a, hα, hs, φ, hK, U)
        ¬ (sampled(τ, S, j, b, K, E) = packetOrbital(packet(p), u, φ) ∧
           sampled(τ, T, k, c, K, D) = packetOrbital(packet(q), u, φ)) := by
  obtain ⟨φ, hband, hrad, hreal, hp, hq⟩ := exists_opposite_packet_test p q hpq u hu
  refine ⟨φ, hband, hrad, hreal, ?_⟩
  intro τ a α s hα hs hK U S T j k b c hb hc hbτ hcτ E D K hm
  have hφ (g : C₁) (y : C𝔽) : φ.val (g.val * y) = ((1 : PontryaginDual C₁) g : ℂ) * φ.val y := by
    simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul] using
      hrad (g.val * y) y (by rw [map_mul, MonoidHom.mem_ker.mp g.property, one_mul])
  have hj := (orbitalShell_smoothenedStrip_eq_coefficient_mul τ S j b hbτ E 1 a hα hs φ hφ hK U).symm.trans hm.1
  have hk := (orbitalShell_smoothenedStrip_eq_coefficient_mul τ T k c hcτ D 1 a hα hs φ hφ hK U).symm.trans hm.2
  obtain ⟨r, hr, h₁⟩ := orbitalShellAngularCoefficient_one_nonpos S j b hb E
  obtain ⟨t, ht, h₂⟩ := orbitalShellAngularCoefficient_one_nonpos T k c hc D
  rw [h₁] at hj
  rw [h₂] at hk
  exact not_opposite_shell_re hr ht _ ((congrArg Complex.re hj).symm ▸ hp)
    ((congrArg Complex.re hk).symm ▸ hq)

set_option maxHeartbeats 800000 in
open Classical in
/-- Paper: (11.3.2.1), p. 495. One real compact radial test separates two rational-prime
packets. On every admissible half-twisted strip at least one of the packets is missed
by every nonnegative dilation-invariant lift, even when the norm section, averaging
sequence and shell data are chosen separately for that packet after seeing the test.
Reconstruction: the quotient kernel is smoothened before the normalized lift is applied. -/
theorem exists_radial_test_with_unrealizable_orbitalPacket
    (p q : HeightOneSpectrum (𝓞 ℚ)) (hpq : p ≠ q) (u : ∀ v : V, (v.adicCompletion F)ˣ)
    (hu : ∀ v ∈ packet(p) ∪ packet(q), Valued.v.IsUniformizer (u v : v.adicCompletion F)) :
    ∃ φ : BruhatCompactSupport C𝔽, aboveOne(φ) ∧ radial(φ) ∧ (∀ x, (φ.val x).im = 0) ∧
      ∀ {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s), ∃ r ∈ ({p, q} : Finset _),
        ∀ (τ : ℝ≥0ˣ →ₜ* I𝔽) (_hτ : RightInverse τ (ideleNorm F)) (S : Finset V) (j : ℕ)
          (b : I𝔽 → ℝ) (_hb : ∀ x, 0 ≤ b x)
          (_hi : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y))
          (E : Set N𝔽) (hK : stripKernel((1 / 2), hα.le, hs₁(hs), φ))
          (U : ℕ → Set C𝔽) (_hU : IsDPrimeSequence μ𝔽 U) (_hUm : ∀ n, MeasurableSet (U n)),
          let K := smooth((1 / 2), hα.le, hs₁(hs), φ, hK, U)
          sampled(τ, S, j, b, K, E) ≠ packetOrbital(packet(r), u, φ) := by
  obtain ⟨φ, hband, hrad, hreal, hp, hq⟩ := exists_opposite_packet_test p q hpq u hu
  refine ⟨φ, hband, hrad, hreal, ?_⟩
  intro α s hα hs
  have hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1 / 2) hα.le hs₀(hs₁(hs)) φ
  let d := traceFactor(hα.le, hs, φ, hK)
  have hφ (g : C₁) (y : C𝔽) : φ.val (g.val * y) = ((1 : PontryaginDual C₁) g : ℂ) * φ.val y := by
    simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul] using
      hrad (g.val * y) y (by rw [map_mul, MonoidHom.mem_ker.mp g.property, one_mul])
  have hvan (g : C₁) : φ.val g.val = 0 := by
    by_contra hn
    have hh := hband (subset_tsupport _ hn)
    change 1 < nrm(g.val) at hh
    rw [MonoidHom.mem_ker.mp g.property] at hh
    exact (lt_irrefl (1 : ℝ)) hh
  obtain ⟨r, hr, hmiss⟩ : ∃ r ∈ ({p, q} : Finset _), ∀ z : ℝ, z ≤ 0 →
      (z : ℂ) * d ≠ packetOrbital(packet(r), u, φ) := by
    by_cases h : ∃ z : ℝ, z ≤ 0 ∧ (z : ℂ) * d = packetOrbital(packet(p), u, φ)
    · obtain ⟨z, hz, he⟩ := h
      refine ⟨q, by simp, fun t ht htq ↦ ?_⟩
      exact not_opposite_shell_re hz ht d ((congrArg Complex.re he).symm ▸ hp)
        ((congrArg Complex.re htq).symm ▸ hq)
    · exact ⟨p, by simp, fun z hz he ↦ h ⟨z, hz, he⟩⟩
  refine ⟨r, hr, ?_⟩
  intro τ hτ S j b hb hi E hK U hU hUm K hmatch
  have he := orbitalShell_smoothenedStrip_eq_coefficient_mul_trace τ hτ S j b hi E 1
    hα hs φ hφ hvan hK U hU hUm
  obtain ⟨z, hz, hcoef⟩ := orbitalShellAngularCoefficient_one_nonpos S j b hb E
  rw [hcoef] at he
  exact hmiss z hz (he.symm.trans hmatch)

local notation "RatPlace" => HeightOneSpectrum (𝓞 ℚ)

open Classical in
/-- Paper: (11.3.2.1), p. 495. Every finitely supported family of complex packet
values is realized by a compact radial test supported above norm one. The choice of
test is complex linear and works simultaneously for every choice of uniformizers.
Reconstruction: the packet is the sum over all places above one rational prime. -/
theorem exists_linear_orbitalPacket_interpolator :
    ∃ L : (RatPlace →₀ ℂ) →ₗ[ℂ] BruhatCompactSupport C𝔽, ∀ a,
      aboveOne(L a) ∧ radial(L a) ∧
      (∀ (v : V) (z : (v.adicCompletion F)ˣ), Valued.v.IsUniformizer (z : v.adicCompletion F) →
        Summable fun n : ℤ ↦ (L a).val (placeClass(v, z) ^ n)) ∧
      ∀ (q : RatPlace) (u : ∀ v : V, (v.adicCompletion F)ˣ),
        (∀ v ∈ packet(q), Valued.v.IsUniformizer (u v : v.adicCompletion F)) →
        packetOrbital(packet(q), u, L a) = a q := by
  classical
  choose φ d hd hband hrad _ hsum hrow using exists_universal_packet_probe (F := F)
  let L := Finsupp.linearCombination ℂ (fun p ↦ ((d p : ℂ)⁻¹) • φ p)
  refine ⟨L, fun a ↦ ?_⟩
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    have hz (x : C𝔽) : (0 : BruhatCompactSupport C𝔽).val x = 0 := rfl
    have hzero : (0 : BruhatCompactSupport C𝔽).val = (fun _ ↦ 0) := rfl
    simp [hz, hzero, tsupport]
  | add a b ha hb =>
    obtain ⟨haB, haR, haS, haP⟩ := ha
    obtain ⟨hbB, hbR, hbS, hbP⟩ := hb
    rw [map_add]
    have hv (x : C𝔽) : (L a + L b).val x = (L a).val x + (L b).val x := rfl
    refine ⟨(tsupport_binop_subset (· + ·) (zero_add (0 : ℂ)) _ _).trans (union_subset haB hbB),
      fun x y h ↦ by rw [hv, hv, haR x y h, hbR x y h],
      fun v z hz ↦ (haS v z hz).add (hbS v z hz), ?_⟩
    intro q u hu
    rw [Finsupp.add_apply, ← haP q u hu, ← hbP q u hu, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hmem
    simp_rw [hv]
    rw [(haS v _ (hu v hmem)).tsum_add (hbS v _ (hu v hmem)), mul_add]
  | single p c =>
    let k : ℂ := c * (d p : ℂ)⁻¹
    have hL : L (Finsupp.single p c) = k • φ p := by
      simp only [L, Finsupp.linearCombination_single, smul_smul, k]
    rw [hL]
    have hv (x : C𝔽) : (k • φ p).val x = k * (φ p).val x := rfl
    refine ⟨(tsupport_smul_subset_right (fun _ : C𝔽 ↦ k) (φ p).val).trans (hband p),
      fun x y h ↦ by rw [hv, hv, hrad p x y h],
      fun v z hz ↦ (hsum p v z hz).mul_left _, ?_⟩
    intro q u hu
    calc
      _ = k * packetOrbital(packet(q), u, φ p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        simp_rw [hv, tsum_mul_left]
        ring
      _ = _ := by
        rw [hrow p q u hu, Finsupp.single_apply]
        by_cases hp : q = p
        · subst q
          simp [k, Complex.ofReal_ne_zero.mpr (hd p).ne']
        · simp [hp, Ne.symm hp]

/-- A list of linear observations on finitely supported data can be killed by a linear
correction that changes at most one fixed coordinate per observation. -/
private theorem correct_packet_observations {ι : Type*}
    (obs : List ((ι →₀ ℂ) →ₗ[ℂ] ℂ)) :
    ∃ (R : Finset ι) (P : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)), R.card ≤ obs.length ∧
      (∀ a q, q ∉ R → P a q = a q) ∧ ∀ f ∈ obs, ∀ a, f (P a) = 0 := by
  classical
  induction obs with
  | nil => exact ⟨∅, LinearMap.id, by simp, fun _ _ _ ↦ rfl, by simp⟩
  | cons f obs ih =>
    obtain ⟨R, P, hcard, hkeep, hnull⟩ := ih
    let g := f.comp P
    by_cases h : ∃ p, g (Finsupp.single p 1) ≠ 0
    · obtain ⟨p, hp⟩ := h
      let v := P (Finsupp.single p 1)
      let Q := P - g.smulRight ((g (Finsupp.single p 1))⁻¹ • v)
      refine ⟨insert p R, Q, (Finset.card_insert_le _ _).trans (by simpa using Nat.succ_le_succ hcard), ?_, ?_⟩
      · intro a q hq
        have hqp : q ≠ p := fun e ↦ hq (e ▸ Finset.mem_insert_self _ _)
        have hqR : q ∉ R := fun hmem ↦ hq (Finset.mem_insert_of_mem hmem)
        have hv : v q = 0 := (hkeep _ _ hqR).trans (Finsupp.single_eq_of_ne hqp)
        simp [Q, LinearMap.smulRight_apply, hkeep a q hqR, hv]
      · intro l hl a
        rcases List.mem_cons.mp hl with rfl | hl
        · change l (P a - g a • ((g (Finsupp.single p 1))⁻¹ • v)) = 0
          rw [map_sub, map_smul, map_smul]
          change g a - g a * ((g (Finsupp.single p 1))⁻¹ * g (Finsupp.single p 1)) = 0
          simp [hp]
        · change l (P a - g a • ((g (Finsupp.single p 1))⁻¹ • v)) = 0
          rw [map_sub, map_smul, map_smul, hnull l hl, show l v = 0 from hnull l hl _]
          simp
    · have hzero (a : ι →₀ ℂ) : g a = 0 := by
        induction a using Finsupp.induction_linear with
        | zero => exact map_zero g
        | add a b ha hb => simp [map_add, ha, hb]
        | single p c =>
          have hp : g (Finsupp.single p 1) = 0 := by_contra fun hp ↦ h ⟨p, hp⟩
          have he : Finsupp.single p c = c • Finsupp.single p (1 : ℂ) := by
            simp [Finsupp.smul_single]
          rw [he, map_smul, hp, smul_zero]
      refine ⟨R, P, hcard.trans (by simp), hkeep, ?_⟩
      intro l hl a
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hzero a
      · exact hnull l hl a

attribute [local instance] instSpectralQuotientPolynormableSec3

local notation "stripTrace(" hα ", " hs ", " φ ", " hK ")" =>
  (hilbertTrace (H := spectralSobolevQuotient F (1 / 2) (hStrip(hα)) hs₀(hs₁(hs)))
    ⟨spectralConvolution (F := F) (1 / 2) (hStrip(hα)) hs₀(hs₁(hs)) φ,
      spectralStripConvolution_nuclear_of_projectiveKernel (F := F) hα hs₁(hs) φ hK⟩)

set_option maxHeartbeats 1000000 in
private theorem exists_linear_stripTrace {α s : ℝ} (hα : 0 ≤ α) (hs : 3 ≤ s) :
    ∃ t : BruhatCompactSupport C𝔽 →ₗ[ℂ] ℂ, ∀ φ (hK : stripKernel((1 / 2), hα, hs₁(hs), φ)),
      t φ = stripTrace(hα, hs, φ, hK) := by
  let H := spectralSobolevQuotient F (1 / 2) (hStrip(hα)) hs₀(hs₁(hs))
  let A : BruhatCompactSupport C𝔽 →ₗ[ℂ] (H →L[ℂ] H) :=
    (spectralConvolution_isLinear (F := F) (1 / 2) (hStrip(hα)) hs₀(hs₁(hs))).mk'
      (spectralConvolution (F := F) (1 / 2) (hStrip(hα)) hs₀(hs₁(hs)))
  have hn (φ : BruhatCompactSupport C𝔽) : A φ ∈ nuclearEndomorphisms H :=
    spectralStripConvolution_nuclear_of_projectiveKernel hα hs₁(hs) φ
      (stripTestAction_spectralProjection_has_projectiveKernel (1 / 2) hα _ φ)
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  exact ⟨tr.comp (A.codRestrict _ hn), fun φ _ ↦ htr _⟩

set_option maxHeartbeats 1000000 in
/-- A linear family of compact tests can be corrected to vanish under finitely many
half-twisted strip traces by changing at most one fixed input coordinate per strip. -/
theorem exists_stripTrace_coordinate_correction {ι : Type*}
    (B : (ι →₀ ℂ) →ₗ[ℂ] BruhatCompactSupport C𝔽) (n : ℕ) (α s : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hs : ∀ i, 3 ≤ s i) :
    ∃ (R : Finset ι) (P : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)), R.card ≤ n ∧
      (∀ a q, q ∉ R → P a q = a q) ∧ ∀ a i (hK : stripKernel((1 / 2), hα i, hs₁(hs i), B (P a))),
        stripTrace(hα i, hs i, B (P a), hK) = 0 := by
  classical
  choose tr htr using fun i ↦ exists_linear_stripTrace (F := F) (hα i) (hs i)
  let obs := fun i ↦ (tr i).comp B
  obtain ⟨R, P, hcard, hkeep, hnull⟩ := correct_packet_observations (List.ofFn obs)
  refine ⟨R, P, by simpa using hcard, hkeep, fun a i hK ↦ ?_⟩
  rw [← htr i _ hK]
  exact hnull (obs i) (List.mem_ofFn.mpr ⟨i, rfl⟩) a

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: (11.3.2.1), p. 495, and (12.5.1.4), p. 520. On any finite list of
half-twisted strips a linear family of compact radial tests has zero quotient trace
on every strip and realizes arbitrary finitely supported arithmetic packet values
outside a fixed set of at most one rational prime per strip. The exceptional set is
independent of the prescribed values and the choice of local uniformizers.
Reconstruction: impose the quotient traces as linear constraints on the packet probes. -/
theorem exists_linear_traceZero_orbitalPacket_interpolator (n : ℕ) (α s : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hs : ∀ i, 3 ≤ s i) :
    ∃ (R : Finset RatPlace) (L : (RatPlace →₀ ℂ) →ₗ[ℂ] BruhatCompactSupport C𝔽),
      R.card ≤ n ∧ ∀ a, aboveOne(L a) ∧ radial(L a) ∧
        (∀ (v : V) (z : (v.adicCompletion F)ˣ), Valued.v.IsUniformizer (z : v.adicCompletion F) →
          Summable fun k : ℤ ↦ (L a).val (placeClass(v, z) ^ k)) ∧
        (∀ q ∉ R, ∀ u : ∀ v : V, (v.adicCompletion F)ˣ,
          (∀ v ∈ packet(q), Valued.v.IsUniformizer (u v : v.adicCompletion F)) →
          packetOrbital(packet(q), u, L a) = a q) ∧
        ∀ i (hK : stripKernel((1 / 2), hα i, hs₁(hs i), L a)), stripTrace(hα i, hs i, L a, hK) = 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_linear_orbitalPacket_interpolator (F := F)
  obtain ⟨R, P, hcard, hkeep, hnull⟩ := exists_stripTrace_coordinate_correction B n α s hα hs
  refine ⟨R, B.comp P, hcard, fun a ↦ ?_⟩
  obtain ⟨hb, hr, hsum, hrow⟩ := hB (P a)
  exact ⟨hb, hr, hsum, fun q hq u hu ↦ (hrow q u hu).trans (hkeep a q hq), hnull a⟩

end PrimeProbes

end RiemannMasullo
