module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_WidthInversion
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Carry the width defect as a series of radial decorations

The address of a strip label is its absolute real offset. Each address
retains its response as a function of the test. Summing the two width
series by fibers recovers the smoothed Haar defect with its original sign.
-/

public noncomputable section
open Filter Function MeasureTheory NumberField Set
open scoped Topology NNReal NumberField.AdeleRing
namespace RiemannMasullo.Chapter12

/-- Place an absolutely summable family of responses at real addresses,
retaining the entire sum in each fiber. -/
def placeWidthSeries {ι : Type*} (address : ι → ℝ) (value : ι → ℂ) (r : ℝ) : ℂ :=
  ∑' j : address ⁻¹' {r}, value j.val

/-- Cut the wider order packet at the narrow multiplicity. Recombining the
discarded orders gives exactly their signed Mellin contribution. -/
theorem stripOrderCut_sum {β γ s b : ℝ} {N : ℕ}
    (hβ : 0 ≤ β) (h : β < γ) (value : ℂ) :
    (∑ _j ∈ Finset.Ico (spectralStripMultiplicity β s b N)
        (spectralStripMultiplicity γ s b N), value) =
      ((spectralStripMultiplicity γ s b N : ℂ) -
        (spectralStripMultiplicity β s b N : ℂ)) * value := by
  have hle : spectralStripMultiplicity β s b N ≤ spectralStripMultiplicity γ s b N := by
    by_cases hinside : -β < b ∧ b < β
    · rw [spectralStripMultiplicity_interior hinside,
        spectralStripMultiplicity_interior (show -γ < b ∧ b < γ by
          constructor <;> linarith [hinside.1, hinside.2])]
    by_cases hedge : b = -β ∨ b = β
    · rw [spectralStripMultiplicity_boundary hβ hedge,
        spectralStripMultiplicity_interior (show -γ < b ∧ b < γ by
          rcases hedge with rfl | rfl <;> constructor <;> linarith)]
      exact Nat.le_of_not_gt fun hn =>
        (Nat.lt_irrefl N) ((lt_spectralBoundaryMultiplicity s N N).mp hn).1
    · simp [spectralStripMultiplicity, hinside, hedge]
  simp [Nat.cast_sub hle, nsmul_eq_mul]

/-- Integrating the cumulative placed response counts the length of the
width interval on which each entry is visible. Endpoints have zero Lebesgue mass. -/
theorem integral_placed_width_tail {ι : Type*} [Countable ι] (r : ι → ℝ) (c : ι → ℂ)
    {R : ℝ} (hr : ∀ i, r i ∈ Icc 0 R) (hc : Summable (fun i ↦ ‖c i‖)) :
    HasSum (fun i ↦ (r i : ℂ) * c i)
      (∫ t : ℝ, ∑' i, (Ioc 0 (r i)).indicator (fun _ ↦ c i) t) := by
  classical
  let f (i : ι) := (Ioc 0 (r i)).indicator (fun _ ↦ c i)
  have hvol (i : ι) : volume.real (Ioc 0 (r i)) = r i := by
    simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (hr i).1]
  have hi (i : ι) : Integrable (f i) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by simp [Real.volume_Ioc]))
  have hn (i : ι) : (∫ t, ‖f i t‖) = r i * ‖c i‖ := by
    have he (t : ℝ) : ‖f i t‖ = (Ioc 0 (r i)).indicator (fun _ ↦ ‖c i‖) t := by
      by_cases h : t ∈ Ioc 0 (r i) <;> simp [f, h]
    simp only [he, integral_indicator measurableSet_Ioc, setIntegral_const, hvol, smul_eq_mul]
  have hsum : Summable (fun i ↦ ∫ t, ‖f i t‖) := by
    simp only [hn]
    exact (hc.mul_left R).of_nonneg_of_le (fun i ↦ mul_nonneg (hr i).1 (norm_nonneg _))
      (fun i ↦ mul_le_mul_of_nonneg_right (hr i).2 (norm_nonneg _))
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  simpa only [f, integral_indicator measurableSet_Ioc, setIntegral_const, hvol, Complex.real_smul] using h

/-- Repeated decoration by a bounded radial mask isolates one address
of a summable placed series and carries every other address to zero. -/
theorem placedWidthSeries_select (c : ℝ → ℂ) (hc : Summable (fun r ↦ ‖c r‖)) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑' r, c r * (Real.exp (-|r-s|) : ℂ)^n) atTop (𝓝 (c s)) := by
  classical
  have ht : Tendsto (fun n : ℕ ↦ ∑' r, c r * (Real.exp (-|r-s|) : ℂ)^n) atTop
      (𝓝 (∑' r : ℝ, if r = s then c s else 0)) := by
    apply tendsto_tsum_of_dominated_convergence hc
    · intro r
      by_cases hrs : r = s
      · subst r; simp
      · have hlt : ‖(Real.exp (-|r-s|) : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
          exact neg_neg_of_pos (abs_pos.mpr (sub_ne_zero.mpr hrs))
        simpa only [ite_eq_right hrs, mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_mul (c r)
    · apply Eventually.of_forall
      intro n r
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_of_le_one_right (norm_nonneg _)
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
  simpa using ht

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "u(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "ord(" χ ", " s ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) s
local notation "Z(" χ ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < ord(χ z.1, u(1/2+z.2.1, z.2.2))}
local notation "tensor(" h ", " φ ")" =>
  stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1/2) h (by norm_num : (0:ℝ) ≤ 3) φ
local notation "geom(" h ", " φ ")" =>
  globalStripGeometricKernel (F := F) (1/2) h (by norm_num : (1:ℝ) < 3) φ (tensor(h, φ))

local notation "labels(" τ ")" => {χ : PontryaginDual C𝔽 // ∀ t, χ (τ t) = 1} × ℂ
local notation "divord(" χ ", " z ")" => MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ z
local notation "exterior(" τ ", " α ")" => {z : labels(τ) //
  0 < divord(z.1.val,z.2) ∧ α ≤ |z.2.re-1/2|}
local notation "term(" φ ", " z ")" => (divord((z).1.val, (z).2) : ℂ) *
  modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
    μ𝔽 (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist (z).1.val ((z).2-1/2))
local notation "hs₃" => (Nat.one_lt_cast.mpr (Nat.one_lt_succ_succ 1) : (1:ℝ) < 3)
local notation "T(" h ", " φ ")" => (⟨spectralConvolution (F := F) (1/2) (neg_le_self h)
  (le_of_lt (zero_lt_one.trans hs₃)) φ, spectralStripConvolution_nuclear_of_projectiveKernel h
    hs₃ φ (tensor(h, φ))⟩ : nuclearEndomorphisms
      (spectralSobolevQuotient F (1/2) (neg_le_self h) (le_of_lt (zero_lt_one.trans hs₃))))

/-- Averaging the actual exterior sum in #5571 over half-widths up to a
chosen cap gives every label its absolute real offset truncated at that cap. -/
theorem exteriorZeroSum_width_integral (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) {R : ℝ} (hR : 0 < R) :
    let Z := exterior(τ, 0)
    let value (z : Z) := term(φ,z.val)
    let radius (z : Z) := |z.val.2.re-1/2|
    let outside (t : ℝ) := exterior(τ, t)
    HasSum (fun z : Z ↦ ((min R (radius z) : ℝ) : ℂ) * value z)
      (∫ t in Ioc (0:ℝ) R, ∑' z : outside t, term(φ,z.val)) := by
  classical
  intro Z value radius outside
  have hs : Summable value := widthExteriorZeroTerms_summable τ hτ φ 0
  let S := Function.support value
  let _ : Countable S := hs.countable_support.to_subtype
  let f (t : ℝ) (z : Z) := (Ioc 0 (min R (radius z))).indicator (fun _ ↦ value z) t
  have hr (z : Z) : min R (radius z) ∈ Icc 0 R :=
    ⟨le_min hR.le (abs_nonneg _), min_le_left ..⟩
  have hsum := integral_placed_width_tail (ι := ↥S) (fun z ↦ min R (radius z.val)) (fun z ↦ value z.val)
    (fun z ↦ hr z.val) (hs.norm.subtype (· ∈ S))
  have hsupport : Function.support (fun z : Z ↦ ((min R (radius z) : ℝ) : ℂ) * value z) ⊆ S :=
    fun z hz hv ↦ hz ((congrArg (((min R (radius z) : ℝ) : ℂ) * ·) hv).trans (mul_zero _))
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  suffices heq : (∫ t in Ioc (0:ℝ) R, ∑' z : outside t, term(φ,z.val)) = ∫ t, ∑' i : S, f t i.val by
    rw [heq]; exact hsum
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioc 0 R
  · rw [indicator_of_mem ht]
    let e : outside t ≃ {z : Z // t ≤ radius z} :=
      ⟨fun z ↦ ⟨⟨z.val, z.property.1, abs_nonneg _⟩, z.property.2⟩,
        fun z ↦ ⟨z.val.val, z.val.property.1, z.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have he := e.tsum_eq (fun z ↦ value z.val)
    have hsupport : Function.support (f t) ⊆ S := by
      intro z hz hv
      exact hz (by by_cases hp : t ∈ Ioc 0 (min R (radius z)) <;> simp [f, hv, hp])
    calc
      _ = ∑' z : {z : Z // t ≤ radius z}, value z.val := he
      _ = ∑' z : Z, f t z := by
        change (∑' z : ↥({z : Z | t ≤ radius z} : Set Z), value z.val) = _
        refine (tsum_subtype (s := {z : Z | t ≤ radius z}) (f := value)).trans ?_
        apply tsum_congr
        intro z
        by_cases hz : t ≤ radius z <;> simp [f, ht.1, ht.2, hz, Set.indicator]
      _ = _ := (tsum_subtype_eq_of_support_subset hsupport).symm
  · rw [indicator_of_notMem ht]
    symm
    apply (tsum_congr (g := fun _ : S ↦ (0:ℂ)) ?_).trans tsum_zero
    intro z
    have hz : t ∉ Ioc 0 (min R (radius z.val)) :=
      fun hp ↦ ht ⟨hp.1, hp.2.trans (min_le_left ..)⟩
    exact indicator_of_notMem hz _

/-- Paper: Theorem 12.5.1.1, pp. 519–520. An averaged vanishing for all
inversion-even admissible tests implies the stated exterior cancellation
at every positive half-width. Reconstruction: averaging the exterior cutoff
places the absolute real offset on each zero. Exponential-sum uniqueness
recovers these weights, which vanish only on the central line. -/
theorem exteriorZeroSum_of_even_widthAverage (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {R : ℝ} (hR : 0 < R)
    (hAvg : ∀ ψ : BruhatCompactSupport C𝔽, (∀ g : C₁, ψ.val g = 0) →
      (∀ g, ψ.val g⁻¹ = ψ.val g) →
      (∫ t in Ioc (0:ℝ) R, ∑' z : exterior(τ, t), term(ψ,z.val)) = 0)
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : exterior(τ, α) ↦ term(φ,z.val)) 0 := by
  have hw := exteriorZeroWeight_eq_zero_of_hasSum τ hτ 0
    (fun z ↦ ((min R |z.val.2.re-1/2| : ℝ) : ℂ)) (by
      intro ψ hψ
      let E := inversionRamanujanTest 1 ψ
      have he (g : C₁) : E.val g = 0 := inversionRamanujanTest_even_admissible ψ hψ g
      have hval : (∫ t in Ioc (0:ℝ) R, ∑' z : exterior(τ, t), term(ψ,z.val)) = 0 :=
        (integral_congr_ae (.of_forall fun t ↦ exteriorZeroSum_eq_even τ hτ ψ t)).trans
          (hAvg E he (inversionRamanujanTest_even ψ))
      have h := exteriorZeroSum_width_integral τ hτ ψ hR
      simpa only [hval] using h)
  let _ : IsEmpty (exterior(τ, α)) := ⟨fun z ↦ by
    have hz := hw (⟨z.val, z.property.1, abs_nonneg _⟩ : exterior(τ, 0))
    have hr : min R |z.val.2.re-1/2| = 0 := Complex.ofReal_eq_zero.mp hz
    exact (lt_min hR (hα.trans_le z.property.2)).ne' hr⟩
  exact hasSum_empty

/-- For a fixed norm section and any one positive cap, the averaged even
test identity has exactly the strength of the original family of exterior
vanishings. The forward direction integrates the zero family. -/
theorem exteriorZeroSum_iff_even_widthAverage (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {R : ℝ} (hR : 0 < R) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) → ∀ α : ℝ, 0 < α →
      HasSum (fun z : exterior(τ, α) ↦ term(φ,z.val)) 0) ↔
    (∀ ψ : BruhatCompactSupport C𝔽, (∀ g : C₁, ψ.val g = 0) →
      (∀ g, ψ.val g⁻¹ = ψ.val g) →
      (∫ t in Ioc (0:ℝ) R, ∑' z : exterior(τ, t), term(ψ,z.val)) = 0) := by
  constructor
  · intro hall ψ hψ _
    have hz : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) R), (∑' z : exterior(τ, t), term(ψ,z.val)) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hall ψ hψ t ht.1).tsum_eq
    exact (integral_congr_ae hz).trans (by simp)
  · intro h φ _ α hα
    exact exteriorZeroSum_of_even_widthAverage τ hτ hR h φ hα

/-- The geometric cap average uses the same smoothed Haar diagonal at the
reference half-width for every input width. Values outside positive widths
are immaterial to the integral. -/
def placedHaarArea (R : ℝ) (φ : BruhatCompactSupport C𝔽) (U : ℕ → Set C𝔽) : ℂ :=
  ∫ t in Ioc (0:ℝ) R, if ht : 0 < t then
    ∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(ht.le, φ)) (x,x) -
      dSequenceKernelSmoothening μ𝔽 U (geom((by norm_num : (0:ℝ) ≤ 1/2), φ)) (x,x) ∂μ𝔽
    else 0

/-- The area recomposes to the averaged exterior response, using the
actual projective strip kernels. Widths with edge zeros have measure zero. -/
theorem placedHaarArea_eq_exterior_integral (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {R : ℝ} (hR : R ≤ 1/2)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    placedHaarArea R φ U = ∫ t in Ioc (0:ℝ) R, ∑' z : exterior(τ, t), term(φ,z.val) := by
  unfold placedHaarArea
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (exteriorZeros_ae_hasSum_trace_difference τ hτ hs₃ φ)] with t ht h
  rw [dite_eq_left ht.1]
  have hu : t ≤ 1/2 := ht.2.trans hR
  have hmass := (widthSquare_smoothed_haarDifference ht.1 hu φ hφ hU hm).2
  exact hmass.trans ((h ht.1 (T(ht.1.le, φ)) (T(ht.1.le.trans hu, φ)) rfl rfl).tsum_eq.symm)

/-- Reconstruction: it suffices to prove one geometric width average zero
on even tests. This implies the p. 520 exterior cancellation for all tests
at every positive width, for every choice of norm section. -/
theorem exteriorZeroSum_of_placedHaarArea {R : ℝ} (hR : 0 < R) (hhalf : R ≤ 1/2)
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n))
    (hAvg : ∀ ψ : BruhatCompactSupport C𝔽, (∀ g : C₁, ψ.val g = 0) →
      (∀ g, ψ.val g⁻¹ = ψ.val g) → placedHaarArea R ψ U = 0)
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : exterior(τ, α) ↦ term(φ,z.val)) 0 := by
  refine exteriorZeroSum_of_even_widthAverage τ hτ hR (fun ψ hψ he ↦ ?_) φ hα
  exact (placedHaarArea_eq_exterior_integral τ hτ hhalf ψ hψ hU hm).symm.trans (hAvg ψ hψ he)

/-- The placed coefficient at one address uses the actual strip multiplicity,
including the truncated orders on the edge, for the test supplied later. -/
def stripPlacedCoefficient (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (α r : ℝ) (φ : BruhatCompactSupport C𝔽) : ℂ :=
  placeWidthSeries (fun z : Z(χ, α) ↦ |z.val.2.1|) (fun z ↦
    (spectralStripMultiplicity α 3 z.val.2.1
      (ord(χ z.val.1, u(1/2+z.val.2.1, z.val.2.2))).untop₀.toNat : ℂ) *
      modulatedFourierMellin m𝔽 univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩
        μ𝔽 φ.val (ideleClassNormTwist (χ z.val.1) (u(z.val.2.1, z.val.2.2)))) r

private theorem stripPlacedCoefficient_sum (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) {α : ℝ} (hα : 0 < α)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    HasSum (fun r ↦ stripPlacedCoefficient χ α r φ)
      (-(∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hα.le, φ)) (x,x) ∂μ𝔽)) := by
  have hs := (hasSum_stripZeros_neg_integral_smoothenedDiagonal (F := F) φ hφ χ hχ hα
    (le_rfl (a := (3:ℝ))) (tensor(hα.le, φ)) U hU hm).2.2
  exact hs.tsum_fiberwise (fun z : Z(χ, α) ↦ |z.val.2.1|)

/-- The constant is recovered by summing the deferred width decorations.
An individual decoration is identically invisible to Lebesgue integration
off its address; the full series is Lebesgue-almost everywhere zero. -/
theorem widthHaar_placedSeries (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) {β γ : ℝ} (hβ : 0 < β) (h : β ≤ γ)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    let c := fun r ↦ stripPlacedCoefficient χ γ r φ - stripPlacedCoefficient χ β r φ
    HasSum c (∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hβ.le, φ)) (x,x) -
      dSequenceKernelSmoothening μ𝔽 U (geom(hβ.le.trans h, φ)) (x,x) ∂μ𝔽) ∧
      (c =ᵐ[volume] 0) ∧ ∀ s, Tendsto
        (fun n : ℕ ↦ ∑' r, c r * (Real.exp (-|r-s|) : ℂ)^n) atTop (𝓝 (c s)) := by
  intro c
  obtain ⟨ib, _⟩ := widthSquare_haar_at_width hβ φ hφ hU hm
  obtain ⟨ig, _⟩ := widthSquare_haar_at_width (hβ.trans_le h) φ hφ hU hm
  have hs := (stripPlacedCoefficient_sum χ hχ (hβ.trans_le h) φ hφ hU hm).sub
    (stripPlacedCoefficient_sum χ hχ hβ φ hφ hU hm)
  have hsum := hs.summable
  refine ⟨?_, ?_, placedWidthSeries_select c hsum.norm⟩
  · rw [integral_sub ib ig]
    convert hs using 1; abel
  · filter_upwards [hsum.countable_support.ae_notMem volume] with r hr
    exact notMem_support.mp hr

end RiemannMasullo.Chapter12
