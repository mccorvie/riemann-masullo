module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_FirstPacketComparison
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_FundamentalAngles
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # Exact first-packet values on the paper's angular fundamental domain -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false
attribute [local instance] instIdeleMeasurableSpaceSec1a instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "N𝔽" => (ideleNorm F).ker
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "τ" => canonicalIdeleNormSection F
local notation "ν" => normOneIdeleTamagawaMeasure F
local notation "vol₁" => normOneIdeleClassTamagawaMeasure F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (zero_le_one.trans (hs₁(hs)).le)
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "angle(" g ")" => (⟨π𝔽 (g : N𝔽).val, (g : N𝔽).property⟩ : C₁)
local notation "UnitBasis" => Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))

open Classical in
/-- For the two sheets with probabilities one half plus or minus λ times the
real part of the angular character, the normalized angular coefficient is a
quadratic polynomial in λ on each of the three character types. -/
def firstPacketCosineFactor (ω : PontryaginDual C₁) (l : ℝ) : ℂ :=
  if ω = 1 then 2 * (l : ℂ)^2 - 1 / 2 else if ω ^ 2 = 1 then 2 * (l : ℂ)^2 else (l : ℂ)^2

/-- Paper: (11.3.2.1), p. 495, using the normalized lift (12.2.2.2), p. 508.
A single pair of sheets realizes the prescribed cosine profile on every angular
fundamental domain. Its coefficient is the norm-one class volume times the
explicit constant, independent of the choices of representatives, basis or sector. -/
theorem exists_indentation_fundamentalDomain_firstPacket (S : Finset V)
    (hS : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hsupp : Function.support b ⊆ sLocalDivisorialStratum F S)
    (hinv : ∀ t y, b (y * τ t) = b y) (ω : PontryaginDual C₁)
    {l : ℝ} (hl : |l| ≤ 1 / 2) :
    ∃ b' : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b' ∧
      (∀ t y, b' (y * τ t) = b' y) ∧
      ∀ (β : UnitBasis) (v₀ : InfinitePlace F) (σ : ℂ ≃ₐ[ℝ] ℂ)
        (r : CommRing.Pic (𝓞 F) → N𝔽), r 1 = 1 → (∀ c, ideleIdealClass F (r c).val = c) →
          orbitalShellAngularCoefficient S 0 b' (ideleFundamentalDomain F β v₀ σ r) ω =
            ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) * firstPacketCosineFactor ω l := by
  let f (z : Circle) : ℝ := 1 / 2 + l * (z : ℂ).re
  have hf : Continuous f := by unfold f; fun_prop
  have hI (z : Circle) : f z ∈ Icc 0 1 := by
    have hz := (Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
    have h := abs_le.mp ((abs_mul l (z : ℂ).re).trans_le
      ((mul_le_mul_of_nonneg_left hz (abs_nonneg l)).trans ((mul_one _).le.trans hl)))
    constructor <;> dsimp only [f] <;> linarith
  obtain ⟨b', hb', ht, he⟩ := exists_indentation_firstPacket_profile S hS hb hsupp hinv ω f hf hI
  refine ⟨b', hb', ht, fun β v₀ σ r hr₁ hr ↦ ?_⟩
  let D := ideleFundamentalDomain F β v₀ σ r
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hm := normOneIdeleTamagawaMeasure_fundamentalDomain β v₀ σ r hr₁ hr
  rw [he D (hm ▸ measure_ne_top _ _), firstPacketCosineFactor, ← integral_fundamentalDomain_affineCosine β v₀ σ r hr₁ hr ω l]
  apply integral_congr_ae
  refine .of_forall fun g ↦ ?_
  dsimp only [f]
  simp only [Circle.coe_one, Complex.one_re, mul_one]
  push_cast
  ring

/-- Reversing the convention for the angular character leaves the cosine profile unchanged. -/
theorem firstPacketCosineFactor_inv (ω : PontryaginDual C₁) (l : ℝ) :
    firstPacketCosineFactor ω⁻¹ l = firstPacketCosineFactor ω l := by
  classical
  have h₁ : (ω⁻¹ = 1) ↔ ω = 1 := inv_eq_one
  have h₂ : (ω⁻¹ ^ 2 = 1) ↔ ω ^ 2 = 1 := (inv_pow ω 2) ▸ inv_eq_one
  unfold firstPacketCosineFactor
  split_ifs <;> tauto

open Classical in
/-- At amplitude one quarter the first shell has a definite nonzero size for
each character type, in units of the negative quotient trace. -/
theorem firstPacketCosineFactor_quarter (ω : PontryaginDual C₁) :
    firstPacketCosineFactor ω (1/4) =
      if ω = 1 then -(3/8 : ℂ) else if ω ^ 2 = 1 then (1/8 : ℂ) else (1/16 : ℂ) := by
  unfold firstPacketCosineFactor
  split_ifs <;> norm_num

open Classical in
/-- As the amplitude varies from zero to one half, the two endpoint coefficients
differ by at least one quarter of the norm-one volume. -/
theorem firstPacketCosineFactor_half_sub_zero (ω : PontryaginDual C₁) :
    firstPacketCosineFactor ω (1/2) - firstPacketCosineFactor ω 0 =
      if ω ^ 2 = 1 then (1/2 : ℂ) else (1/4 : ℂ) := by
  by_cases h : ω = 1
  · simp [h, firstPacketCosineFactor]
    norm_num
  · by_cases h₂ : ω ^ 2 = 1 <;> norm_num [firstPacketCosineFactor, h, h₂]

local notation "packet(" S ")" => (finite_nuclearityPlacesAbove (F := F) (primaryDivisorialPrime S 0)).toFinset
local notation "eulerTerm(" χ "," φ "," P "," z ")" =>
  ((orbitalEulerMultiplicity χ P (z).val : ℂ) * nuclearityTestMellin χ φ ((z).val - 1 / 2))

set_option maxHeartbeats 800000 in
/-- Paper: (11.3.2.1), p. 495, for the support and base of p. 520.
One test has positive-real-part quotient trace d on every wide strip and zero
first-packet Euler series. At every sufficiently large saturated base, varying
the cosine amplitude in the normalized lift realizes the explicit multiples of d
on all of the paper's angular fundamental domains simultaneously.
Deviation: the sampled kernel uses the normalized lift of the smoothened
quotient kernel. The choice of lift depends on the base and the amplitude. -/
theorem exists_bandTest_firstPacket_cosine_family {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hb : b ≤ 2) :
    ∃ (φ : BruhatCompactSupport C𝔽) (ω : PontryaginDual C₁) (χ : PontryaginDual C𝔽)
      (d : ℂ), 0 < d.re ∧ (∀ u : C₁, χ u.val = ω u) ∧
      (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo a b) ∧
      (∀ g (u : C₁), φ.val (g * u.val) = (ω u : ℂ)⁻¹ * φ.val g) ∧
      (∀ (v : V) (x : (v.adicCompletion F)ˣ), φ.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) = 0) ∧
      (∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s),
        spectralStripTestTrace (1 / 2) (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) φ = d) ∧
      ∃ B : Finset V, ∀ S : Finset V, B ⊆ S →
        (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
        IsGeometricTraceBase φ (ideleClassNormTwist χ 0) S ∧
        HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(S) z = 0} ↦
          eulerTerm(χ, φ, packet(S), z)) 0 ∧
        ∀ l : ℝ, |l| ≤ 1 / 2 → ∃ w : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count w ∧
          (∀ t y, w (y * τ t) = w y) ∧
          ∀ (β : UnitBasis) (v₀ : InfinitePlace F) (σ : ℂ ≃ₐ[ℝ] ℂ)
            (r : CommRing.Pic (𝓞 F) → N𝔽), r 1 = 1 → (∀ c, ideleIdealClass F (r c).val = c) →
            ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 3 ≤ s) (U : ℕ → Set C𝔽),
              IsDPrimeSequence μ𝔽 U → (∀ n, MeasurableSet (U n)) →
                smoothenedFirstPacketSample (one_half_pos.trans_le hα).le hs₁(hs) φ U S w
                  (ideleFundamentalDomain F β v₀ σ r) = -(firstPacketCosineFactor ω l) * d := by
  classical
  obtain ⟨φ, ω, d, hband, hfin, hhom, hpos, htrace⟩ :=
    exists_homogeneousTest_positive_allWideStripTraces (F := F) ha hab hb
  obtain ⟨κ, hκ⟩ := exists_spectralBasepointChoice F
  let χ := κ ω
  have hχω (u : C₁) : χ u.val = ω u := DFunLike.congr_fun (hκ ω) u
  obtain ⟨b₀, hb₀, hi₀⟩ := exists_normSection_invariant_indentation F
  obtain ⟨B, hB⟩ := normSection_invariant_indentation_support_stage hb₀ hi₀
  obtain ⟨A, hA⟩ := eventually_isGeometricTraceBase φ (ideleClassNormTwist χ 0)
  refine ⟨φ, ω, χ, d, hpos, hχω, hband, hhom, hfin, htrace, A ∪ B, fun S hS hsat ↦ ?_⟩
  have hbase := hA S (Finset.subset_union_left.trans hS)
  refine ⟨hbase, firstPacket_euler_hasSum_zero φ (fun g hg ↦ ⟨ha.trans_lt (hband g hg).1,
    (hband g hg).2.trans_le hb⟩) χ S hbase hsat, fun l hl ↦ ?_⟩
  have hsup : Function.support b₀ ⊆ sLocalDivisorialStratum F S :=
    fun x hx v hv ↦ hB hx v (fun hvB ↦ hv (hS (Finset.mem_union_right A hvB)))
  obtain ⟨w, hw, hi, hcoeff⟩ :=
    exists_indentation_fundamentalDomain_firstPacket S hsat hb₀ hsup hi₀ ω⁻¹ hl
  refine ⟨w, hw, hi, fun β v₀ σ r hr₁ hr {α s} hα hs U hU hUm ↦ ?_⟩
  have hω (u : C₁) (y : C𝔽) : φ.val (u.val * y) = (ω⁻¹ u : ℂ) * φ.val y := by
    rw [mul_comm u.val y, hhom, show (ω⁻¹ u : ℂ) = (ω u : ℂ)⁻¹ from Circle.coe_inv _]
  have hvan (u : C₁) : φ.val u.val = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hu
    have hh := (hband u.val hu).1
    rw [u.property] at hh
    exact (not_lt_of_ge ha) hh
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hv : ((normOneIdeleClassTamagawaMeasure F).real univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  rw [smoothenedFirstPacketSample_eq_coefficient_trace S w hi _ ω⁻¹ (one_half_pos.trans_le hα)
    hs φ hω hvan U hU hUm, hcoeff β v₀ σ r hr₁ hr, firstPacketCosineFactor_inv, htrace hα hs₁(hs)]
  field_simp [hv]

end RiemannMasullo
