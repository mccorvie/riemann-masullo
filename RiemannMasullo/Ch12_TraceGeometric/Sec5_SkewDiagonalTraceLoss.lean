module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_IndentationShells
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_OffPlaceTrace
import RiemannMasullo.Ch11_ShellStructure.Sec3_Indentation
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_ComparisonBase
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # Retained diagonal integrals at a fixed finite set of places -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSpectralQuotientPolynormableSec3

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "stage(" S ")" => sLocalDivisorialStratum F S
local instance : MeasurableSpace I𝔽 := borel _

/-- A norm-dilation invariant indentation is supported in a finite stage:
compactness controls its norm-one part, and dilation preserves finite components. -/
private theorem indentation_finite_stage {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hinv : ∀ t x, b (x * canonicalIdeleNormSection F t) = b x) :
    ∃ T : Finset V, Function.support b ⊆ stage(T) := by
  let := (ideleGroup_topology F).2.1
  let := idele_secondCountable F
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let C := tsupport b ∩ π𝔽 ⁻¹' ((ideleClassNorm F).ker : Set C𝔽)
  have hc : IsCompact C := IsIndentation.isCompact_tsupport_inter_preimage H𝔽 hH Measure.count hb
    (isCompact_iff_compactSpace.mpr (ideleClassGroup_finiteness F).2.1)
  obtain ⟨hmono, hcover⟩ := integralIdeleInsertion_exhaustive F
  obtain ⟨T, hT⟩ := hc.elim_directed_cover (fun T ↦ range (integralIdeleInsertion F T))
    (fun T ↦ (integralIdeleInsertion_isOpenEmbedding F T).isOpen_range)
    (fun z _ ↦ mem_iUnion.mpr (hcover z)) hmono.directed_le
  rw [← sLocalDivisorialStratum_eq_range_integralIdeleInsertion] at hT
  refine ⟨T, fun x hx ↦ ?_⟩
  change b x ≠ 0 at hx
  let t := (ideleNorm F x)⁻¹
  let y := x * canonicalIdeleNormSection F t
  have hy : y ∈ C := by
    refine ⟨subset_tsupport _ (show b y ≠ 0 by simpa only [y, hinv] using hx), ?_⟩
    change ideleNorm F (x * canonicalIdeleNormSection F t) = 1
    rw [map_mul, canonicalIdeleNormSection_rightInverse F]
    exact mul_inv_cancel _
  intro v hv
  have he : y.val.2 = x.val.2 := by
    change x.val.2 * (canonicalIdeleNormSection F t).val.2 = x.val.2
    rw [canonicalIdeleNormSection_finite, mul_one]
  simpa only [he] using hT hy v hv

/-- A normalized indentation constant along the canonical norm section has
all its nonzero values in one finite idele stage. -/
theorem normSection_invariant_indentation_support_stage {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hinv : ∀ t x, b (x * canonicalIdeleNormSection F t) = b x) :
    ∃ T : Finset V, Function.support b ⊆ stage(T) := indentation_finite_stage hb hinv

/-- A normalized indentation supported in a stage supplies a representative in that stage
for each idele class. -/
private theorem exists_stage_representatives {S : Finset V} {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (hS : Function.support b ⊆ stage(S)) :
    ∃ σ : C𝔽 → I𝔽, RightInverse σ π𝔽 ∧ ∀ c, σ c ∈ stage(S) := by
  classical
  have he (c : C𝔽) : ∃ x ∈ stage(S), π𝔽 x = c := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H𝔽 c
    have hne := (hb.2.2.2 x).2.trans_ne one_ne_zero
    obtain ⟨h, hh⟩ := exists_ne_zero_of_integral_ne_zero hne
    refine ⟨(h : I𝔽)⁻¹ * x, hS hh, ?_⟩
    have hp : π𝔽 (h : I𝔽) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
    rw [map_mul, map_inv, hp, inv_one, one_mul]
  choose σ hs hr using he
  exact ⟨σ, hr, hs⟩

private theorem finitePlace_outside (S : Finset V) : ∃ v : V, v ∉ S := by
  have : Infinite (HeightOneSpectrum ℤ) := Infinite.of_injective
    (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm.injective
  have surj : Surjective (fun v : V ↦ v.under ℤ) := by
    rintro ⟨p, _, hp⟩
    obtain ⟨P, hP, rfl⟩ := p.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 F) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (algebraMap ℤ (𝓞 F)).injective_int]
      exact bot_le)
    exact ⟨⟨P, hP, by aesop⟩, rfl⟩
  have : Infinite V := Infinite.of_surjective _ surj
  exact S.finite_toSet.infinite_compl.nonempty

/-- Paper: Proposition 12.2.2.2(2), p. 508, and Theorem 12.5.1.1, p. 520.
The principal sum of the lifted kernel at pairs representing the same class,
with the second idele restricted to the base stage.
Reconstruction: This specifies the retained part for the lift of a quotient kernel
and the representatives supplied as the argument `x`. -/
def retainedSkewDiagonal (S : Finset V) (b : I𝔽 → ℝ) (K : C𝔽 × C𝔽 → ℂ) (x : I𝔽) : ℂ :=
  ∑' h : H𝔽, (stage(S)).indicator
    (fun y ↦ diagonalIndentationLift H𝔽 Measure.count b K (x, y)) ((h : I𝔽) * x)

/-- A real mass identity for the indentation overlaps determines the actual
principal sum of the lifted kernel. -/
private theorem retainedSkewDiagonal_of_mass {S : Finset V} {b : I𝔽 → ℝ} {x : I𝔽} {m : ℝ}
    (hm : HasSum (fun h : H𝔽 ↦ (stage(S)).indicator
      (fun y ↦ diagonalIndentationWeight H𝔽 Measure.count b (x, y)) ((h : I𝔽) * x)) m)
    (K : C𝔽 × C𝔽 → ℂ) :
    retainedSkewDiagonal S b K x = (m : ℂ) * K (π𝔽 x, π𝔽 x) := by
  classical
  apply HasSum.tsum_eq
  apply ((Complex.hasSum_ofReal.mpr hm).mul_right (K (π𝔽 x, π𝔽 x))).congr_fun
  intro h
  have hp : π𝔽 (h : I𝔽) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
  by_cases hh : (h : I𝔽) * x ∈ stage(S)
  · simp only [Set.indicator_of_mem hh, diagonalIndentationLift, Prod.map_apply, map_mul, hp, one_mul]
  · simp only [Set.indicator_of_notMem hh, Complex.ofReal_zero, zero_mul]

/-- Paper: Theorem 12.5.1.1, p. 520, using the same-class pairs of p. 508.
For all sufficiently large finite bases and each integer `n+1`, one normalized
dilation-invariant lift retains exactly `1/(n+1)` of every quotient diagonal
at every stage representative. Such representatives exist for every class.
The lift works for every quotient kernel, before integration. -/
theorem exists_indentation_retainedSkewDiagonal_div_nat :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
      (∃ σ : C𝔽 → I𝔽, RightInverse σ π𝔽 ∧ ∀ c, σ c ∈ stage(S)) ∧
      ∀ n : ℕ, ∃ b : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b ∧
        (∀ t x, b (x * canonicalIdeleNormSection F t) = b x) ∧
        ∀ (K : C𝔽 × C𝔽 → ℂ) (x : I𝔽), x ∈ stage(S) →
          retainedSkewDiagonal S b K x = K (π𝔽 x, π𝔽 x) / ((n + 1 : ℕ) : ℂ) := by
  classical
  obtain ⟨b, hb, hi⟩ := exists_normSection_invariant_indentation F
  obtain ⟨T, hT⟩ := indentation_finite_stage hb hi
  refine ⟨T, fun S hTS ↦ ?_⟩
  have hs : Function.support b ⊆ stage(S) := fun x hx v hv ↦ hT hx v (fun h ↦ hv (hTS h))
  refine ⟨exists_stage_representatives hb hs, fun n ↦ ?_⟩
  obtain ⟨v, hv⟩ := finitePlace_outside (F := F) S
  obtain ⟨b', hb', _, hi', hm⟩ := exists_indentation_sLocal_skewDiagonal_profile S hv hb hs n
    (fun _ ↦ 1) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  refine ⟨b', hb', fun t ↦ hi' t (hi t) (fun _ ↦ rfl), fun K x hx ↦ ?_⟩
  have hmass := (retainedSkewDiagonal_of_mass (hm x hx) K)
  rw [hmass]
  push_cast
  ring

/-- The factor on the retained principal sum survives Haar integration for
every choice of stage representatives. -/
private theorem retainedSkewDiagonal_integral {S : Finset V} {b : I𝔽 → ℝ} {n : ℕ}
    (h : ∀ (K : C𝔽 × C𝔽 → ℂ) (x : I𝔽), x ∈ stage(S) →
      retainedSkewDiagonal S b K x = K (π𝔽 x, π𝔽 x) / ((n + 1 : ℕ) : ℂ))
    (K : C𝔽 × C𝔽 → ℂ) (σ : C𝔽 → I𝔽) (hσ : RightInverse σ π𝔽) (hs : ∀ c, σ c ∈ stage(S)) :
    (∫ c, retainedSkewDiagonal S b K (σ c) ∂μ𝔽) =
      (∫ c, K (c, c) ∂μ𝔽) / ((n + 1 : ℕ) : ℂ) := by
  simp only [h _ _ (hs _), hσ _, integral_div]

local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))
/-- Paper: Definition 10.4.3.7, p. 473, and (12.5.1.4), p. 520.
The smoothened geometric kernel at twist one half, with its projective tensor
supplied by the finite-cluster nuclearity theorem. -/
def smoothenedHalfTwistGeometricKernel {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (U : ℕ → Set C𝔽) : C𝔽 × C𝔽 → ℂ :=
  dSequenceKernelSmoothening μ𝔽 U (globalStripGeometricKernel (F := F) (1 / 2) hα hs φ
    (stripTestAction_spectralProjection_has_projectiveKernel (1 / 2) hα (zero_le_one.trans hs.le) φ))

/-- Evaluate the half-twist kernel using any witness for the projected test action. -/
theorem smoothenedHalfTwistGeometricKernel_eq {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (U : ℕ → Set C𝔽)
    (hK : ∃ K, sobolevProjectiveKernelOperator (F := F) hα (zero_le_one.trans hs.le) K =
      (hardySobolevTestAction μ𝔽 (continuousIdeleClassNorm F) _ _ _ ((neg_nonpos.mpr hα).trans hα)
        (zero_le_one.trans hs.le) φ).comp (spectralProjection (F := F) (1 / 2) hα (zero_le_one.trans hs.le))) :
    smoothenedHalfTwistGeometricKernel hα hs φ U =
      dSequenceKernelSmoothening μ𝔽 U (globalStripGeometricKernel (F := F) (1 / 2) hα hs φ hK) := by
  unfold smoothenedHalfTwistGeometricKernel
  rfl

set_option maxHeartbeats 600000 in
/-- Paper: Theorem 12.5.1.1, p. 520 and Proposition 12.2.2.2(2), p. 508.
A compact test supported in the norm band (5/4, 3/2) vanishes on every local insertion.
For every chosen Hecke character, above every prescribed base is a saturated base
satisfying all the conditions of p. 520 at which a normalized, dilation-invariant
lift retains exactly half the nonzero Haar integral of its smoothened geometric
diagonal. Every representative section into that stage gives the same answer.
Deviation: This tests the same-class lift of the already smoothened quotient kernel
at a fixed base. The lift is chosen after that base. -/
theorem exists_offPlaceTest_half_retained_integral :
    ∃ φ : BruhatCompactSupport C𝔽,
      (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo (5 / 4) (3 / 2)) ∧
      (∀ (w : InfinitePlace F) (u : w.Completionˣ), φ.val (IdeleClassGroup.ofCompletion (𝓞 F) F w u) = 0) ∧
      (∀ (v : V) (u : (v.adicCompletion F)ˣ), φ.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = 0) ∧
      ∀ (χ : HeckeCharacter (𝓞 F) F) (S₀ : Finset V), ∃ S : Finset V,
        S₀ ⊆ S ∧ IsGeometricTraceBase φ χ S ∧
        (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) ∧
        (∃ σ : C𝔽 → I𝔽, RightInverse σ π𝔽 ∧ ∀ c, σ c ∈ stage(S)) ∧
        ∃ b : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b ∧
          (∀ t x, b (x * canonicalIdeleNormSection F t) = b x) ∧
          ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 3 ≤ s),
            ∀ U : ℕ → Set C𝔽, IsDPrimeSequence μ𝔽 U → (∀ n, MeasurableSet (U n)) →
            ∀ σ : C𝔽 → I𝔽, RightInverse σ π𝔽 → (∀ c, σ c ∈ stage(S)) →
            let K := smoothenedHalfTwistGeometricKernel (one_half_pos.trans_le hα).le
              ((by norm_num : (1 : ℝ) < 3).trans_le hs) φ U
            let I := ∫ c, K (c, c) ∂μ𝔽
            let J := ∫ c, retainedSkewDiagonal S b K (σ c) ∂μ𝔽
            I.re < 0 ∧ J = I / 2 ∧ J ≠ I := by
  classical
  obtain ⟨φ, hband, hInf, hFin, hD⟩ := exists_offPlaceTest_negative_stripDiagonal
    (F := F) (a := 5 / 4) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨φ, hband, hInf, hFin, fun χ S₀ ↦ ?_⟩
  obtain ⟨A, hA⟩ := eventually_isGeometricTraceBase φ χ
  obtain ⟨T, hT⟩ := exists_indentation_retainedSkewDiagonal_div_nat (F := F)
  obtain ⟨S, hS, hsat⟩ := exists_saturated_finitePlace_superset (S₀ ∪ A ∪ T)
  have h₀ : S₀ ⊆ S := (Finset.subset_union_left.trans Finset.subset_union_left).trans hS
  have ha : A ⊆ S := (Finset.subset_union_right.trans Finset.subset_union_left).trans hS
  obtain ⟨hrep, hb⟩ := hT S (Finset.subset_union_right.trans hS)
  obtain ⟨b, hb, hi, hmass⟩ := hb 1
  refine ⟨S, h₀, hA S ha, hsat, hrep, b, hb, hi, ?_⟩
  intro α s hα hs
  obtain ⟨hK, hdiag⟩ := hD hα hs
  intro U hU hBorel σ hσ hσS K I J
  have hneg : I.re < 0 := (hdiag U hU hBorel).2
  have hhalf : J = I / 2 := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using retainedSkewDiagonal_integral hmass K σ hσ hσS
  refine ⟨hneg, hhalf, fun he ↦ ?_⟩
  have hr := congrArg Complex.re (hhalf.symm.trans he)
  rw [Complex.div_ofNat_re] at hr
  linarith

end RiemannMasullo
