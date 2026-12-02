module

public import RiemannMasullo.Ch12_TraceGeometric.Sec1a
public import RiemannMasullo.Ch11_ShellStructure.Sec3_Indentation
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_ComparisonBase
import RiemannMasullo.Ch12_TraceGeometric.Sec5_SharpOrbitalDiagonal

/-! # Uniform vanishing of the raw off-base shells on differentiation boxes -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped ENNReal NNReal NumberField.AdeleRing Pointwise

namespace RiemannMasullo

set_option quotPrecheck false
attribute [local instance] instIdeleMeasurableSpaceSec1a instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1

variable {F : Type*} [Field F] [NumberField F]
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "N𝔽" => (ideleNorm F).ker
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "τ" => canonicalIdeleNormSection F
local notation "μ" => multiplicativeTamagawaMeasure F
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b
local notation "lift(" b "," k ")" => diagonalIndentationLift H𝔽 Measure.count b k
local notation "stage(" S ")" => sLocalDivisorialStratum F S

local instance instEventualPartialIdeleBorel : BorelSpace I𝔽 := ⟨rfl⟩
local instance instEventualPartialIdeleT2 : T2Space I𝔽 := (ideleGroup_topology F).1
local instance instEventualPartialIdeleLc : LocallyCompactSpace I𝔽 := (ideleGroup_topology F).2.1
local instance instEventualPartialIdeleSc : SecondCountableTopology I𝔽 := idele_secondCountable F
local instance instEventualPartialIdeleHaar : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
  (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1

/-- Near any fixed compact interval of relative norms containing one, the
relative idele of every pair with nonzero overlap is a unit outside one finite
set, uniformly in the absolute norm of the pair. -/
theorem diagonalIndentationWeight_relativeNorm_unit_outside_finite {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b)
    (hi : ∀ t (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y))
    {A : Set ℝ≥0ˣ} (hA : IsCompact A) (h1 : 1 ∈ A) :
    ∃ T : Finset V, ∀ x y : I𝔽, ideleNorm F y / ideleNorm F x ∈ A →
      W(b) (x, y) ≠ 0 → y / x ∈ stage(T) := by
  obtain ⟨T, hT⟩ := diagonalIndentationWeight_unit_outside_finite hb
    ((isProperMap_ideleClassNorm F).isCompact_preimage hA)
  refine ⟨T, fun x y hxy hw ↦ ?_⟩
  let t := ideleNorm F x
  let z := τ t
  have hz : ideleNorm F z = t := canonicalIdeleNormSection_rightInverse F t
  have hx : π𝔽 (x / z) ∈ (ideleClassNorm F) ⁻¹' A := by
    change ideleNorm F (x / z) ∈ A
    rwa [map_div, hz, show ideleNorm F x = t from rfl, div_self']
  have hy : π𝔽 (y / z) ∈ (ideleClassNorm F) ⁻¹' A := by
    change ideleNorm F (y / z) ∈ A
    rwa [map_div, hz]
  have he := hi t (x / z) (y / z)
  change W(b) (x / z * z, y / z * z) = _ at he
  simp only [div_mul_cancel] at he
  have h := hT (x / z) (y / z) hx hy (he ▸ hw)
  rwa [div_div_div_cancel_right] at h

/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495, as used on p. 520.
For every fixed normalized lift with dilation-invariant overlap, every
sufficiently large saturated base has one window index beyond which *every*
off-base shell vanishes pointwise on *every* box centered at an equal-norm
pair with first coordinate in the base stage. The retained stage cutoff leaves
the raw lifted kernel unchanged on the entire box. -/
theorem eventually_all_partialKernels_on_boxes {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b)
    (hi : ∀ t (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y)) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ (U : ℕ → Set I𝔽), IsDPrimeSequence μ U → ∀ᶠ n in atTop,
        ∀ (p : I𝔽 × I𝔽), p.1 ∈ stage(S) → ideleNorm F p.1 = ideleNorm F p.2 →
          ∀ z ∈ p • (U n ×ˢ U n), ∀ (K : C𝔽 × C𝔽 → ℂ),
            ((stage(S)).indicator (fun y ↦ lift(b,K) (z.1, y)) z.2 = lift(b,K) z) ∧
            ∀ j, divisorialKernelDifference S j (lift(b,K)) z = 0 := by
  classical
  obtain ⟨A, hAc, hA⟩ := exists_compact_mem_nhds (1 : ℝ≥0ˣ)
  obtain ⟨T, hT⟩ := diagonalIndentationWeight_relativeNorm_unit_outside_finite hb hi hAc (mem_of_mem_nhds hA)
  refine ⟨T, fun S hTS hS U hU ↦ ?_⟩
  let H := (integralIdeleInsertion F S).range
  have hStage : stage(S) = (H : Set I𝔽) := sLocalDivisorialStratum_eq_range_integralIdeleInsertion S
  have hHo : IsOpen (H : Set I𝔽) := (integralIdeleInsertion_isOpenEmbedding F S).isOpen_range
  let R (p : I𝔽 × I𝔽) := ideleNorm F p.2 / ideleNorm F p.1
  have hc : Continuous R := ((ideleGroup_topology F).2.2.2.2.1.comp continuous_snd).div'
    ((ideleGroup_topology F).2.2.2.2.1.comp continuous_fst)
  let O := Prod.fst ⁻¹' (H : Set I𝔽) ∩ R ⁻¹' A
  have hO : O ∈ 𝓝 (1 : I𝔽 × I𝔽) := inter_mem
    ((hHo.preimage continuous_fst).mem_nhds H.one_mem)
    (hc.continuousAt.preimage_mem_nhds (by simpa [R] using hA))
  obtain ⟨N, hN⟩ := hU.prod_self.2 O hO
  filter_upwards [eventually_ge_atTop N] with n hn
  intro p hx hp z hz K
  obtain ⟨v, hv, rfl⟩ := hz
  have hu := hN (hU.prod_self.1.2.1 hn hv)
  let x := p.1 * v.1
  let y := p.2 * v.2
  have hx' : x ∈ H := H.mul_mem (by change p.1 ∈ (H : Set I𝔽); rwa [← hStage]) hu.1
  change (stage(S)).indicator (fun z ↦ lift(b,K) (x,z)) y = lift(b,K) (x,y) ∧
    ∀ j, divisorialKernelDifference S j (lift(b,K)) (x,y) = 0
  by_cases hw : W(b) (x,y) = 0
  · have hzero : lift(b,K) (x,y) = 0 := by simp [diagonalIndentationLift, hw]
    refine ⟨?_, fun j ↦ ?_⟩
    · by_cases hy : y ∈ stage(S) <;> simp [hy, hzero]
    · simp [divisorialKernelDifference, hzero]
  · have hr : ideleNorm F y / ideleNorm F x ∈ A := by
      change ideleNorm F (p.2 * v.2) / ideleNorm F (p.1 * v.1) ∈ A
      rw [map_mul, map_mul, hp, mul_div_mul_left_eq_div]
      exact hu.2
    have hrT := hT x y hr hw
    have hrS : y / x ∈ stage(S) := fun v hv ↦ hrT v (fun h ↦ hv (hTS h))
    have hy : y ∈ stage(S) := by
      rw [hStage] at hrS ⊢
      exact div_mul_cancel y x ▸ H.mul_mem hrS hx'
    have hprefix := mem_iInter.mp ((iInter_primaryDivisorialStratum S hS) ▸ hy)
    refine ⟨indicator_of_mem hy _, fun j ↦ ?_⟩
    simp only [divisorialKernelDifference, divisorialIndicator_eq_indicator,
      indicator_of_mem (hprefix _), sub_self, zero_mul]

/-- Two kernels agreeing throughout all sufficiently small differentiation boxes
at a center have the same smoothening there, including at a divergent center. -/
private theorem smoothening_congr_eventually_on_boxes {U : ℕ → Set I𝔽} (hU : IsDPrimeSequence μ U)
    (p : I𝔽 × I𝔽) {f g : I𝔽 × I𝔽 → ℂ}
    (h : ∀ᶠ n in atTop, EqOn f g (p • (U n ×ˢ U n))) :
    dSequenceKernelSmoothening μ U f p = dSequenceKernelSmoothening μ U g p := by
  let η := (multiplicativeTamagawaMeasure F).prod (multiplicativeTamagawaMeasure F)
  let A (n : ℕ) := U n ×ˢ U n
  have he : (fun n ↦ dSequenceAverage η (A n) f p) =ᶠ[atTop]
      (fun n ↦ dSequenceAverage η (A n) g p) := by
    filter_upwards [h] with n hn
    have hm : NullMeasurableSet (p • A n) η := (hU.prod_self.1.1 n).2.1.smul p
    have hi : (∫ x in p • A n, f x ∂η) = ∫ x in p • A n, g x ∂η :=
      integral_congr_ae ((ae_restrict_mem₀ hm).mono fun _ hx ↦ hn hx)
    simp only [dSequenceAverage, setAverage_eq, hi]
  have hr : p ∈ dSequenceRegularSet η A f ↔ p ∈ dSequenceRegularSet η A g := by
    exact exists_congr fun z ↦ tendsto_congr' he
  change dSequenceSmootheningOrZero η A f p = dSequenceSmootheningOrZero η A g p
  unfold dSequenceSmootheningOrZero
  by_cases hf : p ∈ dSequenceRegularSet η A f
  · obtain ⟨z, hz⟩ := hf
    have hg : Tendsto (fun n ↦ dSequenceAverage η (A n) g p) atTop (𝓝 z) :=
      hz.congr' he
    simp only [dite_eq_left (show p ∈ dSequenceRegularSet η A f from ⟨z, hz⟩),
      dite_eq_left (show p ∈ dSequenceRegularSet η A g from ⟨z, hg⟩),
      dSequenceSmoothening, hz.limUnder_eq, hg.limUnder_eq]
  · simp only [dite_eq_right hf, dite_eq_right (fun hg ↦ hf (hr.mpr hg))]

/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495, in the order used on p. 520.
At every equal-norm center whose first idele lies in a sufficiently large
saturated base, cutting before smoothening retains the entire lift in the
base and gives zero in every shell. This holds pointwise for any raw quotient
kernel and any D′-sequence. -/
theorem eventually_smoothened_partialKernels_all_shells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b)
    (hi : ∀ t (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y)) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ (U : ℕ → Set I𝔽), IsDPrimeSequence μ U →
        ∀ (p : I𝔽 × I𝔽), p.1 ∈ stage(S) → ideleNorm F p.1 = ideleNorm F p.2 →
          ∀ K : C𝔽 × C𝔽 → ℂ,
            dSequenceKernelSmoothening μ U (fun z ↦ (stage(S)).indicator
              (fun y ↦ lift(b,K) (z.1, y)) z.2) p = dSequenceKernelSmoothening μ U (lift(b,K)) p ∧
            ∀ j, dSequenceKernelSmoothening μ U (divisorialKernelDifference S j (lift(b,K))) p = 0 := by
  obtain ⟨T, hT⟩ := eventually_all_partialKernels_on_boxes hb hi
  refine ⟨T, fun S hTS hS U hU p hp hn K ↦ ?_⟩
  have h := hT S hTS hS U hU
  refine ⟨smoothening_congr_eventually_on_boxes hU p (h.mono fun n h z hz ↦ (h p hp hn z hz K).1), ?_⟩
  intro j
  have he := smoothening_congr_eventually_on_boxes (g := fun _ ↦ 0) hU p
    (h.mono fun n h z hz ↦ (h p hp hn z hz K).2 j)
  simpa only [dSequenceKernelSmoothening_const _ hU] using he

local notation "C₁" => (ideleClassNorm F).ker
local notation "packet(" S "," k ")" => (finite_nuclearityPlacesAbove (F := F) (primaryDivisorialPrime S k)).toFinset
local notation "atFin(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "eulerTerm(" χ "," φ "," P "," z ")" =>
  ((orbitalEulerMultiplicity χ P (z).val : ℂ) * nuclearityTestMellin χ φ ((z).val - 1 / 2))

/-- Paper: (11.3.2.4)–(11.3.2.5), p. 496, under the two-sided support bound of p. 520.
At every off-base rational prime the reciprocal Euler-zero sum is zero for every
test vanishing on the norm-one classes. No choice of uniformizers is needed in the statement. -/
theorem allPackets_euler_hasSum_zero_of_traceBase (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g.val = 0) (χ : PontryaginDual C𝔽) (S : Finset V)
    (hbase : IsGeometricTraceBase φ (ideleClassNormTwist χ 0) S)
    (hsat : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) (k : ℕ) :
    HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(S,k) z = 0} ↦
      eulerTerm(χ, φ, packet(S,k), z)) 0 := by
  classical
  have hex (v : V) : ∃ π : (v.adicCompletion F)ˣ, Valued.v.IsUniformizer (π : v.adicCompletion F) := by
    let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    obtain ⟨π, hπ⟩ : ∃ π : v.adicCompletionIntegers F, val.IsUniformizer (π : v.adicCompletion F) :=
      val.exists_isUniformizer_of_isCyclic_of_nontrivial
    exact ⟨Units.mk0 π.val hπ.ne_zero, hπ⟩
  choose π hπ using hex
  have hout (v : V) (hv : v ∈ packet(S,k)) : v ∉ S := by
    have hu : v ∈ ⋃ j, (primaryDivisorialPlaces F S j : Set V) := by
      apply mem_iUnion.mpr
      refine ⟨k + 1, ?_⟩
      rw [primaryDivisorialPlaces_succ]
      exact Finset.mem_union_right _ hv
    rwa [iUnion_primaryDivisorialPlaces S hsat] at hu
  convert orbitalEulerSum_eq_poisson χ φ (primaryDivisorialPrime S k)
    (fun v hv ↦ hbase.character v (hout v hv)) π (fun v _ ↦ hπ v) using 1
  symm
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨B, hB, hq⟩ := hbase.support
  have hzero (n : ℤ) (h : C₁) : φ.val ((atFin(v) (π v)) ^ n * h.val) = 0 := by
    apply traceComparison_eq_zero_on_residue_norm_fiber φ hφ (q := v.asIdeal.absNorm)
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le) hB (hq v (hout v hv)).le _ (-n)
    rw [map_mul, map_zpow, show ideleClassNorm F h.val = 1 from h.property, mul_one, ideleClassNorm_ofAdicCompletion,
      Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, Units.coe_map]
    change ‖(π v).val‖ ^ n = _
    rw [norm_uniformizer_adicCompletion v _ (hπ v), inv_zpow', zpow_neg]
  unfold orbitalPlacePoissonTerm
  change (∑' n : ℤ, _ * ∫ h : C₁, φ.val ((atFin(v) (π v)) ^ n * h.val) * (χ h.val : ℂ) ∂normOneIdeleClassTamagawaMeasure F) = 0
  trans ∑' _ : ℤ, (0 : ℂ)
  swap
  · exact tsum_zero
  apply tsum_congr
  intro n
  have hz : (fun h : C₁ ↦ φ.val ((atFin(v) (π v)) ^ n * h.val) * (χ h.val : ℂ)) = fun _ ↦ 0 :=
    funext fun h ↦ by rw [hzero n h, zero_mul]
  rw [hz, integral_zero, mul_zero]

end RiemannMasullo
