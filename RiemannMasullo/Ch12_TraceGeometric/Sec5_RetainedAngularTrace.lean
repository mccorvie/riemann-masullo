module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_RawPacketComparison
public import RiemannMasullo.Ch10_TraceSpectral.Sec4b_ProjectedKernels

/-! # Character selection in the angular sample of the retained raw kernel -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped ENNReal NNReal NumberField.AdeleRing Pointwise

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
local notation "prin" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "τ" => canonicalIdeleNormSection F
local notation "ν" => normOneIdeleTamagawaMeasure F
local notation "μ" => multiplicativeTamagawaMeasure F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "normR(" g ")" => ((↑(ideleClassNorm F g).val : ℝ))
local instance instRetainedSampleIdeleBorel : BorelSpace I𝔽 := ⟨rfl⟩
local instance instRetainedSampleIdeleT2 : T2Space I𝔽 := (ideleGroup_topology F).1
local instance instRetainedSampleIdeleLocallyCompact : LocallyCompactSpace I𝔽 := (ideleGroup_topology F).2.1
local instance instRetainedSampleIdeleSecondCountable : SecondCountableTopology I𝔽 := idele_secondCountable F
local instance instRetainedSampleIdeleHaar : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
  (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1

local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b

local notation "angle(" g ")" => (⟨π𝔽 (g : N𝔽).val, (g : N𝔽).property⟩ : C₁)
local notation "vol₁" => (normOneIdeleClassTamagawaMeasure F)
local notation "UnitBasis" => Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))

/-- Integrating a partition of unity against an integrable two-variable
function commutes with the principal sum, including absolute convergence. -/
private theorem hasSum_partition_integrals {ι X Y : Type*} [Countable ι]
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y} [SFinite μX] [SFinite μY]
    {B : X × Y → ℂ} (hB : Integrable B (μX.prod μY)) (m : ι → X × Y → ℝ)
    (hm : ∀ i, Measurable (m i)) (hp : ∀ i p, 0 ≤ m i p)
    (hs : ∀ p, HasSum (fun i ↦ m i p) 1) :
    HasSum (fun i ↦ ∫ x, ∫ y, (m i (x,y) : ℂ) * B (x,y) ∂μY ∂μX)
      (∫ p, B p ∂μX.prod μY) := by
  let η := μX.prod μY
  let f (i : ι) (p : X × Y) := (m i p : ℂ) * B p
  let M (i : ι) (p : X × Y) := m i p * ‖B p‖
  have he (i p) : ‖f i p‖ = M i p := by simp [f, M, abs_of_nonneg (hp i p)]
  have hs' (p : X × Y) : HasSum (fun i ↦ M i p) ‖B p‖ := by simpa [M] using (hs p).mul_right ‖B p‖
  have hme (i) : AEStronglyMeasurable (f i) η := (hm i).complex_ofReal.aestronglyMeasurable.mul hB.aestronglyMeasurable
  have h := hasSum_integral_of_dominated_convergence («μ» := η) (F := f) (f := B) M hme
    (fun i ↦ .of_forall fun p ↦ (he i p).le) (.of_forall fun p ↦ (hs' p).summable)
    (by change Integrable (fun p ↦ ∑' i, M i p) η; simp_rw [(hs' _).tsum_eq]; exact hB.norm)
    (.of_forall fun p ↦ by simpa [f] using (Complex.hasSum_ofReal.mpr (hs p)).mul_right (B p))
  apply h.congr_fun
  intro i
  apply (integral_prod (f i) _).symm
  apply hB.norm.mono' (hme i)
  apply ae_of_all
  intro p
  rw [he]
  have hi := (hs' p).summable.le_tsum i (fun j _ ↦ mul_nonneg (hp j p) (norm_nonneg _))
  rwa [(hs' p).tsum_eq] at hi

private theorem integrable_normSection_diagonal (D : C𝔽 → ℂ) (hD : Integrable D μ𝔽)
    (hrad : ∀ x y, ideleClassNorm F x = ideleClassNorm F y → D x = D y)
    (σ : ℝ≥0ˣ → C𝔽) (hσ : Continuous σ) (hr : RightInverse σ (ideleClassNorm F)) :
    Integrable (fun t ↦ D (σ t)) positiveRealHaar := by
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (vol₁).IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let j (p : ℝ≥0ˣ × C₁) := σ p.1 * p.2.val
  have hj : Continuous j := (hσ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  rw [← classTamagawa_normProduct σ hσ hr] at hD
  have hI : Integrable (D ∘ j) (positiveRealHaar.prod vol₁) :=
    (integrable_map_measure hD.aestronglyMeasurable hj.measurable.aemeasurable).mp hD
  obtain ⟨k, hk⟩ := hI.prod_left_ae.exists
  exact hk.congr (.of_forall fun t ↦ hrad _ _ (by
    simp only [j, map_mul, show ideleClassNorm F k.val = 1 from k.property, mul_one]))


local notation "raw(" hα "," hs "," φ ")" => globalStripGeometricKernel (F := F)
  (1 / 2) hα hs φ (stripTestAction_spectralProjection_has_projectiveKernel
    (1 / 2) hα (zero_le_one.trans (hs).le) φ)
local notation "lift(" b "," k ")" => diagonalIndentationLift H𝔽 Measure.count b k

/-- Paper: (11.3.2.1), p. 495. One summand of the angular orbital sample,
with an optional character in the angular integral. The trivial character
gives the unweighted summand printed in the manuscript. -/
def angularOrbitalTerm (η : PontryaginDual C₁) (E : Set N𝔽) (K : I𝔽 × I𝔽 → ℂ) (ξ : Fˣ) : ℂ :=
  ∫ t, ∫ g in E, (η angle(g) : ℂ) * K (τ t, prin ξ * g.val * τ t) ∂ν ∂positiveRealHaar

/-- Paper: (11.3.2.1), p. 495, and (12.5.1.4), p. 520. For a test homogeneous
of angular type ω, the full normalized lift, smoothened upstairs, gives the
Fourier moment of the angular integration set at η/ω times the normalized
negative quotient trace. The principal sum converges absolutely for any
normalized lift, including lifts varying along the norm direction. -/
theorem hasSum_rawAngularTrace (b : I𝔽 → ℝ) (hb : IsIndentation H𝔽 Measure.count b)
    (η ω : PontryaginDual C₁) (E : Set N𝔽) (hE : ν E ≠ ∞)
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) (φ : BruhatCompactSupport C𝔽)
    (hφ : (1 : C𝔽) ∉ tsupport φ.val) (hv : ∀ u : C₁, φ.val u.val = 0)
    (hhom : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (U : ℕ → Set I𝔽) (hU : IsDPrimeSequence μ U) (hQ : IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n))
    (hW : ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n)) :
    HasSum (angularOrbitalTerm η E (dSequenceKernelSmoothening μ U (lift(b,raw(hα.le,hs₁(hs),φ)))))
      ((-spectralStripTestTrace (1 / 2) hα.le (zero_le_one.trans hs₁(hs).le) φ /
        ((vol₁).real univ : ℂ)) * ∫ g in E, ((η / ω) angle(g) : ℂ) ∂ν) := by
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable Fˣ := Units.val_injective.countable
  let : Countable H𝔽 := (IdeleGroup.unitEmbedding (𝓞 F) F).rangeRestrict_surjective.countable
  let : DiscreteTopology H𝔽 := isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let : BorelSpace N𝔽 := ⟨by rw [borel_comap]; rfl⟩
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : IsFiniteMeasure ((ν).restrict E) := ⟨by simpa using hE.lt_top⟩
  let hK := stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1/2) hα.le
    (zero_le_one.trans hs₁(hs).le) φ
  let k := raw(hα.le,hs₁(hs),φ)
  let V' (n : ℕ) := π𝔽 '' U n
  let K := dSequenceKernelSmoothening μ𝔽 V' k
  let σ (t : ℝ≥0ˣ) := π𝔽 (τ t)
  have hcσ : Continuous σ := continuous_quotient_mk'.comp (canonicalIdeleNormSection_continuous F)
  have hrσ : RightInverse σ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  let D (t : ℝ≥0ˣ) := K (σ t, σ t)
  have hUm (n : ℕ) : MeasurableSet (V' n) := (QuotientGroup.isOpenMap_coe _ (hW n).1).measurableSet
  obtain ⟨_, hdiag, _⟩ := exists_nuclear_smoothenedStripGeometricKernel_diagonal_trace (hone_lt_three := by norm_num)
    φ hv hα hs hK V' hQ hUm
  have hD : Integrable D positiveRealHaar := integrable_normSection_diagonal (fun x ↦ K (x,x)) hdiag
    (fun x y ↦ smoothenedStripGeometricDiagonal_eq_of_norm_eq (1/2) hα.le hs₁(hs) φ hK V' x y) σ hcσ hrσ
  let ch (g : N𝔽) : ℂ := ((η/ω) angle(g) : ℂ)
  have hcch : Continuous ch := continuous_induced_dom.comp ((η/ω).continuous.comp
    ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _))
  have hi : IntegrableOn ch E ν := Measure.integrableOn_of_bounded hE hcch.aestronglyMeasurable
    (M := 1) (.of_forall fun g ↦ (Circle.norm_coe _).le)
  let m (ξ : Fˣ) (p : ℝ≥0ˣ × N𝔽) := W(b) (τ p.1, prin ξ * p.2.val * τ p.1)
  have hw := IsIndentation.continuous_diagonalWeight H𝔽 (ideleGroup_quotient.{_, 0} F).2.1 hb
  have hm (ξ) : Continuous (m ξ) := hw.comp
    (((canonicalIdeleNormSection_continuous F).comp continuous_fst).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
        ((canonicalIdeleNormSection_continuous F).comp continuous_fst)))
  have hp (ξ p) : 0 ≤ m ξ p := integral_nonneg fun h ↦ mul_nonneg (hb.2.1 _) (hb.2.1 _)
  let e : Fˣ ≃ H𝔽 := (MonoidHom.ofInjective (f := prin) (ideleGroup_quotient.{_, 0} F).1).toEquiv
  have hm1 (p : ℝ≥0ˣ × N𝔽) : HasSum (fun ξ ↦ m ξ p) 1 := by
    have hh := e.hasSum_iff.mpr (IsIndentation.hasSum_diagonalWeight H𝔽 hb (τ p.1) (p.2.val * τ p.1))
    apply hh.congr_fun
    intro ξ
    simp only [Function.comp_apply, m, mul_assoc]
    rfl
  have ha := hasSum_partition_integrals (hD.mul_prod hi) m (fun ξ ↦ (hm ξ).measurable) hp hm1
  rw [integral_prod_mul] at ha
  have htr := integral_normSection_smoothenedStripGeometricDiagonal_eq_trace hα hs φ hv hK σ hcσ hrσ V' hQ hUm
  let T := (⟨_, spectralStripConvolution_nuclear_of_projectiveKernel hα.le hs₁(hs) φ hK⟩ :
    nuclearEndomorphisms (spectralSobolevQuotient F (1/2) _ _))
  rw [spectralStripTestTrace_eq_hilbertTrace (1/2) _ _ φ T rfl, ← htr]
  apply ha.congr_fun
  intro ξ
  unfold angularOrbitalTerm
  apply integral_congr_ae
  filter_upwards [ae_norm_smoothened_weighted_stripKernel_pairs_of_homogeneous (ideleClassTamagawaMeasure_isWeil F)
    hU hQ hW (1/2) one_half_pos hα.le hs₁(hs) φ hφ ω hhom hK] with t ht
  apply integral_congr_ae
  apply ae_of_all
  intro g
  let p : I𝔽 × I𝔽 := (τ t, prin ξ * g.val * τ t)
  have hτ := canonicalIdeleNormSection_rightInverse F
  have hn : ideleNorm F p.2 = t := by
    change ideleNorm F (prin ξ * g.val * τ t) = _
    rw [map_mul, map_mul, (ideleNorm_spec F).2 (show prin ξ ∈ H𝔽 from ⟨ξ, rfl⟩),
      MonoidHom.mem_ker.mp g.property, hτ t, one_mul, one_mul]
  have hw' := Complex.continuous_ofReal.comp hw
  have he := ht p (hτ t) hn (fun v ↦ (W(b) v : ℂ)) hw'.aestronglyMeasurable hw'.continuousAt
  have hπ : π𝔽 (prin ξ) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨ξ, rfl⟩
  have hand := smoothenedStripGeometricKernel_mulLeft_snd (1/2) hα.le hs₁(hs) φ hK V'
    (π𝔽 g.val) g.property (ω angle(g) : ℂ) (Circle.coe_ne_zero _) (hhom angle(g)) (σ t) (σ t)
  change (η angle(g) : ℂ) * dSequenceKernelSmoothening μ U (lift(b,k)) p =
    (W(b) p : ℂ) * (D t * ch g)
  change dSequenceKernelSmoothening μ U (lift(b,k)) p = (W(b) p : ℂ) * K (σ t, π𝔽 (prin ξ * g.val * τ t)) at he
  change K (σ t, π𝔽 g.val * σ t) = (ω angle(g) : ℂ)⁻¹ * D t at hand
  rw [he, map_mul, map_mul, hπ, one_mul, hand]
  change _ = _ * (_ * ((η angle(g) / ω angle(g) : Circle) : ℂ))
  rw [Circle.coe_div, div_eq_mul_inv]
  ring


open Classical in
/-- Paper: pp. 495 and 520. Fix the normalized lift before enlarging the
base, with its overlap invariant under simultaneous norm dilation. On every
manuscript fundamental domain and all sufficiently large saturated bases the
retained raw cut, smoothened upstairs, yields exactly the negative quotient
trace when the inserted angular character matches the test type and zero
otherwise. The threshold is independent of test, characters, windows and strip.
Deviation: this uses the normalized lift of p. 508. -/
theorem eventually_retainedAngularTrace_character_selection (b : I𝔽 → ℝ)
    (hb : IsIndentation H𝔽 Measure.count b)
    (hi : ∀ t (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x,y)) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ (β : UnitBasis) (v₀ : InfinitePlace F) (σ : ℂ ≃ₐ[ℝ] ℂ)
        (r : CommRing.Pic (𝓞 F) → N𝔽), r 1 = 1 → (∀ c, ideleIdealClass F (r c).val = c) →
      ∀ (η ω : PontryaginDual C₁) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
        (φ : BruhatCompactSupport C𝔽), (1 : C𝔽) ∉ tsupport φ.val →
        (∀ u : C₁, φ.val u.val = 0) →
        (∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y) →
      ∀ (U : ℕ → Set I𝔽), IsDPrimeSequence μ U → IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n) →
        (∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n)) →
        let L := lift(b,raw(hα.le,hs₁(hs),φ))
        HasSum (angularOrbitalTerm η (ideleFundamentalDomain F β v₀ σ r)
          (dSequenceKernelSmoothening μ U (fun p ↦ (sLocalDivisorialStratum F S).indicator
            (fun z ↦ L (p.1,z)) p.2)))
          (if η = ω then -spectralStripTestTrace (1/2) hα.le (zero_le_one.trans hs₁(hs).le) φ else 0) := by
  obtain ⟨T, hT⟩ := eventually_smoothened_partialKernels_all_shells hb hi
  refine ⟨T, fun S hTS hsat β v₀ σ r hr₁ hr η ω {α s} hα hs φ hφ hv hhom U hU hQ hW ↦ ?_⟩
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (vol₁).IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let E := ideleFundamentalDomain F β v₀ σ r
  have hm : ν E = vol₁ univ := normOneIdeleTamagawaMeasure_fundamentalDomain β v₀ σ r hr₁ hr
  have ha := hasSum_rawAngularTrace b hb η ω E (hm ▸ measure_ne_top _ _) hα hs φ hφ hv hhom U hU hQ hW
  have hmr : (ν).real (ideleFundamentalDomain F β v₀ σ r) = (vol₁).real univ := congrArg ENNReal.toReal hm
  rw [integral_ideleFundamentalDomain_character β v₀ σ r hr₁ hr, div_eq_one, hmr] at ha
  have hvol : (((vol₁ univ).toReal : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  simp only [Measure.real] at ha
  rw [mul_ite, div_mul_cancel₀ _ hvol, mul_zero] at ha
  apply ha.congr_fun
  intro ξ
  unfold angularOrbitalTerm
  apply integral_congr_ae (.of_forall fun t ↦ ?_)
  apply integral_congr_ae (.of_forall fun g ↦ ?_)
  congr 1
  let τ' : ℝ≥0ˣ →ₜ* I𝔽 := ⟨τ, canonicalIdeleNormSection_continuous F⟩
  have hp : ideleNorm F (prin ξ) = 1 := (ideleNorm_spec F).2 ⟨ξ, rfl⟩
  have hn : ideleNorm F (τ t) = ideleNorm F (prin ξ * g.val * τ t) := by
    rw [map_mul, map_mul, hp, show ideleNorm F g.val = 1 from g.property, one_mul, one_mul]
  exact (hT S hTS hsat U hU (τ t, prin ξ * g.val * τ t) (continuousSection_mem_stage S τ' t) hn _).1

end RiemannMasullo
