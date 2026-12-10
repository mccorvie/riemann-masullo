module

public import RiemannMasullo.Ch12_TraceGeometric.Sec2

/-! # Diagonal differentiation before and after lifting

On a quotient by a discrete subgroup, a translated neighborhood inside a single sheet
pushes its Haar restriction to the Haar restriction of its quotient image. This compares
the upstairs and downstairs product averages at the same scales.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace RiemannMasullo

local instance instWeightedDiagonalQuotientMeasurableSpace
    {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    MeasurableSpace (G ⧸ H) := borel _

section Lift

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H]
  (hH : IsClosed (H : Set G)) {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure (G ⧸ H)}
  (hν : IsWeilQuotientMeasure H μ Measure.count ν)

local notation "π" => QuotientGroup.mk' H
local notation "Q" => G ⧸ H

include hH hν in
/-- Haar measure restricted to a relatively compact open set on which the quotient map
is injective pushes to the restriction of the Weil quotient measure to its image. -/
private theorem map_restrict_eq_restrict_quotient_of_injOn {A : Set G} (hA : IsOpen A)
    (hc : IsCompact (closure A)) (hinj : InjOn π A) :
    (μ.restrict A).map π = ν.restrict (π '' A) := by
  classical
  let : BorelSpace Q := ⟨rfl⟩
  let : IsClosed (H : Set G) := hH
  let : ν.IsHaarMeasure := hν.1
  let : Countable H := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : (Measure.count : Measure H).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h ↦ Measure.count_apply_lt_top.mpr h.finite_of_discrete
      open_pos := fun _ _ h ↦ Measure.count_ne_zero h }
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hπA : IsOpen (π '' A) := QuotientGroup.isOpenMap_coe A hA
  have hfin : μ A ≠ ∞ := ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne
  have hfin' : ν (π '' A) ≠ ∞ :=
    ((measure_mono (image_mono subset_closure)).trans_lt (hc.image hπ).measure_lt_top).ne
  have hπout (q : Q) (b : H) : π (q.out * (b : G)) = q := by
    have hb : π (b : G) = 1 := (QuotientGroup.eq_one_iff _).mpr b.property
    rw [map_mul, hb, mul_one]
    exact Quotient.out_eq' q
  ext S hS
  rw [Measure.map_apply hπ.measurable hS, Measure.restrict_apply (hπ.measurable hS),
    Measure.restrict_apply hS]
  let E := π ⁻¹' S ∩ A
  let T := S ∩ π '' A
  have hE : MeasurableSet E := (hπ.measurable hS).inter hA.measurableSet
  have hT : MeasurableSet T := hS.inter hπA.measurableSet
  let f := E.indicator (fun _ ↦ (1 : ℂ))
  have hf : Integrable f μ :=
    (integrable_indicator_iff hE).mpr (integrableOn_const (measure_ne_top_of_subset inter_subset_right hfin))
  have hrow (q : Q) : lcaCosetIntegral H Measure.count f q = T.indicator (fun _ ↦ (1 : ℂ)) q := by
    change (∫ b : H, f (q.out * (b : G)) ∂Measure.count) = _
    by_cases hq : q ∈ T
    · obtain ⟨x, hx, hxq⟩ := hq.2
      let b₀ : H := ⟨q.out⁻¹ * x, QuotientGroup.eq.mp ((Quotient.out_eq' q).trans hxq.symm)⟩
      have hb₀ : q.out * (b₀ : G) = x := mul_inv_cancel_left ..
      have huniq (b : H) : q.out * (b : G) ∈ E ↔ b = b₀ := by
        constructor
        · intro hb
          apply Subtype.ext
          apply mul_left_cancel (a := q.out)
          rw [hb₀]
          exact hinj hb.2 hx ((hπout q b).trans hxq.symm)
        · rintro rfl
          rw [hb₀]
          exact ⟨show π x ∈ S from hxq.symm ▸ hq.1, hx⟩
      rw [indicator_of_mem hq]
      have hfun : (fun b : H ↦ f (q.out * (b : G))) = ({b₀} : Set H).indicator (fun _ ↦ (1 : ℂ)) := by
        funext b
        by_cases hb : b = b₀ <;> simp [f, huniq, hb]
      rw [hfun, integral_indicator_const _ (measurableSet_singleton b₀)]
      simp [Measure.real]
    · rw [indicator_of_notMem hq]
      have hz (b : H) : q.out * (b : G) ∉ E := by
        intro hb
        exact hq ⟨hπout q b ▸ hb.1, _, hb.2, hπout q b⟩
      simp only [f, indicator_of_notMem (hz _), integral_zero]
  have hi := (weilQuotientIntegral_L1 H hH μ Measure.count ν hν hf).2.2
  rw [show lcaCosetIntegral H Measure.count f = _ from funext hrow] at hi
  change (∫ g, E.indicator (fun _ ↦ (1 : ℂ)) g ∂μ) = _ at hi
  rw [integral_indicator_const _ hE, integral_indicator_const _ hT] at hi
  have he := congrArg Complex.re hi
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top_of_subset inter_subset_right hfin)
    (measure_ne_top_of_subset inter_subset_right hfin')).mp he

include hH hν in
/-- The counting-normalized quotient preserves the Haar mass of each precompact
open set on which its projection is injective. -/
theorem measure_quotient_image_of_precompact_open {A : Set G} (hA : IsOpen A)
    (hc : IsCompact (closure A)) (hinj : InjOn π A) : ν (π '' A) = μ A := by
  let : BorelSpace Q := ⟨rfl⟩
  have hm := congrArg (fun m : Measure Q ↦ m univ)
    (map_restrict_eq_restrict_quotient_of_injOn H hH hν hA hc hinj)
  have hπ : Measurable π := (show Continuous π from QuotientGroup.continuous_mk).measurable
  simpa only [Measure.map_apply hπ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ] using hm.symm

variable {D : Set G} {U : ℕ → Set G} (hS : IsDiagonalIndentationSituation H μ D U)

local notation "π₂" => Prod.map (QuotientGroup.mk' H) (QuotientGroup.mk' H)
local notation "box(" V ", " n ", " p ")" => (p • (V n ×ˢ V n))
local notation "Ū" => (fun n ↦ π '' U n)

include hH hν in
/-- Each translated product of an injective precompact open quotient window
pushes to the corresponding restricted product measure downstairs. -/
theorem measurePreserving_quotient_box_of_injOn (p : G × G) (n : ℕ)
    (huO : IsOpen (U n)) (huC : IsCompact (closure (U n))) (huI : InjOn π (U n)) :
    MeasurePreserving π₂ ((μ.prod μ).restrict box(U, n, p))
      ((ν.prod ν).restrict box(Ū, n, π₂ p)) := by
  let : BorelSpace Q := ⟨rfl⟩
  let : ν.IsHaarMeasure := hν.1
  have hp : Continuous π := QuotientGroup.continuous_mk
  have hsingle (z : G) : (μ.restrict (z • U n)).map π = ν.restrict (π z • Ū n) := by
    have he : π '' (z • U n) = π z • Ū n := by
      change π '' ((z * ·) '' U n) = (π z * ·) '' (π '' U n)
      rw [image_image, image_image]
      simp only [map_mul]
    rw [← he]
    apply map_restrict_eq_restrict_quotient_of_injOn H hH hν (huO.smul z)
    · rw [closure_smul]
      exact huC.smul z
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
      change π (z * a) = π (z * b) at heq
      rw [map_mul, map_mul, mul_right_inj] at heq
      rw [huI ha hb heq]
  refine ⟨hp.measurable.prodMap hp.measurable, ?_⟩
  rcases p with ⟨x, y⟩
  change Measure.map π₂ ((μ.prod μ).restrict ((x, y) • (U n ×ˢ U n))) =
    (ν.prod ν).restrict ((π x, π y) • (Ū n ×ˢ Ū n))
  rw [show (x, y) • (U n ×ˢ U n) = (x • U n) ×ˢ (y • U n) from
    Set.prodMap_image_prod (x * ·) (y * ·) _ _,
    show (π x, π y) • (Ū n ×ˢ Ū n) = (π x • Ū n) ×ˢ (π y • Ū n) from
      Set.prodMap_image_prod (π x * ·) (π y * ·) _ _,
    ← Measure.prod_restrict, ← Measure.prod_restrict, ← Measure.map_prod_map _ _ hp.measurable hp.measurable,
    hsingle x, hsingle y]

/-- A fundamental domain with unique representatives lies in a single sheet of the quotient. -/
theorem IsIndentationFundamentalDomain.injOn_quotient (hD : IsIndentationFundamentalDomain H μ D) :
    InjOn π D := by
  intro x hx y hy he
  let h : H := ⟨x⁻¹ * y, QuotientGroup.eq.mp he⟩
  obtain ⟨a, _, ha⟩ := hD.2.1 x
  have hh : h = 1 := (ha h (by simpa [h, Subgroup.smul_def, smul_eq_mul, mul_comm x y,
    mul_assoc, mul_left_comm] using hy)).trans (ha 1 (by simpa using hx)).symm
  have he' : x⁻¹ * y = 1 := congrArg Subtype.val hh
  exact inv_mul_eq_one.mp he'

include hH hν hS in
/-- The quotient map on both coordinates preserves the restricted measures on every
translated product box, including boxes centered on different sheets. -/
theorem IsDiagonalIndentationSituation.measurePreserving_box (p : G × G) (n : ℕ) :
    MeasurePreserving π₂ ((μ.prod μ).restrict box(U, n, p))
      ((ν.prod ν).restrict box(Ū, n, π₂ p)) := by
  obtain ⟨hD, _, hUn⟩ := hS
  obtain ⟨huD, huO, huC, _⟩ := hUn n
  exact measurePreserving_quotient_box_of_injOn H hH hν p n huO huC ((IsIndentationFundamentalDomain.injOn_quotient H hD).mono huD)

/-- A set average is preserved by a map pushing its restricted measure to the other
restricted measure. This applies to absolute values as well as complex kernels. -/
private theorem setAverage_comp_of_measurePreserving_restrict {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : Measure X} {θ : Measure Y} {A : Set X} {B : Set Y} {f : X → Y}
    (h : MeasurePreserving f (η.restrict A) (θ.restrict B)) (g : Y → E)
    (hg : AEStronglyMeasurable g (θ.restrict B)) :
    (⨍ x in A, g (f x) ∂η) = ⨍ y in B, g y ∂θ := by
  have hmass := h.measure_preimage (s := univ) (by exact MeasurableSet.univ.nullMeasurableSet)
  simp only [preimage_univ, Measure.restrict_apply_univ] at hmass
  rw [setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, hmass]
  congr 1
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

include hH hν in
/-- Paper: Proposition 12.2.2.2(4), pp. 509–511. At every lifted pair whose quotient
averages converge and whose quotient absolute averages are eventually bounded, multiplication
by a measurable weight continuous at that pair commutes with the limit of product averages on injective windows.
The multiplier is applied upstairs before smoothening. -/
theorem tendsto_weighted_quotientPullback_average_of_injOn
    (hU : IsDPrimeSequence μ U) (hQ : IsDPrimeSequence ν Ū)
    (hO : ∀ n, IsOpen (U n)) (hC : ∀ n, IsCompact (closure (U n))) (hI : ∀ n, InjOn π (U n))
    (p : G × G) (k : Q × Q → ℂ) (hk : LocallyIntegrable k (ν.prod ν))
    (w : G × G → ℂ) (hw : AEStronglyMeasurable w (μ.prod μ)) (hwc : ContinuousAt w p)
    (hb : ∃ M : ℝ, ∀ᶠ n in atTop, (⨍ q in box(Ū, n, π₂ p), ‖k q‖ ∂ν.prod ν) ≤ M)
    {z : ℂ} (hz : Tendsto (fun n ↦ dSequenceAverage (ν.prod ν) (Ū n ×ˢ Ū n) k (π₂ p))
      atTop (𝓝 z)) :
    Tendsto (fun n ↦ dSequenceAverage (μ.prod μ) (U n ×ˢ U n) (fun v ↦ w v * k (π₂ v)) p)
      atTop (𝓝 (w p * z)) := by
  let : BorelSpace Q := ⟨rfl⟩
  let : IsClosed (H : Set G) := hH
  let : ν.IsHaarMeasure := hν.1
  have hbox := hU.prod_self
  have hQ₂ := hQ.prod_self
  have hpres (n : ℕ) := measurePreserving_quotient_box_of_injOn H hH hν p n (hO n) (hC n) (hI n)
  have hopen (n : ℕ) : IsOpen box(U, n, p) := ((hO n).prod (hO n)).smul p
  have hk' : IntegrableAtFilter (fun v ↦ k (π₂ v)) (𝓝 p) (μ.prod μ) := by
    obtain ⟨V, hV, hi⟩ := hk (π₂ p)
    obtain ⟨n, hn⟩ := (hQ₂.eventually_translate_subset (π₂ p) V hV).exists
    have hmem : p ∈ box(U, n, p) := by
      refine ⟨1, ⟨(hU.1.1 n).1, (hU.1.1 n).1⟩, ?_⟩
      exact mul_one p
    exact ⟨_, (hopen n).mem_nhds hmem, (hpres n).integrable_comp_of_integrable (hi.mono_set hn)⟩
  refine tendsto_setAverage_mul_of_bounded_norm (hbox.eventually_translate_subset p)
    (fun n ↦ (hopen n).measurableSet) hk' hwc hw ?_ ?_
  · obtain ⟨M, hM⟩ := hb
    refine ⟨M, hM.mono fun n hn ↦ ?_⟩
    exact (setAverage_comp_of_measurePreserving_restrict (hpres n) _ hk.aestronglyMeasurable.norm.restrict).le.trans hn
  · exact hz.congr fun n ↦ (setAverage_comp_of_measurePreserving_restrict (hpres n) k
      hk.aestronglyMeasurable.restrict).symm

include hH hν hS in
/-- Paper: Proposition 12.2.2.2(4), pp. 509–511. At every lifted pair whose quotient
averages converge and whose quotient absolute averages are eventually bounded, multiplication
by a measurable weight continuous at that pair commutes with the limit of product averages.
The multiplier is applied upstairs before smoothening. -/
theorem tendsto_weighted_quotientPullback_average_of_bounded_norm
    (p : G × G) (k : Q × Q → ℂ) (hk : LocallyIntegrable k (ν.prod ν))
    (w : G × G → ℂ) (hw : AEStronglyMeasurable w (μ.prod μ)) (hwc : ContinuousAt w p)
    (hb : ∃ M : ℝ, ∀ᶠ n in atTop, (⨍ q in box(Ū, n, π₂ p), ‖k q‖ ∂ν.prod ν) ≤ M)
    {z : ℂ} (hz : Tendsto (fun n ↦ dSequenceAverage (ν.prod ν) (Ū n ×ˢ Ū n) k (π₂ p))
      atTop (𝓝 z)) :
    Tendsto (fun n ↦ dSequenceAverage (μ.prod μ) (U n ×ˢ U n) (fun v ↦ w v * k (π₂ v)) p)
      atTop (𝓝 (w p * z)) := by
  apply tendsto_weighted_quotientPullback_average_of_injOn H hH hν hS.2.1
    (IsDiagonalIndentationSituation.quotient H hH hν hS) (fun n ↦ (hS.2.2 n).2.1)
    (fun n ↦ (hS.2.2 n).2.2.1) _ p k hk w hw hwc hb hz
  exact fun n ↦ (IsIndentationFundamentalDomain.injOn_quotient H hS.1).mono (hS.2.2 n).1

section Nuclear

local instance instWeightedDiagonalQuotientBorelSpace
    {A : Type*} [Group A] [TopologicalSpace A] (J : Subgroup A) : BorelSpace (A ⧸ J) := ⟨rfl⟩

variable {η : Measure (G ⧸ H)} [IsFiniteMeasureOnCompacts η] [η.InnerRegular]
  {f : (G ⧸ H) → ℝ≥0} {K : Lp ℂ 2 (η.prod η)} {k : (G ⧸ H) × (G ⧸ H) → ℂ}
  (hk : k =ᵐ[η.prod η] K) (hf : Continuous f) (hfpos : ∀ q, 0 < f q)
  (hη : η = ν.withDensity (fun q ↦ ↑(f q)))
  (hn : letI : IsClosed (H : Set G) := hH
    IsNuclearOperator (integralKernelOperator η K).val)

include hH hν hS hk hf hfpos hη hn in
/-- Paper: Proposition 12.2.2.2(4), pp. 509–511. For a nuclear quotient kernel,
almost every diagonal quotient center admits every pair of its lifts and every measurable
multiplier continuous at that pair. The averages of the weighted raw pullback converge
to the weight times the quotient's smoothened diagonal. -/
theorem ae_tendsto_weighted_quotientPullback_on_diagonal_fibres :
    ∀ᵐ q ∂ν, ∀ p : G × G, π p.1 = q → π p.2 = q →
      ∀ w : G × G → ℂ, AEStronglyMeasurable w (μ.prod μ) → ContinuousAt w p →
        Tendsto (fun n ↦ dSequenceAverage (μ.prod μ) (U n ×ˢ U n) (fun v ↦ w v * k (π₂ v)) p)
          atTop (𝓝 (w p * dSequenceKernelSmoothening ν Ū k (q, q))) := by
  let : BorelSpace Q := ⟨rfl⟩
  let : IsClosed (H : Set G) := hH
  let : ν.IsHaarMeasure := hν.1
  have hQ := IsDiagonalIndentationSituation.quotient H hH hν hS
  have hm (n : ℕ) : MeasurableSet (Ū n) :=
    (QuotientGroup.isOpenMap_coe _ (hS.2.2 n).2.1).measurableSet
  have hi := locallyIntegrable_of_weighted_memLp_prod hk hf hfpos hη
  filter_upwards [ae_bounded_norm_dSequenceKernel_diagonal hk hQ hm hf hfpos hη hn,
    ae_diagonal_mem_dSequenceRegularSet hk hQ hm hf hfpos hη hn] with q hb hr
  intro p h₁ h₂ w hw hwc
  have he : π₂ p = (q, q) := Prod.ext h₁ h₂
  apply tendsto_weighted_quotientPullback_average_of_bounded_norm H hH hν hS p k hi w hw hwc
  · simpa only [he] using hb
  · rw [he]
    simpa only [dSequenceKernelSmoothening, dSequenceSmootheningOrZero, dite_eq_left hr,
      dSequenceSmoothening] using (tendsto_nhds_limUnder hr)

include hH hν hS hk hf hfpos hη hn in
/-- Paper: Proposition 12.2.2.2(4), pp. 509–511. For almost every quotient class and
every pair of representatives of that class, smoothening the normalized indentation lift
of a nuclear kernel gives the lift of its smoothening. A single exceptional set works
for all indentations. -/
theorem ae_diagonalIndentationLift_smoothening_on_fibres :
    ∀ᵐ q ∂ν, ∀ p : G × G, π p.1 = q → π p.2 = q →
      ∀ b : G → ℝ, IsIndentation H Measure.count b →
        dSequenceKernelSmoothening μ U (diagonalIndentationLift H Measure.count b k) p =
          diagonalIndentationLift H Measure.count b (dSequenceKernelSmoothening ν Ū k) p := by
  filter_upwards [ae_tendsto_weighted_quotientPullback_on_diagonal_fibres
    H hH hν hS hk hf hfpos hη hn] with q hq
  intro p h₁ h₂ b hb
  let w (v : G × G) : ℂ := diagonalIndentationWeight H Measure.count b v
  have hw : Continuous w := Complex.continuous_ofReal.comp (continuous_diagonalIndentationWeight H hH hν hS hb)
  have he : π₂ p = (q, q) := Prod.ext h₁ h₂
  have ht := hq p h₁ h₂ w hw.aestronglyMeasurable hw.continuousAt
  have hl : Tendsto (fun n ↦ dSequenceAverage (μ.prod μ) (U n ×ˢ U n)
      (diagonalIndentationLift H Measure.count b k) p) atTop
      (𝓝 (diagonalIndentationLift H Measure.count b (dSequenceKernelSmoothening ν Ū k) p)) := by
    change Tendsto _ atTop (𝓝 (w p * dSequenceKernelSmoothening ν Ū k (π₂ p)))
    rw [he]
    exact ht
  have hr : p ∈ dSequenceRegularSet (μ.prod μ) (fun n ↦ U n ×ˢ U n)
      (diagonalIndentationLift H Measure.count b k) := ⟨_, hl⟩
  simpa only [dSequenceKernelSmoothening, dSequenceSmootheningOrZero, dite_eq_left hr,
    dSequenceSmoothening] using hl.limUnder_eq

end Nuclear

end Lift

end RiemannMasullo
