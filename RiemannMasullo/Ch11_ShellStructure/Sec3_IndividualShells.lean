module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_Indentation
public import RiemannMasullo.Ch11_ShellStructure.Sec3_IndentationShells
public import RiemannMasullo.AppA_AlgebraicNT.Sec5a
public import RiemannMasullo.AppD_SchwartzBruhat.Sec1d
public import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! # The individual shells of Proposition 12.2.2.2(2) in Theorem 11.3.2.1

Proposition 12.2.2.2, p. 508, computes the integral of the smoothened diagonal summed over all
translates; Theorem 11.3.2.1, p. 495, and the proof of Theorem 12.5.1.1, p. 520, use the
individual shells (11.3.1.4) of that integral. This file computes the individual shells for the
normalized lifts (12.2.2.2), in the sampled form of (11.3.2.1) and in the skew-diagonal form of
(12.2.2.6)–(12.2.2.7), and shows that the off-base shells carry no mass for a dilation-invariant
lift on a domain inside the `S`-local stratum. Nothing imports it.

* `Isolated.shellIntegral_eq_integral_prefixMass` and `Isolated.hasSum_shellIntegral`: in the
  sampled form of (11.3.2.1) the shell integral of any normalized lift is the integral of the
  kernel against the change in prefix mass of `divisorialIndentationPrefixMass` (#7497), and the
  shells sum absolutely to the `S`-local part minus the whole.
* `hasSum_skewDiagonal_cut`: cutting the translated variable of the second skew diagonal by a
  family of functions of total absolute value at most one gives the individual weights, which
  depend on the indentation and on the fundamental domain, and the cut integrals sum to the
  integral cut by the limit.
* `skewDiagonal_shell_integrand_eq_zero_of_invariant`: for a lift whose weight is invariant under
  norm dilation, every primary shell integrand vanishes on the second skew diagonal over a
  domain inside the `S`-local stratum, once the saturated base contains a finite set.
* `exists_sLocal_diagonalIndentationSituation`: such domains exist, with a D′-sequence, when the
  `S`-integers have trivial Picard group.
* `skewDiagonal_shellIntegral_eq_individualWeight` and
  `skewDiagonal_offBase_shells_eq_zero_of_invariant` put these together: the individual weights
  are determined for every lift and every fundamental domain, and for every dilation-invariant
  lift and every `S`-local domain the off-base shells carry no mass, so the `S`-local part of the
  second skew diagonal integrates to the whole smoothened diagonal. This is what p. 520 takes
  from Theorem 11.3.2.1.

Nothing here identifies the `S`-local part with the local terms of Theorem 12.4.1.1, or the
whole diagonal with the sum over zeros of (12.5.1.4); the kernel is arbitrary. -/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NNReal ENNReal Pointwise RestrictedProduct

set_option quotPrecheck false

namespace RiemannMasullo

section CountableSums

/-- An integral against counting measure on a countable type is the sum. -/
private theorem integral_count_eq_tsum_individualShells {X E : Type*} [MeasurableSpace X]
    [Countable X] [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : X → E} (hf : Integrable f Measure.count) :
    ∫ x, f x ∂Measure.count = ∑' x, f x := by
  rw [integral_countable hf]
  simp

/-- A pointwise sum over `ℕ` of measurable summable complex functions is measurable. -/
private theorem measurable_tsum_nat_individualShells {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℂ} (hf : ∀ n, Measurable (f n)) (hs : ∀ x, Summable fun n ↦ f n x) :
    Measurable fun x ↦ ∑' n, f n x :=
  measurable_of_tendsto_metrizable (f := fun N x ↦ ∑ n ∈ Finset.range N, f n x)
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦ hf n)
    (tendsto_pi_nhds.mpr fun x ↦ (hs x).hasSum.tendsto_sum_nat)

/-- The real version of `measurable_tsum_nat_individualShells`. -/
private theorem measurable_tsum_nat_real_individualShells {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) (hs : ∀ x, Summable fun n ↦ f n x) :
    Measurable fun x ↦ ∑' n, f n x :=
  measurable_of_tendsto_metrizable (f := fun N x ↦ ∑ n ∈ Finset.range N, f n x)
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦ hf n)
    (tendsto_pi_nhds.mpr fun x ↦ (hs x).hasSum.tendsto_sum_nat)

end CountableSums

section Weights

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  (H : Subgroup G) [Countable H] [MeasurableSingletonClass H]
  {b : G → ℝ} (hb : IsIndentation H Measure.count b)

include hb in
/-- The indentation translates of one point sum to one (copied from the private
`hasSum_indentation_sheets` of `Sec3_IndentationShells`). -/
private theorem hasSum_indentation_sheets_individualShells (x : G) :
    HasSum (fun r : H ↦ b ((r : G) * x)) 1 := by
  obtain ⟨hi, h1⟩ := hb.2.2.2 x
  have hs := (integrable_count_iff.mp hi).of_norm
  have ht : ∑' r : H, b ((r : G)⁻¹ * x) = 1 := by
    simpa [integral_countable hi] using h1
  apply (Equiv.inv H).hasSum_iff.mp
  simpa only [Function.comp_apply, Equiv.inv_apply, Subgroup.coe_inv] using ht ▸ hs.hasSum

include hb in
/-- Summed over the subgroup translates of the second point, the averaged indentation weight
is one. -/
private theorem hasSum_diagonalIndentationWeight_translate_individualShells (x y : G) :
    HasSum (fun h : H ↦ diagonalIndentationWeight H Measure.count b (x, (h : G) * y)) 1 := by
  let raw (rs : H × H) := b ((rs.1 : G) * x) * b ((rs.2 : G) * y)
  let e : H × H ≃ H × H :=
    { toFun := fun p ↦ (p.2⁻¹, p.2⁻¹ * p.1)
      invFun := fun p ↦ (p.2 / p.1, p.1⁻¹)
      left_inv := fun p ↦ Prod.ext (mul_div_cancel_left _ _) (inv_inv _)
      right_inv := fun p ↦ Prod.ext (inv_inv _) (by simp) }
  have hx := hasSum_indentation_sheets_individualShells H hb x
  have hy := hasSum_indentation_sheets_individualShells H hb y
  have hraw : Summable raw := hx.summable.mul_of_nonneg hy.summable
    (fun _ ↦ hb.2.1 _) (fun _ ↦ hb.2.1 _)
  have hraw1 : ∑' rs, raw rs = 1 := by
    simpa using (hx.mul hy hraw).tsum_eq
  have hpair := e.summable_iff.mpr hraw
  have htotal : ∑' p : H × H, raw p = ∑' (h : H) (r : H), raw (e (h, r)) :=
    (e.tsum_eq raw).symm.trans hpair.tsum_prod
  rw [← hraw1, htotal]
  apply hpair.prod.hasSum.congr_fun
  intro h
  let z := (h : G) * y
  have hxi := (hb.2.2.2 x).1
  have hz := (hb.2.2.2 z).1
  have hi : Integrable (fun r : H ↦ b ((r : G)⁻¹ * x) * b ((r : G)⁻¹ * z)) Measure.count :=
    hxi.mul_bdd hz.aestronglyMeasurable
      (ae_of_all _ fun r ↦ (integrable_count_iff.mp hz).le_tsum r fun _ _ ↦ norm_nonneg _)
  change (∫ r : H, b ((r : G)⁻¹ * x) * b ((r : G)⁻¹ * z) ∂Measure.count) = _
  rw [integral_countable hi]
  apply tsum_congr
  intro r
  simp [e, raw, z, mul_assoc]

end Weights

/-- The averaged indentation weight is continuous: `continuous_diagonalIndentationWeight` without
the standing measure-theoretic hypotheses of §12.2.2, which its proof does not use. -/
private theorem continuous_diagonalIndentationWeight_individualShells
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] [MeasurableSpace G] (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSingletonClass H] (hH : IsClosed (H : Set G))
    {b : G → ℝ} (hb : IsIndentation H Measure.count b) :
    Continuous (diagonalIndentationWeight H Measure.count b) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨C, hC, hp⟩ := exists_compact_mem_nhds p.1
  let K := tsupport b ∩ QuotientGroup.mk' H ⁻¹' (QuotientGroup.mk' H '' C)
  have hK : IsCompact K := hb.2.2.1 C hC
  let T := (Subtype.val : H → G) ⁻¹' ((fun z : G × G ↦ z.1 * z.2⁻¹) '' (C ×ˢ K))
  have hT : T.Finite := (hH.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((hC.prod hK).image (continuous_fst.mul continuous_snd.inv))).finite_of_discrete
  let term (h : H) (q : G × G) := b ((h : G)⁻¹ * q.1) * b ((h : G)⁻¹ * q.2)
  have hc (h : H) : Continuous (term h) :=
    (hb.1.comp (continuous_const.mul continuous_fst)).mul
      (hb.1.comp (continuous_const.mul continuous_snd))
  apply (continuous_finsetSum hT.toFinset fun h _ ↦ hc h).continuousAt.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt hp] with q hq
  have hzero (h : H) (hh : h ∉ hT.toFinset) : term h q = 0 := by
    suffices hz : b ((h : G)⁻¹ * q.1) = 0 by simp [term, hz]
    by_contra hn
    apply hh
    refine hT.mem_toFinset.mpr ⟨(q.1, (h : G)⁻¹ * q.1), ⟨hq, ?_⟩, ?_⟩
    · refine ⟨subset_tsupport b hn, q.1, hq, ?_⟩
      have hπ : QuotientGroup.mk' H (h : G) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
      simp [map_mul, map_inv, hπ]
    · change q.1 * ((h : G)⁻¹ * q.1)⁻¹ = (h : G)
      simp [mul_inv_rev, ← mul_assoc]
  have hi : Integrable (fun h ↦ term h q) (Measure.count : Measure H) := integrable_count_iff.mpr
    (summable_of_ne_finset_zero (s := hT.toFinset) fun h hh ↦ by simp [hzero h hh])
  change (∫ h, term h q ∂(Measure.count : Measure H)) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (hT.toFinset : Set H)) hzero,
    setIntegral_finset hT.toFinset hi.integrableOn]
  simp only [count_real_singleton, one_smul]


section ShellIndicators

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F

/-- The successive difference of two nested primary strata indicators is `0` or `-1`. -/
private theorem shellIndicator_individualShells (S : Finset V) (k : ℕ) (z : I𝔽) :
    divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
        divisorialIndicator (primaryDivisorialPlaces F S k) z =
      -((‖divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
        divisorialIndicator (primaryDivisorialPlaces F S k) z‖ : ℝ) : ℂ) ∧
    ‖divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
        divisorialIndicator (primaryDivisorialPlaces F S k) z‖ ≤ 1 := by
  have hsub : divisorialStratum F (primaryDivisorialPlaces F S (k + 1)) ⊆
      divisorialStratum F (primaryDivisorialPlaces F S k) :=
    fun g hg v hv ↦ hg v (primaryDivisorialPlaces_mono S (Nat.le_succ k) hv)
  simp only [divisorialIndicator_eq_indicator]
  by_cases h1 : z ∈ divisorialStratum F (primaryDivisorialPlaces F S (k + 1))
  · simp [h1, hsub h1]
  · by_cases h0 : z ∈ divisorialStratum F (primaryDivisorialPlaces F S k)
    · simp [h1, h0]
    · simp [h1, h0]

/-- The successive differences of the primary strata indicators are continuous: the strata are
open and closed. -/
private theorem continuous_shellIndicator_individualShells (S : Finset V) (k : ℕ) :
    Continuous fun z : I𝔽 ↦ divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
      divisorialIndicator (primaryDivisorialPlaces F S k) z := by
  have hc (T : Finset V) : Continuous (divisorialIndicator (F := F) T) := by
    rw [divisorialIndicator_eq_indicator]
    exact (isClopen_divisorialStratum T).continuous_indicator continuous_const
  exact (hc _).sub (hc _)

/-- At a saturated base the absolute values of the successive shell indicators sum to the
distance of the `S`-local indicator from one: at most one shell is nonzero. -/
private theorem hasSum_norm_shellIndicator_individualShells (S : Finset V)
    (hS : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) (z : I𝔽) :
    HasSum (fun k ↦ ‖divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
        divisorialIndicator (primaryDivisorialPlaces F S k) z‖)
      ‖(sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) z - 1‖ := by
  have h := hasSum_divisorialKernelDifference S hS (fun _ ↦ (1 : ℂ)) (z, z)
  simp only [divisorialKernelDifference, mul_one] at h
  have hneg : HasSum (fun k ↦ ((‖divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
      divisorialIndicator (primaryDivisorialPlaces F S k) z‖ : ℝ) : ℂ))
      (1 - (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) z) := by
    have h' := h.neg
    simp only [neg_sub] at h'
    refine h'.congr_fun fun k ↦ ?_
    linear_combination (shellIndicator_individualShells S k z).1
  have hval : (1 - (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) z) =
      ((‖(sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) z - 1‖ : ℝ) : ℂ) := by
    by_cases hz : z ∈ sLocalDivisorialStratum F S <;> simp [hz]
  rw [hval] at hneg
  exact Complex.hasSum_ofReal.mp hneg

/-- The indicator of the `S`-local stratum is continuous: the stratum is an open subgroup. -/
private theorem continuous_sLocalIndicator_individualShells (S : Finset V) :
    Continuous ((sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ))) := by
  let U := (integralIdeleInsertion F S).range
  have hU : IsOpen (U : Set I𝔽) := (integralIdeleInsertion_isOpenEmbedding F S).isOpen_range
  have hcl : IsClopen (sLocalDivisorialStratum F S) := by
    rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion]
    exact ⟨U.isClosed_of_isOpen hU, hU⟩
  exact hcl.continuous_indicator continuous_const

end ShellIndicators

section DiagShells

local instance instQuotientMeasurableSpaceIndividualShells {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G) : MeasurableSpace (G ⧸ H) := borel _

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H]

/-- Paper: Proposition 12.2.2.2(2), (12.2.2.6)–(12.2.2.7), p. 508, as used in (11.3.2.3),
p. 495. Cut the translated variable of the second skew diagonal by a family `c k` with
`∑ ‖c k‖ ≤ 1`. Each cut integral is the smoothened quotient diagonal integrated against the
individual weight `∑ h, c k (h⁻¹ x) W (x, h⁻¹ x)`, which depends on the indentation and on the
fundamental domain, and the cut integrals sum to the integral cut by the limit of the family.
Deviation: The paper states (12.2.2.6)–(12.2.2.7) only for the uncut integral, summed over all
translates; for `c k` the successive shell indicators of (11.3.1.4) these are the individual
shells. The individual weights vary with the indentation (I292). -/
theorem hasSum_skewDiagonal_cut (hH : IsClosed (H : Set G)) {μ : Measure G} [μ.IsHaarMeasure]
    {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure H μ Measure.count ν)
    {D : Set G} {U : ℕ → Set G} (hS : IsDiagonalIndentationSituation H μ D U)
    {b : G → ℝ} (hb : IsIndentation H Measure.count b)
    {u : (G ⧸ H) × (G ⧸ H) → ℂ} (hu : LocallyIntegrable u (ν.prod ν))
    (hdiag : ∀ᵐ q ∂ν, (q, q) ∈ dSequenceRegularSet (ν.prod ν)
      (fun n ↦ (QuotientGroup.mk' H '' U n) ×ˢ (QuotientGroup.mk' H '' U n)) u)
    (hi : Integrable (fun q ↦
      dSequenceKernelSmoothening ν (fun n ↦ QuotientGroup.mk' H '' U n) u (q, q)) ν)
    (c : ℕ → G → ℂ) (hc : ∀ k, Measurable (c k)) (hc1 : ∀ x, ∑' k, ‖c k x‖ ≤ 1)
    (hcs : ∀ x, Summable fun k ↦ ‖c k x‖) (cLim : G → ℂ)
    (hlim : ∀ x, HasSum (fun k ↦ c k x) (cLim x)) :
    let uS := dSequenceKernelSmoothening ν (fun n ↦ QuotientGroup.mk' H '' U n) u
    let Ψ := diagonalIndentationLift H (Measure.count : Measure H) b uS
    let W := diagonalIndentationWeight H (Measure.count : Measure H) b
    (∀ k, (∫ x in D, ∑' h : H, c k ((h : G)⁻¹ * x) * Ψ (x, (h : G)⁻¹ * x) ∂μ) =
      ∫ x in D, uS (QuotientGroup.mk' H x, QuotientGroup.mk' H x) *
        ∑' h : H, c k ((h : G)⁻¹ * x) * (W (x, (h : G)⁻¹ * x) : ℂ) ∂μ) ∧
    HasSum (fun k ↦ ∫ x in D, ∑' h : H, c k ((h : G)⁻¹ * x) * Ψ (x, (h : G)⁻¹ * x) ∂μ)
      (∫ x in D, ∑' h : H, cLim ((h : G)⁻¹ * x) * Ψ (x, (h : G)⁻¹ * x) ∂μ) := by
  intro uS Ψ W
  let : Countable H := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hπ (h : H) (x : G) : QuotientGroup.mk' H ((h : G)⁻¹ * x) = QuotientGroup.mk' H x := by
    have h1 : QuotientGroup.mk' H (h : G) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
    rw [map_mul, map_inv, h1, inv_one, one_mul]
  refine ⟨fun k ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_), ?_⟩
  · have hpt (h : H) : c k ((h : G)⁻¹ * x) * Ψ (x, (h : G)⁻¹ * x) =
        uS (QuotientGroup.mk' H x, QuotientGroup.mk' H x) *
          (c k ((h : G)⁻¹ * x) * (W (x, (h : G)⁻¹ * x) : ℂ)) := by
      simp only [Ψ, W, diagonalIndentationLift, Prod.map_apply, hπ]
      ring
    simp only [hpt]
    exact tsum_mul_left
  have hΨ := integrable_diagonalIndentationLift_right H hH hν hS hb hu hdiag hi
  let P := (μ.restrict D).prod (Measure.count : Measure H)
  let z : G × H → G := fun p ↦ (p.2 : G)⁻¹ * p.1
  have hz : Measurable z :=
    ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst).measurable
  have hck1 (k : ℕ) (x : G) : ‖c k x‖ ≤ 1 :=
    ((hcs x).le_tsum k fun j _ ↦ norm_nonneg _).trans (hc1 x)
  have hcLim_eq : cLim = fun x ↦ ∑' k, c k x := funext fun x ↦ (hlim x).tsum_eq.symm
  have hcLim : Measurable cLim := by
    rw [hcLim_eq]
    exact measurable_tsum_nat_individualShells hc fun x ↦ (hlim x).summable
  have hcLim1 (x : G) : ‖cLim x‖ ≤ 1 := by
    rw [← (hlim x).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hcs x)).trans (hc1 x)
  have hbridge (a : G → ℂ) (ha : Measurable a) (ha1 : ∀ x, ‖a x‖ ≤ 1) :
      Integrable (fun p : G × H ↦ a (z p) * Ψ (p.1, z p)) P ∧
        (∫ x in D, ∑' h : H, a ((h : G)⁻¹ * x) * Ψ (x, (h : G)⁻¹ * x) ∂μ) =
          ∫ p, a (z p) * Ψ (p.1, z p) ∂P := by
    have hint : Integrable (fun p : G × H ↦ a (z p) * Ψ (p.1, z p)) P :=
      hΨ.bdd_mul (ha.comp hz).aestronglyMeasurable (Eventually.of_forall fun p ↦ ha1 (z p))
    refine ⟨hint, ?_⟩
    rw [integral_prod _ hint]
    refine integral_congr_ae (hint.prod_right_ae.mono fun x hx ↦ ?_)
    exact (integral_count_eq_tsum_individualShells hx).symm
  have hDC := hasSum_integral_of_dominated_convergence (μ := P)
    (F := fun k p ↦ c k (z p) * Ψ (p.1, z p)) (f := fun p ↦ cLim (z p) * Ψ (p.1, z p))
    (fun k p ↦ ‖c k (z p)‖ * ‖Ψ (p.1, z p)‖)
    (fun k ↦ ((hc k).comp hz).aestronglyMeasurable.mul hΨ.aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun p ↦ (norm_mul _ _).le)
    (Eventually.of_forall fun p ↦ (hcs (z p)).mul_right _)
    (by
      have hfun : (fun p : G × H ↦ ∑' k, ‖c k (z p)‖ * ‖Ψ (p.1, z p)‖) =
          fun p ↦ (∑' k, ‖c k (z p)‖) * ‖Ψ (p.1, z p)‖ := funext fun p ↦ tsum_mul_right
      rw [hfun]
      refine hΨ.norm.bdd_mul (c := 1) ?_ (Eventually.of_forall fun p ↦ ?_)
      · exact ((measurable_tsum_nat_real_individualShells
          (fun k ↦ (hc k).norm) hcs).comp hz).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ norm_nonneg _)]
        exact hc1 (z p))
    (Eventually.of_forall fun p ↦ (hlim (z p)).mul_right _)
  convert hDC using 1
  · funext k
    exact (hbridge (c k) (hc k) (hck1 k)).2
  · exact (hbridge cLim hcLim hcLim1).2

end DiagShells

section SLocalDomains

open InfinitePlace.Completion NumberField.Units.dirichletUnitTheorem
open scoped Classical

/-- A neighbourhood family whose difference sets are covered by a bounded number of translates
is a D′-sequence for every Haar measure. -/
private theorem isDPrimeSequence_of_covering_individualShells {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {U : ℕ → Set G}
    (h1 : ∀ k, (1 : G) ∈ U k) (hopen : ∀ k, IsOpen (U k)) (hcpt : ∀ k, IsCompact (closure (U k)))
    (hanti : Antitone U) (hcof : ∀ W ∈ 𝓝 (1 : G), ∃ k, U k ⊆ W) (M : ℕ)
    (hcov : ∀ k, ∃ T : Finset G, T.card ≤ M ∧ U k * (U k)⁻¹ ⊆ ⋃ g ∈ T, g • U k) :
    IsDPrimeSequence μ U := by
  have hpos (k : ℕ) : 0 < μ (U k) := (hopen k).measure_pos μ ⟨1, h1 k⟩
  have hfin (k : ℕ) : μ (U k) < ⊤ :=
    (measure_mono subset_closure).trans_lt (hcpt k).measure_lt_top
  refine ⟨⟨fun k ↦ ⟨h1 k, (hopen k).measurableSet.nullMeasurableSet, hpos k, hfin k⟩, hanti,
    M + 1, by positivity, fun k ↦ ⟨?_, ?_⟩⟩, hcof⟩
  · refine (hpos k).trans_le (measure_mono fun x hx ↦ ?_)
    exact ⟨x, hx, 1, by simpa using h1 k, mul_one x⟩
  · obtain ⟨T, hT, hsub⟩ := hcov k
    calc μ (U k * (U k)⁻¹) ≤ μ (⋃ g ∈ T, g • U k) := measure_mono hsub
      _ ≤ ∑ g ∈ T, μ (g • U k) := measure_biUnion_finset_le T _
      _ = T.card * μ (U k) := by simp [measure_smul]
      _ ≤ M * μ (U k) := by gcongr
      _ < ENNReal.ofReal ((M : ℝ) + 1) * μ (U k) := by
        rw [show ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        exact (ENNReal.mul_lt_mul_iff_left (hpos k).ne' (hfin k).ne).mpr
          (by exact_mod_cast Nat.lt_succ_self M)


section ArchBoxes

variable {F : Type*} [Field F] [NumberField F]

/-- The image under the exponential of the open square of half-width `r`, read at an
archimedean completion through its embedding into `ℂ`. -/
private def archBoxIndividualShells (w : InfinitePlace F) (r : ℝ) : Set w.Completionˣ :=
  {u | ∃ z : ℂ, |z.re| < r ∧ |z.im| < r ∧ extensionEmbedding w u.val = Complex.exp z}

/-- An archimedean completion embeds its units into `ℂ` through `extensionEmbedding`. -/
private theorem isInducing_ext_units_individualShells (w : InfinitePlace F) :
    IsInducing fun u : w.Completionˣ ↦ extensionEmbedding w u.val :=
  (isometry_extensionEmbedding w).isEmbedding.isInducing.comp
    (Units.isEmbedding_val₀ (G₀ := w.Completion)).isInducing

/-- The exponential boxes are open. -/
private theorem isOpen_archBox_individualShells (w : InfinitePlace F) (r : ℝ) :
    IsOpen (archBoxIndividualShells w r) := by
  have hB : IsOpen {z : ℂ | |z.re| < r ∧ |z.im| < r} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have heq : archBoxIndividualShells w r = (fun u : w.Completionˣ ↦ extensionEmbedding w u.val) ⁻¹'
      (Complex.exp '' {z : ℂ | |z.re| < r ∧ |z.im| < r}) := by
    ext u
    simp only [archBoxIndividualShells, mem_ofPred_eq, mem_preimage, mem_image]
    constructor
    · rintro ⟨z, h1, h2, h3⟩
      exact ⟨z, ⟨h1, h2⟩, h3.symm⟩
    · rintro ⟨z, ⟨h1, h2⟩, h3⟩
      exact ⟨z, h1, h2, h3.symm⟩
  rw [heq]
  exact (Complex.isOpenMap_exp _ hB).preimage
    (isInducing_ext_units_individualShells w).continuous

/-- The exponential boxes contain the identity. -/
private theorem one_mem_archBox_individualShells (w : InfinitePlace F) {r : ℝ} (hr : 0 < r) :
    (1 : w.Completionˣ) ∈ archBoxIndividualShells w r :=
  ⟨0, by simpa using hr, by simpa using hr, by simp⟩

/-- The exponential boxes are symmetric. -/
private theorem inv_archBox_individualShells (w : InfinitePlace F) (r : ℝ) :
    (archBoxIndividualShells w r)⁻¹ = archBoxIndividualShells w r := by
  have key (u : w.Completionˣ) (hu : u ∈ archBoxIndividualShells w r) :
      u⁻¹ ∈ archBoxIndividualShells w r := by
    obtain ⟨z, h1, h2, h3⟩ := hu
    refine ⟨-z, by simpa using h1, by simpa using h2, ?_⟩
    rw [Units.val_inv_eq_inv_val, map_inv₀, h3, Complex.exp_neg]
  ext u
  exact ⟨fun h ↦ by simpa using key _ h, key u⟩

/-- The exponential boxes increase with their half-width. -/
private theorem archBox_mono_individualShells (w : InfinitePlace F) {r s : ℝ} (h : r ≤ s) :
    archBoxIndividualShells w r ⊆ archBoxIndividualShells w s :=
  fun _ ⟨z, h1, h2, h3⟩ ↦ ⟨z, h1.trans_le h, h2.trans_le h, h3⟩

/-- The exponential boxes are relatively compact. -/
private theorem isCompact_closure_archBox_individualShells (w : InfinitePlace F) (r : ℝ) :
    IsCompact (closure (archBoxIndividualShells w r)) := by
  let φ := fun u : w.Completionˣ ↦ extensionEmbedding w u.val
  have hφ := isInducing_ext_units_individualShells w
  let B : Set ℂ := {z | |z.re| ≤ r ∧ |z.im| ≤ r}
  have hBc : IsCompact B := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 * r)).subset fun z hz ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [Complex.norm_le_abs_re_add_abs_im z, hz.1, hz.2]
  let K := Complex.exp '' B ∩ range (extensionEmbedding w)
  have hKc : IsCompact K :=
    (hBc.image Complex.continuous_exp).inter_right (isClosed_image_extensionEmbedding w)
  have hKφ : K ⊆ range φ := by
    rintro _ ⟨⟨z, -, rfl⟩, x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact Complex.exp_ne_zero z (by simpa using hx.symm)
    exact ⟨Units.mk0 x hx0, hx⟩
  have hpre : IsCompact (φ ⁻¹' K) := (hφ.isCompact_preimage_iff hKφ).mpr hKc
  refine hpre.of_isClosed_subset isClosed_closure (closure_minimal ?_
    (hKc.isClosed.preimage hφ.continuous))
  rintro u ⟨z, h1, h2, h3⟩
  exact ⟨⟨z, ⟨h1.le, h2.le⟩, h3.symm⟩, u.val, rfl⟩

/-- Small exponential boxes lie in any neighbourhood of the identity. -/
private theorem exists_archBox_subset_individualShells (w : InfinitePlace F)
    {W : Set w.Completionˣ} (hW : W ∈ 𝓝 (1 : w.Completionˣ)) :
    ∃ ε > 0, ∀ r ≤ ε, archBoxIndividualShells w r ⊆ W := by
  have hφ := isInducing_ext_units_individualShells w
  rw [hφ.nhds_eq_comap] at hW
  obtain ⟨t, ht, htW⟩ := hW
  have h1 : extensionEmbedding w ((1 : w.Completionˣ) : w.Completion) = 1 := by simp
  rw [h1] at ht
  have hexp : Complex.exp ⁻¹' t ∈ 𝓝 (0 : ℂ) :=
    Complex.continuous_exp.continuousAt.preimage_mem_nhds (by simpa using ht)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hexp
  refine ⟨ε / 2, by positivity, fun r hr u ⟨z, hz1, hz2, hz3⟩ ↦ htW ?_⟩
  change extensionEmbedding w u.val ∈ t
  rw [hz3]
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- At a real place a short logarithm of a unit is real. -/
private theorem im_eq_zero_of_isReal_individualShells {w : InfinitePlace F} (hw : w.IsReal)
    {r : ℝ} (hr : r ≤ 1) {u : w.Completionˣ} {z : ℂ} (hz : |z.im| < r)
    (hu : extensionEmbedding w u.val = Complex.exp z) : z.im = 0 := by
  have hreal : (Complex.exp z).im = 0 := by
    rw [← hu, ← extensionEmbeddingOfIsReal_apply hw]
    exact Complex.ofReal_im _
  rw [Complex.exp_im] at hreal
  have hsin : Real.sin z.im = 0 :=
    (mul_eq_zero.mp hreal).resolve_left (Real.exp_pos _).ne'
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_abs_le z.im])
    (by linarith [le_abs_self z.im])).mp hsin

/-- Every real number is the image of an element of an archimedean completion. -/
private theorem ofReal_mem_range_ext_individualShells (w : InfinitePlace F) (t : ℝ) :
    (t : ℂ) ∈ range (extensionEmbedding w) := by
  by_cases hw : w.IsReal
  · obtain ⟨x, hx⟩ := surjective_extensionEmbeddingOfIsReal hw t
    exact ⟨x, by rw [← extensionEmbeddingOfIsReal_apply hw, hx]⟩
  · exact surjective_extensionEmbedding_of_isComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hw) _

/-- Round a real number of absolute value below `2 r` to the nearest of `-r, 0, r`. -/
private def roundIndividualShells (r t : ℝ) : ℤ :=
  if r ≤ t then 1 else if t ≤ -r then -1 else 0

/-- Rounding to `-r, 0, r` leaves an error below `r`. -/
private theorem roundIndividualShells_spec {r t : ℝ} (ht : |t| < 2 * r) :
    |t - roundIndividualShells r t * r| < r ∧ roundIndividualShells r t ∈ ({-1, 0, 1} : Finset ℤ) ∧
      (roundIndividualShells r t ≠ 0 → t ≠ 0) := by
  have h1 := neg_abs_le t
  have h2 := le_abs_self t
  unfold roundIndividualShells
  split_ifs with ha hb
  · refine ⟨abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩, by simp, ?_⟩
    intro _ h0
    have hr : 0 < r := by linarith [abs_nonneg t]
    linarith
  · refine ⟨abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩, by simp, ?_⟩
    intro _ h0
    have hr : 0 < r := by linarith [abs_nonneg t]
    linarith
  · exact ⟨abs_lt.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩, by simp,
      fun h ↦ absurd rfl h⟩

/-- The difference set of an exponential box is covered by nine of its translates. -/
private theorem archBox_cover_individualShells (w : InfinitePlace F) {r : ℝ} (hr1 : r ≤ 1) :
    ∃ T : Finset w.Completionˣ, T.card ≤ 9 ∧
      archBoxIndividualShells w r * (archBoxIndividualShells w r)⁻¹ ⊆
        ⋃ g ∈ T, g • archBoxIndividualShells w r := by
  classical
  let c : ℤ → ℤ → ℂ := fun a b ↦ Complex.exp (r * (a + b * Complex.I))
  let g : ℤ → ℤ → w.Completionˣ := fun a b ↦
    if h : ∃ u : w.Completionˣ, extensionEmbedding w u.val = c a b then h.choose else 1
  let S : Finset ℤ := {-1, 0, 1}
  refine ⟨(S ×ˢ S).image fun p ↦ g p.1 p.2, (Finset.card_image_le).trans (by decide), ?_⟩
  rintro x ⟨u, ⟨z, hz1, hz2, hz3⟩, v, hv, rfl⟩
  rw [Set.mem_inv] at hv
  obtain ⟨z', hz1', hz2', hz3'⟩ := hv
  let d := z + -z'
  have hre : |d.re| < 2 * r := by
    simp only [d, Complex.add_re, Complex.neg_re]
    calc |z.re + -z'.re| ≤ |z.re| + |-z'.re| := abs_add_le _ _
      _ < 2 * r := by rw [abs_neg]; linarith
  have him : |d.im| < 2 * r := by
    simp only [d, Complex.add_im, Complex.neg_im]
    calc |z.im + -z'.im| ≤ |z.im| + |-z'.im| := abs_add_le _ _
      _ < 2 * r := by rw [abs_neg]; linarith
  obtain ⟨ha1, haS, -⟩ := roundIndividualShells_spec hre
  obtain ⟨hb1, hbS, hb0⟩ := roundIndividualShells_spec him
  set a := roundIndividualShells r d.re
  set b := roundIndividualShells r d.im
  have hex : ∃ u₀ : w.Completionˣ, extensionEmbedding w u₀.val = c a b := by
    have hrange : c a b ∈ range (extensionEmbedding w) := by
      by_cases hb : b = 0
      · have hc : c a b = ((Real.exp (r * a) : ℝ) : ℂ) := by
          simp only [c, hb, Int.cast_zero, zero_mul, add_zero, Complex.ofReal_exp]
          push_cast
          ring_nf
        rw [hc]
        exact ofReal_mem_range_ext_individualShells w _
      · have hd : d.im ≠ 0 := hb0 hb
        have hw : ¬ w.IsReal := by
          intro hw
          apply hd
          have h1 := im_eq_zero_of_isReal_individualShells hw hr1 hz2 hz3
          have h2 := im_eq_zero_of_isReal_individualShells hw hr1 hz2' hz3'
          simp [d, h1, h2]
        exact surjective_extensionEmbedding_of_isComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp hw) _
    obtain ⟨y, hy⟩ := hrange
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact Complex.exp_ne_zero (r * (a + b * Complex.I)) (by simpa [c] using hy.symm)
    exact ⟨Units.mk0 y hy0, hy⟩
  have hg : extensionEmbedding w (g a b).val = c a b := by
    simp only [g, hex, ↓reduceDIte]
    exact hex.choose_spec
  refine mem_biUnion (x := g a b) (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨haS, hbS⟩, rfl⟩)) ?_
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨d - r * (a + b * Complex.I), ?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg, mul_comm] using ha1
  · simpa [sub_eq_add_neg, mul_comm] using hb1
  · have hv' : extensionEmbedding w v.val = Complex.exp (-z') := by
      rw [Complex.exp_neg, ← hz3', Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
    have hginv : extensionEmbedding w ((g a b)⁻¹ : w.Completionˣ).val = (c a b)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hg]
    rw [smul_eq_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, hginv, hz3, hv']
    simp only [c, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    simp only [d]
    ring

/-- The products over the infinite places of the exponential boxes. -/
private def archBoxPiIndividualShells (r : ℝ) : Set ((w : InfinitePlace F) → w.Completionˣ) :=
  Set.pi univ fun w ↦ archBoxIndividualShells w r

/-- The product boxes are open, relatively compact and symmetric neighbourhoods of
the identity, with difference sets covered by a bounded number of translates. -/
private theorem archBoxPi_props_individualShells {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (1 : (w : InfinitePlace F) → w.Completionˣ) ∈ archBoxPiIndividualShells r ∧
      IsOpen (archBoxPiIndividualShells (F := F) r) ∧
      IsCompact (closure (archBoxPiIndividualShells (F := F) r)) ∧
      (archBoxPiIndividualShells (F := F) r)⁻¹ = archBoxPiIndividualShells r ∧
      ∃ T : Finset ((w : InfinitePlace F) → w.Completionˣ),
        T.card ≤ 9 ^ Fintype.card (InfinitePlace F) ∧
        archBoxPiIndividualShells r * (archBoxPiIndividualShells r)⁻¹ ⊆
          ⋃ g ∈ T, g • archBoxPiIndividualShells (F := F) r := by
  classical
  refine ⟨fun w _ ↦ one_mem_archBox_individualShells w hr,
    isOpen_set_pi finite_univ fun w _ ↦ isOpen_archBox_individualShells w r, ?_, ?_, ?_⟩
  · rw [archBoxPiIndividualShells, closure_pi_set]
    exact isCompact_univ_pi fun w ↦ isCompact_closure_archBox_individualShells w r
  · ext x
    simp only [archBoxPiIndividualShells, Set.mem_inv, Set.mem_pi, mem_univ, true_imp_iff,
      Pi.inv_apply]
    refine forall_congr' fun w ↦ ?_
    rw [← Set.mem_inv, inv_archBox_individualShells]
  · choose T hT hcov using fun w : InfinitePlace F ↦ archBox_cover_individualShells w hr1
    refine ⟨Fintype.piFinset T, ?_, ?_⟩
    · rw [Fintype.card_piFinset]
      calc ∏ w, (T w).card ≤ 9 ^ (Finset.univ : Finset (InfinitePlace F)).card :=
          Finset.prod_le_pow_card _ _ _ fun w _ ↦ hT w
        _ = 9 ^ Fintype.card (InfinitePlace F) := by rw [Finset.card_univ]
    · rintro x ⟨u, hu, v, hv, rfl⟩
      have hx (w : InfinitePlace F) : (u * v) w ∈
          ⋃ g ∈ T w, g • archBoxIndividualShells w r :=
        hcov w ⟨u w, hu w (mem_univ w), v w, by simpa using hv w (mem_univ w), rfl⟩
      choose g hg hgx using fun w ↦ mem_iUnion₂.mp (hx w)
      refine mem_biUnion (x := g) (Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hg)) ?_
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      intro w _
      have := hgx w
      rw [Set.mem_smul_set_iff_inv_smul_mem] at this
      simpa using this

/-- Small product boxes lie in any neighbourhood of the identity. -/
private theorem exists_archBoxPi_subset_individualShells
    {W : Set ((w : InfinitePlace F) → w.Completionˣ)} (hW : W ∈ 𝓝 1) :
    ∃ ε > 0, ∀ r ≤ ε, archBoxPiIndividualShells r ⊆ W := by
  classical
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, -, t, ht, htW⟩ := hW
  choose ε hε hεt using fun w ↦ exists_archBox_subset_individualShells w (ht w)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty ε,
    (Finset.lt_inf'_iff _).mpr fun w _ ↦ hε w, fun r hr x hx ↦ htW fun w _ ↦ ?_⟩
  exact hεt w r (hr.trans (Finset.inf'_le _ (Finset.mem_univ w))) (hx w (mem_univ w))

end ArchBoxes


section FiniteIdeles

variable {F : Type*} [Field F] [NumberField F]

local notation "Rf𝔽" => Πʳ v : HeightOneSpectrum (𝓞 F),
  [(v.adicCompletion F)ˣ, (v.adicCompletionIntegers F).units]

/-- The finite ideles have a decreasing sequence of compact open subgroups that is
cofinal in the neighbourhoods of the identity. -/
private theorem exists_finite_openSubgroups_individualShells
    (hR : SecondCountableTopology Rf𝔽) :
    ∃ K : ℕ → OpenSubgroup Rf𝔽, Antitone (fun k ↦ (K k : Set Rf𝔽)) ∧
      (∀ k, IsCompact (K k : Set Rf𝔽)) ∧ ∀ W ∈ 𝓝 (1 : Rf𝔽), ∃ k, (K k : Set Rf𝔽) ⊆ W := by
  have hOpen (v : HeightOneSpectrum (𝓞 F)) :
      IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    Valued.isOpen_valuationSubring _
  let hUnits : Fact (∀ v : HeightOneSpectrum (𝓞 F), IsOpen
      ((v.adicCompletionIntegers F).units : Set (v.adicCompletion F)ˣ)) :=
    ⟨fun v ↦ Submonoid.isOpen_units (hOpen v)⟩
  let _ (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (v.adicCompletion F) :=
    locallyCompactSpace_adicCompletion v
  let _ (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (v.adicCompletion F)ˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := v.adicCompletion F)).locallyCompactSpace
  have hCompact (v : HeightOneSpectrum (𝓞 F)) : IsCompact
      ((v.adicCompletionIntegers F).units : Set (v.adicCompletion F)ˣ) := by
    let := Valued.toNontriviallyNormedField (v.adicCompletion F) _
    have : ProperSpace (v.adicCompletion F) :=
      .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
    apply Submonoid.units_isCompact
    change IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F))
    convert isCompact_closedBall (0 : v.adicCompletion F) 1 using 1
    ext x
    simp only [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
      Metric.mem_closedBall, dist_zero_right, Valued.toNormedField.norm_le_one_iff]
  let R := Πʳ v : HeightOneSpectrum (𝓞 F),
    [(v.adicCompletion F)ˣ, (v.adicCompletionIntegers F).units]
  let _ : LocallyCompactSpace R :=
    RestrictedProduct.locallyCompactSpace_of_group _ (.of_forall hCompact)
  let _ (v : HeightOneSpectrum (𝓞 F)) : TotallyDisconnectedSpace (v.adicCompletion F)ˣ :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let _ : TotallyDisconnectedSpace R :=
    ⟨isTotallyDisconnected_of_image (RestrictedProduct.continuous_coe).continuousOn
      DFunLike.coe_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let _ : MeasurableSpace R := borel _
  let _ : BorelSpace R := ⟨rfl⟩
  obtain ⟨K, hK, hKc⟩ := exists_isDDoublePrimeSequence_of_totallyDisconnected
    (MeasureTheory.Measure.haar : Measure R)
  exact ⟨K, hK.1.1.2.1, fun k ↦ (hKc k).1, hK.1.2⟩

end FiniteIdeles


section IdeleDPrime

variable {F : Type*} [Field F] [NumberField F]

local notation "I𝔽" => IdeleGroup (𝓞 F) F

/-- The ideles have a D′-sequence of open, relatively compact, symmetric
neighbourhoods of the identity, for every Haar measure: products of exponential boxes at the
infinite places and compact open subgroups at the finite places. -/
private theorem exists_idele_dPrimeSequence_individualShells [MeasurableSpace I𝔽]
    [BorelSpace I𝔽] [SecondCountableTopology I𝔽] (μ : Measure I𝔽) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set I𝔽, IsDPrimeSequence μ U ∧
      ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ (U n)⁻¹ = U n := by
  obtain ⟨-, -, htop, ⟨e, -⟩, -, -⟩ := ideleGroup_topology F
  let A := (v : InfinitePlace F) → v.Completionˣ
  let R := Πʳ v : HeightOneSpectrum (𝓞 F),
    [(v.adicCompletion F)ˣ, (v.adicCompletionIntegers F).units]
  have hAR : SecondCountableTopology (A × R) :=
    e.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have hR : SecondCountableTopology R :=
    (isEmbedding_prodMkRight (1 : A)).secondCountableTopology
  obtain ⟨K, hKanti, hKc, hKcof⟩ := exists_finite_openSubgroups_individualShells hR
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hr0 (n : ℕ) : 0 < r n := by positivity
  have hr1 (n : ℕ) : r n ≤ 1 := by
    simp only [r]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hranti : Antitone r := fun m n hmn ↦ by
    simp only [r]
    gcongr
  let U : ℕ → Set I𝔽 := fun n ↦
    e ⁻¹' (archBoxPiIndividualShells (F := F) (r n) ×ˢ (K n : Set R))
  have hV (n : ℕ) := archBoxPi_props_individualShells (F := F) (hr0 n) (hr1 n)
  have h1 (n : ℕ) : (1 : I𝔽) ∈ U n := by
    show e 1 ∈ archBoxPiIndividualShells (F := F) (r n) ×ˢ (K n : Set R)
    rw [map_one]
    exact ⟨(hV n).1, (K n).one_mem⟩
  have hopen (n : ℕ) : IsOpen (U n) :=
    ((hV n).2.1.prod (K n).isOpen).preimage e.continuous
  have hcpt (n : ℕ) : IsCompact (closure (U n)) := by
    have hX : IsCompact (closure (archBoxPiIndividualShells (F := F) (r n)) ×ˢ (K n : Set R)) :=
      (hV n).2.2.1.prod (hKc n)
    have hpre : IsCompact
        (e ⁻¹' (closure (archBoxPiIndividualShells (F := F) (r n)) ×ˢ (K n : Set R))) :=
      e.toHomeomorph.isCompact_preimage.mpr hX
    refine hpre.of_isClosed_subset isClosed_closure (closure_minimal ?_
      ((isClosed_closure.prod (hKc n).isClosed).preimage e.continuous))
    exact preimage_mono (prod_mono subset_closure le_rfl)
  have hinv (n : ℕ) : (U n)⁻¹ = U n := by
    ext x
    simp only [U, Set.mem_inv, Set.mem_preimage, map_inv, Set.mem_prod, Prod.fst_inv,
      Prod.snd_inv]
    refine and_congr ?_ ?_
    · rw [← Set.mem_inv, (hV n).2.2.2.1]
    · exact inv_mem_iff
  have hanti : Antitone U := fun m n hmn ↦ by
    refine preimage_mono (prod_mono ?_ (hKanti hmn))
    exact fun x hx w _ ↦ archBox_mono_individualShells w (hranti hmn) (hx w (mem_univ w))
  have hcof : ∀ W ∈ 𝓝 (1 : I𝔽), ∃ k, U k ⊆ W := by
    intro W hW
    have hW' : e.symm ⁻¹' W ∈ 𝓝 ((1 : A), (1 : R)) := by
      apply e.symm.continuous.continuousAt.preimage_mem_nhds
      have he1 : e.symm.toHomeomorph ((1 : A), (1 : R)) = 1 := map_one e.symm
      rw [he1]
      exact hW
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hW'
    obtain ⟨ε, hε, hεu⟩ := exists_archBoxPi_subset_individualShells (F := F) hu
    obtain ⟨k, hk⟩ := hKcof v hv
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ⟨max k m, fun x hx ↦ ?_⟩
    have hrm : r (max k m) ≤ ε := by
      simp only [r]
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hm
      have : (m : ℝ) ≤ (max k m : ℕ) := by exact_mod_cast le_max_right k m
      nlinarith
    have hx' := huv ⟨hεu _ hrm hx.1, hk (hKanti (le_max_left k m) hx.2)⟩
    simpa using hx'
  refine ⟨U, isDPrimeSequence_of_covering_individualShells μ h1 hopen hcpt hanti hcof
    (9 ^ Fintype.card (InfinitePlace F)) fun n ↦ ?_, fun n ↦ ⟨hopen n, hcpt n, hinv n⟩⟩
  classical
  obtain ⟨T, hT, hcov⟩ := (hV n).2.2.2.2
  refine ⟨T.image fun g ↦ e.symm (g, 1), (Finset.card_image_le).trans hT, ?_⟩
  rintro x ⟨y, hy, z, hz, rfl⟩
  rw [Set.mem_inv] at hz
  have hz' : e z ∈ (archBoxPiIndividualShells (F := F) (r n))⁻¹ ×ˢ (K n : Set R) := by
    have := hz
    simp only [U, Set.mem_preimage, map_inv, Set.mem_prod, Prod.fst_inv, Prod.snd_inv] at this
    exact ⟨this.1, by simpa using this.2⟩
  obtain ⟨g, hg, hgx⟩ := mem_iUnion₂.mp (hcov ⟨(e y).1, hy.1, (e z).1, hz'.1, rfl⟩)
  refine mem_biUnion (x := e.symm (g, 1)) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg)) ?_
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hgx ⊢
  show e ((e.symm (g, 1))⁻¹ * (y * z)) ∈
    archBoxPiIndividualShells (F := F) (r n) ×ˢ (K n : Set R)
  rw [map_mul, map_inv, map_mul, e.apply_symm_apply]
  exact ⟨by simpa using hgx, by simpa using (K n).mul_mem hy.2 hz'.2⟩

end IdeleDPrime


section ClassReps

variable {F : Type*} [Field F] [NumberField F]

local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "V" => HeightOneSpectrum (𝓞 F)

/-- The local ideal class is multiplicative. -/
private theorem localIdealClass_mul_individualShells (v : V) (x y : (v.adicCompletion F)ˣ) :
    localIdealClass F v (x * y) = localIdealClass F v x * localIdealClass F v y := by
  have hx : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hy : Valued.v y.val ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
  simp only [localIdealClass, Units.val_mul, map_mul, WithZero.log_mul hx hy, neg_add,
    zpow_add]

/-- The ideal class of ideles as a homomorphism. -/
private def ideleIdealClassHomIndividualShells : I𝔽 →* CommRing.Pic (𝓞 F) where
  toFun := ideleIdealClass F
  map_one' := by
    unfold ideleIdealClass
    simp only [map_one]
    exact finprod_eq_one_of_forall_eq_one fun v ↦
      (localIdealClass_normalization F v 1).1 (one_mem _)
  map_mul' g h := by
    unfold ideleIdealClass
    simp only [map_mul, localIdealClass_mul_individualShells]
    exact finprod_mul_distrib (ideleIdealClass_finite_support F g)
      (ideleIdealClass_finite_support F h)

/-- An idele supported at a place of `S` is a unit outside `S`. -/
private theorem ofAdicCompletion_mem_sLocal_individualShells {S : Finset V} {v : V}
    (hv : v ∈ S) (x : (v.adicCompletion F)ˣ) :
    IdeleGroup.ofAdicCompletion (𝓞 F) F v x ∈ sLocalDivisorialStratum F S := by
  classical
  intro w hw
  have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
  have h1 : (IdeleGroup.ofAdicCompletion (𝓞 F) F v x).val.2 w = 1 :=
    Pi.mulSingle_eq_of_ne (M := fun w : V ↦ w.adicCompletion F) hne x.val
  rw [h1, map_one]

/-- The canonical norm section is a unit at every finite place. -/
private theorem canonicalIdeleNormSection_mem_sLocal_individualShells (S : Finset V)
    (t : NNRealˣ) : canonicalIdeleNormSection F t ∈ sLocalDivisorialStratum F S := by
  intro v _
  rw [canonicalIdeleNormSection_finite]
  exact map_one _

/-- The canonical norm section has trivial ideal class. -/
private theorem ideleIdealClass_canonicalIdeleNormSection_individualShells (t : NNRealˣ) :
    ideleIdealClass F (canonicalIdeleNormSection F t) = 1 := by
  unfold ideleIdealClass
  refine finprod_eq_one_of_forall_eq_one fun v ↦ (localIdealClass_normalization F v _).1 ?_
  rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
  change Valued.v ((canonicalIdeleNormSection F t).val.2 v) = 1
  rw [canonicalIdeleNormSection_finite]
  exact map_one _

/-- When the `S`-integers have trivial Picard group, every ideal class has a norm-one idele
representative that is a unit outside `S`, the trivial class being represented by one. -/
private theorem exists_sLocal_classRepresentatives_individualShells (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) :
    ∃ r : CommRing.Pic (𝓞 F) → (ideleNorm F).ker, r 1 = 1 ∧
      (∀ c, ideleIdealClass F (r c).val = c) ∧ ∀ c, (r c).val ∈ sLocalDivisorialStratum F S := by
  classical
  obtain ⟨e, he⟩ := (picard_uniformization F S).2.2.1 S hPic
  have hsurj (c : CommRing.Pic (𝓞 F)) : ∃ x : (v : S) → (v.val.adicCompletion F)ˣ,
      ∏ v, localIdealClass F v.val (x v) = c := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (e.symm c)
    choose x hx using fun v ↦ QuotientGroup.mk_surjective (y v)
    refine ⟨x, ?_⟩
    rw [← he x]
    have hy' : (fun v ↦ (QuotientGroup.mk (x v) : _)) = y := funext hx
    rw [hy', hy, e.apply_symm_apply]
  choose x hx using hsurj
  let cls := ideleIdealClassHomIndividualShells (F := F)
  let g (c : CommRing.Pic (𝓞 F)) : I𝔽 := ∏ v : S, IdeleGroup.ofAdicCompletion (𝓞 F) F v.val (x c v)
  have hg (c : CommRing.Pic (𝓞 F)) : ideleIdealClass F (g c) = c := by
    change cls (g c) = c
    rw [map_prod]
    simp only [cls, ideleIdealClassHomIndividualShells, MonoidHom.coe_mk, OneHom.coe_mk,
      ideleIdealClass_ofAdicCompletion]
    exact hx c
  have hgS (c : CommRing.Pic (𝓞 F)) : g c ∈ sLocalDivisorialStratum F S := by
    rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion]
    refine (integralIdeleInsertion F S).range.prod_mem fun v _ ↦ ?_
    have h := ofAdicCompletion_mem_sLocal_individualShells (F := F) v.property (x c v)
    rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion] at h
    exact h
  let r₀ (c : CommRing.Pic (𝓞 F)) : (ideleNorm F).ker :=
    ⟨g c * (canonicalIdeleNormSection F (ideleNorm F (g c)))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, canonicalIdeleNormSection_rightInverse F,
        mul_inv_cancel]⟩
  have hr₀ (c : CommRing.Pic (𝓞 F)) : ideleIdealClass F (r₀ c).val = c := by
    change cls (g c * (canonicalIdeleNormSection F (ideleNorm F (g c)))⁻¹) = c
    rw [map_mul, map_inv]
    change ideleIdealClass F (g c) * (ideleIdealClass F (canonicalIdeleNormSection F _))⁻¹ = c
    rw [hg, ideleIdealClass_canonicalIdeleNormSection_individualShells, inv_one, mul_one]
  have hr₀S (c : CommRing.Pic (𝓞 F)) : (r₀ c).val ∈ sLocalDivisorialStratum F S := by
    have h1 := hgS c
    have h2 := canonicalIdeleNormSection_mem_sLocal_individualShells (F := F) S
      (ideleNorm F (g c))
    rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion] at h1 h2 ⊢
    exact (integralIdeleInsertion F S).range.mul_mem h1
      ((integralIdeleInsertion F S).range.inv_mem h2)
  refine ⟨Function.update r₀ 1 1, Function.update_self .., fun c ↦ ?_, fun c ↦ ?_⟩
  · by_cases hc : c = 1
    · subst c
      rw [Function.update_self]
      exact (ideleIdealClassHomIndividualShells (F := F)).map_one
    · rw [Function.update_of_ne hc]
      exact hr₀ c
  · by_cases hc : c = 1
    · subst c
      rw [Function.update_self]
      intro v _
      exact map_one _
    · rw [Function.update_of_ne hc]
      exact hr₀S c

end ClassReps


section FundDomain

variable {F : Type*} [Field F] [NumberField F]

local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "N₁" => (ideleNorm F).ker
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "τ₀" => canonicalIdeleNormSection F
local notation "prin" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "atInf" => Units.map (RingHom.toMonoidHom
  (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))
local notation "intUnits" => (Units.map (integralAdelesOutside F ∅).subtype.toMonoidHom).range

/-- The retraction of the ideles onto the norm-one ideles along the canonical section. -/
private def normOneRetractIndividualShells (x : I𝔽) : N₁ :=
  ⟨x * (τ₀ (ideleNorm F x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, canonicalIdeleNormSection_rightInverse F,
      mul_inv_cancel]⟩

local notation "ρ" => normOneRetractIndividualShells (F := F)

/-- The norm-one retraction is continuous. -/
private theorem continuous_normOneRetract_individualShells : Continuous ρ :=
  (continuous_id.mul ((canonicalIdeleNormSection_continuous F).comp
    (ideleGroup_topology F).2.2.2.2.1).inv).subtype_mk _

/-- The norm-one retraction commutes with multiplication by norm-one ideles. -/
private theorem normOneRetract_mul_individualShells (h x : I𝔽) (hh : ideleNorm F h = 1) :
    ρ (h * x) = ⟨h, hh⟩ * ρ x := by
  apply Subtype.ext
  change h * x * (τ₀ (ideleNorm F (h * x)))⁻¹ = h * (x * (τ₀ (ideleNorm F x))⁻¹)
  rw [map_mul, hh, one_mul, mul_assoc]

/-- The norm-one retraction fixes the identity. -/
private theorem normOneRetract_one_individualShells : ρ 1 = 1 := by
  apply Subtype.ext
  change 1 * (τ₀ (ideleNorm F 1))⁻¹ = 1
  rw [map_one, map_one, inv_one, one_mul]

/-- An idele is its norm-one retraction times the section at its norm. -/
private theorem normOneRetract_spec_individualShells (x : I𝔽) :
    x = (ρ x).val * τ₀ (ideleNorm F x) := by
  change x = x * (τ₀ (ideleNorm F x))⁻¹ * τ₀ (ideleNorm F x)
  rw [inv_mul_cancel_right]

/-- The integral units are the ideles that are units at every finite place. -/
private theorem intUnits_eq_sLocal_individualShells :
    ((intUnits : Subgroup I𝔽) : Set I𝔽) = sLocalDivisorialStratum F ∅ := by
  ext g
  rw [SetLike.mem_coe, mem_integralIdeleRange_iff]
  exact ⟨fun h v _ ↦ h v, fun h v ↦ h v (Finset.notMem_empty v)⟩

/-- The `S`-local stratum is open and closed. -/
private theorem isClopen_sLocal_individualShells (S : Finset V) :
    IsClopen (sLocalDivisorialStratum F S) := by
  let U := (integralIdeleInsertion F S).range
  have hU : IsOpen (U : Set I𝔽) := (integralIdeleInsertion_isOpenEmbedding F S).isOpen_range
  rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion]
  exact ⟨U.isClosed_of_isOpen hU, hU⟩

/-- The archimedean projection of a norm-one integral idele has norm one (copied from the
private `atInfinity_mem_ker_of_integral` of `AppA_AlgebraicNT/Sec5a`). -/
private theorem atInf_mem_ker_individualShells (g : N₁) (hg : g.val ∈ intUnits) :
    atInf g.val ∈ (infiniteIdeleNorm F).ker := by
  classical
  have hfin (v : V) : ‖g.val.val.2 v‖ = 1 := by
    obtain ⟨u, hu⟩ := hg
    let eval := (RestrictedProduct.evalRingHom
      (fun w : HeightOneSpectrum (𝓞 F) ↦ w.adicCompletion F) v).comp
        (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    have hmem (a : integralAdelesOutside F ∅) : eval a.val ∈ v.adicCompletionIntegers F := by
      have ha := a.property
      simp only [integralAdelesOutside, Subring.mem_iInf, Finset.notMem_empty, not_false_eq_true,
        true_implies] at ha
      exact ha v
    apply Valued.toNormedField.norm_eq_one_iff.mpr
    apply (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (a := Units.map eval.toMonoidHom g.val)).mp
    rw [← hu]
    exact ⟨hmem u.val, hmem u.inv⟩
  let x := Units.map (MonoidHom.inl (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    (atInf g.val)
  have hxfin (v : V) : x.val.2 v = 1 := rfl
  change infiniteIdeleNorm F (atInf g.val) = 1
  rw [infiniteIdeleNorm_eq_global]
  change ideleNorm F x = 1
  apply Units.ext
  apply NNReal.coe_injective
  have hxinf : x.val.1 = g.val.val.1 := rfl
  rw [((ideleNorm_spec F).1 x).2, hxinf]
  simp only [hxfin, norm_one, finprod_one, mul_one, Units.val_one, NNReal.coe_one]
  have h := ((ideleNorm_spec F).1 g.val).2
  rw [show ideleNorm F g.val = 1 from g.prop] at h
  simpa only [hfin, finprod_one, mul_one, Units.val_one, NNReal.coe_one] using h.symm

/-- The logarithms of the archimedean components at the places other than `w₀`. -/
private def logCoordIndividualShells (x : I𝔽) : logSpace F :=
  fun w ↦ infiniteIdeleLog F (atInf x) w.val

/-- The logarithmic coordinates are continuous. -/
private theorem continuous_logCoord_individualShells :
    Continuous (logCoordIndividualShells (F := F)) := by
  have h : Continuous fun x : I𝔽 ↦ infiniteIdeleLog F (atInf x) :=
    (infiniteIdeleLog_continuous F).comp (Continuous.units_map _ continuous_fst)
  exact continuous_pi fun w ↦ (continuous_apply w.val).comp h

/-- The logarithmic coordinates are additive. -/
private theorem logCoord_mul_individualShells (x y : I𝔽) :
    logCoordIndividualShells (x * y) = logCoordIndividualShells x + logCoordIndividualShells y := by
  funext w
  simp only [logCoordIndividualShells, map_mul, infiniteIdeleLog_mul, Pi.add_apply]

/-- The basis of the logarithmic space given by the chosen units. -/
private def regBasisIndividualShells
    (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))) :
    Module.Basis (Fin (Units.rank F)) ℝ (logSpace F) :=
  Module.Basis.ofZLatticeBasis (E := logSpace F) ℝ (Units.unitLattice F)
    (b.map (Units.logEmbeddingEquiv F))

/-- The centred coordinates of the regulator parallelotope. -/
private def regCoordIndividualShells
    (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (i : Fin (Units.rank F)) (y : logSpace F) : ℝ :=
  (regBasisIndividualShells b).equivFun
    (∑ j, (1 / 2 : ℝ) • regBasisIndividualShells b j + y) i

/-- The centred coordinates are continuous. -/
private theorem continuous_regCoord_individualShells
    (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (i : Fin (Units.rank F)) : Continuous (regCoordIndividualShells b i) :=
  (continuous_apply i).comp
    ((regBasisIndividualShells b).equivFun.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_const.add continuous_id))

/-- The centred regulator parallelotope in centred coordinates. -/
private theorem mem_centeredRegulatorParallelotope_iff_individualShells
    (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (y : logSpace F) :
    y ∈ centeredRegulatorParallelotope F b ↔ ∀ i, regCoordIndividualShells b i y ∈ Ico 0 1 := by
  have hB (j : Fin (Units.rank F)) :
      Units.logEmbeddingQuot F (b j) = regBasisIndividualShells b j := by
    rw [regBasisIndividualShells, Module.Basis.ofZLatticeBasis_apply]
    rfl
  simp only [centeredRegulatorParallelotope, hB]
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
  change _ ∈ ZSpan.fundamentalDomain (regBasisIndividualShells b) ↔ _
  rw [ZSpan.mem_fundamentalDomain]
  rfl

/-- Translating by a basis vector shifts the corresponding centred coordinate. -/
private theorem regCoord_add_basis_individualShells
    (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (i : Fin (Units.rank F)) (t : ℝ) (y : logSpace F) :
    regCoordIndividualShells b i (t • regBasisIndividualShells b i + y) =
      t + regCoordIndividualShells b i y := by
  classical
  simp only [regCoordIndividualShells, add_left_comm _ (t • _), map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, Module.Basis.equivFun_self, ↓reduceIte, smul_eq_mul, mul_one]

/-- The origin has centred coordinates one half. -/
private theorem regCoord_zero_individualShells
    (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (i : Fin (Units.rank F)) : regCoordIndividualShells b i 0 = 1 / 2 := by
  simp only [regCoordIndividualShells, add_zero, Module.Basis.equivFun_apply,
    (regBasisIndividualShells b).repr_sum_self]

/-- The archimedean coordinate read at the chosen place. -/
private def placeCoordIndividualShells (v₀ : InfinitePlace F) (x : I𝔽) : ℂ :=
  extensionEmbedding v₀ (x.val.1 v₀)

/-- The coordinate at the chosen place is continuous. -/
private theorem continuous_placeCoord_individualShells (v₀ : InfinitePlace F) :
    Continuous (placeCoordIndividualShells (F := F) v₀) :=
  (isometry_extensionEmbedding v₀).continuous.comp
    ((continuous_apply v₀).comp (continuous_fst.comp Units.continuous_val))

/-- The coordinate at the chosen place of an idele is nonzero. -/
private theorem placeCoord_ne_zero_individualShells (v₀ : InfinitePlace F) (x : I𝔽) :
    placeCoordIndividualShells v₀ x ≠ 0 := by
  have h := (Units.map (RingHom.toMonoidHom (Pi.evalRingHom InfinitePlace.Completion v₀))
    (atInf x)).ne_zero
  simpa [placeCoordIndividualShells] using h

/-- Membership in the centred integral domain of §A.5.2 through the coordinates. -/
private theorem mem_centeredIntegralIdeleDomain_iff_individualShells
    (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
    (v₀ : InfinitePlace F) (g : N₁) :
    g ∈ centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl ↔
      g.val ∈ intUnits ∧ logCoordIndividualShells g.val ∈ centeredRegulatorParallelotope F b ∧
        (placeCoordIndividualShells v₀ g.val).arg ∈
          Ico (-Real.pi / (Units.torsionOrder F : ℝ)) (Real.pi / (Units.torsionOrder F : ℝ)) := by
  constructor
  · rintro ⟨h1, y, ⟨h2, h3⟩, hy⟩
    have hy' : y.val = atInf g.val := hy
    refine ⟨h1, ?_, ?_⟩
    · have : logCoordIndividualShells g.val = fun w ↦ infiniteIdeleLog F y.val w.val := by
        funext w
        rw [logCoordIndividualShells, hy']
      rw [this]
      exact h2
    · have : placeCoordIndividualShells v₀ g.val =
          (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) (extensionEmbedding v₀
            (Units.map (RingHom.toMonoidHom (Pi.evalRingHom InfinitePlace.Completion v₀))
              y.val).val) := by
        rw [hy']
        rfl
      rw [this]
      exact h3
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨atInf g.val, atInf_mem_ker_individualShells g h1⟩, ⟨h2, h3⟩, rfl⟩


section Domain

variable (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
  (v₀ : InfinitePlace F)

/-- Every idele has exactly one principal translate whose norm-one retraction lies in the
union of the class translates of the centred integral domain. -/
private theorem existsUnique_smul_mem_domain_individualShells
    (r : CommRing.Pic (𝓞 F) → (ideleNorm F).ker) (hr₁ : r 1 = 1)
    (hr : ∀ c, ideleIdealClass F (r c).val = c) (x : IdeleGroup (𝓞 F) F) :
    ∃! a : IdeleGroup.principalSubgroup (𝓞 F) F,
      a • x ∈ normOneRetractIndividualShells ⁻¹'
        (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl) := by
  obtain ⟨ξ, hξ, huniq⟩ := centeredIntegralIdeleDomain_fundamental F b v₀ AlgEquiv.refl r hr₁ hr
    (normOneRetractIndividualShells x)
  have key (h : I𝔽) (hh : h ∈ H𝔽) : h * x ∈ normOneRetractIndividualShells ⁻¹'
      (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl) ↔
      h * (normOneRetractIndividualShells x).val ∈ (ideleNorm F).ker.subtype ''
        (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl) := by
    have hn : ideleNorm F h = 1 := (ideleNorm_spec F).2 hh
    rw [mem_preimage, normOneRetract_mul_individualShells h x hn]
    constructor
    · intro hm
      exact ⟨_, hm, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have : y = ⟨h, hn⟩ * normOneRetractIndividualShells x := Subtype.ext hyx
      rw [← this]
      exact hy
  have hmemξ : (prin ξ)⁻¹ ∈ IdeleGroup.principalSubgroup (𝓞 F) F :=
    (IdeleGroup.principalSubgroup (𝓞 F) F).inv_mem ⟨ξ, rfl⟩
  refine ⟨⟨(prin ξ)⁻¹, hmemξ⟩, (key _ hmemξ).mpr hξ, fun a ha ↦ ?_⟩
  · obtain ⟨η, hη⟩ := a.property
    have hmem := (key a.val a.property).mp ha
    have h2 : (prin η⁻¹)⁻¹ * (normOneRetractIndividualShells x).val ∈
        (ideleNorm F).ker.subtype ''
          (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl) := by
      rw [map_inv, inv_inv, hη]
      exact hmem
    have hηξ := huniq η⁻¹ h2
    apply Subtype.ext
    change a.val = (prin ξ)⁻¹
    rw [← hη, ← hηξ, map_inv, inv_inv]

/-- With class representatives that are units outside `S`, the domain lies in the
`S`-local stratum. -/
private theorem domain_subset_sLocal_individualShells (S : Finset V)
    (r : CommRing.Pic (𝓞 F) → (ideleNorm F).ker)
    (hrS : ∀ c, (r c).val ∈ sLocalDivisorialStratum F S) :
    normOneRetractIndividualShells ⁻¹'
        (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl) ⊆
      sLocalDivisorialStratum F S := by
  intro x hx
  obtain ⟨c, hc⟩ := mem_iUnion.mp hx
  obtain ⟨y, hy, hyx⟩ := hc
  have hyS : y.val ∈ sLocalDivisorialStratum F S := by
    have h := hy.1
    rw [← SetLike.mem_coe, intUnits_eq_sLocal_individualShells] at h
    exact fun v _ ↦ h v (Finset.notMem_empty v)
  have hρ : (normOneRetractIndividualShells x).val = (r c).val * y.val := by
    rw [← hyx]
    rfl
  have hτ : τ₀ (ideleNorm F x) ∈ sLocalDivisorialStratum F S := by
    intro v _
    rw [canonicalIdeleNormSection_finite]
    exact map_one _
  rw [normOneRetract_spec_individualShells x, hρ]
  have h1 := hrS c
  rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion] at h1 hyS hτ ⊢
  exact (integralIdeleInsertion F S).range.mul_mem
    ((integralIdeleInsertion F S).range.mul_mem h1 hyS) hτ

/-- The centred integral domain is a neighbourhood of the identity. -/
private theorem centeredIntegralIdeleDomain_mem_nhds_individualShells :
    centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl ∈ 𝓝 (1 : (ideleNorm F).ker) := by
  let a := Real.pi / (Units.torsionOrder F : ℝ)
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast Units.torsionOrder_pos F)
  have h1 : {g : (ideleNorm F).ker | g.val ∈ intUnits} ∈ 𝓝 1 := by
    refine IsOpen.mem_nhds ?_ ?_
    · have : {g : (ideleNorm F).ker | g.val ∈ intUnits} =
          Subtype.val ⁻¹' sLocalDivisorialStratum F ∅ := by
        ext g
        rw [mem_preimage, ← intUnits_eq_sLocal_individualShells]
        rfl
      rw [this]
      exact (isClopen_sLocal_individualShells ∅).isOpen.preimage continuous_subtype_val
    · exact (intUnits).one_mem
  have h2 : {g : (ideleNorm F).ker | ∀ i, regCoordIndividualShells b i
      (logCoordIndividualShells g.val) ∈ Ioo 0 1} ∈ 𝓝 1 := by
    refine IsOpen.mem_nhds ?_ ?_
    · have : {g : (ideleNorm F).ker | ∀ i, regCoordIndividualShells b i
          (logCoordIndividualShells g.val) ∈ Ioo 0 1} =
          (fun g : (ideleNorm F).ker ↦ fun i ↦ regCoordIndividualShells b i
            (logCoordIndividualShells g.val)) ⁻¹' Set.pi univ fun _ ↦ Ioo 0 1 := by
        ext g
        simp
      rw [this]
      exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage
        (continuous_pi fun i ↦ (continuous_regCoord_individualShells b i).comp
          (continuous_logCoord_individualShells.comp continuous_subtype_val))
    · intro i
      have hlog : logCoordIndividualShells ((1 : (ideleNorm F).ker) : I𝔽) = 0 := by
        funext w
        change (w.val.mult : ℝ) * Real.log ‖(1 : w.val.Completion)‖ = 0
        simp
      rw [hlog, regCoord_zero_individualShells]
      norm_num
  have h3 : {g : (ideleNorm F).ker | (placeCoordIndividualShells v₀ g.val).arg ∈ Ioo (-a) a} ∈
      𝓝 1 := by
    have hz1 : placeCoordIndividualShells v₀ ((1 : (ideleNorm F).ker) : I𝔽) = 1 := by
      exact map_one (extensionEmbedding v₀)
    have hc : ContinuousAt (fun g : (ideleNorm F).ker ↦
        (placeCoordIndividualShells v₀ g.val).arg) 1 :=
      (Complex.continuousAt_arg (by rw [hz1]; exact Complex.one_mem_slitPlane)).comp
        ((continuous_placeCoord_individualShells v₀).comp continuous_subtype_val).continuousAt
    refine hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
    change (placeCoordIndividualShells v₀ ((1 : (ideleNorm F).ker) : I𝔽)).arg ∈ Ioo (-a) a
    rw [hz1, Complex.arg_one]
    exact ⟨neg_lt_zero.mpr ha, ha⟩
  filter_upwards [h1, h2, h3] with g hg1 hg2 hg3
  refine (mem_centeredIntegralIdeleDomain_iff_individualShells b v₀ g).mpr ⟨hg1, ?_, ?_⟩
  · exact (mem_centeredRegulatorParallelotope_iff_individualShells b _).mpr
      fun i ↦ Ioo_subset_Ico_self (hg2 i)
  · rw [neg_div]
    exact Ioo_subset_Ico_self hg3

/-- The domain is a neighbourhood of the identity. -/
private theorem domain_mem_nhds_individualShells
    (r : CommRing.Pic (𝓞 F) → (ideleNorm F).ker) (hr₁ : r 1 = 1) :
    normOneRetractIndividualShells ⁻¹'
        (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl) ∈ 𝓝 (1 : I𝔽) := by
  apply continuous_normOneRetract_individualShells.continuousAt.preimage_mem_nhds
  rw [normOneRetract_one_individualShells]
  refine mem_of_superset (centeredIntegralIdeleDomain_mem_nhds_individualShells b v₀) ?_
  intro g hg
  exact mem_iUnion.mpr ⟨1, by rw [hr₁, one_smul]; exact hg⟩

end Domain

/-- A measurable set whose translates along a bounded family indexed by `[0, 1]` are pairwise
disjoint is null for every left-invariant measure finite on compacts. -/
private theorem measure_eq_zero_of_disjoint_translates_individualShells {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [SigmaCompactSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {A : Set G} (hA : MeasurableSet A) {K : Set G} (hK : IsCompact K) (g : ℝ → G)
    (hgK : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ K)
    (hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t → Disjoint (g s • A) (g t • A)) :
    μ A = 0 := by
  have hC (C : Set G) (hC : IsCompact C) : μ (A ∩ C) = 0 := by
    by_contra h0
    have hKC : μ (K * C) ≠ ⊤ := (hK.mul hC).measure_lt_top.ne
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h0 hKC
    let t : ℕ → ℝ := fun j ↦ (j : ℝ) / (N + 1)
    have hpos : (0 : ℝ) < N + 1 := by positivity
    have ht (j : ℕ) (hj : j ∈ Finset.range (N + 1)) : t j ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hpos]
      have : j < N + 1 := Finset.mem_range.mp hj
      exact_mod_cast this.le
    have hinj (i j : ℕ) (h : t i = t j) : i = j := by
      have : (i : ℝ) = j := by
        simpa [t, div_left_inj₀ hpos.ne'] using h
      exact_mod_cast this
    have hdisj' : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint
        (fun j ↦ g (t j) • (A ∩ C)) := by
      intro i hi j hj hij
      exact (hdisj _ (ht i hi) _ (ht j hj) fun h ↦ hij (hinj i j h)).mono
        (smul_set_mono inter_subset_left) (smul_set_mono inter_subset_left)
    have hU : μ (⋃ j ∈ Finset.range (N + 1), g (t j) • (A ∩ C)) = (N + 1) * μ (A ∩ C) := by
      rw [measure_biUnion_finset hdisj'
        (fun j _ ↦ (hA.inter hC.isClosed.measurableSet).const_smul _)]
      simp [measure_smul]
    have hsub : (⋃ j ∈ Finset.range (N + 1), g (t j) • (A ∩ C)) ⊆ K * C := by
      intro x hx
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Set.mul_mem_mul (hgK _ (ht j hj)) hy.2
    have hle : ((N : ℝ≥0∞) + 1) * μ (A ∩ C) ≤ μ (K * C) := hU ▸ measure_mono hsub
    have hlt : (N : ℝ≥0∞) * μ (A ∩ C) ≤ ((N : ℝ≥0∞) + 1) * μ (A ∩ C) := by gcongr; simp
    exact (lt_irrefl _) (hN.trans_le (hlt.trans hle))
  have hcov : A = ⋃ n, A ∩ compactCovering G n := by
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  rw [hcov]
  exact measure_iUnion_null fun n ↦ hC _ (isCompact_compactCovering G n)

/-- A number field has at least two roots of unity. -/
private theorem two_le_torsionOrder_individualShells : (2 : ℝ) ≤ Units.torsionOrder F := by
  obtain ⟨m, hm⟩ := Units.even_torsionOrder F
  have := Units.torsionOrder_pos F
  exact_mod_cast (by omega : 2 ≤ Units.torsionOrder F)

section Boundary

variable (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
  (v₀ : InfinitePlace F)

/-- The frontier of the centred integral domain lies on finitely many level sets of the
logarithmic coordinates and on one ray of the argument at the chosen place. -/
private theorem closure_diff_centeredIntegralIdeleDomain_subset_individualShells :
    closure (centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl) \
        centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl ⊆
      (⋃ i, {g : (ideleNorm F).ker |
        regCoordIndividualShells b i (logCoordIndividualShells g.val) = 1}) ∪
        {g : (ideleNorm F).ker | (placeCoordIndividualShells v₀ g.val).arg =
          Real.pi / (Units.torsionOrder F : ℝ)} := by
  set a := Real.pi / (Units.torsionOrder F : ℝ) with ha_def
  have hw2 := two_le_torsionOrder_individualShells (F := F)
  have ha0 : 0 < a := div_pos Real.pi_pos (by linarith)
  have ha2 : a ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hw2
  have hiff := mem_centeredIntegralIdeleDomain_iff_individualShells b v₀
  have hplace : Continuous fun g : (ideleNorm F).ker ↦ placeCoordIndividualShells v₀ g.val :=
    (continuous_placeCoord_individualShells v₀).comp continuous_subtype_val
  rintro g ⟨hgc, hgn⟩
  have h1 : g.val ∈ intUnits := by
    refine closure_minimal (t := {g : (ideleNorm F).ker | g.val ∈ intUnits})
      (fun g hg ↦ ((hiff g).mp hg).1) ?_ hgc
    have : {g : (ideleNorm F).ker | g.val ∈ intUnits} =
        Subtype.val ⁻¹' sLocalDivisorialStratum F ∅ := by
      ext g
      rw [mem_preimage, ← intUnits_eq_sLocal_individualShells]
      rfl
    rw [this]
    exact (isClopen_sLocal_individualShells ∅).isClosed.preimage continuous_subtype_val
  have h2 : ∀ i, regCoordIndividualShells b i (logCoordIndividualShells g.val) ∈ Icc 0 1 := by
    refine closure_minimal (s := centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl)
      (t := {g : (ideleNorm F).ker | ∀ i, regCoordIndividualShells b i
        (logCoordIndividualShells g.val) ∈ Icc 0 1})
      (fun g hg i ↦ Ico_subset_Icc_self
        ((mem_centeredRegulatorParallelotope_iff_individualShells b _).mp ((hiff g).mp hg).2.1 i))
      ?_ hgc
    have : {g : (ideleNorm F).ker | ∀ i, regCoordIndividualShells b i
        (logCoordIndividualShells g.val) ∈ Icc 0 1} =
        (fun g : (ideleNorm F).ker ↦ fun i ↦ regCoordIndividualShells b i
          (logCoordIndividualShells g.val)) ⁻¹' Set.pi univ fun _ ↦ Icc 0 1 := by
      ext g
      simp only [mem_ofPred_eq, mem_preimage, Set.mem_univ_pi]
    rw [this]
    exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
      (continuous_pi fun i ↦ (continuous_regCoord_individualShells b i).comp
        (continuous_logCoord_individualShells.comp continuous_subtype_val))
  have h3 : 0 ≤ (placeCoordIndividualShells v₀ g.val).re := by
    refine closure_minimal (s := centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl)
      (t := {g : (ideleNorm F).ker | 0 ≤ (placeCoordIndividualShells v₀ g.val).re})
      (fun g hg ↦ ?_) (isClosed_le continuous_const (Complex.continuous_re.comp hplace)) hgc
    have harg := ((hiff g).mp hg).2.2
    rw [neg_div] at harg
    refine Complex.abs_arg_le_pi_div_two_iff.mp (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [harg.1]
    · linarith [harg.2]
  by_cases hL : logCoordIndividualShells g.val ∈ centeredRegulatorParallelotope F b
  · right
    have hA : (placeCoordIndividualShells v₀ g.val).arg ∉
        Ico (-Real.pi / (Units.torsionOrder F : ℝ)) (Real.pi / (Units.torsionOrder F : ℝ)) :=
      fun hA ↦ hgn ((hiff g).mpr ⟨h1, hL, hA⟩)
    rw [neg_div, ← ha_def] at hA
    have hz0 := placeCoord_ne_zero_individualShells v₀ g.val
    by_cases hs : placeCoordIndividualShells v₀ g.val ∈ Complex.slitPlane
    · have hcont : ContinuousAt (fun g : (ideleNorm F).ker ↦
          (placeCoordIndividualShells v₀ g.val).arg) g :=
        have hc1 : ContinuousAt Complex.arg (placeCoordIndividualShells v₀ g.val) :=
          Complex.continuousAt_arg hs
        have hc2 : ContinuousAt (fun g : (ideleNorm F).ker ↦ placeCoordIndividualShells v₀ g.val)
            g := hplace.continuousAt
        ContinuousAt.comp (f := fun g : (ideleNorm F).ker ↦ placeCoordIndividualShells v₀ g.val)
          (x := g) hc1 hc2
      have hmem := mem_closure_image hcont hgc
      have hsub : (fun g : (ideleNorm F).ker ↦ (placeCoordIndividualShells v₀ g.val).arg) ''
          centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl ⊆ Ico (-a) a := by
        rintro _ ⟨g, hg, rfl⟩
        have := ((hiff g).mp hg).2.2
        rwa [neg_div] at this
      have hIcc := closure_mono hsub hmem
      rw [closure_Ico (by linarith)] at hIcc
      change _ = a
      by_contra hne
      exact hA ⟨hIcc.1, lt_of_le_of_ne hIcc.2 hne⟩
    · exfalso
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      exact hz0 (Complex.ext (le_antisymm hs.1 h3) hs.2)
  · left
    rw [mem_centeredRegulatorParallelotope_iff_individualShells, not_forall] at hL
    obtain ⟨i, hi⟩ := hL
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change _ = 1
    by_contra hne
    exact hi ⟨(h2 i).1, lt_of_le_of_ne (h2 i).2 hne⟩

end Boundary

/-- The norm of an archimedean idele is the exponential of the sum of its logarithms (copied
from the private `infiniteIdeleNorm_eq_exp_sum_log` of `AppA_AlgebraicNT/Sec5a`). -/
private theorem infiniteIdeleNorm_eq_exp_sum_log_individualShells (g : (InfiniteAdeleRing F)ˣ) :
    ((infiniteIdeleNorm F g).val : ℝ) = Real.exp (∑ v, infiniteIdeleLog F g v) := by
  simp only [infiniteIdeleNorm, MonoidHom.finsetProd_apply, Units.coe_prod, MonoidHom.pow_apply,
    NNReal.coe_prod]
  change (∏ v : InfinitePlace F, ‖g.val v‖ ^ v.mult) = _
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  have hne : g.val v ≠ 0 := (Units.map (Pi.evalRingHom InfinitePlace.Completion v).toMonoidHom
    g).ne_zero
  rw [infiniteIdeleLog, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hne)]

section NullBoundary

variable (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
  (v₀ : InfinitePlace F)

/-- The level set at the face of the regulator box of a centred logarithmic coordinate of
the norm-one retraction is Haar-null: archimedean ideles of norm one shift that coordinate. -/
private theorem measure_regCoord_level_individualShells [MeasurableSpace I𝔽] [BorelSpace I𝔽]
    [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    (μ : Measure I𝔽) [μ.IsHaarMeasure] (i : Fin (Units.rank F)) :
    μ (normOneRetractIndividualShells ⁻¹' {g : (ideleNorm F).ker |
      regCoordIndividualShells b i (logCoordIndividualShells g.val) = 1}) = 0 := by
  classical
  let B := regBasisIndividualShells b
  let ŷ : InfinitePlace F → ℝ := fun w ↦
    if h : w = w₀ then -∑ w' : {w : InfinitePlace F // w ≠ w₀}, B i w' else B i ⟨w, h⟩
  have hŷ (w : {w : InfinitePlace F // w ≠ w₀}) : ŷ w.val = B i w := by
    simp only [ŷ, w.property, ↓reduceDIte]
  have hsum : ∑ w, ŷ w = 0 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
    simp only [hŷ, ŷ, ↓reduceDIte, neg_add_cancel]
  let φ : (InfiniteAdeleRing F)ˣ →* I𝔽 :=
    Units.map (MonoidHom.inl (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  have hφc : Continuous φ := Continuous.units_map _ (continuous_id.prodMk continuous_const)
  have hφnorm (h : (InfiniteAdeleRing F)ˣ) (hh : ∑ v, infiniteIdeleLog F h v = 0) :
      ideleNorm F (φ h) = 1 := by
    rw [← infiniteIdeleNorm_eq_global]
    apply Units.ext
    apply NNReal.coe_injective
    rw [infiniteIdeleNorm_eq_exp_sum_log_individualShells, hh, Real.exp_zero]
    rfl
  choose hfun hspec using fun t : ℝ ↦ infiniteIdeleLog_surjective F (t • ŷ)
  let g : ℝ → I𝔽 := fun t ↦ φ (hfun t)
  have hgnorm (t : ℝ) : ideleNorm F (g t) = 1 := by
    refine hφnorm _ ?_
    rw [hspec]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_zero]
  have hglog (t : ℝ) : logCoordIndividualShells (g t) = t • B i := by
    funext w
    change infiniteIdeleLog F (hfun t) w.val = _
    rw [hspec, Pi.smul_apply, hŷ]
    rfl
  let Fc : I𝔽 → ℝ := fun x ↦
    regCoordIndividualShells b i (logCoordIndividualShells (normOneRetractIndividualShells x).val)
  have hFc : Continuous Fc := (continuous_regCoord_individualShells b i).comp
    (continuous_logCoord_individualShells.comp
      (continuous_subtype_val.comp continuous_normOneRetract_individualShells))
  have hval (t : ℝ) (x : I𝔽) : Fc (g t * x) = t + Fc x := by
    simp only [Fc]
    rw [normOneRetract_mul_individualShells _ _ (hgnorm t)]
    change regCoordIndividualShells b i
      (logCoordIndividualShells (g t * (normOneRetractIndividualShells x).val)) = _
    rw [logCoord_mul_individualShells, hglog, regCoord_add_basis_individualShells]
  have hAm : MeasurableSet (Fc ⁻¹' {1}) := (isClosed_singleton.preimage hFc).measurableSet
  have hmem (t : ℝ) (z : I𝔽) (hz : z ∈ g t • (Fc ⁻¹' {1})) : Fc z = t + 1 := by
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz
    have h := hval t ((g t)⁻¹ • z)
    rw [smul_eq_mul, mul_inv_cancel_left] at h
    rw [h]
    rw [mem_preimage, mem_singleton_iff, smul_eq_mul] at hz
    rw [hz]
  let K := φ '' (infiniteIdeleLog F ⁻¹' ((fun t : ℝ ↦ t • ŷ) '' Icc 0 1))
  have hK : IsCompact K :=
    ((infiniteIdeleLog_proper F).isCompact_preimage
      (isCompact_Icc.image (continuous_id.smul continuous_const))).image hφc
  change μ (Fc ⁻¹' {1}) = 0
  refine measure_eq_zero_of_disjoint_translates_individualShells μ hAm hK g
    (fun t ht ↦ ⟨hfun t, ⟨t, ht, (hspec t).symm⟩, rfl⟩) fun s _ t _ hst ↦ ?_
  rw [Set.disjoint_left]
  intro z hzs hzt
  have := (hmem s z hzs).symm.trans (hmem t z hzt)
  exact hst (by linarith)

/-- The ray of argument `a` at a complex place, read on the norm-one retraction, is Haar-null:
rotations at that place move it to disjoint rays. At a real place it is empty. -/
private theorem measure_placeArg_level_individualShells [MeasurableSpace I𝔽] [BorelSpace I𝔽]
    [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    (μ : Measure I𝔽) [μ.IsHaarMeasure] {a : ℝ} (ha0 : 0 < a) (haπ : a < Real.pi) :
    μ (normOneRetractIndividualShells ⁻¹' {g : (ideleNorm F).ker |
      (placeCoordIndividualShells v₀ g.val).arg = a}) = 0 := by
  classical
  by_cases hv : v₀.IsReal
  · have hempty : normOneRetractIndividualShells ⁻¹' {g : (ideleNorm F).ker |
        (placeCoordIndividualShells v₀ g.val).arg = a} = ∅ := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      have hreal : placeCoordIndividualShells v₀ (normOneRetractIndividualShells x).val =
          ((extensionEmbeddingOfIsReal hv
            ((normOneRetractIndividualShells x).val.val.1 v₀) : ℝ) : ℂ) :=
        (extensionEmbeddingOfIsReal_apply hv _).symm
      rw [hreal] at h
      rcases le_or_gt 0 (extensionEmbeddingOfIsReal hv
          ((normOneRetractIndividualShells x).val.val.1 v₀)) with h0 | h0
      · rw [Complex.arg_ofReal_of_nonneg h0] at h
        linarith
      · rw [Complex.arg_ofReal_of_neg h0] at h
        linarith
    rw [hempty, measure_empty]
  have hc : v₀.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hv
  obtain ⟨-, -, -, ⟨e, he⟩, -, -⟩ := ideleGroup_topology F
  let ψ := (ringEquivComplexOfIsComplex hc).symm
  have hψ (z : ℂ) : extensionEmbedding v₀ (ψ z) = z :=
    (ringEquivComplexOfIsComplex hc).apply_symm_apply z
  let u : ℝ → v₀.Completionˣ := fun θ ↦
    Units.mk0 (ψ (Complex.exp (θ * Complex.I))) (by
      intro h0
      have := hψ (Complex.exp (θ * Complex.I))
      rw [h0, map_zero] at this
      exact Complex.exp_ne_zero _ this.symm)
  have hu (θ : ℝ) : extensionEmbedding v₀ (u θ).val = Complex.exp (θ * Complex.I) := hψ _
  have hucont : Continuous u := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous fun θ : ℝ ↦ (isometryEquivComplexOfIsComplex hc).symm
      (Complex.exp (θ * Complex.I))
    exact (isometryEquivComplexOfIsComplex hc).symm.continuous.comp (by fun_prop)
  let g : ℝ → I𝔽 := fun θ ↦ e.symm (Pi.mulSingle v₀ (u θ), 1)
  have hgcont : Continuous g :=
    e.symm.continuous.comp (((continuous_mulSingle v₀).comp hucont).prodMk continuous_const)
  have hge (θ : ℝ) : e (g θ) = (Pi.mulSingle v₀ (u θ), 1) := e.apply_symm_apply _
  have hginf (θ : ℝ) (w : InfinitePlace F) : (g θ).val.1 w =
      ((Pi.mulSingle v₀ (u θ) : (v : InfinitePlace F) → v.Completionˣ) w).val := by
    rw [← (he (g θ)).1 w, hge]
  have hgfin (θ : ℝ) (v : V) : (g θ).val.2 v = 1 := by
    rw [← (he (g θ)).2 v, hge]
    rfl
  have hgnorm (θ : ℝ) : ideleNorm F (g θ) = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    rw [((ideleNorm_spec F).1 (g θ)).2]
    have h1 (w : InfinitePlace F) : ‖(g θ).val.1 w‖ = 1 := by
      rw [hginf]
      by_cases hw : w = v₀
      · subst hw
        rw [Pi.mulSingle_eq_same, ← (isometry_extensionEmbedding w).norm_map_of_map_zero
          (map_zero _), hu, Complex.norm_exp_ofReal_mul_I]
      · rw [Pi.mulSingle_eq_of_ne hw]
        simp
    simp [h1, hgfin]
  have hplace (θ : ℝ) (y : I𝔽) : placeCoordIndividualShells v₀ (g θ * y) =
      Complex.exp (θ * Complex.I) * placeCoordIndividualShells v₀ y := by
    simp only [placeCoordIndividualShells]
    rw [show (g θ * y).val.1 v₀ = (g θ).val.1 v₀ * y.val.1 v₀ from rfl, map_mul, hginf,
      Pi.mulSingle_eq_same, hu]
  let Fc : I𝔽 → ℂ := fun x ↦ placeCoordIndividualShells v₀ (normOneRetractIndividualShells x).val
  have hFc : Continuous Fc := (continuous_placeCoord_individualShells v₀).comp
    (continuous_subtype_val.comp continuous_normOneRetract_individualShells)
  have hval (θ : ℝ) (x : I𝔽) : Fc (g θ * x) = Complex.exp (θ * Complex.I) * Fc x := by
    simp only [Fc]
    rw [normOneRetract_mul_individualShells _ _ (hgnorm θ)]
    exact hplace θ _
  let A := Fc ⁻¹' (Complex.arg ⁻¹' {a})
  have hAm : MeasurableSet A :=
    (Complex.measurable_arg.comp hFc.measurable) (measurableSet_singleton a)
  have hmem (θ : ℝ) (z : I𝔽) (hz : z ∈ g θ • A) :
      ∃ w : ℂ, Fc z = Complex.exp (θ * Complex.I) * w ∧ w.arg = a ∧ w ≠ 0 := by
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz
    refine ⟨Fc ((g θ)⁻¹ * z), ?_, hz, placeCoord_ne_zero_individualShells v₀ _⟩
    rw [← hval, mul_inv_cancel_left]
  change μ A = 0
  refine measure_eq_zero_of_disjoint_translates_individualShells μ hAm
    (isCompact_Icc.image hgcont) g (fun t ht ↦ ⟨t, ht, rfl⟩) fun s hs t ht hst ↦ ?_
  rw [Set.disjoint_left]
  intro z hzs hzt
  obtain ⟨w, hw, hwa, hw0⟩ := hmem s z hzs
  obtain ⟨w', hw', hwa', hw0'⟩ := hmem t z hzt
  have hnorm : ‖w‖ = ‖w'‖ := by
    have h := congrArg norm (hw.symm.trans hw')
    simpa [Complex.norm_exp_ofReal_mul_I] using h
  have hww : w = w' := Complex.ext_norm_arg hnorm (hwa.trans hwa'.symm)
  rw [← hww] at hw'
  have hexp : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) :=
    mul_right_cancel₀ hw0 (hw.symm.trans hw')
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hn' : s = t + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hst' : |s - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hn0
    rw [hn', abs_le] at *
    nlinarith [Real.pi_pos]
  · subst hn0
    simp at hn'
    exact hst hn'
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    rw [hn', abs_le] at *
    nlinarith [Real.pi_pos]

end NullBoundary




/-- A measurable fundamental domain whose closure exceeds it by a null set has null overlaps
of its closure with the closures of its nontrivial translates. -/
private theorem measure_closure_inter_smul_closure_individualShells {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (H : Subgroup G) {D : Set G}
    (hD : ∀ x : G, ∃! a : H, a • x ∈ D) (hN : μ (closure D \ D) = 0) (a : H) (ha : a ≠ 1) :
    μ (closure D ∩ a • closure D) = 0 := by
  refine measure_mono_null (t := (closure D \ D) ∪ (a : G) • (closure D \ D)) ?_
    (measure_union_null hN (by rw [measure_smul]; exact hN))
  rintro x ⟨hx, y, hy, rfl⟩
  by_cases hxD : a • y ∈ D
  · by_cases hyD : y ∈ D
    · exfalso
      obtain ⟨c, -, hc⟩ := hD y
      have h1 := hc a hxD
      have h2 := hc 1 (show (1 : H) • y ∈ D by rwa [one_smul])
      exact ha (h1.trans h2.symm)
    · right
      exact ⟨y, ⟨hy, hyD⟩, rfl⟩
  · left
    exact ⟨hx, hxD⟩

section Assembly

variable (b : Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F)))
  (v₀ : InfinitePlace F)

/-- The closure of the domain exceeds it by a Haar-null set. -/
private theorem measure_closure_diff_domain_individualShells [MeasurableSpace I𝔽] [BorelSpace I𝔽]
    [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    (μ : Measure I𝔽) [μ.IsHaarMeasure] (r : CommRing.Pic (𝓞 F) → (ideleNorm F).ker) :
    μ (closure (normOneRetractIndividualShells ⁻¹'
        (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl)) \
      normOneRetractIndividualShells ⁻¹'
        (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl)) = 0 := by
  have : Finite (CommRing.Pic (𝓞 F)) := Finite.of_equiv _ (ClassGroup.equivPic (𝓞 F)).toEquiv
  set cID := centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl
  have hw2 := two_le_torsionOrder_individualShells (F := F)
  have ha0 : 0 < Real.pi / (Units.torsionOrder F : ℝ) := div_pos Real.pi_pos (by linarith)
  have haπ : Real.pi / (Units.torsionOrder F : ℝ) < Real.pi :=
    div_lt_self Real.pi_pos (by linarith)
  let Z := normOneRetractIndividualShells ⁻¹' (closure cID \ cID)
  have hZ : μ Z = 0 := by
    refine measure_mono_null (preimage_mono
      (closure_diff_centeredIntegralIdeleDomain_subset_individualShells b v₀)) ?_
    rw [preimage_union, preimage_iUnion]
    exact measure_union_null (measure_iUnion_null fun i ↦
      measure_regCoord_level_individualShells b μ i)
      (measure_placeArg_level_individualShells v₀ μ ha0 haπ)
  have hsub : closure (normOneRetractIndividualShells ⁻¹' (⋃ c, r c • cID)) \
      normOneRetractIndividualShells ⁻¹' (⋃ c, r c • cID) ⊆ ⋃ c, ((r c : I𝔽)) • Z := by
    rintro x ⟨hxc, hxn⟩
    have h1 := continuous_normOneRetract_individualShells.closure_preimage_subset _ hxc
    rw [mem_preimage, closure_iUnion_of_finite] at h1
    obtain ⟨c, hc⟩ := mem_iUnion.mp h1
    rw [closure_smul, Set.mem_smul_set_iff_inv_smul_mem] at hc
    refine mem_iUnion.mpr ⟨c, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    have hn : ideleNorm F ((r c : I𝔽)⁻¹) = 1 := by
      rw [map_inv, MonoidHom.mem_ker.mp (r c).property, inv_one]
    have hρ : normOneRetractIndividualShells ((r c : I𝔽)⁻¹ • x) =
        (r c)⁻¹ • normOneRetractIndividualShells x := by
      rw [smul_eq_mul, normOneRetract_mul_individualShells _ _ hn, smul_eq_mul]
      rfl
    refine ⟨?_, fun hmem ↦ hxn ?_⟩
    · change normOneRetractIndividualShells ((r c : I𝔽)⁻¹ • x) ∈ closure cID
      rw [hρ]
      exact hc
    · refine mem_iUnion.mpr ⟨c, ?_⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      change normOneRetractIndividualShells ((r c : I𝔽)⁻¹ • x) ∈ cID at hmem
      rwa [hρ] at hmem
  exact measure_mono_null hsub (measure_iUnion_null fun c ↦ by rw [measure_smul]; exact hZ)

end Assembly

end FundDomain


end SLocalDomains

section IdelicDiagShells

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b

local instance instQuotientMeasurableSpaceIdelicIndividualShells {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G) : MeasurableSpace (G ⧸ H) := borel _
local instance instIdeleMeasurableSpaceIdelicIndividualShells : MeasurableSpace I𝔽 := borel _
local instance instIdeleBorelIdelicIndividualShells : BorelSpace I𝔽 := ⟨rfl⟩

/-- Paper: Theorem 12.5.1.1, p. 520, invoking (11.3.2.1), p. 495, and Proposition 12.2.2.2(2),
p. 508. For a normalized indentation whose weight is invariant under norm dilation, as the
printed weight (11.3.2.2) is, there is a finite set `T` of places such that for every saturated
base containing `T` and every fundamental domain inside the `S`-local stratum, the integrand of
every primary shell on the second skew diagonal vanishes identically, for every quotient kernel.
Reconstruction: the kernel is lifted by a normalized indentation (12.2.2.2), not by the printed
weight, which vanishes off a null set (F244). The proof rests on
`diagonalIndentationWeight_normSection_unit_outside_finite` (#7415): a pair of equal norm with
nonzero weight differs by a unit outside `T`.
Deviation: Page 520 uses "∫_{C_F} k_p(x,x) dμ = 0 for every p not under S"; this is that
statement in the skew-diagonal form of Proposition 12.2.2.2(2), not on the quotient diagonal. -/
theorem skewDiagonal_shell_integrand_eq_zero_of_invariant {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b)
    (hinv : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b)
      (x * canonicalIdeleNormSection F t, y * canonicalIdeleNormSection F t) = W(b) (x, y)) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ (D : Set I𝔽), D ⊆ sLocalDivisorialStratum F S →
      ∀ (k : ℕ) (u : (I𝔽 ⧸ H𝔽) × (I𝔽 ⧸ H𝔽) → ℂ) (x : I𝔽), x ∈ D → ∀ h : H𝔽,
        (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
          divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
          diagonalIndentationLift H𝔽 Measure.count b u (x, (h : I𝔽)⁻¹ * x) = 0 := by
  obtain ⟨T, hT⟩ := diagonalIndentationWeight_normSection_unit_outside_finite hb hinv
  refine ⟨T, fun S hTS hS D hD k u x hx h ↦ ?_⟩
  by_cases hw : W(b) (x, (h : I𝔽)⁻¹ * x) = 0
  · simp only [diagonalIndentationLift, hw, Complex.ofReal_zero, zero_mul, mul_zero]
  · have hh : ideleNorm F (h : I𝔽) = 1 := (ideleNorm_spec F).2 h.property
    have hn : ideleNorm F x = ideleNorm F ((h : I𝔽)⁻¹ * x) := by
      rw [map_mul, map_inv, hh, inv_one, one_mul]
    have hr : (h : I𝔽)⁻¹ * x / x ∈ sLocalDivisorialStratum F S :=
      fun v hv ↦ hT _ _ hn hw v (fun hvT ↦ hv (hTS hvT))
    have hy : (h : I𝔽)⁻¹ * x ∈ sLocalDivisorialStratum F S := by
      have hx' := hD hx
      rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion] at hx' hr ⊢
      exact div_mul_cancel ((h : I𝔽)⁻¹ * x) x ▸
        (integralIdeleInsertion F S).range.mul_mem hr hx'
    rw [← iInter_primaryDivisorialStratum S hS] at hy
    have hall := mem_iInter.mp hy
    simp only [divisorialIndicator_eq_indicator, indicator_of_mem (hall _), sub_self, zero_mul]


/-- Paper: Situation 12.2.2.1, p. 508, and §11.3.2, p. 495. When the `S`-integers have trivial
Picard group, the principal ideles have a fundamental domain inside the `S`-local stratum that
contains a D′-sequence of symmetric relatively compact open neighbourhoods of the identity, for
every Haar measure.
Reconstruction: the domain is the preimage, under the retraction onto the norm-one ideles along
the canonical norm section, of the union of the class translates of the centred integral domain
of Lemma A.5.2.12(1) (`centeredIntegralIdeleDomain_fundamental`), with class representatives
supported in `S`; they exist because `Pic(𝒪_{F,S})` is trivial (Remark A.1.5.3,
`picard_uniformization`). Its frontier lies on finitely many level sets of the logarithmic
coordinates and on one ray of the argument, which norm-one archimedean ideles translate to
disjoint sets, so the overlaps of closures are null. The D′-sequence is a product of
exponential boxes at the infinite places and compact open subgroups at the finite places.
Deviation: Lemmas A.5.2.13–A.5.2.16 claim D′-sequences of log neighbourhoods; those fail
(see the TODO notes in `AppA_AlgebraicNT/Sec5a.lean`), so the sequence here is a different one. -/
theorem exists_sLocal_diagonalIndentationSituation
    [IsTopologicalGroup I𝔽] [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    (μ : Measure I𝔽) [μ.IsHaarMeasure] (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) :
    ∃ (D : Set I𝔽) (U : ℕ → Set I𝔽), IsDiagonalIndentationSituation H𝔽 μ D U ∧
      D ⊆ sLocalDivisorialStratum F S := by
  obtain ⟨r, hr₁, hr, hrS⟩ := exists_sLocal_classRepresentatives_individualShells S hPic
  obtain ⟨b⟩ := regulator_units_mod_torsion_basis F
  let v₀ : InfinitePlace F := NumberField.Units.dirichletUnitTheorem.w₀
  let D := normOneRetractIndividualShells ⁻¹'
    (⋃ c, r c • centeredIntegralIdeleDomain F b v₀ AlgEquiv.refl)
  have hD1 : D ∈ 𝓝 (1 : I𝔽) := domain_mem_nhds_individualShells b v₀ r hr₁
  obtain ⟨U, hU, hUprops⟩ := exists_idele_dPrimeSequence_individualShells μ
  obtain ⟨N, hN⟩ := hU.2 (interior D) (interior_mem_nhds.mpr hD1)
  have hfund : ∀ x : I𝔽, ∃! a : H𝔽, a • x ∈ D :=
    existsUnique_smul_mem_domain_individualShells b v₀ r hr₁ hr
  refine ⟨D, fun n ↦ U (n + N), ⟨⟨⟨1, mem_interior_iff_mem_nhds.mpr hD1⟩, hfund,
    fun a ha ↦ measure_closure_inter_smul_closure_individualShells μ H𝔽 hfund
      (measure_closure_diff_domain_individualShells b v₀ μ r) a ha⟩,
    ⟨hU.1.tail N, fun W hW ↦ ?_⟩, fun n ↦ ⟨?_, (hUprops (n + N))⟩⟩,
    domain_subset_sLocal_individualShells b v₀ S r hrS⟩
  · obtain ⟨k, hk⟩ := hU.2 W hW
    exact ⟨k, (hU.1.2.1 (Nat.le_add_right k N)).trans hk⟩
  · exact ((hU.1.2.1 (Nat.le_add_left N n)).trans hN).trans interior_subset



/-- Paper: Proposition 12.2.2.2(2), (12.2.2.6)–(12.2.2.7), p. 508, as used in (11.3.2.3),
p. 495, and in the proof of Theorem 12.5.1.1, p. 520. For every normalized indentation and
every diagonal-indentation situation of the ideles, the `k`-th primary shell of the second skew
diagonal is the smoothened quotient diagonal integrated against an individual weight, and at a
saturated base the shells sum to the `S`-local cut minus the whole. So the individual weights
are determined by the pair formed by the lift and the fundamental domain.
Deviation: The paper gives only the total over all translates (12.2.2.4)–(12.2.2.7). This is
`hasSum_skewDiagonal_cut` with the successive shell indicators of (11.3.1.4). -/
theorem skewDiagonal_shellIntegral_eq_individualWeight
    [IsTopologicalGroup I𝔽] [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    {μ : Measure I𝔽} [μ.IsHaarMeasure] {ν : Measure (I𝔽 ⧸ H𝔽)}
    (hν : IsWeilQuotientMeasure H𝔽 μ Measure.count ν)
    {D : Set I𝔽} {U : ℕ → Set I𝔽} (hS : IsDiagonalIndentationSituation H𝔽 μ D U)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    {u : (I𝔽 ⧸ H𝔽) × (I𝔽 ⧸ H𝔽) → ℂ} (hu : LocallyIntegrable u (ν.prod ν))
    (hdiag : ∀ᵐ q ∂ν, (q, q) ∈ dSequenceRegularSet (ν.prod ν)
      (fun n ↦ (QuotientGroup.mk' H𝔽 '' U n) ×ˢ (QuotientGroup.mk' H𝔽 '' U n)) u)
    (hi : Integrable (fun q ↦
      dSequenceKernelSmoothening ν (fun n ↦ QuotientGroup.mk' H𝔽 '' U n) u (q, q)) ν)
    (S : Finset V) (hSat : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) :
    let uS := dSequenceKernelSmoothening ν (fun n ↦ QuotientGroup.mk' H𝔽 '' U n) u
    let Ψ := diagonalIndentationLift H𝔽 (Measure.count : Measure H𝔽) b uS
    (∀ k : ℕ, (∫ x in D, ∑' h : H𝔽,
        (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
          divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
        Ψ (x, (h : I𝔽)⁻¹ * x) ∂μ) =
      ∫ x in D, uS (QuotientGroup.mk' H𝔽 x, QuotientGroup.mk' H𝔽 x) * ∑' h : H𝔽,
        (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
          divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
        (W(b) (x, (h : I𝔽)⁻¹ * x) : ℂ) ∂μ) ∧
    HasSum (fun k : ℕ ↦ ∫ x in D, ∑' h : H𝔽,
        (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
          divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
        Ψ (x, (h : I𝔽)⁻¹ * x) ∂μ)
      (∫ x in D, ∑' h : H𝔽,
        ((sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) ((h : I𝔽)⁻¹ * x) - 1) *
        Ψ (x, (h : I𝔽)⁻¹ * x) ∂μ) := by
  intro uS Ψ
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  have hlim (z : I𝔽) : HasSum (fun k ↦
      divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
        divisorialIndicator (primaryDivisorialPlaces F S k) z)
      ((sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) z - 1) := by
    have h := hasSum_divisorialKernelDifference S hSat (fun _ ↦ (1 : ℂ)) (z, z)
    simp only [divisorialKernelDifference, mul_one] at h
    exact h
  have hnorm (z : I𝔽) := hasSum_norm_shellIndicator_individualShells S hSat z
  have hc1 (z : I𝔽) : ∑' k, ‖divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
      divisorialIndicator (primaryDivisorialPlaces F S k) z‖ ≤ 1 := by
    rw [(hnorm z).tsum_eq]
    by_cases hz : z ∈ sLocalDivisorialStratum F S <;> simp [hz]
  exact hasSum_skewDiagonal_cut H𝔽 (ideleGroup_quotient.{_, 0} F).2.1 hν hS hb hu hdiag hi
    (fun k z ↦ divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
      divisorialIndicator (primaryDivisorialPlaces F S k) z)
    (fun k ↦ (continuous_shellIndicator_individualShells S k).measurable) hc1
    (fun z ↦ (hnorm z).summable) _ hlim

/-- Paper: the proof of Theorem 12.5.1.1, p. 520, invoking Theorem 11.3.2.1, p. 495, and
Proposition 12.2.2.2(2), p. 508. For a normalized indentation whose weight is invariant under
norm dilation there is a finite set `T` of places such that, for every saturated base `S`
containing `T` and every diagonal-indentation situation whose domain lies in the `S`-local
stratum, the off-base shells carry no mass: the individual weight of every primary shell
vanishes on the domain, every shell integral of the second skew diagonal is zero, and the
`S`-local cut of the second skew diagonal integrates to the whole smoothened quotient diagonal.
Such domains exist when `Pic(𝒪_{F,S})` is trivial (`exists_sLocal_diagonalIndentationSituation`).
Reconstruction: the kernel is lifted by a normalized indentation (12.2.2.2), not by the printed
weight (11.3.2.2) (F244); it is not known which lift the author intends (I292), and this holds
for every lift whose weight is invariant under norm dilation, as the printed weight is.
Deviation: The kernel is arbitrary. Nothing here identifies the `S`-local part with the local
terms (Theorem 12.4.1.1) or the whole diagonal with a sum over zeros (12.5.1.4). -/
theorem skewDiagonal_offBase_shells_eq_zero_of_invariant
    [IsTopologicalGroup I𝔽] [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hinv : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b)
      (x * canonicalIdeleNormSection F t, y * canonicalIdeleNormSection F t) = W(b) (x, y)) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ (μ : Measure I𝔽) [μ.IsHaarMeasure] {ν : Measure (I𝔽 ⧸ H𝔽)},
        IsWeilQuotientMeasure H𝔽 μ Measure.count ν →
      ∀ {D : Set I𝔽} {U : ℕ → Set I𝔽}, IsDiagonalIndentationSituation H𝔽 μ D U →
        D ⊆ sLocalDivisorialStratum F S →
      ∀ {u : (I𝔽 ⧸ H𝔽) × (I𝔽 ⧸ H𝔽) → ℂ}, LocallyIntegrable u (ν.prod ν) →
        (∀ᵐ q ∂ν, (q, q) ∈ dSequenceRegularSet (ν.prod ν)
          (fun n ↦ (QuotientGroup.mk' H𝔽 '' U n) ×ˢ (QuotientGroup.mk' H𝔽 '' U n)) u) →
        Integrable (fun q ↦
          dSequenceKernelSmoothening ν (fun n ↦ QuotientGroup.mk' H𝔽 '' U n) u (q, q)) ν →
        let uS := dSequenceKernelSmoothening ν (fun n ↦ QuotientGroup.mk' H𝔽 '' U n) u
        let Ψ := diagonalIndentationLift H𝔽 (Measure.count : Measure H𝔽) b uS
        (∀ k : ℕ, ∀ x ∈ D, (∑' h : H𝔽,
            (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
              divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
            (W(b) (x, (h : I𝔽)⁻¹ * x) : ℂ)) = 0) ∧
        (∀ k : ℕ, (∫ x in D, ∑' h : H𝔽,
            (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
              divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
            Ψ (x, (h : I𝔽)⁻¹ * x) ∂μ) = 0) ∧
        (∫ x in D, ∑' h : H𝔽, (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ))
            ((h : I𝔽)⁻¹ * x) * Ψ (x, (h : I𝔽)⁻¹ * x) ∂μ) = ∫ q, uS (q, q) ∂ν := by
  obtain ⟨T, hT⟩ := skewDiagonal_shell_integrand_eq_zero_of_invariant hb hinv
  refine ⟨T, fun S hTS hSat μ _ ν hν D U hS hDS u hu hdiag hi ↦ ?_⟩
  intro uS Ψ
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  let : Countable F := Countable.of_moduleFinite (R := ℚ)
  let : Countable Fˣ := Units.val_injective.countable
  let : Countable H𝔽 := (IdeleGroup.unitEmbedding (𝓞 F) F).rangeRestrict_surjective.countable
  have hz := hT S hTS hSat D hDS
  have hπ (h : H𝔽) (x : I𝔽) : QuotientGroup.mk' H𝔽 ((h : I𝔽)⁻¹ * x) = QuotientGroup.mk' H𝔽 x := by
    have h1 : QuotientGroup.mk' H𝔽 (h : I𝔽) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
    rw [map_mul, map_inv, h1, inv_one, one_mul]
  have hWsum (x : I𝔽) : HasSum (fun h : H𝔽 ↦ W(b) (x, (h : I𝔽)⁻¹ * x)) 1 := by
    have h := hasSum_diagonalIndentationWeight_translate_individualShells H𝔽 hb x x
    exact ((Equiv.inv H𝔽).hasSum_iff.mpr h).congr_fun fun h ↦ by simp
  have hΨsum (x : I𝔽) : ∑' h : H𝔽, Ψ (x, (h : I𝔽)⁻¹ * x) =
      uS (QuotientGroup.mk' H𝔽 x, QuotientGroup.mk' H𝔽 x) := by
    have hpt (h : H𝔽) : Ψ (x, (h : I𝔽)⁻¹ * x) =
        (W(b) (x, (h : I𝔽)⁻¹ * x) : ℂ) * uS (QuotientGroup.mk' H𝔽 x, QuotientGroup.mk' H𝔽 x) := by
      simp only [Ψ, diagonalIndentationLift, Prod.map_apply, hπ]
    simp only [hpt]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, (hWsum x).tsum_eq, Complex.ofReal_one, one_mul]
  refine ⟨fun k x hx ↦ ?_, fun k ↦ ?_, ?_⟩
  · refine (tsum_congr fun h ↦ ?_).trans tsum_zero
    have := hz k (fun _ ↦ 1) x hx h
    simpa only [diagonalIndentationLift, mul_one] using this
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    exact (tsum_congr fun h ↦ hz k uS x hx h).trans tsum_zero
  · have hloc (x : I𝔽) (hx : x ∈ D) (h : H𝔽) :
        (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) ((h : I𝔽)⁻¹ * x) *
          Ψ (x, (h : I𝔽)⁻¹ * x) = Ψ (x, (h : I𝔽)⁻¹ * x) := by
      by_cases hΨ : Ψ (x, (h : I𝔽)⁻¹ * x) = 0
      · rw [hΨ, mul_zero]
      · have hk (k : ℕ) : divisorialIndicator (primaryDivisorialPlaces F S (k + 1))
            ((h : I𝔽)⁻¹ * x) - divisorialIndicator (primaryDivisorialPlaces F S k)
            ((h : I𝔽)⁻¹ * x) = 0 := (mul_eq_zero.mp (hz k uS x hx h)).resolve_right hΨ
        have hsum := hasSum_divisorialKernelDifference S hSat (fun _ ↦ (1 : ℂ))
          ((h : I𝔽)⁻¹ * x, (h : I𝔽)⁻¹ * x)
        simp only [divisorialKernelDifference, mul_one, hk] at hsum
        have h0 := hsum.unique hasSum_zero
        by_cases hm : (h : I𝔽)⁻¹ * x ∈ sLocalDivisorialStratum F S
        · rw [indicator_of_mem hm, one_mul]
        · rw [indicator_of_notMem hm] at h0
          norm_num at h0
    have hD0 : NullMeasurableSet D μ := hS.1.isFundamentalDomain.nullMeasurableSet
    rw [setIntegral_congr_fun₀ hD0 fun x hx ↦ tsum_congr (hloc x hx),
      integral_diagonalIndentationLift_left H𝔽 (ideleGroup_quotient.{_, 0} F).2.1 hν hS hb hu
        hdiag hi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change ∑' h : H𝔽, Ψ (x, (h : I𝔽)⁻¹ * x) = ∫ h : H𝔽, Ψ ((h : I𝔽)⁻¹ * x, x) ∂Measure.count
    have hsymm (h : H𝔽) : Ψ ((h : I𝔽)⁻¹ * x, x) = Ψ (x, (h : I𝔽)⁻¹ * x) := by
      simp only [Ψ, diagonalIndentationLift, Prod.map_apply, hπ]
      congr 2
      exact integral_congr_ae (ae_of_all _ fun k ↦ mul_comm _ _)
    have hint : Integrable (fun h : H𝔽 ↦ Ψ ((h : I𝔽)⁻¹ * x, x)) Measure.count := by
      refine integrable_count_iff.mpr ?_
      simp only [hsymm]
      have hW0 (y : I𝔽) : 0 ≤ W(b) (x, y) :=
        integral_nonneg fun k ↦ mul_nonneg (hb.2.1 _) (hb.2.1 _)
      refine ((hWsum x).summable.mul_right
        ‖uS (QuotientGroup.mk' H𝔽 x, QuotientGroup.mk' H𝔽 x)‖).congr fun h ↦ ?_
      simp only [Ψ, diagonalIndentationLift, Prod.map_apply, hπ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hW0 _)]
    rw [integral_count_eq_tsum_individualShells hint]
    exact tsum_congr fun h ↦ (hsymm h).symm
end IdelicDiagShells

end RiemannMasullo

namespace RiemannMasullo.Isolated

section Shells

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
attribute [local instance] instIdeleMeasurableSpaceSec1a instMeasurableSpaceAdicUnitsSec3a

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "N𝔽" => (ideleNorm F).ker
local notation "principal" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "τ₀" => canonicalIdeleNormSection F
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "mass(" T ", " b ", " x ", " y ")" =>
  divisorialIndentationPrefixMass (F := F) T b x y
local notation "lift(" b ", " K ")" => diagonalIndentationLift H𝔽 Measure.count b K
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b

local instance instIdeleT2IndividualShells : T2Space I𝔽 := (ideleGroup_topology F).1
local instance instIdeleBorelIndividualShells : BorelSpace I𝔽 := ⟨rfl⟩
local instance instIdeleSecondCountableIndividualShells : SecondCountableTopology I𝔽 :=
  idele_secondCountable F
local instance instNumberFieldCountableIndividualShells : Countable F :=
  Countable.of_moduleFinite (R := ℚ)
local instance instFieldUnitsCountableIndividualShells : Countable Fˣ :=
  Units.val_injective.countable
local instance instPrincipalCountableIndividualShells : Countable H𝔽 :=
  (IdeleGroup.unitEmbedding (𝓞 F) F).rangeRestrict_surjective.countable
local instance instFieldUnitsMeasurableSpaceIndividualShells : MeasurableSpace Fˣ := ⊤
local instance instFieldUnitsDiscreteIndividualShells : DiscreteMeasurableSpace Fˣ :=
  ⟨fun _ ↦ trivial⟩
local instance instPositiveRealBorelIndividualShells : BorelSpace ℝ≥0ˣ :=
  borelSpace_units_of_continuousInv₀ ℝ≥0
local instance instPositiveRealSecondCountableIndividualShells : SecondCountableTopology ℝ≥0ˣ :=
  (Units.isEmbedding_val₀ (G₀ := ℝ≥0)).secondCountableTopology


/-- The principal ideles indexed by the multiplicative group (copied from the private
`principalSheetEquiv` of `Sec3_IndentationShells`). -/
private def principalSheetEquivIndividualShells : Fˣ ≃ H𝔽 :=
  (MonoidHom.ofInjective (f := principal) (ideleGroup_quotient.{_, 0} F).1).toEquiv

/-- The principal sheet equivalence is the diagonal embedding. -/
private theorem principalSheetEquivIndividualShells_apply (r : Fˣ) :
    ((principalSheetEquivIndividualShells r : H𝔽) : I𝔽) = principal r :=
  MonoidHom.ofInjective_apply (ideleGroup_quotient.{_, 0} F).1

/-- Summed over the principal translates of the second point, the averaged indentation weight
is one. -/
private theorem hasSum_principal_weight_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (x y : I𝔽) :
    HasSum (fun ξ : Fˣ ↦ W(b) (x, principal ξ * y)) 1 := by
  have h := hasSum_diagonalIndentationWeight_translate_individualShells H𝔽 hb x y
  apply ((principalSheetEquivIndividualShells (F := F)).hasSum_iff.mpr h).congr_fun
  intro ξ
  simp [principalSheetEquivIndividualShells_apply]

/-- The averaged indentation weight on the ideles is continuous. -/
private theorem continuous_weight_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) : Continuous (W(b)) := by
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  let : LocallyCompactSpace I𝔽 := (ideleGroup_topology F).2.1
  exact continuous_diagonalIndentationWeight_individualShells H𝔽
    (ideleGroup_quotient.{_, 0} F).2.1 hb

/-- The restricted norm-one Tamagawa measure is s-finite. -/
private theorem sFinite_normOne_individualShells (E : Set N𝔽) :
    SFinite ((normOneIdeleTamagawaMeasure F).restrict E) := by
  have hcl : IsClosed ((ideleNorm F).ker : Set I𝔽) := (ideleGroup_topology F).2.2.2.2.2
  let : LocallyCompactSpace I𝔽 := (ideleGroup_topology F).2.1
  let : LocallyCompactSpace N𝔽 := hcl.locallyCompactSpace
  let : BorelSpace N𝔽 := ⟨by rw [borel_comap]; rfl⟩
  let : (normOneIdeleTamagawaMeasure F).IsHaarMeasure :=
    (normOneIdeleTamagawaMeasure_existsUnique F).exists.choose_spec.1
  let : SecondCountableTopology N𝔽 := TopologicalSpace.Subtype.secondCountableTopology _
  let : SigmaCompactSpace N𝔽 := inferInstance
  let : SigmaFinite (normOneIdeleTamagawaMeasure F) := inferInstance
  infer_instance

/-- The measure `dt/t` is s-finite. -/
private theorem sFinite_positiveRealHaar_individualShells : SFinite positiveRealHaar := by
  unfold positiveRealHaar
  infer_instance

/-- The principal translate of the sampled pair keeps the class of the second point. -/
private theorem lift_sample_individualShells (b : I𝔽 → ℝ) (K : C𝔽 × C𝔽 → ℂ) (ξ : Fˣ)
    (p : ℝ≥0ˣ × N𝔽) :
    lift(b, K) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1) =
      (W(b) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1) : ℂ) *
        K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1)) := by
  have hπ : π𝔽 (principal ξ) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨ξ, rfl⟩
  simp only [diagonalIndentationLift, Prod.map_apply, map_mul, hπ, one_mul]

section Bridge



/-- The sampled second point is measurable. -/
private theorem measurable_sample_individualShells (ξ : Fˣ) :
    Measurable fun p : ℝ≥0ˣ × N𝔽 ↦ principal ξ * p.2.val * τ₀ p.1 :=
  ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
    ((canonicalIdeleNormSection_continuous F).comp continuous_fst)).measurable

/-- The sampled pair is continuous. -/
private theorem continuous_samplePair_individualShells (ξ : Fˣ) :
    Continuous fun p : ℝ≥0ˣ × N𝔽 ↦ ((τ₀ p.1, principal ξ * p.2.val * τ₀ p.1) : I𝔽 × I𝔽) := by
  have hτ : Continuous fun p : ℝ≥0ˣ × N𝔽 ↦ τ₀ p.1 :=
    (canonicalIdeleNormSection_continuous F).comp continuous_fst
  have hg : Continuous fun p : ℝ≥0ˣ × N𝔽 ↦ (p.2.val : I𝔽) :=
    continuous_subtype_val.comp continuous_snd
  exact hτ.prodMk ((continuous_const.mul hg).mul hτ)

/-- The averaged weight at the sampled pair is measurable. -/
private theorem measurable_weight_sample_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (ξ : Fˣ) :
    Measurable fun p : ℝ≥0ˣ × N𝔽 ↦ W(b) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1) :=
  ((continuous_weight_individualShells hb).comp
    (continuous_samplePair_individualShells ξ)).measurable

/-- A cut of the sampled lifted kernel by a measurable function of the translated point is
measurable for the product of counting measure on the principal multipliers with the sampling
measure. -/
private theorem aestronglyMeasurable_cut_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (K : C𝔽 × C𝔽 → ℂ)
    (E : Set N𝔽) (hK : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1)))
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E)))
    {a : I𝔽 → ℂ} (ha : Measurable a) :
    AEStronglyMeasurable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      a (principal q.1 * q.2.2.val * τ₀ q.2.1) *
        lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
      ((Measure.count : Measure Fˣ).prod
        (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) := by
  let := sFinite_normOne_individualShells E
  let := sFinite_positiveRealHaar_individualShells
  have hg : Measurable fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      a (principal q.1 * q.2.2.val * τ₀ q.2.1) *
        (W(b) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1) : ℂ) := by
    refine measurable_from_prod_countable_right fun ξ ↦ ?_
    exact (ha.comp (measurable_sample_individualShells ξ)).mul
      (measurable_weight_sample_individualShells hb ξ).complex_ofReal
  have hfun : (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      a (principal q.1 * q.2.2.val * τ₀ q.2.1) *
        lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)) =
      fun q ↦ (a (principal q.1 * q.2.2.val * τ₀ q.2.1) *
        (W(b) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1) : ℂ)) *
          K (π𝔽 (τ₀ q.2.1), π𝔽 (q.2.2.val * τ₀ q.2.1)) := by
    funext q
    rw [lift_sample_individualShells]
    ring
  rw [hfun]
  exact hg.aestronglyMeasurable.mul
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

/-- The sampled lifted kernel is integrable for the product of counting measure on the
principal multipliers with the sampling measure: the weights of the translates sum to one. -/
private theorem integrable_lift_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (K : C𝔽 × C𝔽 → ℂ)
    (E : Set N𝔽) (hK : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1)))
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) :
    Integrable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
      ((Measure.count : Measure Fˣ).prod
        (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) := by
  let := sFinite_normOne_individualShells E
  let := sFinite_positiveRealHaar_individualShells
  have hm := aestronglyMeasurable_cut_individualShells hb K E hK (a := fun _ ↦ 1) measurable_const
  simp only [one_mul] at hm
  refine ⟨hm, ?_⟩
  have hW0 (x y : I𝔽) : 0 ≤ W(b) (x, y) :=
    integral_nonneg fun h ↦ mul_nonneg (hb.2.1 _) (hb.2.1 _)
  have hnorm (ξ : Fˣ) (p : ℝ≥0ˣ × N𝔽) :
      ‖lift(b, K) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1)‖ₑ =
        ENNReal.ofReal (W(b) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1)) *
          ‖K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1))‖ₑ := by
    rw [← ofReal_norm, lift_sample_individualShells, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hW0 _ _), ENNReal.ofReal_mul (hW0 _ _), ofReal_norm]
  have hWsum (p : ℝ≥0ˣ × N𝔽) :
      ∑' ξ : Fˣ, ENNReal.ofReal (W(b) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1)) = 1 := by
    have h := hasSum_principal_weight_individualShells hb (τ₀ p.1) (p.2.val * τ₀ p.1)
    simp only [← mul_assoc] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hW0 _ _) h.summable, h.tsum_eq,
      ENNReal.ofReal_one]
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm, lintegral_count]
  simp only [hnorm]
  rw [← lintegral_tsum (f := fun (ξ : Fˣ) (p : ℝ≥0ˣ × N𝔽) ↦
      ENNReal.ofReal (W(b) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1)) *
        ‖K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1))‖ₑ) fun ξ ↦
    (measurable_weight_sample_individualShells hb ξ).ennreal_ofReal.aemeasurable.mul
      hK.aestronglyMeasurable.eNorm]
  simp only [ENNReal.tsum_mul_right, hWsum, one_mul]
  exact hasFiniteIntegral_iff_eNorm.mp hK.hasFiniteIntegral

/-- Bounded by the sampled lifted kernel, a measurable integrand is integrable for the product
of counting measure and the sampling measure. -/
private theorem integrable_of_le_lift_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (K : C𝔽 × C𝔽 → ℂ)
    (E : Set N𝔽) (hK : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1)))
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E)))
    {G : Fˣ × (ℝ≥0ˣ × N𝔽) → ℂ}
    (hG : AEStronglyMeasurable G ((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))))
    (hle : ∀ q, ‖G q‖ ≤ ‖lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)‖) :
    Integrable G ((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) :=
  (integrable_lift_individualShells hb K E hK).norm.mono' hG (Eventually.of_forall hle)

/-- An integrable function on the product of counting measure with the sampling measure has
the sampled iterated form of (11.3.2.1). -/
private theorem tsum_integral_eq_integral_individualShells (E : Set N𝔽)
    {G : Fˣ → ℝ≥0ˣ → N𝔽 → ℂ}
    (hG : Integrable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦ G q.1 q.2.1 q.2.2)
      ((Measure.count : Measure Fˣ).prod
        (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E)))) :
    (∑' ξ : Fˣ, ∫ t, ∫ g in E, G ξ t g ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar) =
      ∫ q, G q.1 q.2.1 q.2.2 ∂((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) := by
  let := sFinite_normOne_individualShells E
  let := sFinite_positiveRealHaar_individualShells
  rw [integral_prod _ hG, integral_count_eq_tsum_individualShells hG.integral_prod_left]
  refine tsum_congr fun ξ ↦ ?_
  have hξ : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ G ξ p.1 p.2)
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E)) :=
    (Measure.ae_count_iff.mp hG.prod_right_ae) ξ
  exact (integral_prod _ hξ).symm

/-- An integrable function on the product of counting measure with the sampling measure,
summable over the multipliers at every sample, integrates to the iterated integral of the
sum. -/
private theorem integral_eq_integral_tsum_individualShells (E : Set N𝔽)
    {G : Fˣ → ℝ≥0ˣ → N𝔽 → ℂ}
    (hG : Integrable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦ G q.1 q.2.1 q.2.2)
      ((Measure.count : Measure Fˣ).prod
        (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))))
    (hs : ∀ p : ℝ≥0ˣ × N𝔽, Integrable (fun ξ ↦ G ξ p.1 p.2) (Measure.count : Measure Fˣ)) :
    ∫ q, G q.1 q.2.1 q.2.2 ∂((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) =
      ∫ t, ∫ g in E, ∑' ξ : Fˣ, G ξ t g ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar := by
  let := sFinite_normOne_individualShells E
  let := sFinite_positiveRealHaar_individualShells
  have heq (p : ℝ≥0ˣ × N𝔽) : ∫ ξ, G ξ p.1 p.2 ∂(Measure.count : Measure Fˣ) = ∑' ξ, G ξ p.1 p.2 :=
    integral_count_eq_tsum_individualShells (hs p)
  have hint : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ ∑' ξ : Fˣ, G ξ p.1 p.2)
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E)) := by
    simpa only [heq] using hG.integral_prod_right
  rw [integral_prod_symm _ hG]
  simp only [heq]
  exact integral_prod _ hint

/-- Summable over the multipliers: a function bounded by the sampled lifted kernel at one
sample is integrable for counting measure. -/
private theorem integrable_count_of_le_lift_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (K : C𝔽 × C𝔽 → ℂ) (p : ℝ≥0ˣ × N𝔽) {G : Fˣ → ℂ}
    (hle : ∀ ξ, ‖G ξ‖ ≤ ‖lift(b, K) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1)‖) :
    Integrable G (Measure.count : Measure Fˣ) := by
  have hW0 (x y : I𝔽) : 0 ≤ W(b) (x, y) :=
    integral_nonneg fun h ↦ mul_nonneg (hb.2.1 _) (hb.2.1 _)
  have h := hasSum_principal_weight_individualShells hb (τ₀ p.1) (p.2.val * τ₀ p.1)
  simp only [← mul_assoc] at h
  refine integrable_count_iff.mpr (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ξ ↦ (hle ξ).trans_eq ?_) (h.summable.mul_right ‖K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1))‖))
  rw [lift_sample_individualShells, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 _ _)]

end Bridge

/-- The successive shell indicators are measurable. -/
private theorem measurable_shellIndicator_individualShells (S : Finset V) (k : ℕ) :
    Measurable fun z : I𝔽 ↦ divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
      divisorialIndicator (primaryDivisorialPlaces F S k) z :=
  (continuous_shellIndicator_individualShells S k).measurable

/-- The sampled shell kernel is measurable for counting measure times the sampling
measure. -/
private theorem aestronglyMeasurable_shell_individualShells {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (S : Finset V) (k : ℕ) (K : C𝔽 × C𝔽 → ℂ)
    (E : Set N𝔽) (hK : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1)))
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) :
    AEStronglyMeasurable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      divisorialKernelDifference S k (lift(b, K))
        (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)) ((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) := by
  have hm := aestronglyMeasurable_cut_individualShells hb K E hK
    (a := fun z ↦ divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) z -
      divisorialIndicator (primaryDivisorialPlaces F S k) z)
    (measurable_shellIndicator_individualShells S k)
  simpa only [divisorialKernelDifference] using hm

/-- A shell kernel is bounded by the lifted kernel. -/
private theorem norm_shell_le_individualShells (b : I𝔽 → ℝ) (S : Finset V) (k : ℕ)
    (K : C𝔽 × C𝔽 → ℂ) (x y : I𝔽) :
    ‖divisorialKernelDifference S k (lift(b, K)) (x, y)‖ ≤ ‖lift(b, K) (x, y)‖ := by
  rw [divisorialKernelDifference, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (shellIndicator_individualShells S k _).2

/-- Paper: Proposition 12.2.2.2(2), p. 508, as used in (11.3.2.1), p. 495.
For every normalized indentation, no invariance assumed, and every quotient kernel integrable
on the sampled pairs, the shell integral of (11.3.2.1) is the integral of the kernel against
the change, through the packet of the shell, in the prefix mass `divisorialIndentationPrefixMass`:
the probability that two independent principal translates have matching valuations. The sum
over the principal translates and the two integrals converge absolutely.
Reconstruction: the weight (11.3.2.2) is replaced by the normalized lift (12.2.2.2) of the
indentation, as in `orbitalShell_invariantLift_integral_eq_zero`; the printed weight vanishes off
a null set (F244). This integrates the pointwise formula
`hasSum_divisorialKernelDifference_indentation_prefixMass` (#7497).
Deviation: Page 508 gives (12.2.2.4)–(12.2.2.7) only for the sum over all translates; the
individual weight here depends on the indentation (I292). -/
theorem shellIntegral_eq_integral_prefixMass {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (S : Finset V) (k : ℕ)
    (K : C𝔽 × C𝔽 → ℂ) (E : Set N𝔽)
    (hK : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1)))
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) :
    (∑' ξ : Fˣ, ∫ t, ∫ g in E,
      divisorialKernelDifference S k (lift(b, K)) (τ₀ t, principal ξ * g.val * τ₀ t)
      ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar) =
    ∫ t, ∫ g in E,
      (((mass(primaryDivisorialPlaces F S (k + 1), b, τ₀ t, g.val * τ₀ t) -
          mass(primaryDivisorialPlaces F S k, b, τ₀ t, g.val * τ₀ t) : ℝ) : ℂ) *
        K (π𝔽 (τ₀ t), π𝔽 (g.val * τ₀ t)))
      ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar := by
  have hle (q : Fˣ × (ℝ≥0ˣ × N𝔽)) :
      ‖divisorialKernelDifference S k (lift(b, K))
          (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)‖ ≤
        ‖lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)‖ :=
    norm_shell_le_individualShells b S k K _ _
  have hG : Integrable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      divisorialKernelDifference S k (lift(b, K))
        (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)) ((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) :=
    integrable_of_le_lift_individualShells hb K E hK
      (aestronglyMeasurable_shell_individualShells hb S k K E hK) hle
  have hs (p : ℝ≥0ˣ × N𝔽) : Integrable (fun ξ : Fˣ ↦
      divisorialKernelDifference S k (lift(b, K)) (τ₀ p.1, principal ξ * p.2.val * τ₀ p.1))
      (Measure.count : Measure Fˣ) :=
    integrable_count_of_le_lift_individualShells hb K p fun ξ ↦ hle (ξ, p)
  rw [tsum_integral_eq_integral_individualShells E
      (G := fun ξ t g ↦ divisorialKernelDifference S k (lift(b, K))
        (τ₀ t, principal ξ * g.val * τ₀ t)) hG,
    integral_eq_integral_tsum_individualShells E
      (G := fun ξ t g ↦ divisorialKernelDifference S k (lift(b, K))
        (τ₀ t, principal ξ * g.val * τ₀ t)) hG hs]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  have h := hasSum_divisorialKernelDifference_indentation_prefixMass S k hb K
    (τ₀ t) (g.val * τ₀ t)
  simp only [← mul_assoc] at h
  exact h.tsum_eq

/-- Paper: §11.3.1.1, p. 491, (11.3.1.4), p. 494, and Proposition 12.2.2.2(2), p. 508.
At a saturated base the shell integrals of (11.3.2.1), for every normalized indentation and
every quotient kernel integrable on the sampled pairs, sum absolutely to the sampled integral of
the `S`-local restriction of the lifted kernel minus the sampled integral of the whole lifted
kernel.
Reconstruction: the kernel is lifted by a normalized indentation, as in
`shellIntegral_eq_integral_prefixMass`. The pointwise telescoping is
`hasSum_divisorialKernelDifference`; the sum is exchanged with the integrals by dominated
convergence, since at each sampled pair at most one shell is nonzero. -/
theorem hasSum_shellIntegral {b : I𝔽 → ℝ}
    (hb : IsIndentation H𝔽 Measure.count b) (S : Finset V)
    (hS : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S)
    (K : C𝔽 × C𝔽 → ℂ) (E : Set N𝔽)
    (hK : Integrable (fun p : ℝ≥0ˣ × N𝔽 ↦ K (π𝔽 (τ₀ p.1), π𝔽 (p.2.val * τ₀ p.1)))
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) :
    HasSum (fun k ↦ ∑' ξ : Fˣ, ∫ t, ∫ g in E,
      divisorialKernelDifference S k (lift(b, K)) (τ₀ t, principal ξ * g.val * τ₀ t)
      ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar)
      ((∑' ξ : Fˣ, ∫ t, ∫ g in E,
        (sLocalDivisorialStratum F S).indicator
          (fun _ ↦ lift(b, K) (τ₀ t, principal ξ * g.val * τ₀ t)) (principal ξ * g.val * τ₀ t)
        ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar) -
       ∑' ξ : Fˣ, ∫ t, ∫ g in E, lift(b, K) (τ₀ t, principal ξ * g.val * τ₀ t)
        ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar) := by
  let := sFinite_normOne_individualShells E
  let := sFinite_positiveRealHaar_individualShells
  have hL : Integrable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
      ((Measure.count : Measure Fˣ).prod
        (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) :=
    integrable_lift_individualShells hb K E hK
  have hFk (k : ℕ) : Integrable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      divisorialKernelDifference S k (lift(b, K))
        (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)) ((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) := by
    exact integrable_of_le_lift_individualShells hb K E hK
      (aestronglyMeasurable_shell_individualShells hb S k K E hK)
      fun q ↦ norm_shell_le_individualShells b S k K _ _
  have hFSeq (q : Fˣ × (ℝ≥0ˣ × N𝔽)) :
      (sLocalDivisorialStratum F S).indicator
          (fun _ ↦ lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
          (principal q.1 * q.2.2.val * τ₀ q.2.1) =
        (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ))
          (principal q.1 * q.2.2.val * τ₀ q.2.1) *
          lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1) := by
    by_cases hq : principal q.1 * q.2.2.val * τ₀ q.2.1 ∈ sLocalDivisorialStratum F S <;>
      simp [hq]
  have hFS : Integrable (fun q : Fˣ × (ℝ≥0ˣ × N𝔽) ↦
      (sLocalDivisorialStratum F S).indicator
          (fun _ ↦ lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
          (principal q.1 * q.2.2.val * τ₀ q.2.1)) ((Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E))) := by
    simp only [hFSeq]
    refine integrable_of_le_lift_individualShells hb K E hK
      (aestronglyMeasurable_cut_individualShells hb K E hK
        (a := (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)))
        (continuous_sLocalIndicator_individualShells S).measurable) fun q ↦ ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    by_cases hq : principal q.1 * q.2.2.val * τ₀ q.2.1 ∈ sLocalDivisorialStratum F S <;>
      simp [hq]
  have hbound (q : Fˣ × (ℝ≥0ˣ × N𝔽)) :
      ∑' k, ‖divisorialIndicator (primaryDivisorialPlaces F S (k + 1))
            (principal q.1 * q.2.2.val * τ₀ q.2.1) -
          divisorialIndicator (primaryDivisorialPlaces F S k)
            (principal q.1 * q.2.2.val * τ₀ q.2.1)‖ *
          ‖lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)‖ =
        ‖(sLocalDivisorialStratum F S).indicator
            (fun _ ↦ lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
            (principal q.1 * q.2.2.val * τ₀ q.2.1) -
          lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)‖ := by
    rw [tsum_mul_right, (hasSum_norm_shellIndicator_individualShells S hS _).tsum_eq, hFSeq,
      ← sub_one_mul, norm_mul]
  have hDC := hasSum_integral_of_dominated_convergence
    (μ := (Measure.count : Measure Fˣ).prod
      (positiveRealHaar.prod ((normOneIdeleTamagawaMeasure F).restrict E)))
    (F := fun k q ↦ divisorialKernelDifference S k (lift(b, K))
        (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
    (f := fun q ↦ (sLocalDivisorialStratum F S).indicator
          (fun _ ↦ lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
          (principal q.1 * q.2.2.val * τ₀ q.2.1) -
          lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
    (fun k q ↦ ‖divisorialIndicator (primaryDivisorialPlaces F S (k + 1))
            (principal q.1 * q.2.2.val * τ₀ q.2.1) -
          divisorialIndicator (primaryDivisorialPlaces F S k)
            (principal q.1 * q.2.2.val * τ₀ q.2.1)‖ *
          ‖lift(b, K) (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1)‖)
    (fun k ↦ (hFk k).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun q ↦ by rw [divisorialKernelDifference, norm_mul])
    (Eventually.of_forall fun q ↦
      (hasSum_norm_shellIndicator_individualShells S hS _).summable.mul_right _)
    (by simpa only [hbound, Pi.sub_apply] using (hFS.sub hL).norm)
    (Eventually.of_forall fun q ↦ hasSum_divisorialKernelDifference S hS (lift(b, K))
      (τ₀ q.2.1, principal q.1 * q.2.2.val * τ₀ q.2.1))
  rw [integral_sub hFS hL] at hDC
  rw [tsum_integral_eq_integral_individualShells E
      (G := fun ξ t g ↦ (sLocalDivisorialStratum F S).indicator
          (fun _ ↦ lift(b, K) (τ₀ t, principal ξ * g.val * τ₀ t)) (principal ξ * g.val * τ₀ t))
      hFS,
    tsum_integral_eq_integral_individualShells E
      (G := fun ξ t g ↦ lift(b, K) (τ₀ t, principal ξ * g.val * τ₀ t)) hL]
  refine hDC.congr_fun fun k ↦ ?_
  exact tsum_integral_eq_integral_individualShells E
    (G := fun ξ t g ↦ divisorialKernelDifference S k (lift(b, K))
      (τ₀ t, principal ξ * g.val * τ₀ t)) (hFk k)

end Shells
end RiemannMasullo.Isolated
