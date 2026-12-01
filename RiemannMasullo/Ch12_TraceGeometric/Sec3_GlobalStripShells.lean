module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5
public import RiemannMasullo.Ch12_TraceGeometric.Sec1b
public import RiemannMasullo.Ch11_ShellStructure.Sec3_IndividualShells
import RiemannMasullo.Ch09_HardySobolev.Sec3

/-! # Global to S-local deconstruction of the geometric kernel: the off-base shells

Section 12.3, p. 514, is titled "global to S-local deconstruction of the geometric kernel". The
proof of Theorem 12.5.1.1, p. 520, takes from (11.3.1.4), p. 494, and Theorem 11.3.2.1, p. 495,
through Proposition 12.2.2.2(2), p. 508, that the shells of the smoothened global strip geometric
kernel at the places outside the base carry no mass, so that its `S`-local part integrates to the
whole diagonal of (12.5.1.4). `Ch11_ShellStructure/Sec3_IndividualShells.lean` proves this for an
arbitrary quotient kernel that is locally integrable, regular almost everywhere on the diagonal
for the projected D′-sequence and has an integrable smoothened diagonal, lifted by a normalized
indentation whose weight is invariant under norm dilation
(`skewDiagonal_offBase_shells_eq_zero_of_invariant`). This file checks those three hypotheses for
the kernel p. 520 integrates: `globalStripGeometricKernel` at the critical twist `a = 1/2`, a
half-width `α > 0` and a Sobolev order `s ≥ 3`, with its projective tensor. Nothing imports it.

* `globalStripSpectralKernel_locallyIntegrable_ae_diagonal_regular` and
  `globalStripGeometricKernel_locallyIntegrable_ae_diagonal_regular`: the strip kernels of
  Definition 10.4.3.7 are locally integrable and regular almost everywhere on the diagonal for
  every Borel D′-sequence, as Theorem 12.1.1.3(1) states for the line kernels.
* `integrable_smoothenedStripGeometricKernel_diagonal` and
  `integral_smoothenedStripGeometricKernel_diagonal_congr_dPrimeSequence`: the smoothened diagonal
  is Haar-integrable and its integral does not depend on the D′-sequence. Main's
  `integral_smoothenedStripGeometricKernel_diagonal` also gives this, but its statement names
  `spectralStripConvolution_nuclear`, which rests on the recorded gap
  `spectralStripConvolution_traceCauchy_compact_block_series`; the proofs here avoid it.
* `globalStripGeometricKernel_offBase_shells_eq_zero`: for such a lift there is a finite set `T`
  of places such that for every saturated base containing `T` every off-base shell of the second
  skew diagonal vanishes and the `S`-local cut integrates to the whole smoothened diagonal.
* `exists_saturated_subsingleton_picard_superset`: every finite set of places lies in a saturated
  base with trivial Picard group.
* `exists_normSection_invariant_globalStripGeometricKernel_offBase_shells_eq_zero`: the canonical
  section's invariant lift (`exists_normSection_invariant_indentation`) as the instance, with the
  Tamagawa measures and the closed-strip zero sum of (12.5.1.4).

## The lift and the order of choices

The finite set `T` depends on the lift, and the base must contain it; it is not known which lift
the author intends (ERRATA I292). Page 520 fixes the base from the test alone. The step holds for
every normalized lift whose weight is invariant under norm dilation once the base is chosen after
the lift, containing its `T`, which the conditions of p. 520 allow, since each of them survives
enlarging the base. It can fail for a base fixed first: mrshu ("A normalized shell counterexample
under the exact p. 520 support restriction", issue #5571, 29 November 2026; mathematics, not
formalized here) takes, over `ℚ`, a base meeting every condition of p. 520, a prime `q` outside
it and the averaged lifts `b_N(x) = N⁻¹ ∑_{j<N} b₀(q^{-j} x)` of `b₀ = ½ 1_{ℝ^× × Ẑ^×}`, and
finds the `S`-local part `1/N` of the diagonal and the shell at `q` equal to `-(1 - 1/N)` times
it. These lifts are themselves invariant under the archimedean canonical section, so the theorem
here applies to them as well, with `q` in their `T`: what fails is the order of the choices, not
the invariance.

Nothing here identifies the `S`-local part with the local terms of Theorem 12.4.1.1 (#7353, #7354).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped ENNReal NNReal NumberField.AdeleRing Pointwise

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "logNorm" => (logIdeleClassNorm F)
local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs₁(hs)))
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "stripTensorExists(" hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) (1 / 2) hα hs₀(hs)))
local notation "kspec(" hα ", " hs ", " φ ", " hK ")" =>
  (globalStripSpectralKernel (F := F) (1 / 2) hα hs₁(hs) φ hK : C𝔽 × C𝔽 → ℂ)
local notation "kgeom(" hα ", " hs ", " φ ", " hK ")" =>
  (globalStripGeometricKernel (F := F) (1 / 2) hα hs₁(hs) φ hK)
local notation "C₁" => (ideleClassNorm F).ker
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ :
  IsModulation m𝔽)
local notation "M(" φ ", " c ")" =>
  modulatedFourierMellin m𝔽 univ hm𝔽 μ𝔽 (φ : BruhatCompactSupport C𝔽).val c
local notation "twist(" χ ", " s ")" => ideleClassNormTwist (F := F) χ s

section KernelRegularity

/-- The Hardy–Sobolev density is positive (copied from the private
`intervalSobolevDensity_pos'` of `Ch09_HardySobolev/Sec3`). -/
private theorem intervalSobolevDensity_pos_globalStripShells (a b s t : ℝ) :
    0 < intervalSobolevDensity a b s t := by
  unfold intervalSobolevDensity
  exact mul_pos (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)

/-- The Sobolev weight of the strip, as a function of the idele class, is continuous (after the
private `continuous_intervalSobolevDensity` of `Ch09_HardySobolev/Sec3`). -/
private theorem continuous_stripWeight_globalStripShells (α s : ℝ) :
    Continuous (fun g : C𝔽 ↦ intervalSobolevDensity (-α) α s (logNorm g)) := by
  have hw : Continuous (intervalSobolevDensity (-α) α s) := by
    unfold intervalSobolevDensity
    refine Continuous.mul (by fun_prop) (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl ?_)
    positivity
  have ht : Continuous (fun g : C𝔽 ↦ logNorm g) :=
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp
      (isProperMap_ideleClassNorm F).continuous))).log fun _ ↦
        ne_of_gt (NNReal.coe_pos.mpr (Units.zero_lt _))
  exact hw.comp ht

/-- A kernel square-integrable for a product of continuous positive densities is locally
integrable for product Haar measure (copied from the private
`locallyIntegrable_of_weighted_memLp_prod` of `Ch12_TraceGeometric/Sec1a`). -/
private theorem locallyIntegrable_of_weighted_memLp_prod_globalStripShells {G : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ ν : Measure G} [μ.IsHaarMeasure] [IsFiniteMeasureOnCompacts ν]
    {f : G → ℝ≥0} {k : Lp ℂ 2 (ν.prod ν)} {κ : G × G → ℂ}
    (hκ : κ =ᵐ[ν.prod ν] k) (hf : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hν : ν = μ.withDensity (fun x ↦ ↑(f x))) :
    LocallyIntegrable κ (μ.prod μ) := by
  let w (p : G × G) := f p.1 * f p.2
  have hw : Continuous w := (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have hwpos (p : G × G) : 0 < (w p : ℝ) := by
    exact_mod_cast mul_pos (hf_pos p.1) (hf_pos p.2)
  have hprod : ν.prod ν = (μ.prod μ).withDensity (fun p ↦ (w p : ENNReal)) := by
    rw [hν]
    have hm : Measurable (fun x ↦ (f x : ENNReal)) := (ENNReal.continuous_coe.comp hf).measurable
    simpa only [w, ENNReal.coe_mul] using (prod_withDensity (μ := μ) (ν := μ) hm hm)
  have hloc := ((Lp.memLp k).locallyIntegrable one_le_two).congr hκ.symm
  have hweighted : LocallyIntegrable (fun p ↦ (w p : ℝ) • κ p) (μ.prod μ) := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have hi := hloc.integrableOn_isCompact hK
    rw [IntegrableOn, hprod, restrict_withDensity hK.measurableSet] at hi
    exact (integrable_withDensity_iff_integrable_smul hw.measurable).mp hi
  have hinv : Continuous (fun p ↦ (w p : ℝ)⁻¹) :=
    (NNReal.continuous_coe.comp hw).inv₀ (fun p ↦ (hwpos p).ne')
  refine (hweighted.continuous_smul hinv).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [smul_smul, inv_mul_cancel₀ (hwpos p).ne', one_smul]

/-- Paper: Theorem 12.1.1.3(1), p. 502, for the strip kernels of Definition 10.4.3.7, p. 473,
which (12.5.1.4), p. 520, integrates. The global strip spectral kernel is locally integrable for
product Haar measure, and for every Borel D′-sequence its product averages converge at
Haar-almost every diagonal point.
Deviation: The kernel is the mixed-weight class of Definition 10.4.3.7 in Lean; the regularity
comes from its Hilbert–Schmidt representative, the kernel divided by the input weight, whose
operator, convolution after spectral projection, is nuclear because it has a projective
tensor. -/
theorem globalStripSpectralKernel_locallyIntegrable_ae_diagonal_regular
    (φ : BruhatCompactSupport C𝔽) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (hK : stripTensorExists(hα.le, hs, φ))
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    LocallyIntegrable kspec(hα.le, hs, φ, hK) ((μ𝔽).prod μ𝔽) ∧
      ∀ᵐ x ∂μ𝔽, (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n)
        kspec(hα.le, hs, φ, hK) := by
  let w (g : C𝔽) : ℝ := intervalSobolevDensity (-α) α s (logNorm g)
  let ν : Measure C𝔽 := (μ𝔽).withDensity (fun g ↦ ENNReal.ofReal (w g))
  let κHS : C𝔽 × C𝔽 → ℂ := fun p ↦ ((w p.2)⁻¹ : ℝ) • kspec(hα.le, hs, φ, hK) p
  have hw_cont : Continuous w := continuous_stripWeight_globalStripShells (F := F) α s
  have hw_pos (g : C𝔽) : 0 < w g := intervalSobolevDensity_pos_globalStripShells _ _ _ _
  let fNN : C𝔽 → ℝ≥0 := fun g ↦ ⟨w g, (hw_pos g).le⟩
  have hf_cont : Continuous fNN := hw_cont.subtype_mk _
  have hf_pos (g : C𝔽) : 0 < fNN g := hw_pos g
  have hν : ν = (μ𝔽).withDensity (fun g ↦ (fNN g : ENNReal)) :=
    congrArg (μ𝔽).withDensity (funext fun g ↦ ENNReal.ofReal_eq_coe_nnreal (hw_pos g).le)
  let : IsLocallyFiniteMeasure ν := sobolevKernelWeight_locallyFinite (F := F) α s
  have hnuc : IsNuclearOperator ((hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα.le)) hs₀(hs)
      φ).comp (spectralProjection (F := F) (1 / 2) hα.le hs₀(hs))) :=
    hK.choose_spec ▸ (isNuclearOperator_iff_isBanachNuclear _).mpr
      ((isBanachNuclear_iff_mem_range _).mpr ⟨_, rfl⟩)
  obtain ⟨hk, hk_op⟩ :=
    spectralStripKernel_hilbertSchmidt (F := F) (1 / 2) hα.le hs₁(hs) φ (by norm_num) hK
  have hκHS : κHS =ᵐ[ν.prod ν] hk.toLp κHS := hk.coeFn_toLp.symm
  have hT_HS : IsNuclearOperator (integralKernelOperator ν (hk.toLp κHS)).val :=
    (congrArg (fun L ↦ IsNuclearOperator L) hk_op).mpr hnuc
  have hmul_eq : (fun p : C𝔽 × C𝔽 ↦ (w p.2 : ℂ) * κHS p) = kspec(hα.le, hs, φ, hK) := by
    funext p
    simp only [κHS, Complex.real_smul, Complex.ofReal_inv]
    exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hw_pos p.2).ne') _
  have hloc_HS : LocallyIntegrable κHS ((μ𝔽).prod μ𝔽) :=
    locallyIntegrable_of_weighted_memLp_prod_globalStripShells hκHS hf_cont hf_pos hν
  refine ⟨?_, ?_⟩
  · rw [← hmul_eq]
    have hcont2 : Continuous (fun p : C𝔽 × C𝔽 ↦ (w p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (hw_cont.comp continuous_snd)
    simpa only [smul_eq_mul] using hloc_HS.continuous_smul hcont2
  · have hae := dSequenceKernelSmoothening_mul_continuous_snd_diagonal hU hBorel hf_cont hf_pos
      hν hκHS hT_HS (fun x ↦ (w x : ℂ)) (Complex.continuous_ofReal.comp hw_cont)
    rw [hmul_eq] at hae
    exact hae.mono fun _ h ↦ h.1

/-- At Haar-almost every point the diagonal of the geometric strip kernel is regular and its
smoothening is the test at the identity minus that of the spectral strip kernel (after the private
`ae_diagonal_globalLineGeometricKernel_eq_sub` of `Ch12_TraceGeometric/Sec1b`, which does this for
the line kernels). -/
private theorem ae_diagonal_globalStripGeometricKernel_eq_sub_globalStripShells
    (φ : BruhatCompactSupport C𝔽) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (hK : stripTensorExists(hα.le, hs, φ))
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    LocallyIntegrable kgeom(hα.le, hs, φ, hK) ((μ𝔽).prod μ𝔽) ∧
      ∀ᵐ x ∂μ𝔽, (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n)
        kgeom(hα.le, hs, φ, hK) ∧
        dSequenceKernelSmoothening μ𝔽 U kgeom(hα.le, hs, φ, hK) (x, x) =
          φ.val 1 - dSequenceKernelSmoothening μ𝔽 U kspec(hα.le, hs, φ, hK) (x, x) := by
  obtain ⟨hloc_spec, hae_spec⟩ :=
    globalStripSpectralKernel_locallyIntegrable_ae_diagonal_regular φ hα hs hK hU hBorel
  have hdef : kgeom(hα.le, hs, φ, hK) =
      fun p ↦ φ.val (p.1 * p.2⁻¹) - kspec(hα.le, hs, φ, hK) p := rfl
  have hc : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hconv : Continuous (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹)) :=
    hc.comp (continuous_fst.mul continuous_snd.inv)
  refine ⟨?_, ?_⟩
  · rw [hdef]
    exact hconv.locallyIntegrable.sub hloc_spec
  have rectSeq [m : MeasurableSpace (C𝔽 × C𝔽)] (hm : m = borel _)
      (η : Measure (C𝔽 × C𝔽)) [η.IsHaarMeasure]
      (hrect : ∀ v w : Set C𝔽, MeasurableSet v → MeasurableSet w →
        η (v ×ˢ w) = (μ𝔽) v * (μ𝔽) w) :
      IsDPrimeSequence η (fun n ↦ U n ×ˢ U n) := by
    subst m
    exact IsDPrimeSequence.prod hrect hU hU
  have hseq : IsDPrimeSequence ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n) :=
    rectSeq BorelSpace.measurable_eq _ (fun v w _ _ ↦ Measure.prod_prod v w)
  filter_upwards [hae_spec] with x hxreg
  obtain ⟨hconv_int, hconv_lim⟩ := diagonal_mem_convolutionKernelRegularSet_averages hU hBorel φ x
  obtain ⟨W, hW, hiW⟩ := hloc_spec (x, x)
  have hpre : (fun y : C𝔽 × C𝔽 ↦ (x, x) * y) ⁻¹' W ∈ 𝓝 (1 : C𝔽 × C𝔽) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨N, hN⟩ := hseq.2 _ hpre
  have hspec_int : ∀ᶠ n in atTop,
      IntegrableOn kspec(hα.le, hs, φ, hK) ((x, x) • (U n ×ˢ U n)) ((μ𝔽).prod μ𝔽) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hiW.mono_set (Set.smul_set_subset_iff.mpr fun _ hy ↦ hN (hseq.1.2.1 hn hy))
  obtain ⟨v, hv⟩ := hxreg
  have hreg0 : (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n)
      kspec(hα.le, hs, φ, hK) := ⟨v, hv⟩
  have hv_eq : dSequenceKernelSmoothening μ𝔽 U kspec(hα.le, hs, φ, hK) (x, x) = v := by
    simpa only [dSequenceKernelSmoothening, dSequenceSmootheningOrZero, dite_eq_left hreg0,
      dSequenceSmoothening] using hv.limUnder_eq
  have hsub_avg : ∀ᶠ n in atTop,
      dSequenceAverage ((μ𝔽).prod μ𝔽) (U n ×ˢ U n) kgeom(hα.le, hs, φ, hK) (x, x) =
        dSequenceAverage ((μ𝔽).prod μ𝔽) (U n ×ˢ U n)
          (fun p : C𝔽 × C𝔽 ↦ φ.val (p.1 * p.2⁻¹)) (x, x) -
          dSequenceAverage ((μ𝔽).prod μ𝔽) (U n ×ˢ U n) kspec(hα.le, hs, φ, hK) (x, x) := by
    filter_upwards [hconv_int, hspec_int] with n h1 h2
    rw [hdef]
    exact setAverage_fun_sub h1 h2
  have hlim : Tendsto (fun n ↦ dSequenceAverage ((μ𝔽).prod μ𝔽) (U n ×ˢ U n)
      kgeom(hα.le, hs, φ, hK) (x, x)) atTop (𝓝 (φ.val 1 - v)) :=
    (hconv_lim.sub hv).congr' (hsub_avg.mono fun _ h ↦ h.symm)
  have hreg_g : (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n)
      kgeom(hα.le, hs, φ, hK) := ⟨φ.val 1 - v, hlim⟩
  refine ⟨hreg_g, ?_⟩
  rw [hv_eq]
  simpa only [dSequenceKernelSmoothening, dSequenceSmootheningOrZero, dite_eq_left hreg_g,
    dSequenceSmoothening] using hlim.limUnder_eq

/-- Paper: Theorem 12.1.1.3(1), p. 502, for the geometric strip kernel of Definition 10.4.3.7(2),
p. 473, which (12.5.1.4), p. 520, integrates. The global strip geometric kernel is locally
integrable for product Haar measure, and for every Borel D′-sequence its product averages
converge at Haar-almost every diagonal point: the convolution part is continuous, and the
spectral part is `globalStripSpectralKernel_locallyIntegrable_ae_diagonal_regular`. -/
theorem globalStripGeometricKernel_locallyIntegrable_ae_diagonal_regular
    (φ : BruhatCompactSupport C𝔽) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (hK : stripTensorExists(hα.le, hs, φ))
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    LocallyIntegrable kgeom(hα.le, hs, φ, hK) ((μ𝔽).prod μ𝔽) ∧
      ∀ᵐ x ∂μ𝔽, (x, x) ∈ dSequenceRegularSet ((μ𝔽).prod μ𝔽) (fun n ↦ U n ×ˢ U n)
        kgeom(hα.le, hs, φ, hK) := by
  obtain ⟨hloc, hae⟩ :=
    ae_diagonal_globalStripGeometricKernel_eq_sub_globalStripShells φ hα hs hK hU hBorel
  exact ⟨hloc, hae.mono fun _ h ↦ h.1⟩

/-- The weighted Hilbert–Schmidt diagonal formula transferred to Haar measure (copied from the
private `stripDiagonal_withDensity` of `Ch12_TraceGeometric/Sec5`). -/
private theorem stripDiagonal_withDensity_globalStripShells {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G}
    [μ.IsHaarMeasure] [IsFiniteMeasureOnCompacts ν] [ν.InnerRegular] {U : ℕ → Set G}
    (hU : IsDPrimeSequence μ U) (hBorel : ∀ n, MeasurableSet (U n))
    {w : G → ℝ≥0} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (hν : ν = μ.withDensity (fun x ↦ ↑(w x)))
    {k : Lp ℂ 2 (ν.prod ν)} {κ K : G × G → ℂ}
    (hκ : κ =ᵐ[ν.prod ν] k) (hK : ∀ p, K p = ((w p.2 : ℝ) : ℂ) * κ p)
    (hT : IsNuclearOperator (integralKernelOperator ν k).val) :
    Integrable (fun x ↦ dSequenceKernelSmoothening μ U K (x, x)) μ ∧
      (∫ x, dSequenceKernelSmoothening μ U K (x, x) ∂μ) =
        hilbertTrace ⟨(integralKernelOperator ν k).val, hT⟩ := by
  have hd := dSequenceKernelSmoothening_mul_continuous_snd_diagonal hU hBorel hw hp hν hκ hT
    (fun x ↦ ((w x : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp hw))
  rw [← funext hK] at hd
  have hdiag : (fun x ↦ w x • dSequenceKernelSmoothening μ U κ (x, x)) =ᵐ[μ]
      fun x ↦ dSequenceKernelSmoothening μ U K (x, x) := by
    filter_upwards [hd] with x hx
    rw [hx.2]
    change (w x : ℝ) • dSequenceKernelSmoothening μ U κ (x, x) = _
    rw [Complex.real_smul]
  obtain ⟨hi, heq⟩ := integral_dSequenceKernelSmoothening_diagonal hκ hU hBorel hw hp hν hT
  rw [hν, integrable_withDensity_iff_integrable_smul hw.measurable] at hi
  have hchange : (∫ x, dSequenceKernelSmoothening μ U κ (x, x) ∂ν) =
      ∫ x, w x • dSequenceKernelSmoothening μ U κ (x, x) ∂μ := by
    rw [hν, integral_withDensity_eq_integral_smul hw.measurable]
  exact ⟨hi.congr hdiag, (integral_congr_ae hdiag.symm).trans (hchange.symm.trans heq)⟩

/-- The smoothened diagonal of the global strip spectral kernel is Haar-integrable for every Borel
D′-sequence, with an integral that does not depend on the sequence: it is the trace of the
Hilbert–Schmidt representative, the operator of convolution after spectral projection. -/
private theorem exists_integral_globalStripSpectralKernel_diagonal_globalStripShells
    (φ : BruhatCompactSupport C𝔽) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (hK : stripTensorExists(hα.le, hs, φ)) :
    ∃ c : ℂ, ∀ {U : ℕ → Set C𝔽}, IsDPrimeSequence μ𝔽 U → (∀ n, MeasurableSet (U n)) →
      Integrable (fun x ↦ dSequenceKernelSmoothening μ𝔽 U kspec(hα.le, hs, φ, hK) (x, x)) μ𝔽 ∧
        (∫ x, dSequenceKernelSmoothening μ𝔽 U kspec(hα.le, hs, φ, hK) (x, x) ∂μ𝔽) = c := by
  let w (g : C𝔽) : ℝ := intervalSobolevDensity (-α) α s (logNorm g)
  let ν : Measure C𝔽 := (μ𝔽).withDensity (fun g ↦ ENNReal.ofReal (w g))
  let κHS : C𝔽 × C𝔽 → ℂ := fun p ↦ ((w p.2)⁻¹ : ℝ) • kspec(hα.le, hs, φ, hK) p
  have hw_cont : Continuous w := continuous_stripWeight_globalStripShells (F := F) α s
  have hw_pos (g : C𝔽) : 0 < w g := intervalSobolevDensity_pos_globalStripShells _ _ _ _
  let fNN : C𝔽 → ℝ≥0 := fun g ↦ ⟨w g, (hw_pos g).le⟩
  have hf_cont : Continuous fNN := hw_cont.subtype_mk _
  have hf_pos (g : C𝔽) : 0 < fNN g := hw_pos g
  have hν : ν = (μ𝔽).withDensity (fun g ↦ (fNN g : ENNReal)) :=
    congrArg (μ𝔽).withDensity (funext fun g ↦ ENNReal.ofReal_eq_coe_nnreal (hw_pos g).le)
  let : IsLocallyFiniteMeasure ν := sobolevKernelWeight_locallyFinite (F := F) α s
  have hnuc : IsNuclearOperator ((hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα.le)) hs₀(hs)
      φ).comp (spectralProjection (F := F) (1 / 2) hα.le hs₀(hs))) :=
    hK.choose_spec ▸ (isNuclearOperator_iff_isBanachNuclear _).mpr
      ((isBanachNuclear_iff_mem_range _).mpr ⟨_, rfl⟩)
  obtain ⟨hk, hk_op⟩ :=
    spectralStripKernel_hilbertSchmidt (F := F) (1 / 2) hα.le hs₁(hs) φ (by norm_num) hK
  have hκHS : κHS =ᵐ[ν.prod ν] hk.toLp κHS := hk.coeFn_toLp.symm
  have hT_HS : IsNuclearOperator (integralKernelOperator ν (hk.toLp κHS)).val :=
    (congrArg (fun L ↦ IsNuclearOperator L) hk_op).mpr hnuc
  have hKw (p : C𝔽 × C𝔽) : kspec(hα.le, hs, φ, hK) p = ((fNN p.2 : ℝ) : ℂ) * κHS p := by
    change _ = (w p.2 : ℂ) * (((w p.2)⁻¹ : ℝ) • kspec(hα.le, hs, φ, hK) p)
    rw [Complex.real_smul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hw_pos p.2).ne')]
  exact ⟨_, fun hU hBorel ↦
    stripDiagonal_withDensity_globalStripShells hU hBorel hf_cont hf_pos hν hκHS hKw hT_HS⟩

/-- For a test vanishing at the identity, the smoothened diagonal of the global strip geometric
kernel is minus that of the spectral kernel almost everywhere, so the statement of
`exists_integral_globalStripSpectralKernel_diagonal_globalStripShells` carries over. -/
private theorem exists_integral_globalStripGeometricKernel_diagonal_globalStripShells
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (hK : stripTensorExists(hα.le, hs, φ)) :
    ∃ c : ℂ, ∀ {U : ℕ → Set C𝔽}, IsDPrimeSequence μ𝔽 U → (∀ n, MeasurableSet (U n)) →
      Integrable (fun x ↦ dSequenceKernelSmoothening μ𝔽 U kgeom(hα.le, hs, φ, hK) (x, x)) μ𝔽 ∧
        (∫ x, dSequenceKernelSmoothening μ𝔽 U kgeom(hα.le, hs, φ, hK) (x, x) ∂μ𝔽) = -c := by
  obtain ⟨c, hc⟩ :=
    exists_integral_globalStripSpectralKernel_diagonal_globalStripShells φ hα hs hK
  refine ⟨c, fun {U} hU hBorel ↦ ?_⟩
  obtain ⟨hint, heq⟩ := hc hU hBorel
  have hae : (fun x ↦ dSequenceKernelSmoothening μ𝔽 U kgeom(hα.le, hs, φ, hK) (x, x)) =ᵐ[μ𝔽]
      fun x ↦ -dSequenceKernelSmoothening μ𝔽 U kspec(hα.le, hs, φ, hK) (x, x) := by
    filter_upwards [(ae_diagonal_globalStripGeometricKernel_eq_sub_globalStripShells
      φ hα hs hK hU hBorel).2] with x hx
    rw [hx.2, hφ, zero_sub]
  refine ⟨hint.neg.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_neg, heq]

/-- Paper: (12.5.1.4), p. 520, with Theorem 12.1.1.2(1), p. 499. For a test vanishing at the
identity, the smoothened diagonal of the global strip geometric kernel is Haar-integrable for
every Borel D′-sequence.
Deviation: Main's `integral_smoothenedStripGeometricKernel_diagonal` states this together with
the value of the integral as a quotient trace, whose nuclearity `spectralStripConvolution_nuclear`
rests on the recorded gap `spectralStripConvolution_traceCauchy_compact_block_series`; this
proof goes through the Hilbert–Schmidt representative instead and uses no gap. -/
theorem integrable_smoothenedStripGeometricKernel_diagonal
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (hK : stripTensorExists(hα.le, hs, φ))
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    Integrable (fun x ↦ dSequenceKernelSmoothening μ𝔽 U kgeom(hα.le, hs, φ, hK) (x, x)) μ𝔽 :=
  ((exists_integral_globalStripGeometricKernel_diagonal_globalStripShells φ hφ hα hs hK).choose_spec
    hU hBorel).1

/-- Paper: (12.5.1.4), p. 520, with Theorem 12.1.1.2(1), p. 499. For a test vanishing at the
identity, the Haar integral of the smoothened diagonal of the global strip geometric kernel does
not depend on the Borel D′-sequence: it is minus the trace of convolution after spectral
projection on the strip Sobolev space.
Deviation: See `integrable_smoothenedStripGeometricKernel_diagonal`; the identification of the
value with minus the strip quotient trace (`integral_smoothenedStripGeometricKernel_diagonal`)
is not used. -/
theorem integral_smoothenedStripGeometricKernel_diagonal_congr_dPrimeSequence
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0) {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s)
    (hK : stripTensorExists(hα.le, hs, φ))
    {U U' : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n))
    (hU' : IsDPrimeSequence μ𝔽 U') (hBorel' : ∀ n, MeasurableSet (U' n)) :
    (∫ x, dSequenceKernelSmoothening μ𝔽 U kgeom(hα.le, hs, φ, hK) (x, x) ∂μ𝔽) =
      ∫ x, dSequenceKernelSmoothening μ𝔽 U' kgeom(hα.le, hs, φ, hK) (x, x) ∂μ𝔽 := by
  obtain ⟨c, hc⟩ :=
    exists_integral_globalStripGeometricKernel_diagonal_globalStripShells φ hφ hα hs hK
  rw [(hc hU hBorel).2, (hc hU' hBorel').2]

/-- The zero-sum part of `hasSum_stripZeros_neg_integral_smoothenedDiagonal` of `Sec5`. -/
private theorem hasSum_stripZeros_neg_integral_smoothenedDiagonal_globalStripShells
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s) (hK : stripTensorExists(hα.le, hs, φ))
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hBorel : ∀ n, MeasurableSet (U n)) :
    let shift (c t : ℝ) := (c : ℂ) + (t : ℂ) * Complex.I
    let order (η : PontryaginDual C𝔽) := meromorphicOrderAt (continuedCompletedHeckeL η)
    let Z := {z : PontryaginDual C₁ × ℝ × ℝ //
      z.2.1 ∈ Icc (-α) α ∧ 0 < order (χ z.1) (shift (1 / 2 + z.2.1) z.2.2)}
    let term (z : Z) := ((spectralStripMultiplicity α s z.val.2.1
      (order (χ z.val.1) (shift (1 / 2 + z.val.2.1) z.val.2.2)).untop₀.toNat : ℕ) : ℂ) *
      M(φ, twist(χ z.val.1, shift z.val.2.1 z.val.2.2))
    Summable (fun z ↦ ‖term z‖) ∧
      HasSum term (-∫ x, dSequenceKernelSmoothening μ𝔽 U kgeom(hα.le, hs, φ, hK) (x, x) ∂μ𝔽) :=
  (hasSum_stripZeros_neg_integral_smoothenedDiagonal φ hφ χ hχ hα hs hK U hU hBorel).2

end KernelRegularity

section GlobalStripShells

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b

-- The class group keeps the Borel structure of Sec1, not the quotient σ-algebra of the ideles.
attribute [-instance] QuotientGroup.measurableSpace Quotient.instMeasurableSpace

local instance instIdeleMeasurableSpaceGlobalStripShells : MeasurableSpace I𝔽 := borel _
local instance instIdeleBorelGlobalStripShells : BorelSpace I𝔽 := ⟨rfl⟩

/-- Paper: the proof of Theorem 12.5.1.1, p. 520, step (11.3.1.4) with Theorem 11.3.2.1, p. 495,
and Proposition 12.2.2.2(2), p. 508, for the kernel p. 520 integrates: the global strip geometric
kernel `k` of Definition 10.4.3.7(2), p. 473, at the critical twist `a = 1/2`, half-width `α > 0`
and Sobolev order `s ≥ 3`. For a normalized indentation whose weight is invariant under norm
dilation along the canonical section there is a finite set `T` of places such that, for every
saturated base `S ⊇ T`, every diagonal-indentation situation whose domain lies in the `S`-local
stratum, and Haar measure normalized by Weil's formula against the Tamagawa measure of the class
group, every off-base shell integral of the second skew diagonal of the lifted smoothened kernel
vanishes, and the `S`-local cut integrates to the whole smoothened diagonal `∫ k(x, x)`, which is
integrable and does not depend on the D′-sequence. The test need only vanish at the identity.
Reconstruction: The kernel is lifted by a normalized indentation (12.2.2.2), not by the printed
weight (11.3.2.2) (F244); it is not known which lift the author intends (I292). This is
`skewDiagonal_offBase_shells_eq_zero_of_invariant` (#7898) for this kernel; its three
hypotheses on the quotient kernel are checked here: local integrability, almost-everywhere
regularity of the diagonal for the projected D′-sequence
(`globalStripGeometricKernel_locallyIntegrable_ae_diagonal_regular`), and integrability of the
smoothened diagonal (`integrable_smoothenedStripGeometricKernel_diagonal`).
Deviation: The shells are those of Proposition 12.2.2.2(2) on the second skew diagonal, not of
the quotient diagonal "∫_{C_F} k_p(x, x) dμ" printed on p. 520. The finite set `T` depends on the
lift: the base must be chosen after the lift (see the module docstring). -/
theorem globalStripGeometricKernel_offBase_shells_eq_zero
    [IsTopologicalGroup I𝔽] [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    (φ : BruhatCompactSupport C𝔽) (hφ : φ.val 1 = 0) {α s : ℝ} (hα : 0 < α)
    (hs : 3 ≤ s) (hK : stripTensorExists(hα.le, hs, φ))
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hinv : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b)
      (x * canonicalIdeleNormSection F t, y * canonicalIdeleNormSection F t) = W(b) (x, y)) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      ∀ (μ : Measure I𝔽) [μ.IsHaarMeasure], IsWeilQuotientMeasure H𝔽 μ Measure.count μ𝔽 →
      ∀ {D : Set I𝔽} {U : ℕ → Set I𝔽}, IsDiagonalIndentationSituation H𝔽 μ D U →
        D ⊆ sLocalDivisorialStratum F S →
        let uS := dSequenceKernelSmoothening μ𝔽 (fun n ↦ QuotientGroup.mk' H𝔽 '' U n)
          kgeom(hα.le, hs, φ, hK)
        let Ψ := diagonalIndentationLift H𝔽 (Measure.count : Measure H𝔽) b uS
        (∀ k : ℕ, (∫ x in D, ∑' h : H𝔽,
            (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
              divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
            Ψ (x, (h : I𝔽)⁻¹ * x) ∂μ) = 0) ∧
        (∫ x in D, ∑' h : H𝔽, (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ))
            ((h : I𝔽)⁻¹ * x) * Ψ (x, (h : I𝔽)⁻¹ * x) ∂μ) = ∫ q, uS (q, q) ∂μ𝔽 ∧
        Integrable (fun q ↦ uS (q, q)) μ𝔽 ∧
        ∀ U' : ℕ → Set C𝔽, IsDPrimeSequence μ𝔽 U' → (∀ n, MeasurableSet (U' n)) →
          (∫ q, uS (q, q) ∂μ𝔽) =
            ∫ q, dSequenceKernelSmoothening μ𝔽 U' kgeom(hα.le, hs, φ, hK) (q, q) ∂μ𝔽 := by
  obtain ⟨T, hT⟩ := skewDiagonal_offBase_shells_eq_zero_of_invariant hb hinv
  refine ⟨T, fun S hTS hSat μ _ hν D U hS hDS ↦ ?_⟩
  intro uS Ψ
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  have hUq : IsDPrimeSequence μ𝔽 (fun n ↦ QuotientGroup.mk' H𝔽 '' U n) :=
    IsDiagonalIndentationSituation.quotient H𝔽 hH hν hS
  have hUB (n : ℕ) : MeasurableSet (QuotientGroup.mk' H𝔽 '' U n) :=
    (QuotientGroup.isOpenMap_coe (U n) (hS.2.2 n).2.1).measurableSet
  obtain ⟨hloc, hreg⟩ :=
    globalStripGeometricKernel_locallyIntegrable_ae_diagonal_regular φ hα hs hK hUq hUB
  have hi := integrable_smoothenedStripGeometricKernel_diagonal φ hφ hα hs hK hUq hUB
  obtain ⟨-, hshell, hcut⟩ := hT S hTS hSat μ hν hS hDS hloc hreg hi
  exact ⟨hshell, hcut, hi, fun U' hU' hB' ↦
    integral_smoothenedStripGeometricKernel_diagonal_congr_dPrimeSequence φ hφ hα hs hK hUq hUB
      hU' hB'⟩

/-- Paper: Remark A.1.5.3, p. 544, and the choice of the base on p. 520. Every finite set of
places lies in a finite set that is saturated (closed under the places over the same rational
prime) and whose ring of `S`-integers has trivial Picard group.
Reconstruction: enlarge the set to kill the Picard group (`picard_uniformization`), then
saturate; the Picard group of the larger ring of `S`-integers is a quotient
(`picard_localization_exact`). The remaining conditions of p. 520 on the base survive
enlargement, so a base meeting them can be taken to contain any given finite set. -/
theorem exists_saturated_subsingleton_picard_superset (T : Finset V) :
    ∃ S : Finset V, T ⊆ S ∧ (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) ∧
      Subsingleton (CommRing.Pic ((S : Set V).integer F)) := by
  classical
  obtain ⟨T₁, hT₁, hPic⟩ := (picard_uniformization F T).1
  have hfin (p : HeightOneSpectrum (𝓞 ℚ)) : {v : V | v.under (𝓞 ℚ) = p}.Finite := by
    apply Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
      (hi := HeightOneSpectrum.asIdeal_injective.injOn)
    apply (IsDedekindDomain.primesOver_finite p.asIdeal (𝓞 F)).subset
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal (show w.under (𝓞 ℚ) = p from hw).symm⟩⟩
  let S : Finset V := T₁.biUnion fun v ↦ (hfin (v.under (𝓞 ℚ))).toFinset
  have hT₁S : T₁ ⊆ S := fun v hv ↦
    Finset.mem_biUnion.mpr ⟨v, hv, (hfin _).mem_toFinset.mpr rfl⟩
  refine ⟨S, hT₁.trans hT₁S, fun v hv w hw ↦ ?_, ?_⟩
  · obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨u, hu,
      (hfin _).mem_toFinset.mpr (hw.trans ((hfin _).mem_toFinset.mp hvu))⟩
  · obtain ⟨-, -, -, hsurj, -⟩ := picard_localization_exact F T₁ S hT₁S
    exact hsurj.subsingleton

/-- Paper: the proof of Theorem 12.5.1.1, p. 520, steps (11.3.1.4), Theorem 11.3.2.1, p. 495, and
(12.5.1.4), for the global strip geometric kernel and the canonical lift. There is a normalized
indentation, constant along the canonical norm section, and a finite set `T` of places such that
for every saturated base `S ⊇ T` with `Pic(𝒪_{F,S}) = 1` there is a diagonal-indentation
situation for the Tamagawa measure with domain in the `S`-local stratum on which every off-base
shell of the second skew diagonal of the lifted smoothened kernel vanishes, the `S`-local cut is
the whole smoothened diagonal, and that is minus the absolutely convergent sum of the zero terms
in the closed strip, counted with the multiplicities of `spectralStripMultiplicity`. Bases of
this kind containing any finite set exist (`exists_saturated_subsingleton_picard_superset`).
Reconstruction: the lift is the invariant extension of an indentation along the canonical section
(`exists_normSection_invariant_indentation`), not the printed weight (11.3.2.2) (F244, I292).
Deviation: The shells are those of Proposition 12.2.2.2(2) on the second skew diagonal. The base
is chosen after the lift: for a base fixed first, some normalized lifts have nonzero outside
shells (see the module docstring). The closed strip is counted with edge multiplicities; when both
edges are zero-free the sum is the interior sum of (12.5.1.4). -/
theorem exists_normSection_invariant_globalStripGeometricKernel_offBase_shells_eq_zero
    [IsTopologicalGroup I𝔽] [T2Space I𝔽] [LocallyCompactSpace I𝔽] [SecondCountableTopology I𝔽]
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0) {α s : ℝ} (hα : 0 < α)
    (hs : 3 ≤ s) (hK : stripTensorExists(hα.le, hs, φ))
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ) :
    ∃ b : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b ∧
      (∀ (t : ℝ≥0ˣ) (x : I𝔽), b (x * canonicalIdeleNormSection F t) = b x) ∧
      ∃ T : Finset V, ∀ S : Finset V, T ⊆ S →
        (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
        Subsingleton (CommRing.Pic ((S : Set V).integer F)) →
        ∃ (D : Set I𝔽) (U : ℕ → Set I𝔽),
          IsDiagonalIndentationSituation H𝔽 (multiplicativeTamagawaMeasure F) D U ∧
          D ⊆ sLocalDivisorialStratum F S ∧
          let uS := dSequenceKernelSmoothening μ𝔽 (fun n ↦ QuotientGroup.mk' H𝔽 '' U n)
            kgeom(hα.le, hs, φ, hK)
          let Ψ := diagonalIndentationLift H𝔽 (Measure.count : Measure H𝔽) b uS
          let shift (c t : ℝ) := (c : ℂ) + (t : ℂ) * Complex.I
          let order (η : PontryaginDual C𝔽) := meromorphicOrderAt (continuedCompletedHeckeL η)
          let Z := {z : PontryaginDual C₁ × ℝ × ℝ //
            z.2.1 ∈ Icc (-α) α ∧ 0 < order (χ z.1) (shift (1 / 2 + z.2.1) z.2.2)}
          let term (z : Z) := ((spectralStripMultiplicity α s z.val.2.1
            (order (χ z.val.1) (shift (1 / 2 + z.val.2.1) z.val.2.2)).untop₀.toNat : ℕ) : ℂ) *
            M(φ, twist(χ z.val.1, shift z.val.2.1 z.val.2.2))
          (∀ k : ℕ, (∫ x in D, ∑' h : H𝔽,
              (divisorialIndicator (primaryDivisorialPlaces F S (k + 1)) ((h : I𝔽)⁻¹ * x) -
                divisorialIndicator (primaryDivisorialPlaces F S k) ((h : I𝔽)⁻¹ * x)) *
              Ψ (x, (h : I𝔽)⁻¹ * x) ∂multiplicativeTamagawaMeasure F) = 0) ∧
          (∫ x in D, ∑' h : H𝔽,
            (sLocalDivisorialStratum F S).indicator (fun _ ↦ (1 : ℂ)) ((h : I𝔽)⁻¹ * x) *
              Ψ (x, (h : I𝔽)⁻¹ * x) ∂multiplicativeTamagawaMeasure F) = ∫ q, uS (q, q) ∂μ𝔽 ∧
          Summable (fun z ↦ ‖term z‖) ∧ HasSum term (-∫ q, uS (q, q) ∂μ𝔽) := by
  obtain ⟨b, hb, hbinv⟩ := exists_normSection_invariant_indentation F
  have hinv (t : ℝ≥0ˣ) (x y : I𝔽) : W(b)
      (x * canonicalIdeleNormSection F t, y * canonicalIdeleNormSection F t) = W(b) (x, y) := by
    unfold diagonalIndentationWeight
    simp only [← mul_assoc, hbinv]
  have hφ1 : φ.val 1 = 0 := by simpa using hφ 1
  obtain ⟨T, hT⟩ := globalStripGeometricKernel_offBase_shells_eq_zero φ hφ1 hα hs hK hb hinv
  refine ⟨b, hb, hbinv, T, fun S hTS hSat hPic ↦ ?_⟩
  let : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1
  obtain ⟨D, U, hS, hDS⟩ :=
    exists_sLocal_diagonalIndentationSituation (multiplicativeTamagawaMeasure F) S hPic
  refine ⟨D, U, hS, hDS, ?_⟩
  intro uS Ψ shift order Z term
  obtain ⟨hshell, hcut, -, -⟩ := hT S hTS hSat (multiplicativeTamagawaMeasure F)
    (ideleClassTamagawaMeasure_isWeil F) hS hDS
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 :=
    isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  have hUq : IsDPrimeSequence μ𝔽 (fun n ↦ QuotientGroup.mk' H𝔽 '' U n) :=
    IsDiagonalIndentationSituation.quotient H𝔽 hH (ideleClassTamagawaMeasure_isWeil F) hS
  have hUB (n : ℕ) : MeasurableSet (QuotientGroup.mk' H𝔽 '' U n) :=
    (QuotientGroup.isOpenMap_coe (U n) (hS.2.2 n).2.1).measurableSet
  obtain ⟨hsum, hhas⟩ :=
    hasSum_stripZeros_neg_integral_smoothenedDiagonal_globalStripShells φ hφ χ hχ hα hs hK hUq hUB
  exact ⟨hshell, hcut, hsum, hhas⟩

end GlobalStripShells

end RiemannMasullo
