module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_OrbitalShellProfiles
public import RiemannMasullo.Ch12_TraceGeometric.Sec2_WeightedDiagonal

/-! # Smoothening the partial orbital kernels

The sampling pairs of (11.3.2.1) have equal norms but may represent distinct classes.
For a radial test the raw strip kernel is invariant under separate angular translations,
up to product-null sets. Translation of each finite box carries absolute bounds and
regularity from almost every diagonal class to every pair over almost every norm.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped ENNReal NNReal NumberField.AdeleRing Pointwise

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleMeasurableSpaceSec1a instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "μ₂" => ((μ𝔽).prod μ𝔽)
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs))
local notation "stripKernel(" a ", " hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) a hα hs₀(hs)))
local notation "rect(" U ", " n ")" => (U n ×ˢ U n)
local notation "raw(" a ", " hα ", " hs ", " φ ", " hK ")" =>
  globalStripGeometricKernel (F := F) a hα hs φ hK
local notation "regular(" U ", " k ", " p ")" =>
  (p ∈ dSequenceRegularSet μ₂ (fun n ↦ rect(U, n)) k ∧
    ∃ M : ℝ, ∀ᶠ n in atTop, (⨍ y in p • rect(U, n), ‖k y‖ ∂μ₂) ≤ M)

/-- An absolute-average bound persists under multiplication by a locally bounded
factor. Equality with this product is needed only on a neighborhood of the center. -/
private theorem bounded_norm_average_of_local_mul {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {A : ℕ → Set X} {x : X} {k f w : X → ℂ}
    (hA : ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, A n ⊆ V) (hm : ∀ n, MeasurableSet (A n))
    (hk : IntegrableAtFilter k (𝓝 x) μ) (hw : ContinuousAt w x)
    (he : ∀ᶠ y in 𝓝 x, f y = w y * k y)
    (hb : ∃ M : ℝ, ∀ᶠ n in atTop, (⨍ y in A n, ‖k y‖ ∂μ) ≤ M) :
    ∃ M : ℝ, ∀ᶠ n in atTop, (⨍ y in A n, ‖f y‖ ∂μ) ≤ M := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨V, hV, hi⟩ := hk
  let c := ‖w x‖ + 1
  have hc : 0 ≤ c := by positivity
  have hsmall : {y | ‖w y‖ < c} ∈ 𝓝 x := hw.norm (Iio_mem_nhds (lt_add_one _))
  refine ⟨c * M, ?_⟩
  filter_upwards [hA V hV, hA _ he, hA _ hsmall, hM] with n hn heq hw' hm'
  have bound : ∫ y in A n, ‖f y‖ ∂μ ≤ ∫ y in A n, c * ‖k y‖ ∂μ := by
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      ((hi.mono_set hn).norm.const_mul c) ?_
    filter_upwards [ae_restrict_mem (hm n)] with y hy
    rw [show f y = w y * k y from heq hy, norm_mul]
    exact mul_le_mul_of_nonneg_right (show ‖w y‖ < c from hw' hy).le (norm_nonneg _)
  calc
    _ ≤ ⨍ y in A n, c * ‖k y‖ ∂μ := by
      simp only [setAverage_eq, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left bound (by positivity)
    _ = c * ⨍ y in A n, ‖k y‖ ∂μ := average_const_mul _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' hc

/-- Paper: Definition 10.4.3.7, pp. 473–474, and Theorem 12.1.1.2, p. 499.
For a test vanishing near the identity, the raw geometric kernel has convergent
averages and bounded absolute averages at almost every diagonal center. The input
weight is restored before averaging the mixed-weight representative. -/
theorem globalStripGeometricKernel_ae_diagonal_regular_bounded (a : ℝ) (ha : 0 < a)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (hφ : (1 : C𝔽) ∉ tsupport φ.val) (hK : stripKernel(a, hα, hs, φ))
    (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    let k := raw(a, hα, hs, φ, hK)
    LocallyIntegrable k μ₂ ∧ ∀ᵐ x ∂μ𝔽, regular(U, k, (x, x)) := by
  intro k
  let d (x : C𝔽) := intervalSobolevDensity (-α) α s (logIdeleClassNorm F x)
  have hc : Continuous d := (continuous_intervalSobolevDensity ..).comp
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'))
  have hp (x : C𝔽) : 0 < d x := intervalSobolevDensity_pos' ..
  let η := (μ𝔽).withDensity (fun x ↦ ENNReal.ofReal (d x))
  let dNN (x : C𝔽) : ℝ≥0 := ⟨d x, (hp x).le⟩
  have hd : η = (μ𝔽).withDensity (fun x ↦ (dNN x : ℝ≥0∞)) :=
    congrArg (μ𝔽).withDensity (funext fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hp x).le)
  let : IsLocallyFiniteMeasure η := sobolevKernelWeight_locallyFinite (F := F) α s
  let sK := globalStripSpectralKernel (F := F) a hα hs φ hK
  let κ (p : C𝔽 × C𝔽) := ((d p.2)⁻¹ : ℝ) • sK p
  let w (p : C𝔽 × C𝔽) : ℂ := -(d p.2 : ℂ)
  have hw : Continuous w := (Complex.continuous_ofReal.comp (hc.comp continuous_snd)).neg
  have hnuc : IsNuclearOperator ((hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs₀(hs) φ).comp
      (spectralProjection (F := F) a hα hs₀(hs))) := hK.choose_spec ▸
    (isNuclearOperator_iff_isBanachNuclear _).mpr ((isBanachNuclear_iff_mem_range _).mpr ⟨_, rfl⟩)
  obtain ⟨hκ, hOp⟩ := spectralStripKernel_hilbertSchmidt (F := F) a hα hs φ ha hK
  have he : κ =ᵐ[η.prod η] hκ.toLp κ := hκ.coeFn_toLp.symm
  have hN : IsNuclearOperator (integralKernelOperator η (hκ.toLp κ)).val :=
    (congrArg (fun L ↦ IsNuclearOperator L) hOp).mpr hnuc
  have hpos (x : C𝔽) : 0 < dNN x := hp x
  have hcnn : Continuous dNN := hc.subtype_mk _
  have hloc := locallyIntegrable_of_weighted_memLp_prod he hcnn hpos hd
  let u (p : C𝔽 × C𝔽) := p.1 * p.2⁻¹
  have hu : Continuous u := continuous_fst.mul continuous_snd.inv
  have htest : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have hval (p : C𝔽 × C𝔽) : k p = φ.val (u p) + w p * κ p := by
    change φ.val (u p) - sK p = φ.val (u p) + _ * _
    simp only [w, κ, Complex.real_smul, Complex.ofReal_inv, neg_mul,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hp p.2).ne'), sub_eq_add_neg]
  constructor
  · have hi := (htest.comp hu).locallyIntegrable (μ := μ₂)
    exact (hi.add (hloc.continuous_smul hw)).congr (.of_forall fun p ↦ (hval p).symm)
  filter_upwards [ae_bounded_norm_dSequenceKernel_diagonal he hU hm hcnn hpos hd hN,
    ae_diagonal_tendsto_dSequenceKernel_mul_continuousAt he hU hm hcnn hpos hd hN] with x hb hlim
  have hu₁ : Tendsto u (𝓝 (x, x)) (𝓝 1) := by simpa [u] using hu.tendsto (x, x)
  have hz : ∀ᶠ p in 𝓝 (x, x), φ.val (u p) = 0 :=
    hu₁.eventually (notMem_tsupport_iff_eventuallyEq.mp hφ)
  have hlocal : ∀ᶠ p in 𝓝 (x, x), k p = w p * κ p :=
    hz.mono fun p h ↦ by rw [hval, h, zero_add]
  have hbox := hU.prod_self.eventually_translate_subset (x, x)
  have hboxm (n : ℕ) : MeasurableSet ((x, x) • rect(U, n)) := ((hm n).prod (hm n)).const_smul _
  refine ⟨⟨_, (hlim w hw.aestronglyMeasurable hw.continuousAt).congr' ?_⟩,
    bounded_norm_average_of_local_mul hbox hboxm (hloc _) hw.continuousAt hlocal hb⟩
  filter_upwards [hbox _ hlocal] with n hn
  exact average_congr ((ae_restrict_mem (hboxm n)).mono fun p hp' ↦ (hn hp').symm)

/-- Exact translation of one finite average uses only an almost-everywhere symmetry of
its integrand. It therefore applies to the norm of the raw kernel as well. -/
private theorem setAverage_mulLeft_of_ae {G E : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure G) [μ.IsMulLeftInvariant]
    (f : G → E) (g x : G) (hf : ∀ᵐ y ∂μ, f (g * y) = f y) (V : Set G) :
    (⨍ y in (g * x) • V, f y ∂μ) = ⨍ y in x • V, f y ∂μ := by
  rw [mul_smul, setAverage_eq, setAverage_eq, measureReal_def, measureReal_def, measure_smul]
  congr 1
  exact ((measurePreserving_mul_left μ g).setIntegral_image_emb
    (MeasurableEquiv.mulLeft g).measurableEmbedding f (x • V)).trans
      (integral_congr_ae (ae_restrict_of_ae hf))

/-- For radial tests angular translations in the two coordinates can be prescribed
independently in the almost-everywhere symmetry of the raw kernel. -/
private theorem rawStripKernel_angularPair (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽)
    (hrad : ∀ x y, ideleClassNorm F x = ideleClassNorm F y → φ.val x = φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) (l r : C𝔽)
    (hl : ideleClassNorm F l = 1) (hr : ideleClassNorm F r = 1) :
    let k := raw(a, hα, hs, φ, hK)
    ∀ᵐ p ∂μ₂, k ((l, r) * p) = k p := by
  intro k
  have hdiv : ideleClassNorm F (l / r) = 1 := by rw [map_div, hl, hr, div_one]
  have he := stripGeometricKernel_mulLeft_fst_ae a hα hs φ hK (l / r) hdiv 1 one_ne_zero (fun y ↦ by
    rw [one_mul]; exact hrad _ _ (by rw [map_mul, hdiv, one_mul]))
  have htr := (measurePreserving_mul_left μ₂ (r, r)).quasiMeasurePreserving.ae he
  filter_upwards [htr, globalStripGeometricKernel_normOneTranslation_ae a hα hs φ hK r hr] with p hp hq
  change k (l * p.1, r * p.2) = k p
  change k ((l / r) * (r * p.1), r * p.2) = 1 * k (r * p.1, r * p.2) at hp
  change k (r * p.1, r * p.2) = k p at hq
  rwa [← mul_assoc, div_mul_cancel, one_mul, hq] at hp

/-- Independent angular translations act on the two arguments of a homogeneous raw
kernel with the phase of the relative angle, almost everywhere. -/
private theorem rawStripKernel_angularPair_of_homogeneous (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)
    (φ : BruhatCompactSupport C𝔽) (hK : stripKernel(a, hα, hs, φ))
    (ω : PontryaginDual C₁) (hφω : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (l r : C𝔽) (hl : ideleClassNorm F l = 1) (hr : ideleClassNorm F r = 1) :
    ∃ c : Circle, ∀ᵐ p ∂μ₂, raw(a, hα, hs, φ, hK) ((l, r) * p) =
      (c : ℂ) * raw(a, hα, hs, φ, hK) p := by
  let u : C₁ := ⟨l / r, by change ideleClassNorm F (l / r) = 1; rw [map_div, hl, hr, div_one]⟩
  let k := raw(a, hα, hs, φ, hK)
  refine ⟨ω u, ?_⟩
  have he := stripGeometricKernel_mulLeft_fst_ae a hα hs φ hK u.val u.property (ω u : ℂ)
    (Circle.coe_ne_zero _) (hφω u)
  have htr := (measurePreserving_mul_left μ₂ (r, r)).quasiMeasurePreserving.ae he
  filter_upwards [htr, globalStripGeometricKernel_normOneTranslation_ae a hα hs φ hK r hr] with p hp hq
  change k (l * p.1, r * p.2) = (ω u : ℂ) * k p
  change k ((l / r) * (r * p.1), r * p.2) = (ω u : ℂ) * k (r * p.1, r * p.2) at hp
  change k (r * p.1, r * p.2) = k p at hq
  rwa [← mul_assoc, div_mul_cancel, hq] at hp

private theorem ae_norm_regular_pairs_of_covariance (a : ℝ) (ha : 0 < a)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (hφ : (1 : C𝔽) ∉ tsupport φ.val)
    (hK : stripKernel(a, hα, hs, φ))
    (hphase : ∀ (l r : C𝔽), ideleClassNorm F l = 1 → ideleClassNorm F r = 1 →
      ∃ c : Circle, ∀ᵐ p ∂μ₂, raw(a, hα, hs, φ, hK) ((l, r) * p) =
        (c : ℂ) * raw(a, hα, hs, φ, hK) p) (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U)
    (hm : ∀ n, MeasurableSet (U n)) :
    let k := raw(a, hα, hs, φ, hK)
    ∀ᵐ t ∂positiveRealHaar, ∀ p : C𝔽 × C𝔽, ideleClassNorm F p.1 = t →
      ideleClassNorm F p.2 = t → regular(U, k, p) := by
  intro k
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (normOneIdeleClassTamagawaMeasure F).IsHaarMeasure :=
    (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let σ (t : ℝ≥0ˣ) : C𝔽 := π𝔽 (canonicalIdeleNormSection F t)
  have hc : Continuous σ := QuotientGroup.continuous_mk.comp (canonicalIdeleNormSection_continuous F)
  have hr : RightInverse σ (ideleClassNorm F) := canonicalIdeleNormSection_rightInverse F
  let split (p : ℝ≥0ˣ × C₁) := σ p.1 * p.2.val
  have hsplit : Continuous split := (hc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hd := (globalStripGeometricKernel_ae_diagonal_regular_bounded a ha hα hs φ hφ hK U hU hm).2
  let good (x : C𝔽) : Prop := regular(U, k, (x, x))
  have hd' : ∀ᵐ x ∂μ𝔽, good x := hd
  rw [← classTamagawa_normProduct σ hc hr] at hd'
  have hprod := ae_of_ae_map hsplit.measurable.aemeasurable hd'
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with t ht
  obtain ⟨v, hgood⟩ := ht.exists
  let x := split (t, v)
  have hx : ideleClassNorm F x = t := by
    change ideleClassNorm F (σ t * v.val) = t
    rw [map_mul, hr t, MonoidHom.mem_ker.mp v.property, mul_one]
  intro p h₁ h₂
  let g := (p.1 / x, p.2 / x)
  have hgp : g * (x, x) = p := Prod.ext (div_mul_cancel ..) (div_mul_cancel ..)
  obtain ⟨c, hsym⟩ := hphase g.1 g.2
    (by change ideleClassNorm F (p.1 / x) = 1; rw [map_div, h₁, hx, div_self'])
    (by change ideleClassNorm F (p.2 / x) = 1; rw [map_div, h₂, hx, div_self'])
  have havg (n : ℕ) :
      dSequenceAverage μ₂ rect(U, n) k p = (c : ℂ) * dSequenceAverage μ₂ rect(U, n) k (x, x) := by
    rw [← hgp]
    exact dSequenceAverage_translation_of_ae μ₂ rect(U, n) k g (x, x) (c : ℂ) hsym
  obtain ⟨⟨z, hz⟩, M, hM⟩ := hgood
  refine ⟨⟨(c : ℂ) * z, ?_⟩, M, ?_⟩
  · exact (hz.const_mul (c : ℂ)).congr (fun n ↦ (havg n).symm)
  · filter_upwards [hM] with n hn
    rw [← hgp, setAverage_mulLeft_of_ae μ₂ (fun y ↦ ‖k y‖) g (x, x)
      (hsym.mono fun y hy ↦ by
        change k (g * y) = (c : ℂ) * k y at hy
        change ‖k (g * y)‖ = ‖k y‖
        rw [hy, norm_mul, Circle.norm_coe, one_mul])]
    exact hn

/-- Paper: (11.3.2.1), p. 495. For a radial test vanishing near the identity, almost
every norm has the following simultaneous property: every pair of quotient classes at
that norm has convergent geometric-kernel averages and eventually bounded absolute
averages. In particular this covers pairs representing different classes. -/
theorem ae_norm_globalStripGeometricKernel_regular_bounded_pairs (a : ℝ) (ha : 0 < a)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (hφ : (1 : C𝔽) ∉ tsupport φ.val)
    (hrad : ∀ x y, ideleClassNorm F x = ideleClassNorm F y → φ.val x = φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U)
    (hm : ∀ n, MeasurableSet (U n)) :
    let k := raw(a, hα, hs, φ, hK)
    ∀ᵐ t ∂positiveRealHaar, ∀ p : C𝔽 × C𝔽, ideleClassNorm F p.1 = t →
      ideleClassNorm F p.2 = t → regular(U, k, p) := by
  apply ae_norm_regular_pairs_of_covariance a ha hα hs φ hφ hK _ U hU hm
  intro l r hl hr
  exact ⟨1, (rawStripKernel_angularPair a hα hs φ hrad hK l r hl hr).mono
    fun p hp ↦ by simpa only [Circle.coe_one, one_mul] using hp⟩

/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495. For a homogeneous test vanishing
near the identity, almost every norm has convergent raw-kernel averages and
bounded averages of its absolute value at all pairs of that norm. -/
theorem ae_norm_globalStripGeometricKernel_regular_bounded_pairs_of_homogeneous (a : ℝ) (ha : 0 < a)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (hφ : (1 : C𝔽) ∉ tsupport φ.val)
    (ω : PontryaginDual C₁) (hφω : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) (U : ℕ → Set C𝔽) (hU : IsDPrimeSequence μ𝔽 U)
    (hm : ∀ n, MeasurableSet (U n)) :
    let k := raw(a, hα, hs, φ, hK)
    ∀ᵐ t ∂positiveRealHaar, ∀ p : C𝔽 × C𝔽, ideleClassNorm F p.1 = t →
      ideleClassNorm F p.2 = t → regular(U, k, p) :=
  ae_norm_regular_pairs_of_covariance a ha hα hs φ hφ hK
    (rawStripKernel_angularPair_of_homogeneous a hα hs φ hK ω hφω) U hU hm

section PartialKernels

attribute [-instance] QuotientGroup.measurableSpace Quotient.instMeasurableSpace

local instance instWeightedOrbitalIdeleBorelSpace : BorelSpace I𝔽 := ⟨rfl⟩

variable [IsTopologicalGroup (IdeleGroup (𝓞 F) F)] [T2Space (IdeleGroup (𝓞 F) F)] [LocallyCompactSpace (IdeleGroup (𝓞 F) F)] [SecondCountableTopology (IdeleGroup (𝓞 F) F)]
  {μ : Measure (IdeleGroup (𝓞 F) F)} [μ.IsHaarMeasure] (hν : IsWeilQuotientMeasure (IdeleGroup.principalSubgroup (𝓞 F) F) μ Measure.count (ideleClassTamagawaMeasure F))
  {D : Set (IdeleGroup (𝓞 F) F)} {U : ℕ → Set (IdeleGroup (𝓞 F) F)} (hS : IsDiagonalIndentationSituation (IdeleGroup.principalSubgroup (𝓞 F) F) μ D U)

local notation "Ū" => (fun n ↦ π𝔽 '' U n)
local notation "π₂" => Prod.map (QuotientGroup.mk' H𝔽) (QuotientGroup.mk' H𝔽)
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "N𝔽" => (ideleNorm F).ker
local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b
local notation "indLift(" b ", " k ")" => diagonalIndentationLift H𝔽 Measure.count b k
local notation "prin" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "orbitalSample(" τ ", " K ", " E ")" =>
  (∑' ξ : Fˣ, ∫ t, ∫ g in (E : Set N𝔽),
    K (τ t, prin ξ * g.val * τ t) ∂normOneIdeleTamagawaMeasure F ∂positiveRealHaar)

private theorem radialTest_one_homogeneous (φ : BruhatCompactSupport C𝔽)
    (hrad : ∀ x y, ideleClassNorm F x = ideleClassNorm F y → φ.val x = φ.val y)
    (u : C₁) (y : C𝔽) : φ.val (u.val * y) = ((1 : PontryaginDual C₁) u : ℂ) * φ.val y := by
  simpa only [PontryaginDual.one_apply, Circle.coe_one, one_mul] using
    hrad (u.val * y) y (by rw [map_mul, show ideleClassNorm F u.val = 1 from u.property, one_mul])

include hν hS in
private theorem partialKernel_quotient_windows :
    IsDPrimeSequence μ𝔽 Ū ∧ ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n) := by
  let : DiscreteTopology H𝔽 := isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  exact ⟨IsDiagonalIndentationSituation.quotient H𝔽 (ideleGroup_quotient.{_, 0} F).2.1 hν hS,
    fun n ↦ ⟨(hS.2.2 n).2.1, (hS.2.2 n).2.2.1,
      (IsIndentationFundamentalDomain.injOn_quotient H𝔽 hS.1).mono (hS.2.2 n).1⟩⟩

include hν in
/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495. At almost every norm, smoothening an
upstairs multiplier times the raw geometric kernel gives the multiplier times the
quotient smoothening at every pair of ideles of that norm. The test has a single angular character and
vanishes on a neighborhood of the identity. -/
theorem ae_norm_smoothened_weighted_stripKernel_pairs_of_homogeneous
    (hU : IsDPrimeSequence μ U) (hQ : IsDPrimeSequence μ𝔽 Ū)
    (hW : ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n))
    (a : ℝ) (ha : 0 < a) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hφ : (1 : C𝔽) ∉ tsupport φ.val)
    (ω : PontryaginDual C₁) (hφω : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) :
    let k := raw(a, hα, hs, φ, hK)
    ∀ᵐ t ∂positiveRealHaar, ∀ p : I𝔽 × I𝔽, ideleNorm F p.1 = t → ideleNorm F p.2 = t →
      ∀ w : I𝔽 × I𝔽 → ℂ, AEStronglyMeasurable w (μ.prod μ) → ContinuousAt w p →
        dSequenceKernelSmoothening μ U (fun v ↦ w v * k (π₂ v)) p =
          w p * dSequenceKernelSmoothening μ𝔽 Ū k (π₂ p) := by
  intro k
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 := isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  have hm (n : ℕ) : MeasurableSet (Ū n) := (QuotientGroup.isOpenMap_coe _ (hW n).1).measurableSet
  have hi := (globalStripGeometricKernel_ae_diagonal_regular_bounded a ha hα hs φ hφ hK Ū hQ hm).1
  filter_upwards [ae_norm_globalStripGeometricKernel_regular_bounded_pairs_of_homogeneous a ha hα hs φ hφ ω hφω hK
    Ū hQ hm] with t ht
  intro p h₁ h₂ w hw hc
  obtain ⟨hr, hb⟩ := ht (π₂ p) h₁ h₂
  change π₂ p ∈ dSequenceRegularSet μ₂ (fun n ↦ rect(Ū, n)) k at hr
  have hz : Tendsto (fun n ↦ dSequenceAverage μ₂ rect(Ū, n) k (π₂ p)) atTop
      (𝓝 (dSequenceKernelSmoothening μ𝔽 Ū k (π₂ p))) := by
    simpa only [dSequenceKernelSmoothening, dSequenceSmootheningOrZero, dite_eq_left hr,
      dSequenceSmoothening] using (tendsto_nhds_limUnder hr)
  have he := tendsto_weighted_quotientPullback_average_of_injOn H𝔽 hH hν hU hQ
    (fun n ↦ (hW n).1) (fun n ↦ (hW n).2.1) (fun n ↦ (hW n).2.2) p k hi w hw hc hb hz
  have hu : p ∈ dSequenceRegularSet (μ.prod μ) (fun n ↦ rect(U, n)) (fun v ↦ w v * k (π₂ v)) := ⟨_, he⟩
  simpa only [dSequenceKernelSmoothening, dSequenceSmootheningOrZero, dite_eq_left hu,
    dSequenceSmoothening] using he.limUnder_eq

include hν hS in
/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495. At almost every norm, smoothening an
upstairs multiplier times the raw geometric kernel gives the multiplier times the
quotient smoothening at every pair of ideles of that norm. The test is radial and
vanishes on a neighborhood of the identity. -/
theorem ae_norm_smoothened_weighted_stripKernel_pairs (a : ℝ) (ha : 0 < a) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hφ : (1 : C𝔽) ∉ tsupport φ.val)
    (hrad : ∀ x y, ideleClassNorm F x = ideleClassNorm F y → φ.val x = φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) :
    let k := raw(a, hα, hs, φ, hK)
    ∀ᵐ t ∂positiveRealHaar, ∀ p : I𝔽 × I𝔽, ideleNorm F p.1 = t → ideleNorm F p.2 = t →
      ∀ w : I𝔽 × I𝔽 → ℂ, AEStronglyMeasurable w (μ.prod μ) → ContinuousAt w p →
        dSequenceKernelSmoothening μ U (fun v ↦ w v * k (π₂ v)) p =
          w p * dSequenceKernelSmoothening μ𝔽 Ū k (π₂ p) := by
  obtain ⟨hQ, hW⟩ := partialKernel_quotient_windows hν hS
  exact ae_norm_smoothened_weighted_stripKernel_pairs_of_homogeneous hν hS.2.1 hQ hW a ha hα hs φ hφ 1
    (radialTest_one_homogeneous φ hrad) hK

set_option maxHeartbeats 800000 in
include hν in
/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495. Form the partial kernel upstairs first,
including both divisorial indicators and the normalized lift, and then smoothen it.
Its orbital sample agrees with the sample obtained by smoothing downstairs first.
This holds for every homogeneous test vanishing near the identity. -/
theorem orbitalSample_smoothened_partialStripKernel_of_homogeneous
    (hU : IsDPrimeSequence μ U) (hQ : IsDPrimeSequence μ𝔽 Ū)
    (hW : ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n))
    (a : ℝ) (ha : 0 < a) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hφ : (1 : C𝔽) ∉ tsupport φ.val)
    (ω : PontryaginDual C₁) (hφω : ∀ (u : C₁) y, φ.val (u.val * y) = (ω u : ℂ) * φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) (τ : ℝ≥0ˣ →ₜ* I𝔽) (hτ : RightInverse τ (ideleNorm F))
    (S : Finset V) (j : ℕ) (b : I𝔽 → ℝ) (hb : IsIndentation H𝔽 Measure.count b) (E : Set N𝔽) :
    let k := raw(a, hα, hs, φ, hK)
    let Δ := fun K : C𝔽 × C𝔽 → ℂ ↦ divisorialKernelDifference S j (indLift(b, K))
    orbitalSample(τ, dSequenceKernelSmoothening μ U (Δ k), E) =
      orbitalSample(τ, Δ (dSequenceKernelSmoothening μ𝔽 Ū k), E) := by
  intro k Δ
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 := isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  let w (p : I𝔽 × I𝔽) := divisorialKernelDifference S j (fun v ↦ (W(b) v : ℂ)) p
  have hcI (T : Finset V) : Continuous (divisorialIndicator T) := by
    rw [divisorialIndicator_eq_indicator]
    exact (isClopen_divisorialStratum T).continuous_indicator continuous_const
  have hw : Continuous w := ((hcI (primaryDivisorialPlaces F S (j + 1))).comp continuous_snd |>.sub
    ((hcI (primaryDivisorialPlaces F S j)).comp continuous_snd)).mul
    (Complex.continuous_ofReal.comp (IsIndentation.continuous_diagonalWeight H𝔽 hH hb))
  have hshape (K : C𝔽 × C𝔽 → ℂ) : Δ K = fun v ↦ w v * K (π₂ v) := by
    funext v
    exact (mul_assoc _ _ _).symm
  apply tsum_congr
  intro ξ
  apply integral_congr_ae
  filter_upwards [ae_norm_smoothened_weighted_stripKernel_pairs_of_homogeneous hν hU hQ hW a ha hα hs φ hφ ω hφω hK] with t ht
  apply integral_congr_ae
  apply ae_of_all
  intro g
  have hn : ideleNorm F (prin ξ * g.val * τ t) = t := by
    rw [map_mul, map_mul, (ideleNorm_spec F).2 (show prin ξ ∈ H𝔽 from ⟨ξ, rfl⟩),
      MonoidHom.mem_ker.mp g.property, hτ t, one_mul, one_mul]
  rw [hshape k, hshape (dSequenceKernelSmoothening μ𝔽 Ū k)]
  exact ht (τ t, prin ξ * g.val * τ t) (hτ t) hn w hw.aestronglyMeasurable hw.continuousAt

set_option maxHeartbeats 800000 in
include hν hS in
/-- Paper: (11.3.1.4)–(11.3.2.1), pp. 494–495. Form the partial kernel upstairs first,
including both divisorial indicators and the normalized lift, and then smoothen it.
Its orbital sample agrees with the sample obtained by smoothing downstairs first.
This holds without dilation invariance of the indentation. -/
theorem orbitalSample_smoothened_partialStripKernel (a : ℝ) (ha : 0 < a) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hφ : (1 : C𝔽) ∉ tsupport φ.val)
    (hrad : ∀ x y, ideleClassNorm F x = ideleClassNorm F y → φ.val x = φ.val y)
    (hK : stripKernel(a, hα, hs, φ)) (τ : ℝ≥0ˣ →ₜ* I𝔽) (hτ : RightInverse τ (ideleNorm F))
    (S : Finset V) (j : ℕ) (b : I𝔽 → ℝ) (hb : IsIndentation H𝔽 Measure.count b) (E : Set N𝔽) :
    let k := raw(a, hα, hs, φ, hK)
    let Δ := fun K : C𝔽 × C𝔽 → ℂ ↦ divisorialKernelDifference S j (indLift(b, K))
    orbitalSample(τ, dSequenceKernelSmoothening μ U (Δ k), E) =
      orbitalSample(τ, Δ (dSequenceKernelSmoothening μ𝔽 Ū k), E) := by
  obtain ⟨hQ, hW⟩ := partialKernel_quotient_windows hν hS
  exact orbitalSample_smoothened_partialStripKernel_of_homogeneous hν hS.2.1 hQ hW a ha hα hs φ hφ 1
    (radialTest_one_homogeneous φ hrad) hK τ hτ S j b hb E

local notation "nrm(" x ")" => (((ideleClassNorm F x).val : ℝ≥0) : ℝ)
local notation "placeClass(" v ", " u ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u


local notation "unitMass(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v).real ((v).adicCompletionIntegers F).units
local notation "factor(" v ")" => (Real.log ((v).asIdeal.absNorm : ℝ) / unitMass(v) : ℂ)
local notation "orbital(" v ", " u ", " φ ")" =>
  factor(v) * ∑' n : ℤ, (φ : BruhatCompactSupport C𝔽).val (placeClass(v, u) ^ n)
local notation "radial(" φ ")" =>
  (∀ x y : C𝔽, ideleClassNorm F x = ideleClassNorm F y → (φ : BruhatCompactSupport C𝔽).val x = (φ : BruhatCompactSupport C𝔽).val y)
local notation "aboveOne(" φ ")" => (tsupport (φ : BruhatCompactSupport C𝔽).val ⊆ {x | 1 < nrm(x)})


local notation "packet(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "packetOrbital(" P ", " u ", " φ ")" =>
  (∑ v ∈ P, orbital(v, u v, φ))

local notation "hs₁(" hs ")" => (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hs)

set_option maxHeartbeats 800000 in
open Classical in
/-- Paper: (11.3.2.1), p. 495. For any two distinct rational primes a single real radial
test above norm one defeats at least one of their arithmetic packet sums on each
admissible half-twisted strip. This holds when the normalized lift is multiplied by
the shell indicators first and the resulting partial kernel is smoothened upstairs.
All shell data, the dilation-invariant normalized indentation and the averaging
neighborhoods may be chosen after the missed packet is identified.
Reconstruction: the raw quotient kernel is lifted as specified in (12.2.2.2), p. 508. -/
theorem exists_radial_test_with_unrealizable_smoothed_partialPacket
    (p q : HeightOneSpectrum (𝓞 ℚ)) (hpq : p ≠ q) (u : ∀ v : V, (v.adicCompletion F)ˣ)
    (hu : ∀ v ∈ packet(p) ∪ packet(q), Valued.v.IsUniformizer (u v : v.adicCompletion F)) :
    ∃ φ : BruhatCompactSupport C𝔽, aboveOne(φ) ∧ radial(φ) ∧ (∀ x, (φ.val x).im = 0) ∧
      ∀ {α s : ℝ} (hα : 0 < α) (hs : 3 ≤ s), ∃ r ∈ ({p, q} : Finset _),
        ∀ (η : Measure I𝔽) [η.IsHaarMeasure] (_hη : IsWeilQuotientMeasure H𝔽 η Measure.count μ𝔽)
          (D' : Set I𝔽) (U' : ℕ → Set I𝔽) (_hD : IsDiagonalIndentationSituation H𝔽 η D' U')
          (τ : ℝ≥0ˣ →ₜ* I𝔽) (_hτ : RightInverse τ (ideleNorm F)) (S : Finset V) (j : ℕ)
          (b : I𝔽 → ℝ) (_hb : IsIndentation H𝔽 Measure.count b)
          (_hi : ∀ (t : ℝ≥0ˣ) (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y))
          (E : Set N𝔽) (hK : stripKernel((1 / 2), hα.le, hs₁(hs), φ)),
          let k := raw((1 / 2), hα.le, hs₁(hs), φ, hK)
          let K := dSequenceKernelSmoothening η U' (divisorialKernelDifference S j (indLift(b, k)))
          orbitalSample(τ, K, E) ≠ packetOrbital(packet(r), u, φ) := by
  obtain ⟨φ, hband, hrad, hreal, hmiss⟩ := exists_radial_test_with_unrealizable_orbitalPacket p q hpq u hu
  refine ⟨φ, hband, hrad, hreal, ?_⟩
  have hφ : (1 : C𝔽) ∉ tsupport φ.val := by
    intro h
    have hh := hband h
    change 1 < nrm(1) at hh
    simp at hh
  intro α s hα hs
  obtain ⟨r, hr, hm⟩ := hmiss hα hs
  refine ⟨r, hr, ?_⟩
  intro η hη mη D' U' hD τ hτ S j b hb hi E hK k K
  have hH : IsClosed (H𝔽 : Set I𝔽) := (ideleGroup_quotient.{_, 0} F).2.1
  let : DiscreteTopology H𝔽 := isDiscrete_iff_discreteTopology.mp (ideleGroup_quotient.{_, 0} F).2.2.1
  have hQ := IsDiagonalIndentationSituation.quotient H𝔽 hH mη hD
  have hB (n : ℕ) : MeasurableSet (π𝔽 '' U' n) :=
    (QuotientGroup.isOpenMap_coe _ (hD.2.2 n).2.1).measurableSet
  exact (orbitalSample_smoothened_partialStripKernel mη hD (1 / 2) (by norm_num)
    hα.le _ φ hφ hrad hK τ hτ S j b hb E).trans_ne (hm τ hτ S j b hb.2.1 hi E hK _ hQ hB)

end PartialKernels

end RiemannMasullo
