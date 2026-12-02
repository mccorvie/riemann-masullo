module

public import RiemannMasullo.Ch10_TraceSpectral.Sec3_TraceClass
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup

/-!
# Angular decomposition of the spectral strip trace

Compact norm-one averaging preserves compact Bruhat tests. In the Fourier–Mellin
integral each average selects exactly one angular character. On the spectral
Sobolev quotient the traces of these components are therefore the sums on the
angular fibers of the absolutely convergent strip zero series.
-/

public noncomputable section

open Classical Function Set Filter Topology MeasureTheory
open scoped BigOperators NNReal Pointwise

namespace RiemannMasullo

section Projector

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
  (ν : Measure m.toMonoidHom.ker) [ν.IsHaarMeasure]
local notation "K" => m.toMonoidHom.ker
local notation "P(" ω "," f ")" => schwartzBruhatIsotypicProjector m hm ν ω f

/-- Norm-one translates of the original compact support contain the entire projector support. -/
private theorem projector_support_subset (ω : PontryaginDual K) (f : SchwartzBruhat G)
    (hf : HasCompactSupport (f : G → ℂ)) :
    tsupport (P(ω,f) : G → ℂ) ⊆ (K : Set G) * tsupport (f : G → ℂ) := by
  apply closure_minimal _ (hm.isCompact_ker.mul hf).isClosed
  intro x hx
  by_contra he
  apply hx
  rw [(schwartzBruhatIsotypicProjector_apply m hm ν ω f x).2]
  have hz (k : K) : f ((k : G)⁻¹ * x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hk
    exact he ⟨k, k.property, _, hk, mul_inv_cancel_left _ _⟩
  simp [hz]

/-- The angular projector multiplies each Mellin value by the indicator for the
restriction of its quasicharacter to the compact norm-one group. -/
private theorem integral_isotypicProjector_mul (μ : Measure G) [μ.IsHaarMeasure]
    (ω η : PontryaginDual K) (ξ : G →ₜ* ℂ) (hξ : ∀ k : K, ξ k.val = (η k : ℂ))
    (f : SchwartzBruhat G) (hf : HasCompactSupport (f : G → ℂ)) :
    ∫ x, P(ω,f) x * ξ x ∂μ = if ω = η then ∫ x, f x * ξ x ∂μ else 0 := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let A (x : G) (k : K) := star (ω k : ℂ) * f ((k : G)⁻¹ * x) * ξ x
  have hc : Continuous (uncurry A) := by
    apply Continuous.mul _ (ξ.continuous.comp continuous_fst)
    apply Continuous.mul
    · exact (continuous_subtype_val.comp (ω.continuous.comp continuous_snd)).star
    · exact (schwartzBruhat_continuous f).comp
        ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst)
  have hcA : HasCompactSupport (uncurry A) := by
    apply HasCompactSupport.of_support_subset_isCompact ((hm.isCompact_ker.mul hf).prod (isCompact_univ (X := K)))
    rintro ⟨x, k⟩ hx
    refine ⟨⟨k, k.property, k.val⁻¹ * x, subset_tsupport _ ?_, mul_inv_cancel_left _ _⟩, trivial⟩
    intro he
    exact hx (by simp [A, he])
  let I := ∫ x, f x * ξ x ∂μ
  have hinner (k : K) : ∫ x, A x k ∂μ = (star (ω k : ℂ) * (η k : ℂ)) * I := calc
    _ = ∫ x, A (k.val * x) k ∂μ := (integral_mul_left_eq_self (fun x ↦ A x k) k.val).symm
    _ = ∫ x, (star (ω k : ℂ) * (η k : ℂ)) * (f x * ξ x) ∂μ := by
      apply integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [A, inv_mul_cancel_left, map_mul, hξ]
      ring
    _ = _ := integral_const_mul _ _
  calc
    _ = ∫ x, (ν.real univ)⁻¹ • (∫ k, A x k ∂ν) ∂μ := by
      apply integral_congr_ae (.of_forall fun x ↦ ?_)
      rw [(schwartzBruhatIsotypicProjector_apply m hm ν ω f x).2, smul_mul_assoc, ← integral_mul_const]
    _ = (ν.real univ)⁻¹ • (∫ k, ∫ x, A x k ∂μ ∂ν) := by
      rw [integral_smul, integral_integral_swap (hc.integrable_of_hasCompactSupport hcA)]
    _ = (ν.real univ)⁻¹ • ((∫ k, star (ω k : ℂ) * (η k : ℂ) ∂ν) * I) := by
      simp only [hinner, integral_mul_const]
    _ = _ := by
      rw [integral_character_pair ν ω η]
      split_ifs
      · change (ν.real univ)⁻¹ • ((ν.real univ : ℝ) • I) = I
        exact inv_smul_smul₀ (measureReal_univ_ne_zero (μ := ν)) I
      · simp

/-- The normalized compact angular average of a Bruhat test is again a compact Bruhat test. -/
def bruhatCompactAngularProjection (ω : PontryaginDual K) (φ : BruhatCompactSupport G) :
    BruhatCompactSupport G := by
  let f : SchwartzBruhat G := ⟨φ.val, φ.mem_schwartz⟩
  let hf : HasCompactSupport (f : G → ℂ) := φ.property.2
  exact ⟨(P(ω,f)).val, (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth _),
    (hm.isCompact_ker.mul hf).of_isClosed_subset (isClosed_tsupport _)
      (projector_support_subset m hm ν ω f hf)⟩

/-- The compact test projector has the normalized Haar integral formula of (D.2.1.2). -/
theorem bruhatCompactAngularProjection_apply (ω : PontryaginDual K) (φ : BruhatCompactSupport G) (x : G) :
    (bruhatCompactAngularProjection m hm ν ω φ).val x = (ν.real univ)⁻¹ •
      ∫ k : K, star (ω k : ℂ) * φ.val (k.val⁻¹ * x) ∂ν :=
  (schwartzBruhatIsotypicProjector_apply m hm ν ω ⟨φ.val, φ.mem_schwartz⟩ x).2

/-- Each translation period of the test remains a period of every angular component. -/
theorem bruhatCompactAngularProjection_period (ω : PontryaginDual K) (φ : BruhatCompactSupport G)
    (u : G) (hu : ∀ x, φ.val (u * x) = φ.val x) (x : G) :
    (bruhatCompactAngularProjection m hm ν ω φ).val (u * x) =
      (bruhatCompactAngularProjection m hm ν ω φ).val x := by
  simp only [bruhatCompactAngularProjection_apply]
  congr 1
  apply integral_congr_ae (.of_forall fun k ↦ ?_)
  rw [mul_left_comm k.val⁻¹ u, hu]

/-- An angular component has norm support contained in the original norm support. -/
theorem bruhatCompactAngularProjection_norm_support (ω : PontryaginDual K) (φ : BruhatCompactSupport G)
    {x : G} (hx : x ∈ tsupport (bruhatCompactAngularProjection m hm ν ω φ).val) :
    m x ∈ m '' tsupport φ.val := by
  let f : SchwartzBruhat G := ⟨φ.val, φ.mem_schwartz⟩
  obtain ⟨k, hk, y, hy, rfl⟩ := projector_support_subset m hm ν ω f φ.property.2 hx
  exact ⟨y, hy, by rw [map_mul, show m k = 1 from hk, one_mul]⟩

/-- The compact angular projection transforms under its own norm-one character. -/
theorem bruhatCompactAngularProjection_homogeneous (ω : PontryaginDual K) (φ : BruhatCompactSupport G)
    (k : K) (x : G) : (bruhatCompactAngularProjection m hm ν ω φ).val (k.val⁻¹ * x) =
      (ω k : ℂ) * (bruhatCompactAngularProjection m hm ν ω φ).val x := by
  let f : SchwartzBruhat G := ⟨φ.val, φ.mem_schwartz⟩
  obtain ⟨e, he⟩ := schwartzBruhatIsotypicProjector_quotient_equiv m hm ν ω
  let P := schwartzBruhatIsotypicProjector m hm ν ω
  have h := (e (P.ker.mkQ f)).property
  rw [he] at h
  have hk := congrArg (fun u : SchwartzBruhat G ↦ u x) ((mem_actionIsotype ..).mp h k)
  exact (schwartzBruhatTranslationAction_apply k.val x (P f)).symm.trans hk

/-- The Fourier–Mellin moment of an angular component is the original moment on
the matching character and zero at all other angular characters. -/
theorem bruhatCompactAngularProjection_integral_mul (μ : Measure G) [μ.IsHaarMeasure]
    (ω η : PontryaginDual K) (ξ : G →ₜ* ℂ) (hξ : ∀ k : K, ξ k.val = (η k : ℂ))
    (φ : BruhatCompactSupport G) :
    ∫ x, (bruhatCompactAngularProjection m hm ν ω φ).val x * ξ x ∂μ =
      if ω = η then ∫ x, φ.val x * ξ x ∂μ else 0 :=
  integral_isotypicProjector_mul m hm ν μ ω η ξ hξ ⟨φ.val, φ.mem_schwartz⟩ φ.property.2

end Projector

section Spectral

open NumberField
open scoped NumberField.AdeleRing

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ : IsModulation m𝔽)
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "ν𝔽" => normOneIdeleClassTamagawaMeasure F
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "M(" φ "," χ "," z ")" => modulatedFourierMellin m𝔽 univ hm𝔽 μ𝔽
  (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist (F := F) χ z)

local instance instNormOneTamagawaAngularTrace : (ν𝔽).IsHaarMeasure :=
  (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1

local notation "P(" ω "," φ ")" => bruhatCompactAngularProjection m𝔽 hm𝔽 ν𝔽 ω φ

/-- At every complex exponent the twist restricts to its original angular character. -/
theorem ideleClassAngularProjection_mellin
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (ω η : PontryaginDual C₁) (φ : BruhatCompactSupport C𝔽) (z : ℂ) :
    M(P(ω,φ), χ η, z) = if ω = η then M(φ, χ η, z) else 0 := by
  let ξ := ideleClassNormTwist (F := F) (χ η) z
  have hk (k : C₁) : ξ k.val = (η k : ℂ) := by
    change (χ η k.val : ℂ) * (((ideleClassNorm F k.val).val : ℝ) : ℂ) ^ z = _
    rw [k.property]
    have he := DFunLike.congr_fun (hχ η) k
    change χ η k.val = η k at he
    simpa using congrArg (fun u : Circle ↦ (u : ℂ)) he
  simpa only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ] using
    bruhatCompactAngularProjection_integral_mul m𝔽 hm𝔽 ν𝔽 μ𝔽 ω η ξ hk φ

/-- Paper: Theorem 10.3.2.1(2), p. 454. The trace of the actual convolution on
the spectral Sobolev quotient, with nuclearity supplied by the cluster theorem. -/
def spectralStripTestTrace (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) : ℂ :=
  hilbertTrace (H := spectralSobolevQuotient F a hStrip(hα) hs)
    ⟨_, spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) a hα hs φ⟩

/-- The strip test trace agrees with the trace of any nuclear representative of the convolution. -/
theorem spectralStripTestTrace_eq_hilbertTrace (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (T : nuclearEndomorphisms (spectralSobolevQuotient F a hStrip(hα) hs))
    (hT : T.val = spectralConvolution (F := F) a hStrip(hα) hs φ) :
    spectralStripTestTrace a hα hs φ = hilbertTrace T :=
  congrArg hilbertTrace (Subtype.ext hT.symm)

/-- Regroup an unconditionally convergent scalar series by an arbitrary map. -/
private theorem hasSum_angularFibers {X Ω : Type*} (p : X → Ω) (b : X → ℂ) (v : Ω → ℂ) {t : ℂ}
    (h : HasSum b t) (hv : ∀ ω, HasSum (fun x ↦ if ω = p x then b x else 0) (v ω)) :
    HasSum v t := by
  refine (h.tsum_fiberwise p).congr_fun fun ω ↦ ?_
  rw [← (hv ω).tsum_eq, tsum_subtype]
  congr 1
  funext x
  by_cases hx : ω = p x <;> simp [hx, Set.indicator, eq_comm (a := p x)]

set_option maxHeartbeats 800000 in
/-- Paper: Theorem 10.3.2.1(2), p. 454, and the angular reduction on p. 515.
The traces of the compact angular projections sum absolutely and unconditionally
to the quotient trace, for every number field and every fixed strip. -/
theorem spectralStripTestTrace_hasSum_angularProjections
    (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) :
    let tr := spectralStripTestTrace (F := F) a hα (zero_le_one.trans hs.le)
    Summable (fun ω : PontryaginDual C₁ ↦ ‖tr (P(ω,φ))‖) ∧
      HasSum (fun ω : PontryaginDual C₁ ↦ tr (P(ω,φ))) (tr φ) := by
  intro tr
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice F
  let T (ψ : BruhatCompactSupport C𝔽) : nuclearEndomorphisms
      (spectralSobolevQuotient F a hStrip(hα) (zero_le_one.trans hs.le)) :=
    ⟨_, spectralStripConvolution_nuclear_of_summable_clusterTraceNorms (F := F) a hα _ ψ⟩
  have htrace (ψ : BruhatCompactSupport C𝔽) :=
    (spectralStripConvolution_trace (F := F) a χ hχ hα hs ψ (T ψ) rfl).2
  have hsum : HasSum (fun ω : PontryaginDual C₁ ↦ tr (P(ω,φ))) (tr φ) := by
    refine hasSum_angularFibers (fun z ↦ z.val.1) _ _ (htrace φ) fun ω ↦ ?_
    apply (htrace (P(ω,φ))).congr_fun
    intro z
    rw [ideleClassAngularProjection_mellin χ hχ ω]
    split_ifs <;> simp_all
  exact ⟨hsum.summable.norm, hsum⟩

/-- Paper: Theorem 12.4.1.1, p. 515. A test with positive real quotient trace has
a compact homogeneous angular projection with positive real quotient trace at the
same strip and norm support contained in that of the original test. -/
theorem exists_homogeneousTest_positive_stripTrace
    (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (hpos : 0 < (spectralStripTestTrace a hα (zero_le_one.trans hs.le) φ).re) :
    ∃ (ω : PontryaginDual C₁) (ψ : BruhatCompactSupport C𝔽),
      (∀ k : C₁, ∀ x : C𝔽, ψ.val (k.val⁻¹ * x) = (ω k : ℂ) * ψ.val x) ∧
      (∀ x ∈ tsupport ψ.val, m𝔽 x ∈ m𝔽 '' tsupport φ.val) ∧
      0 < (spectralStripTestTrace a hα (zero_le_one.trans hs.le) ψ).re := by
  let tr := spectralStripTestTrace (F := F) a hα (zero_le_one.trans hs.le)
  obtain ⟨_, h⟩ := spectralStripTestTrace_hasSum_angularProjections a hα hs φ
  have hre : HasSum (fun ω : PontryaginDual C₁ ↦ (tr (P(ω,φ))).re) (tr φ).re :=
    Complex.reCLM.hasSum h
  obtain ⟨ω, hω⟩ : ∃ ω : PontryaginDual C₁, 0 < (tr (P(ω,φ))).re := by
    by_contra! hz
    exact hpos.not_ge ((le_of_eq hre.tsum_eq.symm).trans (tsum_nonpos hz))
  exact ⟨ω, P(ω,φ), bruhatCompactAngularProjection_homogeneous m𝔽 hm𝔽 ν𝔽 ω φ,
    fun _ hx ↦ bruhatCompactAngularProjection_norm_support m𝔽 hm𝔽 ν𝔽 ω φ hx, hω⟩

end Spectral
end RiemannMasullo
