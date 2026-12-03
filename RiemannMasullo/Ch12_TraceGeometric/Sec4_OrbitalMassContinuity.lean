module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularSmoothMassBridge
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SharpMassSmallRadius
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L1Space.Continuous
import RiemannMasullo.AppC_LCTVS.Sec1
import RiemannMasullo.AppC_LCTVS.Sec2a
import RiemannMasullo.AppD_SchwartzBruhat.Sec3a_part2
import RiemannMasullo.AppD_SchwartzBruhat.Sec3b

/-!
# The orbital masses at a fixed annulus depend continuously on the lift

For a fixed annulus of Theorem 12.4.1.1 (radius laws `σ` on `[l₀, L]` and `γ` on `[c, B]`), the
summed absolute smoothed orbital masses `Σ_ξ |m(f, ξ)|` of a compact lift `f` are bounded by one
continuous seminorm of `f` (`exists_seminorm_sLocalSmoothMass_tsum_le`). Hence the raw orbital
diagonal at that annulus, which is `Σ_ξ (m_top(f, ξ) - m_floor(f, ξ))`
(`fixedAnnulus_rawDiagonal_integral_eq_tsum`), is a continuous linear functional of the lift
(`exists_continuousLinearMap_fixedAnnulus_smoothMass_difference`), and it can be summed along any
convergent series of lifts (`hasSum_fixedAnnulus_rawDiagonal_of_hasSum`). This is the
fixed-stage half (A) of the passage from homogeneous tests to all tests that p. 515 asserts
without argument (ERRATA I394).

The proof uses no explicit Fourier estimate. Each mass `m(f, ξ)` is an iterated integral of point
values of `f`: the Fourier transform of the translated test, its logarithmic band integral (the
sharp mass) and the average over the radius laws. On a Fréchet stage of the strict LF-space of
compact tests, Fatou's lemma makes each of these integrals continuous
(`MeasureTheory.linearContinuous_integral_of_continuous_eval`), so every finite partial sum
`Σ_{ξ ∈ s} |m(·, ξ)|` is a continuous seminorm. The full sum converges for every test, by the
small-radius bound and the logarithmic expansion of the sharp masses. The compact test space is
barrelled, so the supremum of the partial sums is continuous (`Seminorm.continuous_iSup`).
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "H" => sProjectedDiagonal F S
local notation "J" => SIdeleQuotient F S
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "νA" => sAdditiveTamagawaMeasure F S
local notation "ψ" => sAdeleStandardCharacter F S
local notation "fourierA" => tamagawaFourier νA ψ
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "band(" L ")" => sLocalPWProductRegion (F := F) S L
local notation "vol₁" => ((sLocalNormOneQuotientMeasure F S univ).toReal : ℂ)
local notation "𝒯" => BruhatCompactSupport I

attribute [local instance] instSAdeleMeasurableSpaceSec1 instSIdeleLocallyCompactSec1
  instSIdeleSecondCountableSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1
  instSIdeleQuotientSecondCountableSec1

local instance instSIdeleT2OrbitalMassContinuity : T2Space I := (sIdeleGroup_description F S).2.1

section Summability

/-- A compact test on the S-ideles has finitely many nonzero values on the discrete S-units. -/
private theorem summable_norm_val_sProjectedDiagonal (f : 𝒯) :
    Summable (fun ξ : H ↦ ‖f.val ξ.val‖) := by
  let : DiscreteTopology H := discreteTopology_sProjectedDiagonal
  have hc : IsCompact ((Subtype.val : H → I) ⁻¹' tsupport f.val) :=
    isClosed_sProjectedDiagonal.isClosedEmbedding_subtypeVal.isCompact_preimage f.property.2
  exact summable_of_hasFiniteSupport (hc.finite_of_discrete.subset fun ξ hξ ↦
    subset_tsupport _ (norm_ne_zero_iff.mp hξ))

/-- Two logarithmic expansions with a common constant term bound the first quantity by the
remainders, the logarithmic term and the quantity at radius one. -/
private theorem norm_le_of_logRemainders {X Y W y l κ : ℂ} {b : ℝ}
    (h₁ : ‖X - W * (y * l + κ)‖ ≤ b) (h₂ : ‖Y - W * (y * ((Real.log 1 : ℝ) : ℂ) + κ)‖ ≤ b) :
    ‖X‖ ≤ 2 * b + ‖W‖ * ‖y‖ * ‖l‖ + ‖Y‖ := by
  rw [Real.log_one, Complex.ofReal_zero, mul_zero, zero_add] at h₂
  have e : X = (X - W * (y * l + κ)) - (Y - W * κ) + Y + W * y * l := by ring
  have h₃ := norm_add_le ((X - W * (y * l + κ)) - (Y - W * κ) + Y) (W * y * l)
  have h₄ := norm_add_le ((X - W * (y * l + κ)) - (Y - W * κ)) Y
  have h₅ := norm_sub_le (X - W * (y * l + κ)) (Y - W * κ)
  rw [← e, norm_mul, norm_mul] at h₃
  linarith

/-- For one test, the sharp orbital masses at all radii in `(0, R₁]` are absolutely summable
over the S-units, with one bound. Radii at most one are the small-radius bound; radii in
`[1, R₁]` are the logarithmic expansion, whose constant term is the mass at radius one up to a
summable remainder. -/
private theorem exists_sharpMass_tsum_le
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S) (f : 𝒯) (R₁ : ℝ) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → R ≤ R₁ →
      Summable (fun ξ : H ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
        ∑' ξ : H, ‖sLocalTraceSharpMass f ξ R‖ ≤ C := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_sLocalTraceSharpMass_smallRadius_bound f
  obtain ⟨b, hb, hrem⟩ := sLocalTraceSharpMass_remainder_bound hRam f
  have h₁ := (hsmall one_pos le_rfl).1
  let g (ξ : H) : ℝ := 2 * b ξ + ‖vol₁‖ * ‖f.val ξ.val‖ * |Real.log R₁| +
    ‖sLocalTraceSharpMass f ξ 1‖
  have hg : Summable g := ((hb.mul_left 2).add
    (((summable_norm_val_sProjectedDiagonal f).mul_left ‖vol₁‖).mul_right _)).add h₁
  refine ⟨max C₀ (∑' ξ, g ξ), fun R hR hRR ↦ ?_⟩
  rcases le_or_gt R 1 with hR1 | hR1
  · obtain ⟨hS, hB⟩ := hsmall hR hR1
    refine ⟨hS, hB.trans ((mul_le_of_le_one_right hC₀ ?_).trans (le_max_left _ _))⟩
    exact Real.rpow_le_one hR.le hR1 (by norm_num)
  · have hbd (ξ : H) : ‖sLocalTraceSharpMass f ξ R‖ ≤ g ξ := by
      refine (norm_le_of_logRemainders ((hrem ξ).1 R hR1.le) ((hrem ξ).1 1 le_rfl)).trans ?_
      have hl : ‖((Real.log R : ℝ) : ℂ)‖ ≤ |Real.log R₁| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hR1.le)]
        exact (Real.log_le_log hR hRR).trans (le_abs_self _)
      have := mul_le_mul_of_nonneg_left hl
        (mul_nonneg (norm_nonneg vol₁) (norm_nonneg (f.val ξ.val)))
      simp only [g]
      linarith
    have hS := hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
    exact ⟨hS, (Summable.tsum_le_tsum hbd hS hg).trans (le_max_right _ _)⟩

/-- For every test, the smoothed orbital masses of one annulus are absolutely summable over the
S-units: each is an average of sharp masses at radii in `(0, L B]`. -/
private theorem summable_norm_sLocalSmoothMass
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (f : 𝒯) (D : Set I) (hD : IsFundamentalDomain H D μI)
    (σ γ : Measure ℝ) [IsProbabilityMeasure σ] [IsProbabilityMeasure γ] {l₀ L c B : ℝ}
    (hl₀ : 0 < l₀) (hc : 0 < c) (hσ : σ (Icc l₀ L)ᶜ = 0) (hγ : γ (Icc c B)ᶜ = 0) :
    Summable (fun ξ : H ↦ ‖Isolated.sLocalSmoothMass f ξ D σ γ L‖) := by
  obtain ⟨C, hC⟩ := exists_sharpMass_tsum_le hRam f (L * B)
  let μ := σ.prod γ
  let k (ξ : H) (p : ℝ × ℝ) := sLocalTraceSharpMass f ξ (p.1 * p.2)
  have hI (ξ : H) : Integrable (k ξ) μ ∧ Isolated.sLocalSmoothMass f ξ D σ γ L = ∫ p, k ξ p ∂μ :=
    Isolated.sLocalSmoothMass_eq_average f ξ D hD σ γ hl₀ hc hσ hγ
  have hmem : ∀ᵐ p ∂μ, p.1 ∈ Icc l₀ L ∧ p.2 ∈ Icc c B := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ) (ν := γ)).ae
      (Isolated.ae_mem_of_prob_support hσ),
      (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := γ)).ae
      (Isolated.ae_mem_of_prob_support hγ)] with p h₁ h₂
    exact ⟨h₁, h₂⟩
  refine summable_of_sum_le (c := C) (fun ξ ↦ norm_nonneg _) fun u ↦ ?_
  calc
    _ ≤ ∑ ξ ∈ u, ∫ p, ‖k ξ p‖ ∂μ := Finset.sum_le_sum fun ξ _ ↦ by
      rw [(hI ξ).2]
      exact norm_integral_le_integral_norm _
    _ = ∫ p, ∑ ξ ∈ u, ‖k ξ p‖ ∂μ := (integral_finsetSum u fun ξ _ ↦ (hI ξ).1.norm).symm
    _ ≤ ∫ _ : ℝ × ℝ, C ∂μ := by
      refine integral_mono_ae (integrable_finsetSum u fun ξ _ ↦ (hI ξ).1.norm)
        (integrable_const _) ?_
      filter_upwards [hmem] with p hp
      have hp₁ : 0 < p.1 := hl₀.trans_le hp.1.1
      have hp₂ : 0 < p.2 := hc.trans_le hp.2.1
      obtain ⟨hS, hB⟩ := hC _ (mul_pos hp₁ hp₂)
        (mul_le_mul hp.1.2 hp.2.2 hp₂.le (hp₁.le.trans hp.1.2))
      exact (hS.sum_le_tsum u fun _ _ ↦ norm_nonneg _).trans hB
    _ = C := by simp [μ, integral_const]

end Summability

section Linearity

private theorem bruhatCompactSupport_add_val (f g : 𝒯) (y : I) :
    (f + g).val y = f.val y + g.val y := rfl

private theorem bruhatCompactSupport_smul_val (a : ℂ) (f : 𝒯) (y : I) :
    (a • f).val y = a * f.val y := rfl

/-- At each point, the translated test is a fixed multiple of one value of the test. -/
private theorem exists_sLocalTraceEta_eq_mul_eval (ξ : H) (z : A) :
    ∃ (a : ℂ) (y : I), ∀ f : 𝒯, sLocalTraceEta f ξ z = a * f.val y := by
  by_cases h : 1 + z ∈ range (Units.val : I → A)
  · obtain ⟨u, hu⟩ := h
    refine ⟨((Real.sqrt ((sIdeleNorm F S (ξ.val⁻¹ * u)).val : ℝ) : ℂ))⁻¹, (ξ.val⁻¹ * u)⁻¹,
      fun f ↦ ?_⟩
    rw [sLocalTraceEta, ← hu, Units.val_injective.extend_apply, div_eq_inv_mul]
  · exact ⟨0, 1, fun f ↦ by rw [sLocalTraceEta, Function.extend_apply' _ _ _ h, zero_mul]⟩

/-- An integral of a linear family of integrable functions is linear. -/
private theorem isLinearMap_integral_of_isLinearMap {X α : Type*} [AddCommGroup X]
    [Module ℂ X] [MeasurableSpace α] (μ : Measure α) (G : X → α → ℂ) (hG : IsLinearMap ℂ G)
    (hi : ∀ x, Integrable (G x) μ) : IsLinearMap ℂ (fun x ↦ ∫ a, G x a ∂μ) :=
  ⟨fun x y ↦ (congrArg (fun g : α → ℂ ↦ ∫ a, g a ∂μ) (hG.map_add x y)).trans
      (integral_add (hi x) (hi y)),
    fun c x ↦ (congrArg (fun g : α → ℂ ↦ ∫ a, g a ∂μ) (hG.map_smul c x)).trans
      (integral_smul c (G x))⟩

/-- Precomposition of a linear family with a linear map. -/
private theorem isLinearMap_comp_linearMap {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z] {g : Y → Z}
    (hg : IsLinearMap ℂ g) (ι : X →ₗ[ℂ] Y) : IsLinearMap ℂ (fun x ↦ g (ι x)) :=
  ⟨fun x y ↦ by rw [ι.map_add, hg.map_add], fun c x ↦ by rw [ι.map_smul, hg.map_smul]⟩

private theorem isLinearMap_etaCharacter (ξ : H) (w : A) :
    IsLinearMap ℂ (fun (f : 𝒯) (z : A) ↦ sLocalTraceEta f ξ z * star (ψ (z * w) : ℂ)) := by
  choose a y hay using exists_sLocalTraceEta_eq_mul_eval (F := F) (S := S) ξ
  refine ⟨fun f g ↦ funext fun z ↦ ?_, fun c f ↦ funext fun z ↦ ?_⟩
  · simp only [Pi.add_apply, hay, bruhatCompactSupport_add_val]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, hay, bruhatCompactSupport_smul_val]
    ring

private theorem integrable_etaCharacter (f : 𝒯) (ξ : H) (w : A) :
    Integrable (fun z ↦ sLocalTraceEta f ξ z * star (ψ (z * w) : ℂ)) νA := by
  let : BorelSpace A := sAdeleRing_borelSpace
  let : (νA).IsAddHaarMeasure := sLocalTrace_additiveHaar
  obtain ⟨η, hη⟩ := SLocalTraceEta.eta_test f ξ
  have hc : Continuous (sLocalTraceEta f ξ) :=
    ((schwartzBruhat_continuous η).comp continuous_ofAdd).congr hη
  obtain ⟨e, he, _⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let χ := e (Multiplicative.ofAdd (1 : A))
  have hχ (x : A) : χ (Multiplicative.ofAdd x) = ψ x := by simpa using he 1 x
  have hψ : Continuous fun z : A ↦ star (ψ (z * w) : ℂ) := by
    have h : (fun z : A ↦ star (ψ (z * w) : ℂ)) =
        fun z ↦ star (χ (Multiplicative.ofAdd (z * w)) : ℂ) := funext fun z ↦ by rw [hχ]
    rw [h]
    exact continuous_star.comp (continuous_subtype_val.comp
      (χ.continuous.comp (continuous_ofAdd.comp (continuous_id.mul continuous_const))))
  have hi : Integrable (sLocalTraceEta f ξ) νA :=
    hc.integrable_of_hasCompactSupport (SLocalTraceEta.eta_compact f ξ)
  refine hi.norm.mono' (hc.mul hψ).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  simp

/-- The Fourier transform of the translated test at one frequency is linear in the test. -/
theorem isLinearMap_fourierEta (ξ : H) (w : A) :
    IsLinearMap ℂ (fun f : 𝒯 ↦ fourierA (sLocalTraceEta f ξ) w) :=
  isLinearMap_integral_of_isLinearMap νA _ (isLinearMap_etaCharacter ξ w)
    fun f ↦ integrable_etaCharacter f ξ w

private theorem integrable_sharpIntegrand (f : 𝒯) (ξ : H) (R : ℝ) :
    Integrable (fun w ↦ fourierA (sLocalTraceEta f ξ) w *
      ((Real.log R - Real.log (modS(w)) : ℝ) : ℂ))
      ((νA).restrict (band(R) ∩ range (Units.val : I → A))) := by
  refine Integrable.integrableOn ?_
  refine (((sLocalTraceEta_fourier_integrable f ξ).mul_const ((Real.log R : ℝ) : ℂ)).sub
    (sLocalTrace_fourier_log_integrable f ξ)).congr (ae_of_all _ fun w ↦ ?_)
  simp only [Pi.sub_apply]
  push_cast
  ring

private theorem isLinearMap_sharpIntegrand (ξ : H) (R : ℝ) :
    IsLinearMap ℂ (fun (f : 𝒯) (w : A) ↦ fourierA (sLocalTraceEta f ξ) w *
      ((Real.log R - Real.log (modS(w)) : ℝ) : ℂ)) :=
  ⟨fun f g ↦ funext fun w ↦ by
      simp only [Pi.add_apply, (isLinearMap_fourierEta ξ w).map_add, add_mul],
    fun c f ↦ funext fun w ↦ by
      simp only [Pi.smul_apply, (isLinearMap_fourierEta ξ w).map_smul, smul_eq_mul, mul_assoc]⟩

private theorem isLinearMap_sharpMass (ξ : H) (R : ℝ) :
    IsLinearMap ℂ (fun f : 𝒯 ↦ sLocalTraceSharpMass f ξ R) := by
  have h := isLinearMap_integral_of_isLinearMap _ _ (isLinearMap_sharpIntegrand ξ R)
    fun f ↦ integrable_sharpIntegrand f ξ R
  exact ⟨fun f g ↦ by
      change vol₁ * _ = vol₁ * _ + vol₁ * _
      rw [h.map_add, mul_add],
    fun c f ↦ by
      change vol₁ * _ = c • (vol₁ * _)
      rw [h.map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

private theorem isLinearMap_sharpMass_product (ξ : H) :
    IsLinearMap ℂ (fun (f : 𝒯) (p : ℝ × ℝ) ↦ sLocalTraceSharpMass f ξ (p.1 * p.2)) :=
  ⟨fun f g ↦ funext fun _ ↦ (isLinearMap_sharpMass ξ _).map_add f g,
    fun a f ↦ funext fun _ ↦ (isLinearMap_sharpMass ξ _).map_smul a f⟩

/-- Paper: (12.4.1.11)–(12.4.1.12), pp. 517–518.
The smoothed orbital mass of one S-unit is linear in the test. -/
theorem isLinearMap_sLocalSmoothMass (ξ : H) (D : Set I) (hD : IsFundamentalDomain H D μI)
    (σ γ : Measure ℝ) [IsProbabilityMeasure σ] [IsProbabilityMeasure γ] {l₀ L c B : ℝ}
    (hl₀ : 0 < l₀) (hc : 0 < c) (hσ : σ (Icc l₀ L)ᶜ = 0) (hγ : γ (Icc c B)ᶜ = 0) :
    IsLinearMap ℂ (fun f : 𝒯 ↦ Isolated.sLocalSmoothMass f ξ D σ γ L) := by
  have h := isLinearMap_integral_of_isLinearMap (σ.prod γ) _ (isLinearMap_sharpMass_product ξ)
    fun f ↦ (Isolated.sLocalSmoothMass_eq_average f ξ D hD σ γ hl₀ hc hσ hγ).1
  have he (f : 𝒯) := (Isolated.sLocalSmoothMass_eq_average f ξ D hD σ γ hl₀ hc hσ hγ).2
  exact ⟨fun f g ↦ by simp only [he]; exact h.map_add f g,
    fun a f ↦ by simp only [he]; exact h.map_smul a f⟩

end Linearity

section StageContinuity

/-- Point evaluation is continuous on the compact test space. -/
private theorem continuous_bruhatCompactSupport_eval (y : I) :
    Continuous (fun f : 𝒯 ↦ f.val y) :=
  (continuous_schwartzBruhat_eval y).comp bruhatCompactSupport_continuous_toSchwartzBruhat

/-- On a first countable barrelled space mapped continuously and linearly into the compact
tests, the Fourier transform of the translated test at one frequency is continuous (Fatou's
lemma, `MeasureTheory.linearContinuous_integral_of_continuous_eval`). -/
theorem continuous_fourierEta_comp {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [FirstCountableTopology X] [BarrelledSpace ℂ X]
    (ι : X →ₗ[ℂ] BruhatCompactSupport I) (hι : Continuous ι) (ξ : H) (w : A) :
    Continuous (fun x ↦ fourierA (sLocalTraceEta (ι x) ξ) w) := by
  choose a y hay using exists_sLocalTraceEta_eq_mul_eval (F := F) (S := S) ξ
  refine (linearContinuous_integral_of_continuous_eval νA
    (fun x z ↦ sLocalTraceEta (ι x) ξ z * star (ψ (z * w) : ℂ))
    (isLinearMap_comp_linearMap (isLinearMap_etaCharacter ξ w) ι)
    (fun x ↦ integrable_etaCharacter (ι x) ξ w) fun z ↦ ?_).2
  simp only [hay]
  exact (continuous_const.mul ((continuous_bruhatCompactSupport_eval (y z)).comp hι)).mul
    continuous_const

private theorem continuous_sharpMass_comp {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [FirstCountableTopology X] [BarrelledSpace ℂ X]
    (ι : X →ₗ[ℂ] BruhatCompactSupport I) (hι : Continuous ι) (ξ : H) (R : ℝ) :
    Continuous (fun x ↦ sLocalTraceSharpMass (ι x) ξ R) := by
  have h := (linearContinuous_integral_of_continuous_eval
    ((νA).restrict (band(R) ∩ range (Units.val : I → A)))
    (fun x w ↦ fourierA (sLocalTraceEta (ι x) ξ) w *
      ((Real.log R - Real.log (modS(w)) : ℝ) : ℂ))
    (isLinearMap_comp_linearMap (isLinearMap_sharpIntegrand ξ R) ι)
    (fun x ↦ integrable_sharpIntegrand (ι x) ξ R)
    fun w ↦ (continuous_fourierEta_comp ι hι ξ w).mul continuous_const).2
  exact continuous_const.mul h

private theorem continuous_sLocalSmoothMass_comp {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [FirstCountableTopology X] [BarrelledSpace ℂ X]
    (ι : X →ₗ[ℂ] BruhatCompactSupport I) (hι : Continuous ι) (ξ : H) (D : Set I)
    (hD : IsFundamentalDomain H D μI) (σ γ : Measure ℝ) [IsProbabilityMeasure σ]
    [IsProbabilityMeasure γ] {l₀ L c B : ℝ} (hl₀ : 0 < l₀) (hc : 0 < c)
    (hσ : σ (Icc l₀ L)ᶜ = 0) (hγ : γ (Icc c B)ᶜ = 0) :
    Continuous (fun x ↦ Isolated.sLocalSmoothMass (ι x) ξ D σ γ L) := by
  have h := (linearContinuous_integral_of_continuous_eval (σ.prod γ)
    (fun x (p : ℝ × ℝ) ↦ sLocalTraceSharpMass (ι x) ξ (p.1 * p.2))
    (isLinearMap_comp_linearMap (isLinearMap_sharpMass_product ξ) ι)
    (fun x ↦ (Isolated.sLocalSmoothMass_eq_average (ι x) ξ D hD σ γ hl₀ hc hσ hγ).1)
    fun p ↦ continuous_sharpMass_comp ι hι ξ _).2
  exact h.congr fun x ↦
    ((Isolated.sLocalSmoothMass_eq_average (ι x) ξ D hD σ γ hl₀ hc hσ hγ).2).symm

end StageContinuity

/-- On a strict LF-space, a seminorm is continuous as soon as its restriction to every Fréchet
subspace is. -/
theorem continuous_seminorm_of_isStrictLFSpace {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (hE : IsStrictLFSpace E) (p : Seminorm ℂ E)
    (hp : ∀ U : Submodule ℂ E, IsFrechetTVS U → Continuous (fun x : U ↦ p x)) :
    Continuous p := by
  obtain ⟨_, U, _, hF, _, ht⟩ := hE
  have hP : WithSeminorms (Subtype.val :
      {p : Seminorm ℂ E // ∀ k, Continuous (p ∘ (U k).subtype)} → Seminorm ℂ E) := ⟨ht⟩
  exact hP.continuous_seminorm ⟨p, fun k ↦ hp (U k) (hF k)⟩

/-- The absolute value of one smoothed orbital mass is a continuous seminorm of the test. -/
private theorem exists_continuous_seminorm_sLocalSmoothMass (ξ : H) (D : Set I)
    (hD : IsFundamentalDomain H D μI) (σ γ : Measure ℝ) [IsProbabilityMeasure σ]
    [IsProbabilityMeasure γ] {l₀ L c B : ℝ} (hl₀ : 0 < l₀) (hc : 0 < c)
    (hσ : σ (Icc l₀ L)ᶜ = 0) (hγ : γ (Icc c B)ᶜ = 0) :
    ∃ p : Seminorm ℂ 𝒯, Continuous p ∧ ∀ f, p f = ‖Isolated.sLocalSmoothMass f ξ D σ γ L‖ := by
  let Λ := (isLinearMap_sLocalSmoothMass ξ D hD σ γ hl₀ hc hσ hγ).mk' _
  refine ⟨(normSeminorm ℂ ℂ).comp Λ, ?_, fun _ ↦ rfl⟩
  refine continuous_seminorm_of_isStrictLFSpace bruhatCompactSupport_strictLF _ fun U hU ↦ ?_
  have : BarrelledSpace ℂ U := isFrechetTVS_barrelled hU
  obtain ⟨_, _, hmetr, _⟩ := hU
  have : TopologicalSpace.MetrizableSpace U := hmetr
  exact (continuous_sLocalSmoothMass_comp U.subtype continuous_subtype_val ξ D hD σ γ hl₀ hc hσ
    hγ).norm

/-- Paper: Theorem 12.4.1.1, Step II, (12.4.1.11)–(12.4.1.12), pp. 515–518.
At one annulus, with spatial radius law `σ` on `[l₀, L]` and frequency radius law `γ` on
`[c, B]` (`l₀, c > 0`), the smoothed orbital masses of every compact lift `f` are absolutely
summable over the S-units, and their summed absolute values are bounded by one continuous
seminorm of `f`.
Reconstruction: p. 515 reduces to homogeneous tests "without loss of generality" (ERRATA I394).
Summing the per-type identities over the angular series of a general test needs that the
orbital masses at a fixed annulus depend continuously on the lift; the paper does not state it.
The proof is soft: each mass is continuous on every Fréchet stage by Fatou's lemma, the sum
converges for each test by `exists_sLocalTraceSharpMass_smallRadius_bound` and
`sLocalTraceSharpMass_remainder_bound`, and the compact test space is barrelled. -/
theorem exists_seminorm_sLocalSmoothMass_tsum_le
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (D : Set I) (hD : IsFundamentalDomain H D μI) (σ γ : Measure ℝ)
    [IsProbabilityMeasure σ] [IsProbabilityMeasure γ] {l₀ L c B : ℝ} (hl₀ : 0 < l₀) (hc : 0 < c)
    (hσ : σ (Icc l₀ L)ᶜ = 0) (hγ : γ (Icc c B)ᶜ = 0) :
    ∃ q : Seminorm ℂ 𝒯, Continuous q ∧ ∀ f : 𝒯,
      Summable (fun ξ : H ↦ ‖Isolated.sLocalSmoothMass f ξ D σ γ L‖) ∧
        ∑' ξ : H, ‖Isolated.sLocalSmoothMass f ξ D σ γ L‖ ≤ q f := by
  choose p hpc hp using fun ξ : H ↦
    exists_continuous_seminorm_sLocalSmoothMass ξ D hD σ γ hl₀ hc hσ hγ
  have hsum (f : 𝒯) := summable_norm_sLocalSmoothMass hRam f D hD σ γ hl₀ hc hσ hγ
  let P (s : Finset H) : Seminorm ℂ 𝒯 := ∑ ξ ∈ s, p ξ
  have hP (s : Finset H) (f : 𝒯) :
      P s f = ∑ ξ ∈ s, ‖Isolated.sLocalSmoothMass f ξ D σ γ L‖ := by
    change FunLike.coeAddMonoidHom _ _ _ (∑ ξ ∈ s, p ξ) f = _
    simp only [map_sum, Finset.sum_apply, FunLike.coeAddMonoidHom_apply, hp]
  have hPc (s : Finset H) : Continuous (P s) :=
    Seminorm.continuous_finsetSum fun ξ _ ↦ hpc ξ
  have hbdd : BddAbove (range P) := Seminorm.bddAbove_range_iff.mpr fun f ↦
    ⟨∑' ξ, ‖Isolated.sLocalSmoothMass f ξ D σ γ L‖, forall_mem_range.mpr fun s ↦
      (hP s f).trans_le ((hsum f).sum_le_tsum s fun _ _ ↦ norm_nonneg _)⟩
  have : BarrelledSpace ℂ 𝒯 :=
    (lfSpace_quotient_properties.1 bruhatCompactSupport_strictLF).barrelled
  refine ⟨⨆ s, P s, ?_, fun f ↦ ⟨hsum f, ?_⟩⟩
  · rw [Seminorm.coe_iSup_eq hbdd]
    exact Seminorm.continuous_iSup P hPc hbdd
  · refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rw [← hP, Seminorm.iSup_apply hbdd]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd f) s

/-- Paper: Theorem 12.4.1.1, Step II, (12.4.1.11)–(12.4.1.24), pp. 515–518.
At one annulus, with spatial radius laws `σTop` on `[lTop, L]` and `σFloor` on `[lFloor, A₀]`
and frequency radius law `γ` on `[c, B]` (`lTop, lFloor, c > 0`), the sum over the S-units of
the differences of smoothed orbital masses converges for every compact lift and is a continuous
linear functional of the lift. By `exists_sLocalTrace_fixedAnnulus_smoothMass_difference` this
sum is the raw orbital diagonal at that annulus.
Reconstruction: the continuity in the lift is not stated in the paper; it is what summing the
per-type identities over the angular series of a general test needs (p. 515, ERRATA I394). -/
theorem exists_continuousLinearMap_fixedAnnulus_smoothMass_difference
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (D : Set I) (hD : IsFundamentalDomain H D μI) (σTop σFloor γ : Measure ℝ)
    [IsProbabilityMeasure σTop] [IsProbabilityMeasure σFloor] [IsProbabilityMeasure γ]
    {lTop L lFloor A₀ c B : ℝ} (hTop : 0 < lTop) (hFloor : 0 < lFloor) (hc : 0 < c)
    (hσTop : σTop (Icc lTop L)ᶜ = 0) (hσFloor : σFloor (Icc lFloor A₀)ᶜ = 0)
    (hγ : γ (Icc c B)ᶜ = 0) :
    ∃ Λ : 𝒯 →L[ℂ] ℂ, ∀ f : 𝒯, HasSum (fun ξ : H ↦ Isolated.sLocalSmoothMass f ξ D σTop γ L -
      Isolated.sLocalSmoothMass f ξ D σFloor γ A₀) (Λ f) := by
  obtain ⟨qT, hqT, hT⟩ := exists_seminorm_sLocalSmoothMass_tsum_le hRam D hD σTop γ hTop hc
    hσTop hγ
  obtain ⟨qF, hqF, hF⟩ := exists_seminorm_sLocalSmoothMass_tsum_le hRam D hD σFloor γ hFloor hc
    hσFloor hγ
  let top (f : 𝒯) (ξ : H) := Isolated.sLocalSmoothMass f ξ D σTop γ L
  let floor (f : 𝒯) (ξ : H) := Isolated.sLocalSmoothMass f ξ D σFloor γ A₀
  have hs (f : 𝒯) : Summable (fun ξ ↦ top f ξ - floor f ξ) :=
    (hT f).1.of_norm.sub (hF f).1.of_norm
  have hlT (ξ : H) := isLinearMap_sLocalSmoothMass ξ D hD σTop γ hTop hc hσTop hγ
  have hlF (ξ : H) := isLinearMap_sLocalSmoothMass ξ D hD σFloor γ hFloor hc hσFloor hγ
  let Λ : 𝒯 →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∑' ξ, (top f ξ - floor f ξ)
      map_add' := fun f g ↦ by
        rw [← (hs f).tsum_add (hs g)]
        refine tsum_congr fun ξ ↦ ?_
        simp only [top, floor, (hlT ξ).map_add, (hlF ξ).map_add]
        ring
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun ξ ↦ ?_
        simp only [top, floor, (hlT ξ).map_smul, (hlF ξ).map_smul, smul_eq_mul]
        ring }
  have hle (f : 𝒯) : ‖Λ f‖ ≤ (qT + qF) f := by
    change ‖∑' ξ, (top f ξ - floor f ξ)‖ ≤ qT f + qF f
    refine (norm_tsum_le_tsum_norm (hs f).norm).trans ?_
    refine (Summable.tsum_le_tsum (fun ξ ↦ norm_sub_le (top f ξ) (floor f ξ)) (hs f).norm
      ((hT f).1.add (hF f).1)).trans ?_
    rw [(hT f).1.tsum_add (hF f).1]
    exact add_le_add (hT f).2 (hF f).2
  have hc' : Continuous ((normSeminorm ℂ ℂ).comp Λ) :=
    Seminorm.continuous_of_le (hqT.add hqF) fun f ↦ hle f
  refine ⟨⟨Λ, (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp Λ fun _ ↦ hc'⟩,
    fun f ↦ (hs f).hasSum⟩

/-- Paper: Theorem 12.4.1.1, Step II, (12.4.1.11)–(12.4.1.24), pp. 515–518.
Along a convergent series of compact lifts `Σᵢ uᵢ = f`, the sums over the S-units of the
differences of smoothed orbital masses at one annulus, which are the raw orbital diagonals
(`exists_sLocalTrace_fixedAnnulus_smoothMass_difference`), form a convergent series with sum
the one of `f`.
Reconstruction: the paper sums the per-type identities over the angular types of a test
without argument (p. 515, ERRATA I394); this is the exchange of that sum with the raw diagonal
at a fixed annulus. -/
theorem hasSum_fixedAnnulus_rawDiagonal_of_hasSum
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (D : Set I) (hD : IsFundamentalDomain H D μI) (σTop σFloor γ : Measure ℝ)
    [IsProbabilityMeasure σTop] [IsProbabilityMeasure σFloor] [IsProbabilityMeasure γ]
    {lTop L lFloor A₀ c B : ℝ} (hTop : 0 < lTop) (hFloor : 0 < lFloor) (hc : 0 < c)
    (hσTop : σTop (Icc lTop L)ᶜ = 0) (hσFloor : σFloor (Icc lFloor A₀)ᶜ = 0)
    (hγ : γ (Icc c B)ᶜ = 0) {ι : Type*} (u : ι → 𝒯) (f : 𝒯) (hu : HasSum u f) :
    HasSum (fun i ↦ ∑' ξ : H, (Isolated.sLocalSmoothMass (u i) ξ D σTop γ L -
        Isolated.sLocalSmoothMass (u i) ξ D σFloor γ A₀))
      (∑' ξ : H, (Isolated.sLocalSmoothMass f ξ D σTop γ L -
        Isolated.sLocalSmoothMass f ξ D σFloor γ A₀)) := by
  obtain ⟨Λ, hΛ⟩ := exists_continuousLinearMap_fixedAnnulus_smoothMass_difference hRam D hD
    σTop σFloor γ hTop hFloor hc hσTop hσFloor hγ
  rw [(hΛ f).tsum_eq]
  simpa only [(hΛ _).tsum_eq] using hu.mapL Λ

/-- Paper: (12.4.1.22)–(12.4.1.24), p. 518.
For any kernel `κ` on the S-idele quotient whose values are the sums over the S-units of the
cutoff kernel of the lift `f` (the raw orbital kernel at one annulus), the weighted raw
diagonal is integrable and integrates to the sum over the S-units of the differences of
smoothed orbital masses. The diagonal of `κ` is determined by this property, so this is
`exists_sLocalTrace_fixedAnnulus_smoothMass_difference` for every such kernel.
Deviation: The cutoff profiles come from positive radius laws, as in that theorem. -/
theorem fixedAnnulus_rawDiagonal_integral_eq_tsum
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (f : 𝒯) (D : Set I) (hD : IsFundamentalDomain H D μI)
    (σTop σFloor γ : Measure ℝ)
    [IsProbabilityMeasure σTop] [IsProbabilityMeasure σFloor] [IsProbabilityMeasure γ]
    {lTop L lFloor A₀ c B : ℝ} (hTop : 0 < lTop) (hFloor : 0 < lFloor) (hc : 0 < c)
    (hσTop : σTop (Icc lTop L)ᶜ = 0) (hσFloor : σFloor (Icc lFloor A₀)ᶜ = 0)
    (hγ : γ (Icc c B)ᶜ = 0)
    (b : ℝ → ℂ) {Λ ερ εb Cb s : ℝ} {ρ : J → ℝ}
    (hρ : IsModulatedCutoff Q Λ ερ ρ) (hs : 0 ≤ s)
    (hρLaw : ∀ q : J, ρ q = Isolated.avgCutoff σTop ((Q q).val : ℝ) -
      Isolated.avgCutoff σFloor ((Q q).val : ℝ))
    (hbLaw : ∀ r : ℝ, 0 ≤ r → b r = (Isolated.avgCutoff γ r : ℂ))
    (hb : ContDiff ℝ (2 * (((∑ w : InfinitePlace F, w.mult) + Fintype.card S) + 1) : ℕ) b)
    (hε : 0 < εb) (hplateau : EqOn b (fun _ ↦ b 0) (Icc 0 εb))
    (hderiv : ∀ j ≤ 2 * (((∑ w : InfinitePlace F, w.mult) + Fintype.card S) + 1),
      ∀ r, 0 ≤ r → ‖iteratedDeriv j b r‖ ≤ Cb)
    (κ : J → J → ℂ)
    (hκ : ∀ x y : I, κ (QuotientGroup.mk x) (QuotientGroup.mk y) =
      ∑' ξ : H, sLocalTraceCutoffKernel f (fun x ↦ (ρ (QuotientGroup.mk x) : ℂ))
        (fun z ↦ b (modS(z))) x (ξ.val * y).val) :
    let N (q : J) : ℝ := (Q q).val
    let ℓ := logSIdeleQuotientNorm F S
    let ν := intervalSobolevMeasure μJ ℓ 0 0 s
    let diag (q : J) := (Real.sqrt (N q * N q) : ℂ) * κ q q /
      ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ q) : ℂ))
    Integrable diag ν ∧
      (∫ q, diag q ∂ν) = ∑' ξ : H,
        (Isolated.sLocalSmoothMass f ξ D σTop γ L -
          Isolated.sLocalSmoothMass f ξ D σFloor γ A₀) := by
  intro N ℓ ν diag
  obtain ⟨κ₀, hRep, hDiag, hEq⟩ :=
    exists_sLocalTrace_fixedAnnulus_smoothMass_difference τ hτ f D hD σTop σFloor γ
      hTop hFloor hc hσTop hσFloor hγ b hρ hs hρLaw hbLaw hb hε hplateau hderiv
  have hκκ (q : J) : κ q q = κ₀ q q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hκ, hRep]
  have hd : diag = fun q ↦ (Real.sqrt (N q * N q) : ℂ) * κ₀ q q /
      ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ q) : ℂ)) :=
    funext fun q ↦ by simp only [diag, hκκ]
  rw [hd]
  exact ⟨hDiag, hEq⟩

end RiemannMasullo
