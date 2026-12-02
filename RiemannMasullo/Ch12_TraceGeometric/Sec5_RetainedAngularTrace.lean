module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_RawPacketComparison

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

end RiemannMasullo
