module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_QuantitativeFirstPacket
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_RawFirstPacket
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_EventualPartialKernels

/-! # Comparison of both sides in a lift-adapted base -/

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
local notation "packet(" S ")" => (finite_nuclearityPlacesAbove (F := F) (primaryDivisorialPrime S 0)).toFinset
local notation "eulerTerm(" χ "," φ "," P "," z ")" =>
  ((orbitalEulerMultiplicity χ P (z).val : ℂ) * nuclearityTestMellin χ φ ((z).val - 1 / 2))

local instance instRawComparisonPacketIdeleBorel : BorelSpace I𝔽 := ⟨rfl⟩
local instance instRawComparisonPacketIdeleT2 : T2Space I𝔽 := (ideleGroup_topology F).1
local instance instRawComparisonPacketIdeleLocallyCompact : LocallyCompactSpace I𝔽 := (ideleGroup_topology F).2.1
local instance instRawComparisonPacketIdeleSecondCountable : SecondCountableTopology I𝔽 := idele_secondCountable F
local instance instRawComparisonPacketIdeleHaar : (multiplicativeTamagawaMeasure F).IsHaarMeasure :=
  (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.1

local notation "W(" b ")" => diagonalIndentationWeight H𝔽 Measure.count b
local notation "pack(" S "," k ")" => (finite_nuclearityPlacesAbove (F := F)
  (primaryDivisorialPrime S k)).toFinset

/-- A continuous multiplicative norm parameter lies in every integral idele stage. -/
theorem continuousSection_mem_stage (S : Finset V) (σ : ℝ≥0ˣ →ₜ* I𝔽) (t : ℝ≥0ˣ) :
    σ t ∈ sLocalDivisorialStratum F S := by
  have : ConnectedSpace ℝ≥0ˣ := (Real.expOrderIso.toHomeomorph.trans
    (Nonneg.unitsHomeomorphPos ℝ).symm).surjective.connectedSpace (by fun_prop)
  let H := (integralIdeleInsertion F S).range
  have ho : IsOpen (H : Set I𝔽) := (integralIdeleInsertion_isOpenEmbedding F S).isOpen_range
  rw [sLocalDivisorialStratum_eq_range_integralIdeleInsertion]
  exact (isPreconnected_range σ.continuous).subset_isClopen ⟨H.isClosed_of_isOpen ho, ho⟩
    ⟨1, ⟨1, σ.map_one⟩, H.one_mem⟩ ⟨t, rfl⟩

/-- Paper: (11.3.2.1) and (11.3.2.4)–(11.3.2.5), pp. 495–496, as used on p. 520.
For a fixed normalized lift with dilation-invariant overlap, every sufficiently large
saturated trace base gives exactly the arithmetic sum on every off-base shell: both the
raw cut-then-smooth orbital sample and the reciprocal Euler-zero sum are zero. The
geometric equality is uniform in the raw kernel, integration domain and norm parameter.
This comparison excludes the retained base term. -/
theorem eventually_rawShellSample_eq_euler_of_traceBase (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g.val = 0) (χ : PontryaginDual C𝔽)
    (b : I𝔽 → ℝ) (hb : IsIndentation H𝔽 Measure.count b)
    (hi : ∀ t (x y : I𝔽), W(b) (x * τ t, y * τ t) = W(b) (x, y)) :
    ∃ T : Finset V, ∀ S : Finset V, T ⊆ S → IsGeometricTraceBase φ (ideleClassNormTwist χ 0) S →
      (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
      (∃ U : ℕ → Set I𝔽, IsDPrimeSequence μ U ∧ IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n) ∧
        ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n)) ∧
      ∀ k, HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ pack(S,k) z = 0} ↦
        eulerTerm(χ, φ, pack(S,k), z)) 0 ∧
      ∀ (K : C𝔽 × C𝔽 → ℂ) (U : ℕ → Set I𝔽), IsDPrimeSequence μ U →
        ∀ (σ : ℝ≥0ˣ →ₜ* I𝔽) (E : Set N𝔽),
          (∑' ξ : Fˣ, ∫ t, ∫ g in E, dSequenceKernelSmoothening μ U
            (divisorialKernelDifference S k (diagonalIndentationLift H𝔽 Measure.count b K))
            (σ t, prin ξ * g.val * σ t) ∂ν ∂positiveRealHaar) = 0 := by
  obtain ⟨T, hT⟩ := eventually_smoothened_partialKernels_all_shells hb hi
  refine ⟨T, fun S hTS hbase hsat ↦ ⟨exists_idelic_open_injective_windows S hbase.pic, fun k ↦
    ⟨allPackets_euler_hasSum_zero_of_traceBase φ hφ χ S hbase hsat k, ?_⟩⟩⟩
  intro K U hU σ E
  have hz (ξ : Fˣ) (t : ℝ≥0ˣ) (g : N𝔽) : dSequenceKernelSmoothening μ U
      (divisorialKernelDifference S k (diagonalIndentationLift H𝔽 Measure.count b K))
      (σ t, prin ξ * g.val * σ t) = 0 := by
    have hp : ideleNorm F (prin ξ) = 1 := (ideleNorm_spec F).2 ⟨ξ, rfl⟩
    have hn : ideleNorm F (σ t) = ideleNorm F (prin ξ * g.val * σ t) := by
      rw [map_mul, map_mul, hp, show ideleNorm F g.val = 1 from g.property, one_mul, one_mul]
    exact (hT S hTS hsat U hU (σ t, prin ξ * g.val * σ t) (continuousSection_mem_stage S σ t) hn K).2 k
  simp [hz]

local notation "UnitBasis" => Module.Basis (Fin (Units.rank F)) ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))

/-- Paper: (11.3.2.1), p. 495. For a base chosen before the normalized lift,
the full cosine family is realized after the raw shell has first been cut and
then smoothened upstairs, on every manuscript fundamental domain and all wide strips. -/
theorem exists_bandTest_rawFirstPacket_cosine_family {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hb : b ≤ 2) :
    ∃ (φ : BruhatCompactSupport C𝔽) (ω : PontryaginDual C₁) (χ : PontryaginDual C𝔽)
      (d : ℂ), 0 < d.re ∧ (∀ u : C₁, χ u.val = ω u) ∧
      (∀ g ∈ tsupport φ.val, normR(g) ∈ Ioo a b) ∧
      (∀ g (u : C₁), φ.val (g * u.val) = (ω u : ℂ)⁻¹ * φ.val g) ∧
      (∀ (v : V) (x : (v.adicCompletion F)ˣ), φ.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) = 0) ∧
      (∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 1 < s),
        spectralStripTestTrace (1 / 2) (one_half_pos.trans_le hα).le (zero_le_one.trans hs.le) φ = d) ∧
      ∃ B : Finset V, ∀ S : Finset V, B ⊆ S →
        (∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S) →
        IsGeometricTraceBase φ (ideleClassNormTwist χ 0) S ∧
        HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(S) z = 0} ↦
          eulerTerm(χ, φ, packet(S), z)) 0 ∧
        ∀ l : ℝ, |l| ≤ 1 / 2 → ∃ w : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count w ∧
          (∀ t y, w (y * τ t) = w y) ∧
          ∀ (β : UnitBasis) (v₀ : InfinitePlace F) (σ : ℂ ≃ₐ[ℝ] ℂ)
            (r : CommRing.Pic (𝓞 F) → N𝔽), r 1 = 1 → (∀ c, ideleIdealClass F (r c).val = c) →
            ∀ {α s : ℝ} (hα : 1 / 2 ≤ α) (hs : 3 ≤ s) (U : ℕ → Set I𝔽),
              IsDPrimeSequence μ U → IsDPrimeSequence μ𝔽 (fun n ↦ π𝔽 '' U n) →
              (∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π𝔽 (U n)) →
                rawFirstPacketSample (one_half_pos.trans_le hα).le hs₁(hs) φ U S w
                  (ideleFundamentalDomain F β v₀ σ r) = -(firstPacketCosineFactor ω l) * d := by
  obtain ⟨φ, ω, χ, d, hpos, hχω, hband, hhom, hfin, htrace, B, hB⟩ :=
    exists_bandTest_firstPacket_cosine_family (F := F) ha hab hb
  refine ⟨φ, ω, χ, d, hpos, hχω, hband, hhom, hfin, htrace, B, fun S hS hsat ↦ ?_⟩
  obtain ⟨hbase, heuler, hL⟩ := hB S hS hsat
  refine ⟨hbase, heuler, fun l hl ↦ ?_⟩
  obtain ⟨w, hw, hi, hW⟩ := hL l hl
  refine ⟨w, hw, hi, fun β v₀ σ r hr₁ hr {α s} hα hs U hU hQ hop ↦ ?_⟩
  have hone : (1 : C𝔽) ∉ tsupport φ.val := by
    intro h₁
    have hh := (hband 1 h₁).1
    rw [map_one] at hh
    exact (not_lt_of_ge ha) hh
  have hang (u : C₁) (y : C𝔽) : φ.val (u.val * y) = (ω⁻¹ u : ℂ) * φ.val y := by
    rw [mul_comm u.val y, hhom]; rfl
  rw [rawFirstPacketSample_eq_smoothened hU hQ hop _ _ φ hone ω⁻¹ hang S w hw]
  exact hW β v₀ σ r hr₁ hr hα hs _ hQ fun n ↦
    (QuotientGroup.isOpenMap_coe (N := H𝔽) _ (hop n).1).measurableSet

end RiemannMasullo
