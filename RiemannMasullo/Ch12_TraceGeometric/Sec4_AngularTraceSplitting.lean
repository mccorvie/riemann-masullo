module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_MultiTypeTraceLimitOrder
import RiemannMasullo.AppC_LCTVS.Sec3a_part2
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularProjectionDefect
import RiemannMasullo.Ch10_TraceSpectral.Sec4a
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The compressed trace over infinitely many angular types

Row C1 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354). The full bands `Isolated.sLocalFullPWSobolev` of radius `B` of distinct angular
types are orthogonal (`inner_eq_zero_of_mem_fullBand`). For every nuclear operator `T` of `W(s)`,
the trace of its compression to the closed sum `B̄` of all the full bands is the limit of the
finite sums over the types of the traces of its compressions to the bands, along every monotone
cofinal sequence of finite sets of types
(`tendsto_sum_hilbertTrace_compress_sLocalFullPWSobolev`); when the latter traces are summable,
their sum is the compressed trace (`hasSum_hilbertTrace_compress_sLocalFullPWSobolev`).

The proof applies Proposition C.3.5.1 (`tendsto_sum_hilbertTrace_orthogonalProjections_mul`) on
`W(s)` to the nonzero members of the orthogonal family formed by the bands and `B̄ᗮ`, whose sum is
dense, and to the compression `T'` of `T` to `B̄`. Its terms are the traces of `P_ω T'`, which are
those of the compressions of `T` to the bands, since `P_ω P_B̄ = P_B̄ P_ω = P_ω` and the trace is
cyclic; the term of `B̄ᗮ` vanishes.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

namespace RiemannMasullo

section CompressionTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For closed subspaces `V ≤ B`, the trace of the compression of `T` to `V` is the trace of
`P_V` times the compression of `T` to `B`. -/
private theorem hilbertTrace_compress_eq_of_le (V B : Submodule ℂ E) [V.HasOrthogonalProjection]
    [B.HasOrthogonalProjection] (hVB : V ≤ B) (T : nuclearEndomorphisms E) :
    hilbertTrace (Isolated.nuclearCompress V.starProjection T) =
      hilbertTrace ⟨V.starProjection * (Isolated.nuclearCompress B.starProjection T).val,
        mul_mem_nuclearEndomorphisms_left _ _⟩ := by
  have hVB' : V.starProjection * B.starProjection = V.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le hVB
  have hBV : B.starProjection * V.starProjection = V.starProjection := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hVB (V.starProjection_apply_mem x))
  let A : nuclearEndomorphisms E :=
    ⟨V.starProjection * T.val, mul_mem_nuclearEndomorphisms_left _ T⟩
  rw [hilbertTrace_nuclearCompress_eq_left_of_idempotent _ V.isIdempotentElem_starProjection.eq]
  have h1 : (⟨V.starProjection * (Isolated.nuclearCompress B.starProjection T).val,
      mul_mem_nuclearEndomorphisms_left _ _⟩ : nuclearEndomorphisms E) =
      ⟨A.val * B.starProjection, mul_mem_nuclearEndomorphisms_right _ A⟩ := by
    apply Subtype.ext
    change V.starProjection * (B.starProjection * T.val * B.starProjection) =
      V.starProjection * T.val * B.starProjection
    rw [← mul_assoc, ← mul_assoc, hVB']
  have h2 : (⟨B.starProjection * A.val, mul_mem_nuclearEndomorphisms_left _ A⟩ :
      nuclearEndomorphisms E) = A := by
    apply Subtype.ext
    change B.starProjection * (V.starProjection * T.val) = V.starProjection * T.val
    rw [← mul_assoc, hBV]
  rw [h1, ← spectralRestriction_cyclic B.starProjection A, h2]

end CompressionTrace

section AngularTraceSplitting

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}

set_option quotPrecheck false

local notation "J" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "band(" s ", " hs ", " o ", " B ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs halfPos o B

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

/-- The quotient Sobolev spaces are separable. -/
private theorem separableSpace_sobolev (s : ℝ) : TopologicalSpace.SeparableSpace W(s) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology W(s) := Lp.SecondCountableTopology
  infer_instance

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. The compressed trace splits over all angular types
(row C1 of #7354). Let `s ≥ 0`, `B` a radius, and `T` a nuclear operator of `W(s)`. Along every
monotone cofinal sequence `s_k` of finite sets of angular types, the sum over `ω ∈ s_k` of the
traces of the compressions of `T` to the full bands of type `ω` and radius `B` tends to the trace
of the compression of `T` to the closed sum of all these bands.
Reconstruction: the paper treats one angular type at a time; for finitely many types this is
`hilbertTrace_compress_iSup_sLocalFullPWSobolev_sum_eq`. -/
theorem tendsto_sum_hilbertTrace_compress_sLocalFullPWSobolev {s : ℝ} (hs : 0 ≤ s) (B : ℝ)
    (T : nuclearEndomorphisms W(s)) (sk : ℕ → Finset (PontryaginDual J₁)) (hmono : Monotone sk)
    (hcof : ∀ t : Finset (PontryaginDual J₁), ∃ k, t ⊆ sk k) :
    let typeTrace (om : PontryaginDual J₁) : ℂ :=
      let Band : Submodule ℂ W(s) := band(s, hs, om, B)
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)
    let fullTrace : ℂ :=
      let Band : Submodule ℂ W(s) := (⨆ om, band(s, hs, om, B)).topologicalClosure
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)
    Tendsto (fun k ↦ ∑ om ∈ sk k, typeTrace om) atTop (𝓝 fullTrace) := by
  classical
  intro typeTrace fullTrace
  let := separableSpace_sobolev (F := F) (S := S) s
  -- The orthogonal family: the bands and the complement of their closed sum.
  let Vb (om : PontryaginDual J₁) : Submodule ℂ W(s) := band(s, hs, om, B)
  have hVbc (om : PontryaginDual J₁) : IsClosed (Vb om : Set W(s)) :=
    Submodule.isClosed_topologicalClosure _
  let Bf : Submodule ℂ W(s) := (⨆ om, Vb om).topologicalClosure
  have hBfc : IsClosed (Bf : Set W(s)) := Submodule.isClosed_topologicalClosure _
  let : CompleteSpace Bf := hBfc.completeSpace_coe
  have hle (om : PontryaginDual J₁) : Vb om ≤ Bf :=
    (le_iSup Vb om).trans (Submodule.le_topologicalClosure _)
  let Vo : Option (PontryaginDual J₁) → ClosedSubmodule ℂ W(s) := fun o ↦ o.elim
    ⟨Bfᗮ, Submodule.isClosed_orthogonal Bf⟩ fun om ↦ ⟨Vb om, hVbc om⟩
  let ι := {o : Option (PontryaginDual J₁) // Vo o ≠ ⊥}
  let V : ι → ClosedSubmodule ℂ W(s) := fun i ↦ Vo i.val
  have hortho : Pairwise fun i j : ι ↦ (V i : Submodule ℂ W(s)) ⟂ (V j : Submodule ℂ W(s)) := by
    have hcompl (om : PontryaginDual J₁) : (Bfᗮ : Submodule ℂ W(s)) ⟂ Vb om :=
      (Submodule.isOrtho_orthogonal_left Bf).mono_right (hle om)
    intro i' j' hij
    obtain ⟨i, hi⟩ := i'
    obtain ⟨j, hj⟩ := j'
    have hij' : i ≠ j := fun h ↦ hij (Subtype.ext h)
    rcases i with _ | om <;> rcases j with _ | om'
    · exact absurd rfl hij'
    · exact hcompl om'
    · exact (hcompl om).symm
    · have hne : om ≠ om' := fun h ↦ hij' (by rw [h])
      exact Submodule.isOrtho_iff_inner_eq.mpr fun u hu v hv ↦
        inner_eq_zero_of_mem_fullBand hs hne B B hu hv
  have hne : ∀ i : ι, V i ≠ ⊥ := fun i ↦ i.property
  have hbot (o : Option (PontryaginDual J₁)) (ho : Vo o = ⊥) : (Vo o : Submodule ℂ W(s)) = ⊥ := by
    rw [ho]
    rfl
  have hzero (A : nuclearEndomorphisms W(s)) (hA : A.val = 0) : hilbertTrace A = 0 := by
    obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := W(s))
    rw [show A = 0 from Subtype.ext hA, ← htr, map_zero]
  -- The sum of the family is dense.
  have hdense : Dense (((⨆ i, V i : Submodule ℂ W(s)) : Submodule ℂ W(s)) : Set W(s)) := by
    let M : Submodule ℂ W(s) := ⨆ i, (V i : Submodule ℂ W(s))
    have hVo (o : Option (PontryaginDual J₁)) : (Vo o : Submodule ℂ W(s)) ≤ M := by
      by_cases ho : Vo o = ⊥
      · rw [hbot o ho]
        exact bot_le
      · exact le_iSup (fun i : ι ↦ (V i : Submodule ℂ W(s))) ⟨o, ho⟩
    have hBf : Bf ≤ M.topologicalClosure :=
      Submodule.topologicalClosure_mono (iSup_le fun om ↦ hVo (some om))
    have hcompl : Bfᗮ ≤ M.topologicalClosure := (hVo none).trans (Submodule.le_topologicalClosure _)
    have htop : M.topologicalClosure = ⊤ := by
      rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := Bf)]
      exact sup_le hBf hcompl
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop
  have hSOT := (tendsto_sum_orthogonalProjections_iff_dense_iSup V hortho).mpr hdense
  -- The finite sets of the family along `s_k`.
  let tk (k : ℕ) : Finset ι := (insert none ((sk k).map Embedding.some)).subtype (Vo · ≠ ⊥)
  have htmono : Monotone tk := fun k k' hkk' ↦ Finset.subtype_mono
    (Finset.insert_subset_insert _ (Finset.map_subset_map.mpr (hmono hkk')))
  have htcof : ∀ t : Finset ι, ∃ k, t ⊆ tk k := by
    intro t
    obtain ⟨k, hk⟩ := hcof ((t.image Subtype.val).preimage some (Option.some_injective _).injOn)
    refine ⟨k, fun i hi ↦ ?_⟩
    rw [Finset.mem_subtype]
    rcases hio : i.val with _ | om
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (hk ?_))
      rw [Finset.mem_preimage, ← hio]
      exact Finset.mem_image_of_mem _ hi
  let T' := Isolated.nuclearCompress Bf.starProjection T
  have hlim := tendsto_sum_hilbertTrace_orthogonalProjections_mul V hortho hne hSOT tk htmono
    htcof T'
  -- The terms of the family are the traces of the compressions to the bands.
  have hterm (o : Option (PontryaginDual J₁)) :
      hilbertTrace ⟨(Vo o : Submodule ℂ W(s)).starProjection * T'.val,
        mul_mem_nuclearEndomorphisms_left _ T'⟩ = o.elim 0 typeTrace := by
    rcases o with _ | om
    · have hz : (Bfᗮ).starProjection * T'.val = 0 := by
        change (Bfᗮ).starProjection * (Bf.starProjection * T.val * Bf.starProjection) = 0
        rw [← mul_assoc, ← mul_assoc]
        have h0 : (Bfᗮ).starProjection * Bf.starProjection = 0 :=
          Submodule.starProjection_comp_starProjection_eq_zero_iff.mpr
            (Submodule.isOrtho_orthogonal_left Bf)
        rw [h0, zero_mul, zero_mul]
      exact hzero _ hz
    · exact (hilbertTrace_compress_eq_of_le (Vb om) Bf (hle om) T).symm
  have hsum (k : ℕ) : ∑ i ∈ tk k, hilbertTrace ⟨(V i : Submodule ℂ W(s)).starProjection * T'.val,
      mul_mem_nuclearEndomorphisms_left _ T'⟩ = ∑ om ∈ sk k, typeTrace om := by
    let f : Option (PontryaginDual J₁) → ℂ := fun o ↦ o.elim 0 typeTrace
    calc ∑ i ∈ tk k, hilbertTrace ⟨(V i : Submodule ℂ W(s)).starProjection * T'.val,
          mul_mem_nuclearEndomorphisms_left _ T'⟩
        = ∑ i ∈ tk k, f i.val := Finset.sum_congr rfl fun i _ ↦ hterm i.val
      _ = ∑ o ∈ insert none ((sk k).map Embedding.some), f o := by
          rw [Finset.sum_subtype_eq_sum_filter]
          refine Finset.sum_filter_of_ne fun o _ ho ↦ ?_
          intro hbo
          apply ho
          change o.elim 0 typeTrace = 0
          rw [← hterm o]
          refine hzero _ ?_
          have hP : (Vo o : Submodule ℂ W(s)).starProjection = 0 := by
            have key : ∀ y, y ∈ (Vo o : Submodule ℂ W(s)) → y = 0 := by
              rw [hbot o hbo]
              exact fun y hy ↦ (Submodule.mem_bot ℂ).mp hy
            exact ContinuousLinearMap.ext fun x ↦
              key _ ((Vo o : Submodule ℂ W(s)).starProjection_apply_mem x)
          show (Vo o : Submodule ℂ W(s)).starProjection * T'.val = 0
          rw [hP, zero_mul]
      _ = ∑ om ∈ sk k, typeTrace om := by
          rw [Finset.sum_insert (by simp), Finset.sum_map]
          simp [f]
  exact hlim.congr hsum

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. The compressed trace is the sum over all angular
types (row C1 of #7354): if the traces of the compressions of a nuclear operator `T` of `W(s)` to
the full bands of radius `B` are summable over the types, their sum is the trace of the
compression of `T` to the closed sum of the bands.
Reconstruction: as for `tendsto_sum_hilbertTrace_compress_sLocalFullPWSobolev`; the types form a
countable set, the dual of the compact norm-one group. -/
theorem hasSum_hilbertTrace_compress_sLocalFullPWSobolev {s : ℝ} (hs : 0 ≤ s) (B : ℝ)
    (T : nuclearEndomorphisms W(s)) :
    let typeTrace (om : PontryaginDual J₁) : ℂ :=
      let Band : Submodule ℂ W(s) := band(s, hs, om, B)
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)
    let fullTrace : ℂ :=
      let Band : Submodule ℂ W(s) := (⨆ om, band(s, hs, om, B)).topologicalClosure
      letI : CompleteSpace Band :=
        (show IsClosed (Band : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
      hilbertTrace (Isolated.nuclearCompress Band.starProjection T)
    Summable typeTrace → HasSum typeTrace fullTrace := by
  classical
  intro typeTrace fullTrace hsum
  -- The angular types form a countable set.
  have hK : IsCompact (J₁ : Set J) :=
    (isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1))
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp hK
  let : LocallyCompactSpace J₁ := hK.isClosed.locallyCompactSpace
  let : SecondCountableTopology J₁ := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual J₁) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap J₁ Circle).secondCountableTopology
  let : Countable (PontryaginDual J₁) := countable_of_Lindelof_of_discrete
  obtain ⟨e, he⟩ := exists_surjective_nat (PontryaginDual J₁)
  -- An exhausting sequence of finite sets of types.
  let sk (k : ℕ) : Finset (PontryaginDual J₁) := (Finset.range k).image e
  have hmono : Monotone sk := fun k k' h ↦ Finset.image_subset_image (Finset.range_mono h)
  have hcof (t : Finset (PontryaginDual J₁)) : ∃ k, t ⊆ sk k := by
    choose n hn using he
    refine ⟨t.sup n + 1, fun om hom ↦ Finset.mem_image.mpr ⟨n om, ?_, hn om⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hom))
  have hlim := tendsto_sum_hilbertTrace_compress_sLocalFullPWSobolev hs B T sk hmono hcof
  have htend : Tendsto sk atTop atTop :=
    tendsto_atTop_atTop_of_monotone hmono fun t ↦ hcof t
  have h1 : Tendsto (fun t : Finset (PontryaginDual J₁) ↦ ∑ om ∈ t, typeTrace om) atTop
      (𝓝 (∑' om, typeTrace om)) := hsum.hasSum
  have h2 : Tendsto (fun k ↦ ∑ om ∈ sk k, typeTrace om) atTop (𝓝 (∑' om, typeTrace om)) :=
    h1.comp htend
  convert hsum.hasSum using 1
  exact (tendsto_nhds_unique h2 hlim).symm

end AngularTraceSplitting

end RiemannMasullo
