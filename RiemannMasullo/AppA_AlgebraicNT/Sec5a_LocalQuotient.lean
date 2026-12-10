module

public import RiemannMasullo.AppA_AlgebraicNT.Sec3
public import RiemannMasullo.AppA_AlgebraicNT.Sec5a

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import RiemannMasullo.AppA_AlgebraicNT.Sec1
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Count
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.InfiniteAdeleRing

/-! # Differentiation sequences in local quotient charts -/

public noncomputable section

open Filter Function MeasureTheory NumberField Set Topology
open scoped ENNReal Pointwise

namespace RiemannMasullo

section Quotient

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [secondCountable : SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [discrete : DiscreteTopology H] (hH : IsClosed (H : Set G))

local instance instMeasurableSpaceLocalQuotient : MeasurableSpace (G ⧸ H) := borel _
local notation "q" => QuotientGroup.mk' H

variable {μ : Measure G} [haar : μ.IsHaarMeasure] [sigmaFinite : SigmaFinite μ] (hregular : μ.Regular)
  {ν : Measure (G ⧸ H)} (hν : IsWeilQuotientMeasure H μ Measure.count ν)

include secondCountable discrete hH haar sigmaFinite hregular hν in
/-- Under the counting normalization of Weil measure, the quotient preserves the
mass of a measurable set on which the quotient map is injective. -/
theorem weilQuotientMeasure_image_eq_of_injOn {A : Set G} (hA : MeasurableSet A)
    (hqA : MeasurableSet (q '' A)) (hinj : InjOn q A) : ν (q '' A) = μ A := by
  classical
  let : μ.Regular := hregular
  let : IsClosed (H : Set G) := hH
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  let : (Measure.count : Measure H).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hs ↦ Measure.count_apply_lt_top.mpr hs.finite_of_discrete
      open_pos := fun _ _ hs ↦ Measure.count_ne_zero hs }
  let tr (y : G ⧸ H) (h : H) : G := y.out * (h : G)
  let κ (y : G ⧸ H) : Measure G := Measure.count.map (tr y)
  obtain ⟨hκ, hbind⟩ : Measurable κ ∧ ν.bind κ = μ :=
    weilMeasure_eq_bind H hH μ Measure.count ν hν
  rw [← hbind, Measure.bind_apply hA hκ.aemeasurable, ← lintegral_indicator_one hqA]
  apply lintegral_congr
  intro y
  have htr : Measurable (tr y) := (continuous_const.mul continuous_subtype_val).measurable
  have hqy (h : H) : q (tr y h) = y :=
    (QuotientGroup.mk_mul_of_mem y.out h.property).trans (Quotient.out_eq' y)
  change (q '' A).indicator 1 y = Measure.count.map (tr y) A
  rw [Measure.map_apply htr hA]
  by_cases hy : y ∈ q '' A
  · obtain ⟨x, hx, hxy⟩ := hy
    let k : H := ⟨y.out⁻¹ * x, QuotientGroup.eq.mp ((Quotient.out_eq' y).trans hxy.symm)⟩
    have hk : tr y k = x := mul_inv_cancel_left _ _
    have hpre : tr y ⁻¹' A = {k} := by
      ext h
      change tr y h ∈ A ↔ h = k
      constructor
      · intro hh
        have heq : tr y h = x := hinj hh hx ((hqy h).trans hxy.symm)
        exact Subtype.ext (mul_left_cancel (heq.trans hk.symm))
      · rintro rfl
        rwa [hk]
    rw [hpre, Measure.count_singleton, indicator_of_mem (show y ∈ q '' A from ⟨x, hx, hxy⟩), Pi.one_apply]
  · have hpre : tr y ⁻¹' A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro h hh
      exact hy ⟨tr y h, hh, hqy h⟩
    rw [hpre, measure_empty, indicator_of_notMem hy]

include secondCountable discrete hH haar sigmaFinite hregular hν in
/-- On a measurable injective chart of the counting-normalized quotient, the
ambient restricted Haar measure pushes to the restricted quotient Haar measure. -/
theorem weilQuotientMeasure_map_restrict_eq_of_injOn {A : Set G} (hA : MeasurableSet A)
    (hqA : MeasurableSet (q '' A)) (hinj : InjOn q A) :
    (μ.restrict A).map q = ν.restrict (q '' A) := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hq : Measurable q := QuotientGroup.continuous_mk.measurable
  ext B hB
  rw [Measure.map_apply hq hB, Measure.restrict_apply (hq hB), Measure.restrict_apply hB]
  have himage : q '' (q ⁻¹' B ∩ A) = B ∩ q '' A := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, ha⟩, rfl⟩
      exact ⟨hx, ⟨x, ha, rfl⟩⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hy, hx⟩, rfl⟩
  have hpre : MeasurableSet (q ⁻¹' B ∩ A) := (hq hB).inter hA
  have himageMeas : MeasurableSet (q '' (q ⁻¹' B ∩ A)) := by rw [himage]; exact hB.inter hqA
  simpa only [himage] using
    (weilQuotientMeasure_image_eq_of_injOn H hH hregular hν hpre himageMeas
      (hinj.mono inter_subset_right)).symm

include secondCountable discrete hH haar sigmaFinite hregular hν in
/-- An open D′-sequence and its difference sets descend through a single
injective quotient chart with the same doubling constant. -/
theorem IsDPrimeSequence.quotient_image_of_injOn {U : ℕ → Set G} (hU : IsDPrimeSequence μ U)
    (hOpen : ∀ n, IsOpen (U n)) {V : Set G} (hinj : InjOn q V)
    (hSub : ∀ n, U n * (U n)⁻¹ ⊆ V) :
    IsDPrimeSequence ν (fun n ↦ q '' (U n)) ∧ ∀ n, IsOpen (q '' (U n)) := by
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hqOpen : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hopen (n : ℕ) : IsOpen (q '' U n) := hqOpen _ (hOpen n)
  have hmass (n : ℕ) : ν (q '' U n) = μ (U n) :=
    weilQuotientMeasure_image_eq_of_injOn H hH hregular hν (hOpen n).measurableSet
      (hopen n).measurableSet (hinj.mono (fun x hx ↦ hSub n (Set.mem_mul.mpr
        ⟨x, hx, 1, by simpa using (hU.1.1 n).1, mul_one x⟩)))
  have hdiff (n : ℕ) : ν ((q '' U n) * (q '' U n)⁻¹) = μ (U n * (U n)⁻¹) := by
    rw [← Set.image_inv, ← Set.image_mul]
    have hD : IsOpen (U n * (U n)⁻¹) := (hOpen n).mul_right
    exact weilQuotientMeasure_image_eq_of_injOn H hH hregular hν hD.measurableSet
      (hqOpen _ hD).measurableSet (hinj.mono (hSub n))
  obtain ⟨⟨hb, hanti, C, hC, hdouble⟩, hcofinal⟩ := hU
  refine ⟨⟨⟨fun n ↦ ?_, fun _ _ hij ↦ Set.image_mono (hanti hij), C, hC, fun n ↦ ?_⟩, ?_⟩, hopen⟩
  · refine ⟨⟨1, (hb n).1, map_one q⟩, (hopen n).measurableSet.nullMeasurableSet, ?_⟩
    rw [hmass]
    exact (hb n).2.2
  · rw [hdiff, hmass]
    exact hdouble n
  · intro W hW
    have hq : Continuous q := QuotientGroup.continuous_mk
    have hp : q ⁻¹' W ∈ 𝓝 (1 : G) :=
      hq.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hW)
    obtain ⟨n, hn⟩ := hcofinal _ hp
    exact ⟨n, Set.image_subset_iff.mpr hn⟩

private theorem dPrime_quotient_injective_tail
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) :
    ∃ V : Set G, InjOn q V ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → U n * (U n)⁻¹ ⊆ V := by
  have hsing : IsOpen ({1} : Set H) := isOpen_discrete _
  obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.mp hsing
  have hone : (1 : G) ∈ O := by
    have h : (1 : H) ∈ ({1} : Set H) := mem_singleton _
    simpa only [← hpre, mem_preimage, Subgroup.coe_one] using h
  obtain ⟨V, hV, _, hVinv, hVV⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hO.mem_nhds hone)
  have hinj : InjOn q V := by
    intro x hx y hy hxy
    have hHxy : x⁻¹ * y ∈ H := QuotientGroup.eq.mp hxy
    have hInv : x⁻¹ ∈ V := by rw [← hVinv]; exact Set.inv_mem_inv.mpr hx
    have hOxy : x⁻¹ * y ∈ O := hVV (Set.mem_mul.mpr ⟨x⁻¹, hInv, y, hy, rfl⟩)
    have hOne : (⟨x⁻¹ * y, hHxy⟩ : H) ∈ ({1} : Set H) := by
      rw [← hpre]
      exact hOxy
    exact inv_mul_eq_one.mp (congrArg Subtype.val (mem_singleton_iff.mp hOne))
  obtain ⟨W, hW, _, hWinv, hWW⟩ := exists_closed_nhds_one_inv_eq_mul_subset hV
  obtain ⟨n₀, h₀⟩ := hU.2 _ hW
  refine ⟨V, hinj, n₀, fun n hn ↦ ?_⟩
  have hB : U n ⊆ W := (hU.1.2.1 hn).trans h₀
  have hBinv : (U n)⁻¹ ⊆ W := by
    rw [← hWinv]
    exact Set.inv_subset_inv.mpr hB
  exact (Set.mul_subset_mul hB hBinv).trans hWW

private theorem dPrimeSequence_tail {U : ℕ → Set G} (hU : IsDPrimeSequence μ U)
    (n₀ : ℕ) : IsDPrimeSequence μ (fun n ↦ U (n + n₀)) := by
  obtain ⟨⟨hb, hanti, C, hC, hdouble⟩, hcofinal⟩ := hU
  refine ⟨⟨fun n ↦ hb (n + n₀), fun _ _ h ↦ hanti (Nat.add_le_add_right h n₀),
    C, hC, fun n ↦ hdouble (n + n₀)⟩, ?_⟩
  intro Z hZ
  obtain ⟨n, hn⟩ := hcofinal _ hZ
  exact ⟨n, (hanti (Nat.le_add_right n n₀)).trans hn⟩

include secondCountable discrete hH haar sigmaFinite hregular hν in
/-- A counting-normalized quotient by a closed discrete subgroup inherits an
open D′-sequence from the ambient group. A tail of the sequence stays in one
injective chart, including its difference sets. -/
theorem IsDPrimeSequence.exists_open_quotient_sequence {U : ℕ → Set G}
    (hU : IsDPrimeSequence μ U) (hOpen : ∀ n, IsOpen (U n)) :
    ∃ V : ℕ → Set (G ⧸ H), IsDPrimeSequence ν V ∧ ∀ n, IsOpen (V n) := by
  obtain ⟨V, hV, n₀, hn₀⟩ := dPrime_quotient_injective_tail H hU
  exact ⟨fun n ↦ q '' U (n + n₀),
    (dPrimeSequence_tail hU n₀).quotient_image_of_injOn H hH hregular hν
      (fun n ↦ hOpen (n + n₀)) hV (fun n ↦ hn₀ _ (Nat.le_add_left n₀ n))⟩

end Quotient

section NormalizedProductChart

private theorem map_normalized_measure_of_eq_smul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {q : X → Y} (hq : Measurable q) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hc' : c ≠ ⊤) (hmap : μ.map q = c • ν) :
    ((μ univ)⁻¹ • μ).map q = (ν univ)⁻¹ • ν := by
  have hm : μ univ = c * ν univ := by
    simpa only [Measure.map_apply hq MeasurableSet.univ, preimage_univ,
      smul_apply, smul_eq_mul] using congrArg (fun η : Measure Y ↦ η univ) hmap
  rw [Measure.map_smul _ hq.aemeasurable, hmap, smul_smul, hm,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), mul_right_comm, ENNReal.inv_mul_cancel hc hc', one_mul]

/-- An observed product chart projects to its first-coordinate chart with exactly the
same normalized Haar averaging measure. The chart measures may use different Haar
constants. Use this with injective quotient charts of the global and S-local windows. -/
theorem map_normalized_restriction_of_product_chart {X Y G J : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G] [MeasurableSpace J]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] {μG : Measure G} {κ : Measure J}
    {A : Set X} {B : Set Y} {U : Set G} {V : Set J}
    (f : X × Y → G) (g : X → J) (q : G → J)
    (hf : Measurable f) (hg : Measurable g) (hq : Measurable q)
    (hchart : q ∘ f = g ∘ Prod.fst)
    {c d : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hd : d ≠ 0) (hd' : d ≠ ⊤)
    (hB : ν B ≠ 0) (hB' : ν B ≠ ⊤)
    (hU : μG.restrict U = c • ((μ.prod ν).restrict (A ×ˢ B)).map f)
    (hV : κ.restrict V = d • (μ.restrict A).map g) :
    ((μG U)⁻¹ • μG.restrict U).map q = (κ V)⁻¹ • κ.restrict V := by
  have hcB : c * ν B ≠ 0 := mul_ne_zero hc hB
  have hcB' : c * ν B ≠ ⊤ := ENNReal.mul_ne_top hc' hB'
  let k := (c * ν B) * d⁻¹
  have hk : k ≠ 0 := mul_ne_zero hcB (ENNReal.inv_ne_zero.mpr hd')
  have hk' : k ≠ ⊤ := ENNReal.mul_ne_top hcB' (ENNReal.inv_ne_top.mpr hd)
  have hkd : k * d = c * ν B := by
    dsimp only [k]
    rw [mul_assoc, ENNReal.inv_mul_cancel hd hd', mul_one]
  have hmap : (μG.restrict U).map q = k • κ.restrict V := by
    rw [hU, hV, Measure.map_smul _ hq.aemeasurable, Measure.map_map hq hf, hchart,
      ← Measure.map_map hg measurable_fst, ← Measure.prod_restrict,
      Measure.map_fst_prod, Measure.restrict_apply_univ,
      Measure.map_smul _ hg.aemeasurable, smul_smul, smul_smul, hkd]
  simpa only [Measure.restrict_apply_univ] using
    map_normalized_measure_of_eq_smul hq hk hk' hmap

private theorem normalized_restriction_smul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    ((c • μ) A)⁻¹ • (c • μ).restrict A = (μ A)⁻¹ • μ.restrict A := by
  have hmap : ((c • μ).restrict A).map id = c • μ.restrict A := by
    rw [Measure.map_id, Measure.restrict_smul]
  simpa only [Measure.map_id, Measure.restrict_apply_univ] using
    map_normalized_measure_of_eq_smul measurable_id hc hc' hmap

private theorem dPrimeSequence_smul_measure {X : Type*} [CommGroup X]
    [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} {U : ℕ → Set X}
    (hU : IsDPrimeSequence μ U) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    IsDPrimeSequence (c • μ) U := by
  obtain ⟨⟨hset, hanti, C, hC, hbound⟩, hcofinal⟩ := hU
  refine ⟨⟨?_, hanti, C, hC, ?_⟩, hcofinal⟩
  · intro n
    obtain ⟨h1, hm, hp, ht⟩ := hset n
    exact ⟨h1, hm.smul_measure c, ENNReal.mul_pos hc hp.ne',
      ENNReal.mul_lt_top hc'.lt_top ht⟩
  · intro n
    obtain ⟨hp, ht⟩ := hbound n
    refine ⟨ENNReal.mul_pos hc hp.ne', ?_⟩
    simp only [smul_apply, smul_eq_mul]
    rw [mul_left_comm (ENNReal.ofReal C) c]
    simpa only [mul_comm c] using ENNReal.mul_lt_mul_left hc hc' ht

end NormalizedProductChart

section ProductQuotients

variable {X Y : Type*}
  [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (H : Subgroup (X × Y)) (L : Subgroup X) [DiscreteTopology H] [DiscreteTopology L]

local instance instMeasurableSpaceProductQuotient : MeasurableSpace ((X × Y) ⧸ H) := borel _
local instance instMeasurableSpaceFirstQuotient : MeasurableSpace (X ⧸ L) := borel _

local notation "πG" => QuotientGroup.mk' H
local notation "πJ" => QuotientGroup.mk' L

/-- Counted quotient charts of a product and its first factor synchronize their
normalized Haar averages on rectangular neighborhoods. The two chart injections
exclude lattice overlaps, and the quotient maps commute with first projection. -/
theorem map_normalized_restriction_of_quotient_product
    (hH : IsClosed (H : Set (X × Y))) (hL : IsClosed (L : Set X))
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SFinite ν]
    [μ.IsHaarMeasure] [(μ.prod ν).IsHaarMeasure] [SigmaFinite (μ.prod ν)]
    (hμ : μ.Regular) (hprod : (μ.prod ν).Regular)
    {μG : Measure ((X × Y) ⧸ H)} {μJ : Measure (X ⧸ L)}
    (hG : IsWeilQuotientMeasure H (μ.prod ν) Measure.count μG)
    (hJ : IsWeilQuotientMeasure L μ Measure.count μJ)
    (q : ((X × Y) ⧸ H) → X ⧸ L) (hq : Measurable q)
    (hcomm : q ∘ πG = πJ ∘ Prod.fst)
    {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hB0 : ν B ≠ 0) (hBfin : ν B ≠ ⊤)
    (hinjG : InjOn πG (A ×ˢ B)) (hinjJ : InjOn πJ A) :
    let U := πG '' (A ×ˢ B)
    let V := πJ '' A
    ((μG U)⁻¹ • μG.restrict U).map q = (μJ V)⁻¹ • μJ.restrict V := by
  intro U V
  let : BorelSpace ((X × Y) ⧸ H) := ⟨rfl⟩
  let : BorelSpace (X ⧸ L) := ⟨rfl⟩
  have hU : IsOpen U := QuotientGroup.isOpenMap_coe _ (hA.prod hB)
  have hV : IsOpen V := QuotientGroup.isOpenMap_coe _ hA
  have hmapG : ((μ.prod ν).restrict (A ×ˢ B)).map πG = μG.restrict U :=
    weilQuotientMeasure_map_restrict_eq_of_injOn H hH hprod hG
      (hA.prod hB).measurableSet hU.measurableSet hinjG
  have hmapJ : (μ.restrict A).map πJ = μJ.restrict V :=
    weilQuotientMeasure_map_restrict_eq_of_injOn L hL hμ hJ
      hA.measurableSet hV.measurableSet hinjJ
  exact map_normalized_restriction_of_product_chart μ ν πG πJ q
    QuotientGroup.continuous_mk.measurable QuotientGroup.continuous_mk.measurable hq hcomm
    (c := 1) (d := 1) one_ne_zero ENNReal.one_ne_top one_ne_zero ENNReal.one_ne_top hB0 hBfin
    (by rw [one_smul, hmapG]) (by rw [one_smul, hmapJ])


/-- A product D′-sequence and its first component have synchronized tails on
compatible counted quotients. Each global averaging measure pushes to the corresponding
local averaging measure before any differentiation limit. -/
theorem exists_synchronized_open_DPrimeSequence_of_quotient_product
    (hH : IsClosed (H : Set (X × Y))) (hL : IsClosed (L : Set X))
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SFinite ν]
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] [(μ.prod ν).IsHaarMeasure] [SigmaFinite (μ.prod ν)]
    (hμ : μ.Regular) (hprod : (μ.prod ν).Regular)
    {μG : Measure ((X × Y) ⧸ H)} {μJ : Measure (X ⧸ L)}
    (hG : IsWeilQuotientMeasure H (μ.prod ν) Measure.count μG)
    (hJ : IsWeilQuotientMeasure L μ Measure.count μJ)
    {c d : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (hd : d ≠ 0) (hd' : d ≠ ⊤)
    (q : ((X × Y) ⧸ H) → X ⧸ L) (hq : Measurable q)
    (hcomm : q ∘ πG = πJ ∘ Prod.fst)
    {A : ℕ → Set X} {B : ℕ → Set Y} (hA : IsDPrimeSequence μ A)
    (hB : IsDPrimeSequence ν B) (hAo : ∀ n, IsOpen (A n)) (hBo : ∀ n, IsOpen (B n)) :
    ∃ n₀ : ℕ,
      let U (n : ℕ) := πG '' (A (n + n₀) ×ˢ B (n + n₀))
      let V (n : ℕ) := πJ '' A (n + n₀)
      IsDPrimeSequence (c • μG) U ∧ IsDPrimeSequence (d • μJ) V ∧
        (∀ n, IsOpen (U n) ∧ IsOpen (V n)) ∧
        ∀ n, (((c • μG) (U n))⁻¹ • (c • μG).restrict (U n)).map q =
          ((d • μJ) (V n))⁻¹ • (d • μJ).restrict (V n) := by
  let W (n : ℕ) := A n ×ˢ B n
  have hW : IsDPrimeSequence (μ.prod ν) W := by
    have prodSequence [m : MeasurableSpace (X × Y)] (hm : m = borel _)
        (η : Measure (X × Y)) [η.IsHaarMeasure]
        (hrect : ∀ s t, MeasurableSet s → MeasurableSet t → η (s ×ˢ t) = μ s * ν t) :
        IsDPrimeSequence η W := by
      subst m
      exact IsDPrimeSequence.prod hrect hA hB
    exact prodSequence BorelSpace.measurable_eq _ (fun s t _ _ ↦ Measure.prod_prod s t)
  obtain ⟨EG, hEG, nG, hnG⟩ := dPrime_quotient_injective_tail H hW
  obtain ⟨EJ, hEJ, nJ, hnJ⟩ := dPrime_quotient_injective_tail L hA
  let n₀ := max nG nJ
  have hg (n : ℕ) : W (n + n₀) * (W (n + n₀))⁻¹ ⊆ EG :=
    hnG _ ((le_max_left nG nJ).trans (Nat.le_add_left n₀ n))
  have hj (n : ℕ) : A (n + n₀) * (A (n + n₀))⁻¹ ⊆ EJ :=
    hnJ _ ((le_max_right nG nJ).trans (Nat.le_add_left n₀ n))
  have hWo (n : ℕ) : IsOpen (W n) := (hAo n).prod (hBo n)
  obtain ⟨hUG, hUo⟩ :=
    (dPrimeSequence_tail hW n₀).quotient_image_of_injOn H hH hprod hG
      (fun n ↦ hWo (n + n₀)) hEG hg
  obtain ⟨hVJ, hVo⟩ :=
    (dPrimeSequence_tail hA n₀).quotient_image_of_injOn L hL hμ hJ
      (fun n ↦ hAo (n + n₀)) hEJ hj
  refine ⟨n₀, dPrimeSequence_smul_measure hUG hc hc', dPrimeSequence_smul_measure hVJ hd hd',
    fun n ↦ ⟨hUo n, hVo n⟩, fun n ↦ ?_⟩
  rw [normalized_restriction_smul _ _ hc hc', normalized_restriction_smul _ _ hd hd']
  have hWG : W (n + n₀) ⊆ EG := fun x hx ↦ hg n (Set.mem_mul.mpr
    ⟨x, hx, 1, by simpa using (hW.1.1 (n + n₀)).1, mul_one x⟩)
  have hAJ : A (n + n₀) ⊆ EJ := fun x hx ↦ hj n (Set.mem_mul.mpr
    ⟨x, hx, 1, by simpa using (hA.1.1 (n + n₀)).1, mul_one x⟩)
  exact map_normalized_restriction_of_quotient_product H L hH hL μ ν hμ hprod hG hJ q hq hcomm
    (hAo (n + n₀)) (hBo (n + n₀)) (hB.1.1 (n + n₀)).2.2.1.ne'
    (hB.1.1 (n + n₀)).2.2.2.ne (hEG.mono hWG) (hEJ.mono hAJ)

end ProductQuotients

section InverseWindows

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableInv G] [MeasurableInv H]

/-- Inversion transports a normalized restriction to the normalized restriction of the inverse
window, for every inversion-invariant measure. -/
private theorem map_inv_normalizedRestriction (μ : Measure G) [μ.IsInvInvariant] (U : Set G) :
    (((μ U)⁻¹ • μ.restrict U).map Inv.inv) = (μ U⁻¹)⁻¹ • μ.restrict U⁻¹ := by
  rw [Measure.map_smul _ measurable_inv.aemeasurable, μ.measure_inv]
  have h' := (MeasurableEquiv.inv G).restrict_map μ U⁻¹
  change (μ.map Inv.inv).restrict U⁻¹ = (μ.restrict (U⁻¹)⁻¹).map Inv.inv at h'
  have hμ : μ.map (Inv.inv : G → G) = μ := (Measure.measurePreserving_inv μ).map_eq
  simp only [hμ, inv_inv] at h'
  rw [← h']

/-- If a measurable homomorphism transports normalized window measures, it also transports the
normalized measures of their inverse windows. -/
theorem map_normalizedRestriction_inv_of_map {Q : Type*} [FunLike Q G H] [MonoidHomClass Q G H]
    (q : Q) (hq : Measurable q) (μ : Measure G) [μ.IsInvInvariant]
    (ν : Measure H) [ν.IsInvInvariant] (U : Set G) (V : Set H)
    (h : (((μ U)⁻¹ • μ.restrict U).map q) = (ν V)⁻¹ • ν.restrict V) :
    (((μ U⁻¹)⁻¹ • μ.restrict U⁻¹).map q) = (ν V⁻¹)⁻¹ • ν.restrict V⁻¹ := by
  have hinv : (q : G → H) ∘ Inv.inv = Inv.inv ∘ q := funext fun x ↦ map_inv q x
  rw [← map_inv_normalizedRestriction μ U, Measure.map_map hq measurable_inv, hinv,
    ← Measure.map_map measurable_inv hq, h, map_inv_normalizedRestriction ν V]

end InverseWindows

section SemilocalIdeles

open scoped NumberField.AdeleRing

/-- Dyadic open balls form a differentiation sequence in any finite-dimensional
real normed space, with the additive Haar measure viewed multiplicatively. -/
private theorem exists_open_DPrimeSequence_multiplicative_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set (Multiplicative E),
      IsDPrimeSequence (μ.map MeasurableEquiv.multiplicative) U ∧ ∀ n, IsOpen (U n) := by
  let ν := μ.map MeasurableEquiv.multiplicative
  let r (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let U (n : ℕ) := Multiplicative.ofAdd '' Metric.ball (0 : E) (r n)
  have hr (n : ℕ) : 0 < r n := by positivity
  have hUo (n : ℕ) : IsOpen (U n) := Homeomorph.ofAdd.isOpenMap _ Metric.isOpen_ball
  have h1 (n : ℕ) : (1 : Multiplicative E) ∈ U n := ⟨0, Metric.mem_ball_self (hr n), rfl⟩
  have hvol (s : ℝ) : ν (Multiplicative.ofAdd '' Metric.ball (0 : E) s) = μ (Metric.ball 0 s) := by
    have hm : MeasurableSet (Multiplicative.ofAdd '' Metric.ball (0 : E) s) :=
      (Homeomorph.ofAdd.isOpenMap _ Metric.isOpen_ball).measurableSet
    change (μ.map MeasurableEquiv.multiplicative) (Multiplicative.ofAdd '' _) = _
    rw [Measure.map_apply MeasurableEquiv.multiplicative.measurable hm]
    exact congrArg μ (Set.preimage_image_eq _ Multiplicative.ofAdd.injective)
  have hpos (n : ℕ) : 0 < ν (U n) := by
    rw [hvol]
    exact Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self (hr n)⟩
  have hfin (n : ℕ) : ν (U n) < ⊤ := by
    rw [hvol]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hlarge (n : ℕ) : U n * (U n)⁻¹ ⊆ Multiplicative.ofAdd '' Metric.ball (0 : E) (2 * r n) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    rw [Set.mem_inv] at hy
    obtain ⟨z, hz, hz'⟩ := hy
    have hy' : y = (Multiplicative.ofAdd z)⁻¹ := by rw [← inv_inv y, ← hz']
    change Multiplicative.ofAdd x * y ∈ _
    rw [hy', ← ofAdd_neg, ← ofAdd_add]
    have hx' : ‖x‖ < r n := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hz'' : ‖z‖ < r n := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    refine ⟨x + -z, ?_, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right]
    apply (norm_add_le x (-z)).trans_lt
    rw [norm_neg]
    linarith
  refine ⟨U, ⟨⟨fun n ↦ ⟨h1 n, (hUo n).measurableSet.nullMeasurableSet, hpos n, hfin n⟩,
    ?_, (2 : ℝ) ^ Module.finrank ℝ E + 1, by positivity, ?_⟩, ?_⟩, hUo⟩
  · intro i j hij
    exact image_mono (Metric.ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij))
  · intro n
    have hsub : U n ⊆ U n * (U n)⁻¹ := Set.subset_mul_left _ (by simpa using h1 n)
    refine ⟨(hpos n).trans_le (measure_mono hsub), ?_⟩
    calc
      ν (U n * (U n)⁻¹) ≤ μ (Metric.ball 0 (2 * r n)) := (measure_mono (hlarge n)).trans_eq (hvol _)
      _ = ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) * ν (U n) := by
        rw [hvol, μ.addHaar_ball_mul_of_pos 0 (by norm_num : (0 : ℝ) < 2)]
      _ < _ := ENNReal.mul_lt_mul_left (hpos n).ne' (hfin n).ne
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _))
  · intro W hW
    have hpre : Multiplicative.ofAdd ⁻¹' W ∈ 𝓝 (0 : E) := continuous_ofAdd.continuousAt hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hpre
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, image_subset_iff.mpr ((Metric.ball_subset_ball hn.le).trans hεW)⟩

/-- Open charts given by injective group maps transfer differentiation with
the Haar measure pulled back along the chart. -/
theorem IsDPrimeSequence.image_of_isOpenEmbedding
    {G H : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [CommGroup H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : G →* H) (he : IsOpenEmbedding e) (ν : Measure H)
    {U : ℕ → Set G} (hU : IsDPrimeSequence (ν.comap e) U) (ho : ∀ n, IsOpen (U n)) :
    IsDPrimeSequence ν (fun n ↦ e '' U n) ∧ ∀ n, IsOpen (e '' U n) := by
  have hm (A : Set G) : (ν.comap e) A = ν (e '' A) := he.measurableEmbedding.comap_apply _ _
  have hdiff (n : ℕ) : e '' (U n * (U n)⁻¹) = e '' U n * (e '' U n)⁻¹ := by
    rw [Set.image_mul, Set.image_inv]
  refine ⟨⟨⟨fun n ↦ ?_, fun _ _ h ↦ image_mono (hU.1.2.1 h), ?_⟩, ?_⟩,
    fun n ↦ he.isOpenMap _ (ho n)⟩
  · obtain ⟨h1, _, hpos, hfin⟩ := hU.1.1 n
    exact ⟨⟨1, h1, e.map_one⟩, (he.isOpenMap _ (ho n)).measurableSet.nullMeasurableSet,
      hm _ ▸ hpos, hm _ ▸ hfin⟩
  · obtain ⟨C, hC, hb⟩ := hU.1.2.2
    refine ⟨C, hC, fun n ↦ ?_⟩
    simpa only [hm, hdiff] using hb n
  · intro W hW
    have hp : e ⁻¹' W ∈ 𝓝 (1 : G) := he.continuous.continuousAt (by simpa only [e.map_one] using hW)
    obtain ⟨n, hn⟩ := hU.2 _ hp
    exact ⟨n, Set.image_subset_iff.mpr hn⟩

/-- An open continuous homomorphism with discrete kernel carries open
D′-sequences to the image group after passage to a common tail. The target
Haar normalization can be chosen independently. -/
private theorem exists_open_DPrimeSequence_of_open_hom_discrete_ker
    {G H : Type*}
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ] (hμ : μ.Regular) (ν : Measure H) [ν.IsHaarMeasure]
    (f : G →* H) (hf : Continuous f) (hfo : IsOpenMap f) [DiscreteTopology f.ker]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) (ho : ∀ n, IsOpen (U n)) :
    ∃ V : ℕ → Set H, IsDPrimeSequence ν V ∧ ∀ n, IsOpen (V n) := by
  let : μ.Regular := hμ
  let K := f.ker
  have hK : IsClosed (K : Set G) := isClosed_singleton.preimage hf
  let : IsClosed (K : Set G) := hK
  let : LocallyCompactSpace K := hK.locallyCompactSpace
  let : MeasurableSpace (G ⧸ K) := borel _
  let : BorelSpace (G ⧸ K) := ⟨rfl⟩
  let : (Measure.count : Measure K).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let : (Measure.count : Measure K).Regular := count_regular_of_discreteTopology
  obtain ⟨η, hη, _⟩ := weilQuotientMeasure_existsUnique K hK μ (Measure.count : Measure K)
  let : η.IsHaarMeasure := hη.1
  let : η.Regular := hη.2.1
  obtain ⟨W, hW, hWo⟩ := hU.exists_open_quotient_sequence K hK inferInstance hη ho
  let L : OpenSubgroup H := ⟨f.range, by
    change IsOpen (Set.range f)
    rw [← Set.image_univ]
    exact hfo _ isOpen_univ⟩
  let F : G →* L := f.rangeRestrict
  have hF : IsOpenQuotientMap F := by
    refine ⟨f.rangeRestrict_surjective, hf.subtype_mk _, ?_⟩
    intro A hA
    have hImg : F '' A = Subtype.val ⁻¹' (f '' A) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, hex⟩
        exact ⟨y, hy, Subtype.ext hex⟩
    rw [hImg]
    exact (hfo _ hA).preimage continuous_subtype_val
  let e := QuotientGroup.quotientKerEquivRange f
  have hcomp : (e : (G ⧸ K) → L) ∘ QuotientGroup.mk' K = F := rfl
  have he : IsOpenQuotientMap (e : (G ⧸ K) → L) :=
    QuotientGroup.isOpenQuotientMap_mk.of_comp_iff.mp (hcomp.symm ▸ hF)
  let eh : (G ⧸ K) ≃ₜ L := e.toEquiv.toHomeomorphOfContinuousOpen he.continuous he.isOpenMap
  let j : (G ⧸ K) →* H := L.toSubgroup.subtype.comp e.toMonoidHom
  have hj : IsOpenEmbedding j := L.isOpen.isOpenEmbedding_subtypeVal.comp eh.isOpenEmbedding
  let ν' := ν.comap j
  let : MeasurableMul H :=
    ⟨fun g ↦ (continuous_const_mul g).measurable, fun g ↦ (continuous_mul_const g).measurable⟩
  let : ν'.IsHaarMeasure := Measure.IsHaarMeasure.comap ν (mH := inferInstance) hj
  let c := Measure.haarScalarFactor ν' η
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν' η).ne'
  have hν : ν' = c • η := Measure.isMulLeftInvariant_eq_smul_of_regular ν' η
  have hW' : IsDPrimeSequence ν' W := by
    rw [hν]
    exact dPrimeSequence_smul_measure hW (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  exact ⟨_, hW'.image_of_isOpenEmbedding j hj ν hWo⟩

section Exponential

variable {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E] [NormedAlgebra ℚ E] [CompleteSpace E]

/-- Exponentiation as a monoid homomorphism into the units of a commutative Banach algebra. -/
private def normedAlgebraUnitExp : Multiplicative E →* Eˣ where
  toFun x := (NormedSpace.isUnit_exp x.toAdd).unit
  map_one' := by
    apply Units.ext
    change ((NormedSpace.isUnit_exp (0 : E)).unit : E) = 1
    rw [IsUnit.unit_spec, NormedSpace.exp_zero]
  map_mul' x y := by
    apply Units.ext
    simp only [IsUnit.unit_spec, Units.val_mul]
    exact NormedSpace.exp_add

omit [NormedAlgebra ℝ E] in
private theorem coe_normedAlgebraUnitExp (x : Multiplicative E) :
    ((normedAlgebraUnitExp x : Eˣ) : E) = NormedSpace.exp x.toAdd :=
  IsUnit.unit_spec _

/-- Exponentiation has open image and a discrete kernel. Its inverse-function
chart at zero supplies both assertions. -/
private theorem exists_open_hom_multiplicative_to_normedAlgebraUnits [IsOpenUnits E] :
    ∃ f : Multiplicative E →* Eˣ, Continuous f ∧ IsOpenMap f ∧ DiscreteTopology f.ker := by
  let f : Multiplicative E →* Eˣ := normedAlgebraUnitExp
  have hval : IsOpenEmbedding (Units.val : Eˣ → E) := IsOpenUnits.isOpenEmbedding_unitsVal
  have hcompose : (Units.val : Eˣ → E) ∘ f = NormedSpace.exp ∘ Multiplicative.toAdd :=
    funext coe_normedAlgebraUnitExp
  have hf : Continuous f := hval.isEmbedding.continuous_iff.mpr
    (hcompose.symm ▸ NormedSpace.exp_continuous.comp continuous_toAdd)
  let D := ContinuousLinearEquiv.refl ℝ E
  have hd : HasStrictFDerivAt (NormedSpace.exp : E → E) D.toContinuousLinearMap 0 :=
    hasStrictFDerivAt_exp_zero
  have hmapE : Filter.map (NormedSpace.exp : E → E) (𝓝 0) = 𝓝 (1 : E) := by
    simpa only [NormedSpace.exp_zero] using hd.map_nhds_eq_of_equiv
  have hmap : Filter.map f (𝓝 1) = 𝓝 (1 : Eˣ) := by
    apply Filter.map_injective hval.injective
    rw [Filter.map_map, hcompose, ← Filter.map_map, hval.map_nhds_eq]
    change Filter.map (NormedSpace.exp : E → E) (Filter.map Homeomorph.ofAdd.symm (𝓝 1)) = 𝓝 (1 : E)
    rw [Homeomorph.map_nhds_eq]
    exact hmapE
  have hfo : IsOpenMap f := IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr hmap.ge
  let e := hd.toOpenPartialHomeomorph NormedSpace.exp
  have h0 : (0 : E) ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have he (x : E) : e x = NormedSpace.exp x := rfl
  have hs : (fun x : f.ker ↦ x.val.toAdd) ⁻¹' e.source = {1} := by
    ext x
    change x.val.toAdd ∈ e.source ↔ x = 1
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ h0⟩
    have hk : f x.val = 1 := MonoidHom.mem_ker.mp x.property
    have hEq : e x.val.toAdd = e 0 := by
      rw [he, he, NormedSpace.exp_zero]
      exact (coe_normedAlgebraUnitExp x.val).symm.trans (congrArg Units.val hk)
    exact Subtype.ext (Multiplicative.toAdd.injective (e.injOn hx h0 hEq))
  refine ⟨f, hf, hfo, discreteTopology_iff_isOpen_singleton_one.mpr ?_⟩
  rw [← hs]
  exact e.open_source.preimage (continuous_toAdd.comp continuous_subtype_val)

end Exponential

private theorem multiplicative_map_isHaar {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    (μ.map MeasurableEquiv.multiplicative).IsHaarMeasure := by
  have : IsFiniteMeasureOnCompacts (μ.map MeasurableEquiv.multiplicative) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply MeasurableEquiv.multiplicative.measurable hK.isClosed.measurableSet]
    exact (Homeomorph.ofAdd.isCompact_preimage.mpr hK).measure_lt_top
  have : Measure.IsOpenPosMeasure (μ.map MeasurableEquiv.multiplicative) := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rw [Measure.map_apply MeasurableEquiv.multiplicative.measurable hU.measurableSet]
    refine (hU.preimage continuous_ofAdd).measure_ne_zero μ ?_
    obtain ⟨x, hx⟩ := hUne
    exact ⟨x.toAdd, hx⟩
  have : Measure.IsMulLeftInvariant (μ.map MeasurableEquiv.multiplicative) := by
    refine ⟨fun g ↦ ?_⟩
    rw [Measure.map_map (continuous_const_mul g).measurable MeasurableEquiv.multiplicative.measurable]
    have hcomp : ((g * ·) ∘ MeasurableEquiv.multiplicative) =
        (MeasurableEquiv.multiplicative : E → Multiplicative E) ∘ (g.toAdd + ·) := rfl
    rw [hcomp, ← Measure.map_map MeasurableEquiv.multiplicative.measurable (measurable_const_add _),
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  exact ⟨⟩

private def infiniteAdeleMixedMulEquiv (F : Type*) [Field F] [NumberField F] :
    F∞ ≃ₜ* mixedEmbedding.mixedSpace F :=
  { (InfiniteAdeleRing.ringEquiv_mixedSpace F).toMulEquiv with
    continuous_toFun := continuous_infiniteAdeleRingEquivMixedSpace F
    continuous_invFun := continuous_infiniteAdeleRingEquivMixedSpace_symm F }

/-- The archimedean idèle group admits open differentiation neighborhoods
for every Haar normalization, including its complex angular coordinates. -/
theorem exists_open_DPrimeSequence_infiniteIdeles (F : Type*) [Field F] [NumberField F]
    [MeasurableSpace (F∞)ˣ] [BorelSpace (F∞)ˣ]
    (ν : Measure (F∞)ˣ) [ν.IsHaarMeasure] :
    ∃ U : ℕ → Set (F∞)ˣ, IsDPrimeSequence ν U ∧ ∀ n, IsOpen (U n) := by
  classical
  let E := mixedEmbedding.mixedSpace F
  let : NormedCommRing E := inferInstanceAs (NormedCommRing (mixedEmbedding.mixedSpace F))
  let : NormedAlgebra ℝ E := inferInstanceAs (NormedAlgebra ℝ (mixedEmbedding.mixedSpace F))
  let : NormedAlgebra ℚ E := inferInstanceAs (NormedAlgebra ℚ (mixedEmbedding.mixedSpace F))
  let e : Eˣ ≃ₜ* (F∞)ˣ := Units.mapContinuousMulEquiv (infiniteAdeleMixedMulEquiv F).symm
  let : MeasurableSpace Eˣ := borel _
  let : BorelSpace Eˣ := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let ν' := ν.comap e
  let : MeasurableMul (F∞)ˣ :=
    ⟨fun g ↦ (continuous_const_mul g).measurable, fun g ↦ (continuous_mul_const g).measurable⟩
  let μ' : Measure (Multiplicative E) := μ.map MeasurableEquiv.multiplicative
  let : μ'.IsHaarMeasure := multiplicative_map_isHaar μ
  let : μ'.Regular := by infer_instance
  let : ν'.IsHaarMeasure := Measure.IsHaarMeasure.comap ν (mH := inferInstance) (f := e.toMonoidHom)
    e.toHomeomorph.isOpenEmbedding
  obtain ⟨f, hf, hfo, hdisc⟩ := exists_open_hom_multiplicative_to_normedAlgebraUnits (E := E)
  let : DiscreteTopology f.ker := hdisc
  obtain ⟨U, hU, hUo⟩ := exists_open_DPrimeSequence_multiplicative_normedSpace μ
  obtain ⟨W, hW, hWo⟩ := exists_open_DPrimeSequence_of_open_hom_discrete_ker μ' inferInstance ν' f hf hfo hU hUo
  exact ⟨_, hW.image_of_isOpenEmbedding e.toMonoidHom e.toHomeomorph.isOpenEmbedding ν hWo⟩

/-- A genuine semilocal idèle group has an open D′-sequence. The
archimedean windows are combined with compact open finite-place subgroups. -/
theorem exists_open_DPrimeSequence_sIdeles (F : Type*) [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    [MeasurableSpace (SAdeleRing F S)ˣ] [BorelSpace (SAdeleRing F S)ˣ]
    (ν : Measure (SAdeleRing F S)ˣ) [ν.IsHaarMeasure] :
    ∃ U : ℕ → Set (SAdeleRing F S)ˣ, IsDPrimeSequence ν U ∧ ∀ n, IsOpen (U n) := by
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val (K := F)
  let (v : S) : TotallyDisconnectedSpace (v.val.adicCompletion F) := inferInstance
  let A := (F∞)ˣ
  let B₀ := ((v : S) → v.val.adicCompletion F)
  let B := B₀ˣ
  let hA := IsOpenUnits.isOpenEmbedding_unitsVal (M := ((w : InfinitePlace F) → w.Completion))
  let hB := IsOpenUnits.isOpenEmbedding_unitsVal (M := ((v : S) → v.val.adicCompletion F))
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : LocallyCompactSpace B := hB.locallyCompactSpace
  let : SecondCountableTopology A := hA.isEmbedding.secondCountableTopology
  let : SecondCountableTopology B := hB.isEmbedding.secondCountableTopology
  let : T2Space A := hA.isEmbedding.t2Space
  let : T2Space B := hB.isEmbedding.t2Space
  let : TotallyDisconnectedSpace B := hB.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let : MeasurableSpace A := borel _
  let : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace B := borel _
  let : BorelSpace B := ⟨rfl⟩
  let μ := Measure.haar (G := A)
  let η := Measure.haar (G := B)
  let e : A × B ≃ₜ* (SAdeleRing F S)ˣ := (ContinuousMulEquiv.prodUnits (F∞) B₀).symm
  let ν' := ν.comap e
  let : MeasurableMul (SAdeleRing F S)ˣ :=
    ⟨fun g ↦ (continuous_const_mul g).measurable, fun g ↦ (continuous_mul_const g).measurable⟩
  let : ν'.IsHaarMeasure := Measure.IsHaarMeasure.comap ν (mH := inferInstance) (f := e.toMonoidHom)
    e.toHomeomorph.isOpenEmbedding
  obtain ⟨U, hU, hUo⟩ := exists_open_DPrimeSequence_infiniteIdeles F μ
  obtain ⟨K, hK, _⟩ := exists_isDDoublePrimeSequence_of_totallyDisconnected η
  let W (n : ℕ) := U n ×ˢ (K n : Set B)
  have hW : IsDPrimeSequence (μ.prod η) W := by
    have productSequence [m : MeasurableSpace (A × B)] (hm : m = borel _)
        (τ : Measure (A × B)) [τ.IsHaarMeasure]
        (hrect : ∀ s t, MeasurableSet s → MeasurableSet t → τ (s ×ˢ t) = μ s * η t) :
        IsDPrimeSequence τ W := by
      subst m
      exact IsDPrimeSequence.prod hrect hU hK.1
    exact productSequence BorelSpace.measurable_eq _ (fun s t _ _ ↦ Measure.prod_prod s t)
  let c := Measure.haarScalarFactor ν' (μ.prod η)
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν' (μ.prod η)).ne'
  have hν : ν' = c • (μ.prod η) := Measure.isMulLeftInvariant_eq_smul_of_regular ν' (μ.prod η)
  have hW' : IsDPrimeSequence ν' W := by
    rw [hν]
    exact dPrimeSequence_smul_measure hW (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  exact ⟨_, hW'.image_of_isOpenEmbedding e.toMonoidHom e.toHomeomorph.isOpenEmbedding ν
    (fun n ↦ (hUo n).prod (K n).isOpen)⟩

end SemilocalIdeles

section Ideles

variable (F : Type*) [Field F] [NumberField F]

local instance instIdeleMeasurableSpaceLocalQuotient :
    MeasurableSpace (IdeleGroup (𝓞 F) F) := borel _
local instance instIdeleClassMeasurableSpaceLocalQuotient :
    MeasurableSpace (IdeleClassGroup (𝓞 F) F) := borel _

/-- An open idelic D′-sequence gives an open D′-sequence for the
counting-normalized Tamagawa measure on the idèle class group. -/
theorem exists_open_DPrimeSequence_ideleClass_of_idele
    (F : Type*) [Field F] [NumberField F]
    {U : ℕ → Set (IdeleGroup (𝓞 F) F)}
    (hU : IsDPrimeSequence (multiplicativeTamagawaMeasure F) U)
    (hOpen : ∀ n, IsOpen (U n)) :
    ∃ V : ℕ → Set (IdeleClassGroup (𝓞 F) F),
      IsDPrimeSequence (ideleClassTamagawaMeasure F) V ∧ ∀ n, IsOpen (V n) := by
  let I := IdeleGroup (𝓞 F) F
  let P := IdeleGroup.principalSubgroup (𝓞 F) F
  obtain ⟨h₂, hlc, _⟩ := ideleGroup_topology F
  obtain ⟨_, hP, hPd, _⟩ := ideleGroup_quotient.{_, 0} F
  let : T2Space I := h₂
  let : LocallyCompactSpace I := hlc
  let : SecondCountableTopology I := idele_secondCountable F
  let : BorelSpace I := ⟨rfl⟩
  let : DiscreteTopology P := isDiscrete_iff_discreteTopology.mp hPd
  obtain ⟨hhaar, hregular, _⟩ := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec
  let : (multiplicativeTamagawaMeasure F).IsHaarMeasure := hhaar
  exact hU.exists_open_quotient_sequence P hP hregular (ideleClassTamagawaMeasure_isWeil F) hOpen

end Ideles

end RiemannMasullo
