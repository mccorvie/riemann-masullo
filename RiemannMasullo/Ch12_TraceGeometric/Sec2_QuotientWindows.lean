module

public import RiemannMasullo.Ch12_TraceGeometric.Sec2_WeightedDiagonal
import Mathlib.Topology.Covering.Quotient

/-! # Lifting quotient differentiation windows into one injective neighborhood -/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace RiemannMasullo

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H]
  (hH : IsClosed (H : Set G))

local notation "Q" => G ⧸ H
local notation "π" => QuotientGroup.mk' H
local instance : MeasurableSpace Q := borel _
local instance : BorelSpace Q := ⟨rfl⟩
variable {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure (G ⧸ H)}
  (hν : IsWeilQuotientMeasure H μ Measure.count ν)

/-- A tail of a D′-sequence is again a D′-sequence. -/
theorem IsDPrimeSequence.add_index {A : Type*} [CommGroup A] [MeasurableSpace A]
    [TopologicalSpace A] {η : Measure A} {V : ℕ → Set A} (h : IsDPrimeSequence η V)
    (j : ℕ) : IsDPrimeSequence η (fun n ↦ V (n + j)) := by
  obtain ⟨c, hc, hbound⟩ := h.1.2.2
  refine ⟨⟨fun n ↦ h.1.1 _, fun _ _ hab ↦ h.1.2.1 (Nat.add_le_add_right hab j),
    c, hc, fun n ↦ hbound _⟩, ?_⟩
  intro W hW
  obtain ⟨n, hn⟩ := h.2 W hW
  exact ⟨n, (h.1.2.1 (Nat.le_add_right n j)).trans hn⟩

include hH hν in
/-- Paper: Proposition A.5.2.6, p. 570, and Situation 12.2.2.1, p. 508.
A tail of any open quotient D′-sequence lifts to a precompact open D′-sequence.
The quotient projection is injective on the difference set of each window, and
its image is exactly the original quotient window. This uses a local chart. -/
theorem IsDPrimeSequence.exists_precompact_open_lift {V : ℕ → Set Q}
    (hV : IsDPrimeSequence ν V) (ho : ∀ n, IsOpen (V n)) :
    ∃ (j : ℕ) (U : ℕ → Set G), IsDPrimeSequence μ U ∧ IsDPrimeSequence ν (fun n ↦ π '' U n) ∧
      ∀ n, IsOpen (U n) ∧ IsCompact (closure (U n)) ∧ InjOn π (U n * (U n)⁻¹) ∧
        π '' U n = V (n + j) := by
  classical
  have hq : Continuous π := QuotientGroup.continuous_mk
  have hop : IsOpenMap π := QuotientGroup.isOpenMap_coe
  obtain ⟨N, hN, h1N, hiN⟩ :=
    (H.isQuotientCoveringMap (isDiscrete_iff_discreteTopology.mpr inferInstance)).isLocalHomeomorph.isLocallyInjective (1 : G)
  obtain ⟨L, hL, _, hLi, hLL⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hN.mem_nhds h1N)
  obtain ⟨K, hK, h1K, hKL⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hL)
  let O := interior K
  have hOL : O ⊆ L := interior_subset.trans (hKL.trans interior_subset)
  have hdiff : O * O⁻¹ ⊆ N := (mul_subset_mul hOL (show O⁻¹ ⊆ L from
    hLi ▸ inv_subset_inv.mpr hOL)).trans hLL
  have hsub : O ⊆ O * O⁻¹ := subset_mul_left _ (by simpa using h1K)
  have hiO : InjOn π O := hiN.mono (hsub.trans hdiff)
  have hπO : π '' O ∈ 𝓝 (1 : Q) := (hop _ isOpen_interior).mem_nhds ⟨1, h1K, map_one _⟩
  obtain ⟨j, hj⟩ := hV.2 (π '' O) hπO
  let U (n : ℕ) := O ∩ π ⁻¹' V (n + j)
  have hU (n) : U n ⊆ O := inter_subset_left
  have hUno (n) : 1 ∈ U n := ⟨h1K, by change π 1 ∈ V (n + j); rw [map_one]; exact (hV.1.1 _).1⟩
  have hUo (n) : IsOpen (U n) := isOpen_interior.inter ((ho _).preimage hq)
  have hUc (n) : IsCompact (closure (U n)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal ((hU n).trans interior_subset) hK.isClosed)
  have hUi (n) : InjOn π (U n * (U n)⁻¹) :=
    hiN.mono ((mul_subset_mul (hU n) (inv_subset_inv.mpr (hU n))).trans hdiff)
  have hImg (n) : π '' U n = V (n + j) := by
    refine subset_antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hj (hV.1.2.1 (Nat.le_add_left j n) hz)
    exact ⟨x, ⟨hx, hz⟩, rfl⟩
  have hmass (n) : ν (V (n + j)) = μ (U n) := hImg n ▸
    measure_quotient_image_of_precompact_open H hH hν (hUo n) (hUc n) (hiO.mono (hU n))
  have hdm (n) : ν (V (n+j) * (V (n+j))⁻¹) = μ (U n * (U n)⁻¹) := by
    rw [← hImg n, ← image_inv π, ← image_mul π]
    apply measure_quotient_image_of_precompact_open H hH hν (IsOpen.mul_right (hUo n)) _ (hUi n)
    exact ((hUc n).mul (hUc n).inv).of_isClosed_subset isClosed_closure
      (closure_minimal (mul_subset_mul subset_closure (inv_subset_inv.mpr subset_closure))
        ((hUc n).mul (hUc n).inv).isClosed)
  obtain ⟨c, hc, hbound⟩ := hV.1.2.2
  refine ⟨j, U, ⟨⟨fun n ↦ ⟨hUno n, (hUo n).measurableSet.nullMeasurableSet,
    hmass n ▸ (hV.1.1 _).2.2.1, hmass n ▸ (hV.1.1 _).2.2.2⟩,
    fun _ _ h x hx ↦ ⟨hx.1, hV.1.2.1 (Nat.add_le_add_right h j) hx.2⟩,
    c, hc, fun n ↦ by rw [← hdm n, ← hmass n]; exact hbound _⟩, ?_⟩,
    (show (fun n ↦ π '' U n) = (fun n ↦ V (n + j)) from funext hImg) ▸ hV.add_index j,
    fun n ↦ ⟨hUo n, hUc n, hUi n, hImg n⟩⟩
  intro W hW
  obtain ⟨A, hAW, hoA, h1A⟩ := mem_nhds_iff.mp hW
  have hqA : π '' (O ∩ A) ∈ 𝓝 (1 : Q) :=
    (hop _ (isOpen_interior.inter hoA)).mem_nhds ⟨1, ⟨h1K, h1A⟩, map_one _⟩
  obtain ⟨n, hn⟩ := hV.2 _ hqA
  refine ⟨n, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := hn (hV.1.2.1 (Nat.le_add_right n j) hx.2)
  exact (hiO hy.1 hx.1 he) ▸ hAW hy.2

end RiemannMasullo
