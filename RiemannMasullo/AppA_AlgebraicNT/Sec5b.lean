module

public import RiemannMasullo.AppA_AlgebraicNT.Sec5a
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Maximal theorems and Lebesgue differentiation on locally compact abelian groups

Masullo, §§A.5.3–A.5.4, pp. 699–708.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise

namespace RiemannMasullo

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} {U : ℕ → Set G} {C : ℝ}

/-- A D-sequence admits a single strict upper bound for all its doubling ratios. -/
private theorem IsDSequence.exists_doubling_bound (hU : IsDSequence μ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  obtain ⟨C, hC, hdiff⟩ := hU.2.2
  exact ⟨C, hC, fun k ↦ (hdiff k).2.2⟩

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Paper: Remark A.5.3.2, p. 700. For any nonempty set of centers whose enlargement
has finite Haar outer measure, a finite disjoint selection of allowed translates
has total mass greater than the outer measure of the centers divided by `C`. -/
theorem exists_disjoint_dSequence_translates_outer [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {F : Set (Set G)} (hF : F ⊆ {V | ∃ (x : G) (k : ℕ), V = x • U k})
    {s : Set G} (hsne : s.Nonempty) (hsU : μ (s * U 0) < ∞)
    (hcover : ∀ x ∈ s, ∃ k, x • U k ∈ F) :
    ∃ (n : ℕ) (x : Fin n → G) (k : Fin n → ℕ),
      (∀ i, x i ∈ s ∧ x i • U (k i) ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (x i • U (k i)) (x j • U (k j))) ∧
      μ s / ENNReal.ofReal C < ∑ i, μ (U (k i)) := by
  classical
  let translate (a : G × ℕ) := a.1 • U a.2
  let t : Set (G × ℕ) := {a | a.1 ∈ s ∧ translate a ∈ F}
  -- The geometric spacing forces the selected index to be at most the candidate index.
  let priority (a : G × ℕ) : ℝ := (1 / 2) ^ a.2
  obtain ⟨u, hut, hud, hmatch⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement translate t priority (3 / 2)
      (by norm_num) (fun _ _ ↦ by dsimp [priority]; positivity) 1
      (fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
      (fun a _ ↦ ⟨a.1, Set.mem_smul_set.mpr ⟨1, (hU.1 a.2).1, mul_one _⟩⟩)
  let enlarged (a : u) := a.val.1 • (U a.val.2 * (U a.val.2)⁻¹)
  have hcenters (x : G) (hx : x ∈ s) : ∃ a : u, x ∈ enlarged a := by
    obtain ⟨k, hk⟩ := hcover x hx
    obtain ⟨a, hau, ⟨z, hz₁, hz₂⟩, hpriority⟩ := hmatch (x, k) ⟨hx, hk⟩
    have ha : a.2 ≤ k := by
      by_contra! h
      have hpow : (1 / 2 : ℝ) ^ a.2 ≤ (1 / 2) ^ k * (1 / 2) := by
        rw [← pow_succ]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      change (1 / 2 : ℝ) ^ k ≤ (3 / 2) * (1 / 2) ^ a.2 at hpriority
      have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
      linarith
    obtain ⟨w, hwU, hw⟩ := Set.mem_smul_set.mp hz₁
    obtain ⟨v, hvU, hv⟩ := Set.mem_smul_set.mp hz₂
    change x * w = z at hw
    change a.1 * v = z at hv
    refine ⟨⟨a, hau⟩, Set.mem_smul_set.mpr ⟨v * w⁻¹, ?_, ?_⟩⟩
    · exact Set.mul_mem_mul hvU (Set.mem_inv.mpr (by simpa using hU.2.1 ha hwU))
    · change a.1 * (v * w⁻¹) = x
      rw [← mul_assoc, hv, ← hw, mul_assoc, mul_inv_cancel, mul_one]
  have hdisjoint : Pairwise (fun i j : u ↦ Disjoint (translate i) (translate j)) :=
    hud.on_injective Subtype.val_injective Subtype.property
  let mass (a : u) := μ (U a.val.2)
  have hmass : (∑' a : u, mass a) < ∞ := by
    calc
      (∑' a : u, mass a) = ∑' a : u, μ (translate a) := by
        simp only [mass, translate, measure_smul]
      _ ≤ μ (⋃ a : u, translate a) :=
        tsum_meas_le_meas_iUnion_of_disjoint₀ μ
          (fun a ↦ (hU.1 a.val.2).2.1.smul a.val.1)
          (fun _ _ hij ↦ (hdisjoint hij).aedisjoint)
      _ ≤ μ (s * U 0) := by
        apply measure_mono (iUnion_subset fun a ↦ ?_)
        rintro y ⟨w, hw, rfl⟩
        exact Set.mul_mem_mul (hut a.property).1 (hU.2.1 (Nat.zero_le _) hw)
      _ < ∞ := hsU
  -- Finite total mass and positive mass for every translate give countability.
  have : Countable u := by
    have hsupp : Function.support mass = univ :=
      Set.eq_univ_of_forall fun a ↦ (hU.1 a.val.2).2.2.1.ne'
    exact countable_univ_iff.mp (hsupp ▸ Summable.countable_support_ennreal hmass.ne)
  have hlt (a : u) : μ (enlarged a) < ENNReal.ofReal C * mass a := by
    simpa only [enlarged, mass, measure_smul] using hbound a.val.2
  have hscaled_fin : (∑' a : u, ENNReal.ofReal C * mass a) < ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass.ne).lt_top
  have hsum_fin : (∑' a : u, μ (enlarged a)) ≠ ∞ :=
    ((tsum_le_tsum fun a ↦ (hlt a).le).trans_lt hscaled_fin).ne
  obtain ⟨x₀, hx₀⟩ := hsne
  obtain ⟨a₀, _⟩ := hcenters x₀ hx₀
  have hstrict : μ s < ENNReal.ofReal C * ∑' a : u, mass a := by
    calc
      μ s ≤ μ (⋃ a : u, enlarged a) := measure_mono fun x hx ↦ mem_iUnion.mpr (hcenters x hx)
      _ ≤ ∑' a : u, μ (enlarged a) := measure_iUnion_le _
      _ < ∑' a : u, ENNReal.ofReal C * mass a :=
        ENNReal.tsum_lt_tsum hsum_fin (fun a ↦ (hlt a).le) (hlt a₀)
      _ = ENNReal.ofReal C * ∑' a : u, mass a := ENNReal.tsum_mul_left
  have hfinite : μ s / ENNReal.ofReal C < ∑' a : u, mass a :=
    (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hC).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by simpa only [mul_comm] using hstrict)
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hfinite
  obtain ⟨v, hv⟩ := hfinite
  let e := (Fintype.equivFin (↑v : Type _)).symm
  refine ⟨_, fun i ↦ (e i).val.val.1, fun i ↦ (e i).val.val.2,
    fun i ↦ hut (e i).val.property, fun i j hij ↦ ?_, ?_⟩
  · exact hdisjoint (Subtype.val_injective.ne (e.injective.ne hij))
  · change μ s / ENNReal.ofReal C < ∑ i, mass (e i).val
    rw [← Fintype.sum_equiv e.symm (fun a ↦ mass a.val) _ (by simp)]
    rwa [← Finset.sum_attach, Finset.attach_eq_univ] at hv

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- Paper: Theorem A.5.3.1, p. 699. If each point of `B` centers an allowed translate,
one can select finitely many disjoint translates centered in `B` whose total mass
exceeds the mass of the nonempty set `B` divided by the structural constant. -/
theorem exists_disjoint_dSequence_translates [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {F : Set (Set G)} (hF : F ⊆ {V | ∃ (x : G) (k : ℕ), V = x • U k})
    {s : Set G} (hs : NullMeasurableSet s μ) (hsne : s.Nonempty) (hsU : μ (s * U 0) < ∞)
    (hcover : ∀ x ∈ s, ∃ k, x • U k ∈ F) :
    ∃ (n : ℕ) (x : Fin n → G) (k : Fin n → ℕ),
      (∀ i, x i ∈ s ∧ x i • U (k i) ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (x i • U (k i)) (x j • U (k j))) ∧
      μ s / ENNReal.ofReal C < ∑ i, μ (U (k i)) :=
  exists_disjoint_dSequence_translates_outer hU hC hbound hF hsne hsU hcover

/-- Paper: Theorem A.5.3.1, p. 699. The empty set of centers admits the empty
selection, with total mass zero. -/
theorem exists_disjoint_dSequence_translates_empty (μ : Measure G) (U : ℕ → Set G)
    (F : Set (Set G)) :
    ∃ (x : Fin 0 → G) (k : Fin 0 → ℕ),
      (∀ i, x i ∈ (∅ : Set G) ∧ x i • U (k i) ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (x i • U (k i)) (x j • U (k j))) ∧
      ∑ i, μ (U (k i)) = 0 := by
  refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
  exact Finset.sum_empty

/-- Paper: Remark A.5.3.2, p. 700. The enlargement of the null set `S × {0}` has
finite outer measure. Its intersection with the strip at heights in `(3, 4)` is
`S × (3, 4)`, so the enlargement is outside the Lebesgue completion. -/
theorem not_nullMeasurableSet_add_dSequence_example {S : Set ℝ}
    (hS : S ⊆ Icc 0 1) (hnon : ¬ NullMeasurableSet S volume) :
    let B := S ×ˢ ({0} : Set ℝ)
    let I := Ioo (-1 : ℝ) 1
    let V := (I ×ˢ I) ∪ (({0} : Set ℝ) ×ˢ Icc 3 4)
    volume B = 0 ∧ volume (B + V) < ∞ ∧
      (B + V) ∩ (univ ×ˢ Ioo 3 4) = S ×ˢ Ioo 3 4 ∧ ¬ NullMeasurableSet (B + V) volume := by
  intro B I V
  have hB : volume B = 0 := by
    change volume (S ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have hbox : B + V ⊆ Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 4 := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨u, v⟩, hv, rfl⟩
    have hx' := hS hx
    have hy' : y = 0 := hy
    change (u ∈ I ∧ v ∈ I) ∨ (u = 0 ∧ v ∈ Icc (3 : ℝ) 4) at hv
    change x + u ∈ Icc (-1 : ℝ) 2 ∧ y + v ∈ Icc (-1 : ℝ) 4
    rcases hv with ⟨hu, hv⟩ | ⟨rfl, hv⟩
    · exact ⟨⟨by linarith [hx'.1, hu.1], by linarith [hx'.2, hu.2]⟩,
        ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
    · exact ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
        ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
  have hstrip : (B + V) ∩ (univ ×ˢ Ioo 3 4) = S ×ˢ Ioo 3 4 := by
    apply Subset.antisymm
    · rintro _ ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨u, v⟩, hv, rfl⟩, _, hs⟩
      have hy' : y = 0 := hy
      have hs' : y + v ∈ Ioo (3 : ℝ) 4 := hs
      change (u ∈ I ∧ v ∈ I) ∨ (u = 0 ∧ v ∈ Icc (3 : ℝ) 4) at hv
      rcases hv with ⟨_, hv⟩ | ⟨rfl, _⟩
      · exact (show False by linarith [hs'.1, hv.2]).elim
      · exact ⟨by simpa only [Prod.fst_add, add_zero] using hx, hs⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨(x, 0), ⟨hx, rfl⟩, (0, y), Or.inr ⟨rfl, Ioo_subset_Icc_self hy⟩,
        by simp⟩, mem_univ _, hy⟩
  refine ⟨hB, (measure_mono hbox).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top,
    hstrip, fun h ↦ hnon ?_⟩
  have hprod : NullMeasurableSet (S ×ˢ Ioo (3 : ℝ) 4) (volume : Measure (ℝ × ℝ)) :=
    hstrip ▸ h.inter (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet
  rw [Measure.volume_eq_prod] at hprod
  exact hprod.left_of_prod (by rw [Real.volume_Ioo]; norm_num)

/-- Paper: Remark A.5.3.2, p. 700. The square with the vertical segment adjoined
starts a Borel D′-sequence whose later members are shrinking open squares. -/
theorem isDPrimeSequence_square_segment :
    let square := fun r : ℝ ↦ Ioo (-r) r ×ˢ Ioo (-r) r
    let V : ℕ → Set (ℝ × ℝ) := fun k ↦
      if k = 0 then square 1 ∪ (({0} : Set ℝ) ×ˢ Icc 3 4) else square ((1 / 2) ^ k)
    let U := fun k ↦ Multiplicative.ofAdd '' V k
    IsDPrimeSequence (Measure.map MeasurableEquiv.multiplicative (volume : Measure (ℝ × ℝ))) U ∧
      ∀ k, MeasurableSet (U k) := by
  intro square V U
  let e : (ℝ × ℝ) ≃ᵐ Multiplicative (ℝ × ℝ) := MeasurableEquiv.multiplicative
  let μ := Measure.map e (volume : Measure (ℝ × ℝ))
  let r (k : ℕ) : ℝ := (1 / 2) ^ k
  let segment := ({0} : Set ℝ) ×ˢ Icc (3 : ℝ) 4
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hranti : Antitone r := fun _ _ h ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hsopen (a : ℝ) : IsOpen (square a) := isOpen_Ioo.prod isOpen_Ioo
  have hsmono : Monotone square := fun _ _ h ↦
    Set.prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) (Ioo_subset_Ioo (neg_le_neg h) h)
  have hseg : IsCompact segment := isCompact_singleton.prod isCompact_Icc
  have hzero : V 0 = square 1 ∪ segment := ite_eq_left rfl
  have hsucc {k : ℕ} (hk : k ≠ 0) : V k = square (r k) := ite_eq_right hk
  have hsub (k : ℕ) : square (r k) ⊆ V k := by
    by_cases hk : k = 0
    · subst k
      rw [hzero, show r 0 = 1 from pow_zero _]
      exact subset_union_left
    · rw [hsucc hk]
  have hanti : Antitone V := by
    intro k l hkl
    by_cases hl : l = 0
    · have hk : k = 0 := Nat.eq_zero_of_le_zero (hl ▸ hkl)
      rw [hl, hk]
    · rw [hsucc hl]
      exact (hsmono (hranti hkl)).trans (hsub k)
  have hVm (k : ℕ) : MeasurableSet (V k) := by
    by_cases hk : k = 0
    · rw [hk, hzero]
      exact (hsopen 1).measurableSet.union hseg.measurableSet
    · rw [hsucc hk]
      exact (hsopen _).measurableSet
  have hdiffm (k : ℕ) : MeasurableSet (V k - V k) := by
    by_cases hk : k = 0
    · rw [hk, hzero, sub_eq_add_neg, Set.union_neg, Set.union_add, Set.add_union, Set.add_union]
      exact (((hsopen 1).add_right.measurableSet.union
        (hsopen 1).add_right.measurableSet).union
        ((hsopen 1).neg.add_left.measurableSet.union (hseg.add hseg.neg).measurableSet))
    · rw [hsucc hk, sub_eq_add_neg]
      exact (hsopen _).add_right.measurableSet
  have hmass (s : Set (ℝ × ℝ)) : μ (Multiplicative.ofAdd '' s) = volume s := by
    change (Measure.map e volume) (e '' s) = volume s
    rw [e.map_apply, Set.preimage_image_eq _ e.injective]
  have hdiff (k : ℕ) : U k * (U k)⁻¹ = Multiplicative.ofAdd '' (V k - V k) := by
    have hneg : Multiplicative.ofAdd '' (-V k) = (U k)⁻¹ := by
      rw [← Set.image_neg_eq_neg, ← Set.image_inv_eq_inv, Set.image_image, Set.image_image]
      rfl
    rw [sub_eq_add_neg, ← hneg]
    exact (Set.image_image2_distrib
      (g := (Multiplicative.ofAdd : ℝ × ℝ → Multiplicative (ℝ × ℝ)))
      (g₁ := Multiplicative.ofAdd) (g₂ := Multiplicative.ofAdd)
      (f := (· + ·)) (f' := (· * ·)) (fun _ _ ↦ rfl)).symm
  have hsqvol (a : ℝ) (ha : 0 ≤ a) : volume (square a) = ENNReal.ofReal ((2 * a) ^ 2) := by
    change volume (Ioo (-a) a ×ˢ Ioo (-a) a) = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (by linarith)), pow_two]
    congr 1
    ring
  have hbox : ∀ k, V k ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 := by
    intro k
    apply (hanti (Nat.zero_le k)).trans
    rw [hzero]
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    · change x = 0 at hx
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hy.1], hy.2⟩⟩
  have hUone (k : ℕ) : (1 : Multiplicative (ℝ × ℝ)) ∈ U k :=
    ⟨(0, 0), hsub k ⟨⟨neg_lt_zero.mpr (hr k), hr k⟩, ⟨neg_lt_zero.mpr (hr k), hr k⟩⟩, rfl⟩
  have hUm (k : ℕ) : MeasurableSet (U k) := e.measurableSet_image.mpr (hVm k)
  have hUpos (k : ℕ) : 0 < μ (U k) := by
    rw [hmass]
    refine lt_of_lt_of_le ?_ (measure_mono (hsub k))
    rw [hsqvol _ (hr k).le]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨⟨⟨fun k ↦ ⟨hUone k, (hUm k).nullMeasurableSet, hUpos k, ?_⟩,
    fun k l hkl ↦ Set.image_mono (hanti hkl), 100, by norm_num, fun k ↦ ?_⟩, ?_⟩, hUm⟩
  · rw [hmass]
    exact (measure_mono (hbox k)).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  · refine ⟨(hdiff k ▸ e.measurableSet_image.mpr (hdiffm k)).nullMeasurableSet,
      (hUpos k).trans_le (measure_mono (Set.subset_mul_left _ (by simpa only [Set.mem_inv, inv_one] using hUone k))), ?_⟩
    rw [hdiff, hmass, hmass]
    by_cases hk : k = 0
    · subst k
      have hdiffbox : V 0 - V 0 ⊆ Icc (-8 : ℝ) 8 ×ˢ Icc (-8 : ℝ) 8 := by
        rintro _ ⟨⟨x, y⟩, hx, ⟨u, v⟩, hu, rfl⟩
        obtain ⟨hx₁, hx₂⟩ := hbox 0 hx
        obtain ⟨hu₁, hu₂⟩ := hbox 0 hu
        change x - u ∈ Icc (-8 : ℝ) 8 ∧ y - v ∈ Icc (-8 : ℝ) 8
        exact ⟨⟨by linarith [hx₁.1, hu₁.2], by linarith [hx₁.2, hu₁.1]⟩,
          ⟨by linarith [hx₂.1, hu₂.2], by linarith [hx₂.2, hu₂.1]⟩⟩
      refine (measure_mono hdiffbox).trans_lt (?_ : _ < ENNReal.ofReal 100 * volume (square 1))
        |>.trans_le (mul_le_mul' le_rfl (measure_mono (by rw [hzero]; exact subset_union_left)))
      rw [hsqvol 1 zero_le_one, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8 - -8)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · rw [hsucc hk]
      have hdiffsub : square (r k) - square (r k) ⊆ square (2 * r k) := by
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        change x - u ∈ Ioo (-(2 * r k)) (2 * r k) ∧ y - v ∈ Ioo (-(2 * r k)) (2 * r k)
        exact ⟨⟨by linarith [hx.1, hu.2], by linarith [hx.2, hu.1]⟩,
          ⟨by linarith [hy.1, hv.2], by linarith [hy.2, hv.1]⟩⟩
      refine (measure_mono hdiffsub).trans_lt ?_
      rw [hsqvol _ (by positivity : 0 ≤ 2 * r k), hsqvol _ (hr k).le,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100)]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [sq_pos_of_pos (hr k)]
  · intro W hW
    have he : Continuous e := continuous_id
    have hWpre : e ⁻¹' W ∈ 𝓝 (0 : ℝ × ℝ) :=
      he.continuousAt.preimage_mem_nhds hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hWpre
    have htend : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k, hk, hk₀⟩ := ((htend.eventually (gt_mem_nhds hε)).and
      (eventually_gt_atTop (0 : ℕ))).exists
    refine ⟨k, ?_⟩
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    rw [hsucc hk₀.ne'] at hxy
    apply hεW
    change (x, y) ∈ Metric.ball (0 : ℝ × ℝ) ε
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using (abs_lt.mpr hxy.1).trans hk,
      by simpa [Real.dist_eq] using (abs_lt.mpr hxy.2).trans hk⟩

/-- Paper: Remark A.5.3.2, p. 700. The product of a set of centers with an open
averaging set is open. -/
theorem isOpen_dSequence_enlargement (B : Set G) {V : Set G} (hV : IsOpen V) :
    IsOpen (B * V) := hV.mul_left

variable [SecondCountableTopology G]

-- Retain the original hypotheses for the countable-subcover argument.
set_option linter.unusedSectionVars false in
/-- Paper: Lemma A.5.3.3, p. 700. A set that is negligible on a neighborhood of
every point is negligible and measurable for the completed Haar measure. -/
theorem measure_zero_of_locally_negligible [μ.IsHaarMeasure] {A : Set G}
    (hA : ∀ x : G, ∃ V ∈ 𝓝 x, μ (A ∩ V) = 0) :
    μ A = 0 ∧ NullMeasurableSet A μ := by
  choose V hV hnull using hA
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover V hV
  have hzero : μ A = 0 := by
    rw [← inter_univ A, ← hcover]
    simp only [inter_iUnion]
    exact (measure_biUnion_null_iff ht).2 fun x _ ↦ hnull x
  exact ⟨hzero, NullMeasurableSet.of_null hzero⟩

/-- Paper: (A.5.3.2), p. 701. Take the supremum over all indices of the masses of the
translates under `ν`, normalized by the Haar masses of the sequence members. -/
def dSequenceMeasureMaximal (μ ν : Measure G) (U : ℕ → Set G) (x : G) : ℝ≥0∞ :=
  ⨆ k, ν (x • U k) / μ (U k)

-- Preserve the existing section hypotheses.
set_option linter.unusedSectionVars false in
/-- Paper: (A.5.3.2), p. 701. Taking the same Haar measure in both positions
gives the constant maximal function one. -/
theorem dSequenceMeasureMaximal_haar [μ.IsHaarMeasure] (hU : IsDSequence μ U) (x : G) :
    dSequenceMeasureMaximal μ μ U x = 1 := by
  have hratio (k : ℕ) : μ (x • U k) / μ (U k) = 1 := by
    obtain ⟨_, _, hpos, hfin⟩ := hU.1 k
    rw [measure_smul, ENNReal.div_self hpos.ne' hfin.ne]
  simp only [dSequenceMeasureMaximal, hratio, iSup_const]

/-- Paper: Theorem A.5.3.4, p. 700. Every member of a D-sequence has compact
closure by the finite doubling bound. -/
theorem IsDSequence.isCompact_closure [μ.IsHaarMeasure] (hU : IsDSequence μ U) (k : ℕ) :
    IsCompact (closure (U k)) := by
  classical
  obtain ⟨B, hBU, hBm, hBae⟩ := (hU.1 k).2.1.exists_measurable_subset_ae_eq
  have hBpos : 0 < μ B := (measure_congr hBae).symm ▸ (hU.1 k).2.2.1
  have hBfin : μ B ≠ ∞ := (measure_congr hBae).symm ▸ (hU.1 k).2.2.2.ne
  obtain ⟨P, hPB, hP, hPpos⟩ := hBm.exists_lt_isCompact_of_ne_top hBfin hBpos
  have hPU := hPB.trans hBU
  have hdiff := (IsDSequence.exists_doubling_bound hU).choose_spec.2 k
  have hfin : μ (U k * (U k)⁻¹) < ∞ :=
    hdiff.trans (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hU.1 k).2.2.2)
  let T (x : G) := x • P⁻¹
  have hT (x : G) : (T x).Nonempty :=
    (nonempty_of_measure_ne_zero hPpos.ne').inv.image _
  obtain ⟨A, hAU, hAdisj, hAcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement T (U k) (fun _ ↦ 1) 2
      (by norm_num) (fun _ _ ↦ zero_le_one) 1 (fun _ _ ↦ le_rfl) (fun x _ ↦ hT x)
  have hsum : (∑' _ : A, μ P) < ∞ := by
    calc
      (∑' _ : A, μ P) = ∑' a : A, μ (T a) := by
        simp only [T, measure_smul, Measure.measure_inv]
      _ ≤ μ (⋃ a : A, T a) :=
        tsum_meas_le_meas_iUnion_of_disjoint₀ μ
          (fun a ↦ (hP.inv.smul a.val).measurableSet.nullMeasurableSet)
          (fun i j hij ↦ (hAdisj i.property j.property (Subtype.val_injective.ne hij)).aedisjoint)
      _ ≤ μ (U k * (U k)⁻¹) := by
        apply measure_mono (iUnion_subset fun a ↦ ?_)
        rintro _ ⟨p, hp, rfl⟩
        exact Set.mul_mem_mul (hAU a.property) (Set.inv_subset_inv.mpr hPU hp)
      _ < ∞ := hfin
  have : Finite A := not_infinite_iff_finite.mp fun h ↦ by
    let _ : Infinite A := h
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hPpos.ne'] at hsum
    exact lt_irrefl _ hsum
  let K := ⋃ a : A, a.val • (P⁻¹ * P)
  have hK : IsCompact K := isCompact_iUnion fun a ↦ (hP.inv.mul hP).smul a.val
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  intro x hx
  obtain ⟨a, ha, ⟨y, hyx, hya⟩, _⟩ := hAcover x hx
  obtain ⟨u, hu, hu'⟩ := Set.mem_smul_set.mp hyx
  obtain ⟨v, hv, hv'⟩ := Set.mem_smul_set.mp hya
  refine mem_iUnion.mpr ⟨⟨a, ha⟩, Set.mem_smul_set.mpr ⟨v * u⁻¹, ?_, ?_⟩⟩
  · exact Set.mul_mem_mul hv (Set.mem_inv.mp hu)
  · change a * (v * u⁻¹) = x
    rw [← mul_assoc, show a * v = y from hv', ← (show x * u = y from hu'),
      mul_assoc, mul_inv_cancel, mul_one]

set_option linter.unusedVariables false in
/-- Paper: Theorem A.5.3.4, p. 700. A positive Radon measure gives finite mass to
each translated member of a Borel D-sequence. -/
theorem measure_dSequenceTranslate_lt_top [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (hU : IsDSequence μ U) (hBorel : ∀ k, MeasurableSet (U k)) (x : G) (k : ℕ) :
    ν (x • U k) < ∞ := by
  exact (measure_mono (smul_set_mono subset_closure)).trans_lt
    (((hU.isCompact_closure k).smul x).measure_lt_top)

/-- Paper: Theorem A.5.3.4, p. 700. A point mass at the origin has infinite
maximal function there along shrinking symmetric intervals of the real line. -/
theorem dSequenceMeasureMaximal_dirac_origin :
    let μ := Measure.map MeasurableEquiv.multiplicative (volume : Measure ℝ)
    let U (k : ℕ) := Multiplicative.ofAdd '' Ioo (-((1 / 2 : ℝ) ^ k)) ((1 / 2 : ℝ) ^ k)
    dSequenceMeasureMaximal μ (Measure.dirac 1) U 1 = ∞ := by
  intro μ U
  let r (k : ℕ) : ℝ := (1 / 2) ^ k
  let e : ℝ ≃ᵐ Multiplicative ℝ := MeasurableEquiv.multiplicative
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hmass (k : ℕ) : μ (U k) = ENNReal.ofReal (2 * r k) := by
    change (Measure.map e volume) (e '' Ioo (-(r k)) (r k)) = _
    rw [e.map_apply, Set.preimage_image_eq _ e.injective, Real.volume_Ioo]
    congr 1
    ring
  have hdirac (k : ℕ) : (Measure.dirac 1) (U k) = 1 :=
    Measure.dirac_apply_of_mem ⟨0, ⟨neg_lt_zero.mpr (hr k), hr k⟩, rfl⟩
  have hr₀ : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k ↦ μ (U k)) atTop (𝓝 0) := by
    simpa only [hmass, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hr₀.const_mul 2)
  have hinf : (⨅ k, μ (U k)) = 0 :=
    le_antisymm (ge_of_tendsto hlim (.of_forall fun k ↦ iInf_le _ k)) bot_le
  simp only [dSequenceMeasureMaximal, one_smul, hdirac, one_div, ← ENNReal.inv_iInf, hinf,
    ENNReal.inv_zero]

/-- Paper: Theorem A.5.3.4, p. 700. The supremum of the normalized translated
masses of a Radon measure along a Borel D-sequence is Borel measurable. -/
theorem measurable_dSequenceMeasureMaximal [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (_hU : IsDSequence μ U) (hBorel : ∀ k, MeasurableSet (U k)) :
    Measurable (dSequenceMeasureMaximal μ ν U) := by
  apply Measurable.iSup
  intro k
  have htranslate (x : G) : x • U k = (fun y : G ↦ y * x⁻¹) ⁻¹' U k := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage]
    simp only [smul_eq_mul, mul_comm]
  simp only [htranslate]
  exact ((measurable_measure_mul_right ν (hBorel k)).comp measurable_inv).div_const _

/-- Paper: Theorem A.5.3.4(1), p. 700. The localized weak bound is strict whenever
the strict level set meets `B`. -/
private theorem dSequenceMeasureMaximal_weak_strict [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (hU : IsDSequence μ U) (hBorel : ∀ k, MeasurableSet (U k))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {B : Set G} (hB : NullMeasurableSet B μ) (hBU : μ (B * U 0) < ∞)
    {α : ℝ} (hα : 0 < α) :
    let E := B ∩ {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x}
    E.Nonempty → μ E < ENNReal.ofReal (C / α) * ν (E * U 0) := by
  classical
  intro E hE
  have htranslate (x : G) (k : ℕ) :
      x • U k = (fun y : G ↦ y * x⁻¹) ⁻¹' U k := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage]
    simp only [smul_eq_mul, mul_comm]
  have hmax := measurable_dSequenceMeasureMaximal (ν := ν) hU hBorel
  have hEm : NullMeasurableSet E μ :=
    hB.inter (measurableSet_lt measurable_const hmax).nullMeasurableSet
  have hEsub : E ⊆ B := inter_subset_left
  let F : Set (Set G) :=
    {V | (∃ (x : G) (k : ℕ), V = x • U k) ∧ ENNReal.ofReal α * μ V < ν V}
  have hcover (x : G) (hx : x ∈ E) : ∃ k, x • U k ∈ F := by
    have hlevel : ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x := hx.2
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlevel
    refine ⟨k, ⟨⟨x, k, rfl⟩, ?_⟩⟩
    rw [measure_smul]
    exact lt_of_not_ge fun h ↦ hk.not_ge
      ((ENNReal.div_le_iff (hU.1 k).2.2.1.ne' (hU.1 k).2.2.2.ne).mpr
        (by simpa only [mul_comm] using h))
  obtain ⟨n, x, k, hx, hdisjoint, hmass⟩ :=
    exists_disjoint_dSequence_translates hU hC hbound (F := F) (fun _ hV ↦ hV.1) hEm hE
      ((measure_mono (Set.mul_subset_mul hEsub Subset.rfl)).trans_lt hBU) hcover
  have hunion : (⋃ i, x i • U (k i)) ⊆ E * U 0 := by
    refine iUnion_subset fun i ↦ ?_
    rintro y ⟨w, hw, rfl⟩
    exact Set.mul_mem_mul (hx i).1 (hU.2.1 (Nat.zero_le _) hw)
  have hsum : ∑ i, ENNReal.ofReal α * μ (U (k i)) ≤ ν (E * U 0) := by
    calc
      _ ≤ ∑ i, ν (x i • U (k i)) := Finset.sum_le_sum fun i _ ↦ by
        simpa only [measure_smul] using (hx i).2.2.le
      _ = ν (⋃ i, x i • U (k i)) := by
        rw [measure_iUnion hdisjoint, tsum_fintype]
        intro i
        rw [htranslate]
        exact (hBorel (k i)).preimage (measurable_mul_const _)
      _ ≤ ν (E * U 0) := measure_mono hunion
  calc
    μ E < ENNReal.ofReal C * ∑ i, μ (U (k i)) := by
      rw [mul_comm, ← ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hC).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      exact hmass
    _ ≤ ENNReal.ofReal C * (ν (E * U 0) / ENNReal.ofReal α) := by
      refine mul_le_mul' le_rfl ?_
      apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hα).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr
      simpa only [mul_comm _ (ENNReal.ofReal α), Finset.mul_sum] using hsum
    _ = ENNReal.ofReal (C / α) * ν (E * U 0) := by
      rw [ENNReal.ofReal_div_of_pos hα, ENNReal.div_eq_inv_mul, ← mul_assoc, div_eq_mul_inv]

/-- Paper: Theorem A.5.3.4(1), p. 700. On `B` the measure maximal function satisfies
the localized weak bound, with the mass on the right measured by `ν`. -/
theorem dSequenceMeasureMaximal_weak [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (hU : IsDSequence μ U) (hBorel : ∀ k, MeasurableSet (U k))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {B : Set G} (hB : NullMeasurableSet B μ) (hBU : μ (B * U 0) < ∞)
    {α : ℝ} (hα : 0 < α) :
    let E := B ∩ {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x}
    μ E ≤ ENNReal.ofReal (C / α) * ν (E * U 0) := by
  intro E
  obtain hE | hE := E.eq_empty_or_nonempty
  · simp [hE]
  · exact (dSequenceMeasureMaximal_weak_strict hU hBorel hC hbound hB hBU hα hE).le

/-- Paper: Theorem A.5.3.4(1), p. 700. Equality in the localized weak bound
holds exactly when the part of the strict level set in `B` is empty. -/
theorem dSequenceMeasureMaximal_weak_eq_iff [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (hU : IsDSequence μ U) (hBorel : ∀ k, MeasurableSet (U k))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {B : Set G} (hB : NullMeasurableSet B μ) (hBU : μ (B * U 0) < ∞)
    {α : ℝ} (hα : 0 < α) :
    let E := B ∩ {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x}
    μ E = ENNReal.ofReal (C / α) * ν (E * U 0) ↔ E = ∅ := by
  intro E
  obtain hE | hE := E.eq_empty_or_nonempty
  · simp [hE]
  · exact iff_of_false (dSequenceMeasureMaximal_weak_strict hU hBorel hC hbound hB hBU hα hE).ne
      hE.ne_empty

/-- Paper: Theorem A.5.3.4(2), p. 700. A Borel D-sequence with relatively
compact first member gives an almost everywhere finite measure maximal function. -/
theorem ae_dSequenceMeasureMaximal_lt_top [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (hU : IsDSequence μ U) (hBorel : ∀ k, MeasurableSet (U k))
    (hcompact : IsCompact (closure (U 0))) :
    ∀ᵐ x ∂μ, dSequenceMeasureMaximal μ ν U x < ∞ := by
  rw [ae_iff]
  simp only [not_lt, top_le_iff]
  let A : Set G := {x | dSequenceMeasureMaximal μ ν U x = ∞}
  change μ A = 0
  obtain ⟨C, hC, hbound⟩ := IsDSequence.exists_doubling_bound hU
  have hnull {K : Set G} (hK : IsCompact K) : μ (K ∩ A) = 0 := by
    have hprod := hK.mul hcompact
    have hμ : μ (K * U 0) < ∞ :=
      (measure_mono (Set.mul_subset_mul Subset.rfl subset_closure)).trans_lt hprod.measure_lt_top
    have hν : ν (K * closure (U 0)) < ∞ := hprod.measure_lt_top
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / n) * ν (K * closure (U 0)))
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, zero_mul] using
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C))
          (Or.inr hν.ne)
    refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let E := K ∩ {x | ENNReal.ofReal (n : ℝ) < dSequenceMeasureMaximal μ ν U x}
    calc
      μ (K ∩ A) ≤ μ E := measure_mono fun x hx ↦
        ⟨hx.1, by
          rw [mem_ofPred_eq, show dSequenceMeasureMaximal μ ν U x = ∞ from hx.2]
          exact ENNReal.ofReal_lt_top⟩
      _ ≤ ENNReal.ofReal (C / n) * ν (E * U 0) :=
        dSequenceMeasureMaximal_weak hU hBorel hC hbound
          hK.isClosed.measurableSet.nullMeasurableSet hμ (Nat.cast_pos.mpr hn)
      _ ≤ ENNReal.ofReal (C / n) * ν (K * closure (U 0)) :=
        mul_le_mul' le_rfl (measure_mono (Set.mul_subset_mul inter_subset_left subset_closure))
  rw [← inter_univ A, ← iUnion_compactCovering G, inter_iUnion, measure_iUnion_null_iff]
  intro n
  rw [inter_comm]
  exact hnull (isCompact_compactCovering G n)

set_option linter.unusedSectionVars false in
/-- A tail of a D-sequence is a D-sequence. -/
lemma IsDSequence.tail {U : ℕ → Set G} (hU : IsDSequence μ U) (N : ℕ) :
    IsDSequence μ (fun k ↦ U (k + N)) := by
  refine ⟨fun k ↦ hU.1 (k + N), ?_, ?_⟩
  · intro a b hab
    exact hU.2.1 (by omega)
  · obtain ⟨C, hC, hdoub⟩ := hU.2.2
    exact ⟨C, hC, fun k ↦ hdoub (k + N)⟩

set_option linter.unusedSectionVars false in
/-- Translates of a Haar-null measurable set are `ν`-null for Haar-almost every center. -/
lemma ae_measure_smul_eq_zero_of_haar_null [μ.IsHaarMeasure] {ν : Measure G} [SigmaFinite ν]
    {Z : Set G} (hZ : MeasurableSet Z) (hZ0 : μ Z = 0) :
    ∀ᵐ x ∂μ, ν (x • Z) = 0 := by
  have hmeas : Measurable (fun x : G ↦ ν (x • Z)) := by
    have hmul : Measurable (fun x : G ↦ ν ((fun y ↦ y * x) ⁻¹' Z)) :=
      measurable_measure_mul_right ν hZ
    convert hmul.comp measurable_inv using 1
    ext x
    congr 1
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_comm]
  have hint : ∫⁻ x, ν (x • Z) ∂μ = 0 := by
    have hfun (x : G) : ν (x • Z) = ∫⁻ y, Z.indicator (1 : G → ℝ≥0∞) (x⁻¹ * y) ∂ν := by
      rw [← lintegral_indicator_one (MeasurableSet.const_smul hZ x)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ x • Z
      · have hZmem : x⁻¹ * y ∈ Z := by
          rwa [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hy
        rw [Set.indicator_of_mem hZmem, Set.indicator_of_mem hy]
        rfl
      · have hZmem : x⁻¹ * y ∉ Z := fun h ↦ hy <| by
          rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
          exact h
        rw [Set.indicator_of_notMem hZmem, Set.indicator_of_notMem hy]
    simp_rw [hfun]
    have hf : AEMeasurable (Function.uncurry fun x y ↦
        Z.indicator (1 : G → ℝ≥0∞) (x⁻¹ * y)) (μ.prod ν) := by
      have hprod : Measurable (fun p : G × G ↦ Z.indicator (1 : G → ℝ≥0∞) (p.1⁻¹ * p.2)) :=
        (measurable_const.indicator hZ).comp (measurable_fst.inv.mul measurable_snd)
      exact hprod.aemeasurable.congr (Eventually.of_forall fun _ ↦ rfl)
    rw [lintegral_lintegral_swap hf]
    have hinner (y : G) : ∫⁻ x, Z.indicator (1 : G → ℝ≥0∞) (x⁻¹ * y) ∂μ = 0 := by
      have hset : {x | x⁻¹ * y ∈ Z} = y • Z⁻¹ := by
        ext x
        constructor
        · intro hx
          rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Set.mem_inv, mul_inv_rev, inv_inv]
          exact hx
        · intro hx
          rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Set.mem_inv, mul_inv_rev, inv_inv] at hx
          exact hx
      have hind :
          (fun x ↦ Z.indicator (1 : G → ℝ≥0∞) (x⁻¹ * y)) = (y • Z⁻¹).indicator 1 := by
        funext x
        by_cases hx : x ∈ y • Z⁻¹
        · have hZmem : x⁻¹ * y ∈ Z := by
            have : x ∈ {x | x⁻¹ * y ∈ Z} := by rwa [hset]
            exact this
          rw [Set.indicator_of_mem hZmem, Set.indicator_of_mem hx]
          rfl
        · have hZmem : x⁻¹ * y ∉ Z := by
            intro hZmem
            apply hx
            have : x ∈ {x | x⁻¹ * y ∈ Z} := hZmem
            rwa [hset] at this
          rw [Set.indicator_of_notMem hZmem, Set.indicator_of_notMem hx]
      rw [hind, lintegral_indicator_one ((MeasurableSet.inv hZ).const_smul y), measure_smul,
        (measure_inv_null μ).2 hZ0]
    simp_rw [hinner, lintegral_zero]
  exact (lintegral_eq_zero_iff hmeas).1 hint

set_option linter.unusedSectionVars false in
/-- Around a compact subset of an open set there is a neighborhood `W` of the identity
with `K * W` still inside the open set. -/
lemma exists_mem_nhds_one_mul_subset {K V : Set G} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) : ∃ W ∈ 𝓝 (1 : G), K * W ⊆ V := by
  refine hK.induction_on ?empty ?mono ?union ?nhds
  · exact ⟨univ, Filter.univ_mem, by simp⟩
  · rintro s t hst ⟨W, hW, hWV⟩
    exact ⟨W, hW, (Set.mul_subset_mul hst Subset.rfl).trans hWV⟩
  · rintro s t ⟨W, hW, hWs⟩ ⟨R, hR, hRt⟩
    refine ⟨W ∩ R, inter_mem hW hR, ?_⟩
    rw [Set.union_mul]
    exact union_subset
      ((Set.mul_subset_mul_left Set.inter_subset_left).trans hWs)
      ((Set.mul_subset_mul_left Set.inter_subset_right).trans hRt)
  · intro x hx
    have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' V ∈ 𝓝 (x, 1) :=
      tendsto_mul (by simpa using hV.mem_nhds (hKV hx))
    rw [nhds_prod_eq, mem_prod_iff] at hpre
    obtain ⟨t, ht, W, hW, hTW⟩ := hpre
    rw [← image_subset_iff, image_mul_prod] at hTW
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, W, hW, hTW⟩

/-- A version of the localized supremum estimate for Haar-measurable members.
Both measures evaluate arbitrary translates and products by outer measure. -/
theorem dSequenceMeasureMaximal_weak_null [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    {U : ℕ → Set G} (hU : IsDSequence μ U)
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {B : Set G} (hB : NullMeasurableSet B μ) (hBU : μ (B * U 0) < ∞)
    {α : ℝ} (hα : 0 < α) :
    μ (B ∩ {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x}) ≤
      ENNReal.ofReal (C / α) *
        ν ((B ∩ {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x}) * U 0) := by
  classical
  set E := B ∩ {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x}
  choose Bk hUBk hBkm hBkae using fun k ↦ (hU.1 k).2.1.exists_measurable_superset_ae_eq
  let Z : ℕ → Set G := fun k ↦ toMeasurable μ (Bk k \ U k)
  have hZmeas (k : ℕ) : MeasurableSet (Z k) := measurableSet_toMeasurable _ _
  have hZsub (k : ℕ) : Bk k \ U k ⊆ Z k := subset_toMeasurable _ _
  have hZ0 (k : ℕ) : μ (Z k) = 0 := by
    rw [measure_toMeasurable]
    exact (ae_eq_set.1 (hBkae k)).1
  have hgood : ∀ᵐ x ∂μ, ∀ k, ν (x • Z k) = 0 :=
    ae_all_iff.2 fun k ↦ ae_measure_smul_eq_zero_of_haar_null (hZmeas k) (hZ0 k)
  let good : Set G := {x | ∀ k, ν (x • Z k) = 0}
  have hgood0 : μ goodᶜ = 0 := by
    convert ae_iff.mp hgood using 1
  have hmeasB (k : ℕ) : Measurable (fun x : G ↦ ν (x • Bk k)) := by
    have hmul : Measurable (fun x : G ↦ ν ((fun y ↦ y * x) ⁻¹' Bk k)) :=
      measurable_measure_mul_right ν (hBkm k)
    convert hmul.comp measurable_inv using 1
    ext x
    congr 1
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_comm]
  have hae_ratio : ∀ᵐ x ∂μ, ∀ k, ν (x • U k) = ν (x • Bk k) := by
    filter_upwards [hgood] with x hx k
    apply le_antisymm (measure_mono (smul_set_mono (hUBk k)))
    have hincl : x • Bk k ⊆ x • U k ∪ x • Z k := by
      intro y hy
      by_cases hyU : y ∈ x • U k
      · exact Or.inl hyU
      · obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 hy
        have hbU : b ∉ U k := by
          intro hbU
          exact hyU (Set.mem_smul_set.2 ⟨b, hbU, rfl⟩)
        exact Or.inr (Set.mem_smul_set.2 ⟨b, hZsub k ⟨hb, hbU⟩, rfl⟩)
    calc
      ν (x • Bk k) ≤ ν (x • U k ∪ x • Z k) := measure_mono hincl
      _ ≤ ν (x • U k) + ν (x • Z k) := measure_union_le _ _
      _ = ν (x • U k) := by simp [hx k]
  let MB : G → ℝ≥0∞ := fun x ↦ ⨆ k, ν (x • Bk k) / μ (U k)
  have hMB : Measurable MB := by
    apply Measurable.iSup
    intro k
    exact (hmeasB k).div_const _
  have haeM : (fun x ↦ dSequenceMeasureMaximal μ ν U x) =ᵐ[μ] MB := by
    filter_upwards [hae_ratio] with x hx
    simp only [dSequenceMeasureMaximal, MB]
    simp only [hx]
  have hlevel : NullMeasurableSet {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x} μ := by
    have hset :
        {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x} =ᵐ[μ]
          {x | ENNReal.ofReal α < MB x} := by
      filter_upwards [haeM] with x hx
      simp [hx]
    exact ((measurableSet_lt measurable_const hMB).nullMeasurableSet.congr hset.symm)
  have hEm : NullMeasurableSet E μ := hB.inter hlevel
  have hgoodm : NullMeasurableSet good μ :=
    NullMeasurableSet.of_compl (NullMeasurableSet.of_null hgood0)
  let E' := E ∩ good
  have hE'm : NullMeasurableSet E' μ := hEm.inter hgoodm
  have hμE : μ E' = μ E := by
    apply le_antisymm (measure_mono inter_subset_left)
    calc
      μ E ≤ μ (E' ∪ goodᶜ) := by
        refine measure_mono fun x hx ↦ ?_
        by_cases hxg : x ∈ good
        · exact Or.inl ⟨hx, hxg⟩
        · exact Or.inr hxg
      _ ≤ μ E' + μ goodᶜ := measure_union_le _ _
      _ = μ E' := by simp [hgood0]
  obtain hE' | hE' := E'.eq_empty_or_nonempty
  · have : μ E = 0 := by simpa [hE', E'] using hμE.symm
    simp [E, this]
  let F : Set (Set G) :=
    {V | (∃ (x : G) (k : ℕ), V = x • U k) ∧ ENNReal.ofReal α * μ V < ν V}
  have hcover (x : G) (hx : x ∈ E') : ∃ k, x • U k ∈ F := by
    have hlevelx : ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x := hx.1.2
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlevelx
    refine ⟨k, ⟨⟨x, k, rfl⟩, ?_⟩⟩
    rw [measure_smul]
    exact lt_of_not_ge fun h ↦ hk.not_ge
      ((ENNReal.div_le_iff (hU.1 k).2.2.1.ne' (hU.1 k).2.2.2.ne).mpr
        (by simpa only [mul_comm] using h))
  have hE'sub : E' ⊆ B := fun _ hx ↦ hx.1.1
  obtain ⟨n, x, k, hx, hdisjoint, hmass⟩ :=
    exists_disjoint_dSequence_translates hU hC hbound (F := F) (fun _ hV ↦ hV.1) hE'm hE'
      ((measure_mono (Set.mul_subset_mul hE'sub Subset.rfl)).trans_lt hBU) hcover
  have hunion : (⋃ i, x i • U (k i)) ⊆ E' * U 0 := by
    refine iUnion_subset fun i ↦ ?_
    rintro y ⟨w, hw, rfl⟩
    exact Set.mul_mem_mul (hx i).1 (hU.2.1 (Nat.zero_le _) hw)
  have hnm (i : Fin n) : NullMeasurableSet (x i • U (k i)) ν := by
    have hxg : ∀ j, ν (x i • Z j) = 0 := hx i |>.1.2
    have hBmeas : MeasurableSet (x i • Bk (k i)) := (hBkm (k i)).const_smul (x i)
    have hdiff0 : ν (x i • Bk (k i) \ x i • U (k i)) = 0 := by
      refine measure_mono_null ?_ (hxg (k i))
      intro y hy
      obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 hy.1
      have hbU : b ∉ U (k i) := by
        intro hbU
        exact hy.2 (Set.mem_smul_set.2 ⟨b, hbU, rfl⟩)
      exact Set.mem_smul_set.2 ⟨b, hZsub (k i) ⟨hb, hbU⟩, rfl⟩
    have hae : x i • U (k i) =ᵐ[ν] x i • Bk (k i) := by
      rw [ae_eq_set]
      refine ⟨?_, hdiff0⟩
      · have hempty : x i • U (k i) \ x i • Bk (k i) = ∅ := by
          rw [Set.sdiff_eq_empty]
          exact smul_set_mono (hUBk (k i))
        simp [hempty]
    exact hBmeas.nullMeasurableSet.congr hae.symm
  have hsum : ∑ i, ENNReal.ofReal α * μ (U (k i)) ≤ ν (E' * U 0) := by
    calc
      _ ≤ ∑ i, ν (x i • U (k i)) := Finset.sum_le_sum fun i _ ↦ by
        simpa only [measure_smul] using (hx i).2.2.le
      _ = ν (⋃ i, x i • U (k i)) := by
        rw [measure_iUnion₀ (fun i j hij ↦ (hdisjoint hij).aedisjoint) hnm, tsum_fintype]
      _ ≤ ν (E' * U 0) := measure_mono hunion
  have hE'le : μ E' ≤ ENNReal.ofReal (C / α) * ν (E' * U 0) := by
    calc
      μ E' ≤ ENNReal.ofReal C * ∑ i, μ (U (k i)) := by
        rw [mul_comm, ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
        exact hmass.le
      _ ≤ ENNReal.ofReal C * (ν (E' * U 0) / ENNReal.ofReal α) := by
        refine mul_le_mul' le_rfl ?_
        apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hα).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr
        simpa only [mul_comm _ (ENNReal.ofReal α), Finset.mul_sum] using hsum
      _ = ENNReal.ofReal (C / α) * ν (E' * U 0) := by
        rw [ENNReal.ofReal_div_of_pos hα, ENNReal.div_eq_inv_mul, ← mul_assoc, div_eq_mul_inv]
  calc
    μ E = μ E' := hμE.symm
    _ ≤ ENNReal.ofReal (C / α) * ν (E' * U 0) := hE'le
    _ ≤ ENNReal.ofReal (C / α) * ν (E * U 0) :=
      mul_le_mul' le_rfl (measure_mono (Set.mul_subset_mul inter_subset_left Subset.rfl))

/-- Paper: (A.5.3.5), p. 702. The upper derivative of a measure is the limit
superior of the normalized translated masses. -/
def dSequenceMeasureUpperDerivative (μ ν : Measure G) (U : ℕ → Set G) (x : G) : ℝ≥0∞ :=
  limsup (fun k ↦ ν (x • U k) / μ (U k)) atTop

/-- Paper: Theorem A.5.3.5, p. 702. The upper derivative is the infimum of the
maximal functions of the tails. -/
theorem dSequenceMeasureUpperDerivative_eq_iInf (μ ν : Measure G) (U : ℕ → Set G) (x : G) :
    dSequenceMeasureUpperDerivative μ ν U x =
      ⨅ N : ℕ, dSequenceMeasureMaximal μ ν (fun k ↦ U (k + N)) x := by
  rw [dSequenceMeasureUpperDerivative, limsup_eq_iInf_iSup_of_nat']
  rfl

/-- Paper: Theorem A.5.3.5, p. 702. The upper derivative of a Radon measure
along a Borel D′-sequence is Borel measurable. -/
theorem measurable_dSequenceMeasureUpperDerivative [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (_hU : IsDPrimeSequence μ U) (hBorel : ∀ k, MeasurableSet (U k)) :
    Measurable (dSequenceMeasureUpperDerivative μ ν U) := by
  apply Measurable.limsup
  intro k
  have htranslate (x : G) : x • U k = (fun y : G ↦ y * x⁻¹) ⁻¹' U k := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage]
    simp only [smul_eq_mul, mul_comm]
  simp only [htranslate]
  exact ((measurable_measure_mul_right ν (hBorel k)).comp measurable_inv).div_const _

/-- The compact weak estimate extends to D′-sequence members measurable for completed
Haar measure. Each numerator is the outer measure of a translate under `ν`. -/
theorem dSequenceMeasureUpperDerivative_weak_compact_null [μ.IsHaarMeasure] {ν : Measure G}
    [ν.Regular] (hU : IsDPrimeSequence μ U)
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {K : Set G} (hK : IsCompact K) {α : ℝ} (hα : 0 < α) :
    μ (K ∩ {x | ENNReal.ofReal α < dSequenceMeasureUpperDerivative μ ν U x}) ≤
      ENNReal.ofReal (C / α) * ν K := by
  classical
  set E := K ∩ {x | ENNReal.ofReal α < dSequenceMeasureUpperDerivative μ ν U x}
  let c := ENNReal.ofReal (C / α)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (div_pos hC hα)).ne'
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hcb ↦ ?_
  have hKfin : ν K < ∞ := by
    refine lt_of_le_of_ne le_top ?_
    intro htop
    have : c * ν K = ∞ := by simp [htop, ENNReal.mul_top, hc0]
    exact hcb.ne this
  have hηpos : 0 < (ε : ℝ) / (C / α) := div_pos (NNReal.coe_pos.mpr hε) (div_pos hC hα)
  let η : ℝ≥0∞ := ENNReal.ofReal ((ε : ℝ) / (C / α))
  have hη0 : η ≠ 0 := (ENNReal.ofReal_pos.mpr hηpos).ne'
  obtain ⟨V, hKV, hVopen, hVlt⟩ :=
    K.exists_isOpen_lt_of_lt (ν K + η) (ENNReal.lt_add_right hKfin.ne hη0)
  have hEV : μ E ≤ c * ν V := by
    obtain ⟨W, hWmem, hKW⟩ := exists_mem_nhds_one_mul_subset hK hVopen hKV
    obtain ⟨S, hScomp, hSmem⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨N, hN⟩ := hU.2 (W ∩ S) (inter_mem hWmem hSmem)
    have hUNS : U N ⊆ S := hN.trans inter_subset_right
    have hUNW : U N ⊆ W := hN.trans inter_subset_left
    have hfin : μ (K * U (0 + N)) < ∞ := by
      simpa [Nat.zero_add] using
        lt_of_le_of_lt (measure_mono (Set.mul_subset_mul Subset.rfl hUNS))
          (hK.mul hScomp).measure_lt_top
    have htail : IsDSequence μ (fun k ↦ U (k + N)) := hU.1.tail N
    let T := fun k ↦ U (k + N)
    let E' := K ∩ {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν T x}
    have hsub : E ⊆ E' := by
      intro x hx
      have hlt : ENNReal.ofReal α < dSequenceMeasureUpperDerivative μ ν U x := hx.2
      refine ⟨hx.1, hlt.trans_le ?_⟩
      rw [dSequenceMeasureUpperDerivative, limsup_eq_iInf_iSup_of_nat']
      exact iInf_le _ N
    have hweak := dSequenceMeasureMaximal_weak_null (ν := ν) htail hC
      (fun k ↦ hbound (k + N)) (hK.isClosed.measurableSet.nullMeasurableSet (μ := μ)) hfin hα
    calc
      μ E ≤ μ E' := measure_mono hsub
      _ ≤ c * ν (E' * U N) := by simpa only [T, E', Nat.zero_add] using hweak
      _ ≤ c * ν (K * U N) :=
        mul_le_mul' le_rfl (measure_mono (Set.mul_subset_mul inter_subset_left Subset.rfl))
      _ ≤ c * ν V :=
        mul_le_mul' le_rfl (measure_mono ((Set.mul_subset_mul Subset.rfl hUNW).trans hKW))
  have hprod : c * η = (ε : ℝ≥0∞) := by
    calc
      c * η = ENNReal.ofReal (C / α) * ENNReal.ofReal ((ε : ℝ) / (C / α)) := rfl
      _ = ENNReal.ofReal ((C / α) * ((ε : ℝ) / (C / α))) :=
        (ENNReal.ofReal_mul (div_pos hC hα).le).symm
      _ = ENNReal.ofReal (ε : ℝ) := by
        congr 1
        rw [mul_comm]
        exact div_mul_cancel₀ (ε : ℝ) (div_pos hC hα).ne'
      _ = ε := ENNReal.ofReal_coe_nnreal
  calc
    μ E ≤ c * ν V := hEV
    _ ≤ c * (ν K + η) := mul_le_mul' le_rfl hVlt.le
    _ = c * ν K + c * η := by rw [mul_add]
    _ = c * ν K + ε := by rw [hprod]

set_option linter.unusedVariables false in
/-- Paper: Theorem A.5.3.5, p. 702. On a compact set the level set of the
upper derivative of a Radon measure along a Borel D′-sequence is bounded using
the mass of the compact set itself. -/
theorem dSequenceMeasureUpperDerivative_weak_compact [μ.IsHaarMeasure] {ν : Measure G} [ν.Regular]
    (hU : IsDPrimeSequence μ U) (hBorel : ∀ k, MeasurableSet (U k))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {K : Set G} (hK : IsCompact K) {α : ℝ} (hα : 0 < α) :
    μ (K ∩ {x | ENNReal.ofReal α < dSequenceMeasureUpperDerivative μ ν U x}) ≤
      ENNReal.ofReal (C / α) * ν K :=
  dSequenceMeasureUpperDerivative_weak_compact_null hU hC hbound hK hα

/-- Paper: (A.5.3.8), p. 702. The maximal function is the supremum of the
normalized absolute averages over all translated members. -/
def dSequenceMaximal (μ : Measure G) (U : ℕ → Set G) (f : G → ℂ) (x : G) : ℝ≥0∞ :=
  ⨆ k, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ

/-- Paper: (A.5.3.8), p. 702. The maximal function of a constant equals its
norm at every center. -/
theorem dSequenceMaximal_const [μ.IsHaarMeasure] (hU : IsDSequence μ U) (c : ℂ) (x : G) :
    dSequenceMaximal μ U (fun _ ↦ c) x = ‖c‖ₑ := by
  have havg (k : ℕ) : (⨍⁻ _y in x • U k, ‖c‖ₑ ∂μ) = ‖c‖ₑ := by
    apply setLAverage_const
    · rw [measure_smul]
      exact (hU.1 k).2.2.1.ne'
    · rw [measure_smul]
      exact (hU.1 k).2.2.2.ne
  simp only [dSequenceMaximal, havg, iSup_const]

/-- Paper: Theorem A.5.3.6, p. 702. The upper limit of the normalized absolute
averages is denoted by an overlined maximal function. -/
def dSequenceUpperDerivative (μ : Measure G) (U : ℕ → Set G) (f : G → ℂ) (x : G) : ℝ≥0∞ :=
  limsup (fun k ↦ ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ) atTop

/-- If the sets are eventually the identity singleton of positive finite Haar
mass, the upper limit of the absolute averages is the pointwise norm. -/
theorem dSequenceUpperDerivative_eventually_singleton [μ.IsHaarMeasure]
    (h₀ : 0 < μ {1}) (hfin : μ {1} < ∞) (hU : ∀ᶠ k in atTop, U k = {1})
    (f : G → ℂ) (x : G) : dSequenceUpperDerivative μ U f x = ‖f x‖ₑ := by
  have hx : μ {x} = μ {1} := by
    rw [← measure_smul μ x ({1} : Set G), Set.smul_set_singleton, smul_eq_mul, mul_one]
  have hev : ∀ᶠ k in atTop, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ = ‖f x‖ₑ := by
    filter_upwards [hU] with k hk
    rw [hk, Set.smul_set_singleton, smul_eq_mul, mul_one, setLAverage_eq, lintegral_singleton,
      hx, ENNReal.mul_div_cancel_right h₀.ne' hfin.ne]
  rw [dSequenceUpperDerivative, limsup_congr hev, limsup_const]

set_option linter.unusedSectionVars false in
/-- Multiplication on the left by a fixed element preserves equality of sets
up to a null set for an invariant measure. -/
private theorem smul_ae_eq_mul_left [μ.IsHaarMeasure] (x : G) {s t : Set G}
    (h : s =ᵐ[μ] t) :
    x • s =ᵐ[μ] x • t := by
  rw [ae_eq_set, ← Set.smul_set_sdiff, ← Set.smul_set_sdiff]
  obtain ⟨h1, h2⟩ := ae_eq_set.mp h
  rw [measure_smul μ x, measure_smul μ x]
  exact ⟨h1, h2⟩

-- The proof only needs measurability, so some automatic section variables stay unused.
set_option linter.unusedSectionVars false in
/-- Paper: Theorem A.5.3.6, p. 702. The local function maximal operator gives
a Borel measurable function by replacing the input and the averaging sets by Borel representatives. -/
theorem measurable_dSequenceMaximal [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (_hcompact : IsCompact (closure (U 0))) {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    Measurable (dSequenceMaximal μ U f) := by
  classical
  -- A measurable representative of the norm of `f`.
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable.aemeasurable
  have hF : Measurable fun y ↦ ‖g y‖ₑ := hg.stronglyMeasurable.eNorm
  have hnorm : (fun y ↦ ‖f y‖ₑ) =ᵐ[μ] (fun y ↦ ‖g y‖ₑ) := by
    filter_upwards [hfg] with y hy
    rw [hy]
  -- Borel representatives of the sequence members.
  have hVmeas : ∀ k, MeasurableSet (toMeasurable μ (U k)) :=
    fun k ↦ measurableSet_toMeasurable μ _
  have hVae : ∀ k, toMeasurable μ (U k) =ᵐ[μ] U k :=
    fun k ↦ (hU.1 k).2.1.toMeasurable_ae_eq
  -- Each translated averaged norm is measurable.
  have hmeas : ∀ k : ℕ, Measurable (fun x : G ↦
      ⨍⁻ y in x • toMeasurable μ (U k), ‖g y‖ₑ ∂μ) := by
    intro k
    have hpre : ∀ x : G, x • toMeasurable μ (U k)
        = (fun y : G ↦ y * x⁻¹) ⁻¹' toMeasurable μ (U k) := by
      intro x
      ext y
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage]
      simp only [smul_eq_mul, mul_comm]
    have hC : Measurable (fun _ : G ↦ (1 : ℝ≥0∞)) := measurable_const
    have hW : Measurable (Function.uncurry
        (fun (x y : G) ↦ ‖g y‖ₑ * ((toMeasurable μ (U k)).indicator 1 (y * x⁻¹)))) := by
      have h1 : Measurable fun p : G × G ↦ ‖g p.2‖ₑ := hF.comp measurable_snd
      have h2 : Measurable fun p : G × G ↦ p.2 * p.1⁻¹ :=
        (measurable_snd).mul (Measurable.inv measurable_fst)
      have h3 : Measurable fun p : G × G ↦
          (toMeasurable μ (U k)).indicator 1 (p.2 * p.1⁻¹) :=
        hC.indicator (hVmeas k) |>.comp h2
      exact h1.mul h3
    have hint : ∀ x : G, ⨍⁻ y in x • toMeasurable μ (U k), ‖g y‖ₑ ∂μ
        = (∫⁻ y, ‖g y‖ₑ * ((toMeasurable μ (U k)).indicator 1 (y * x⁻¹)) ∂μ)
            / μ (toMeasurable μ (U k)) := by
      intro x
      have hfun : ((fun z : G ↦ z * x⁻¹) ⁻¹' toMeasurable μ (U k)).indicator
          (fun y ↦ ‖g y‖ₑ)
          = fun y ↦ ‖g y‖ₑ * ((toMeasurable μ (U k)).indicator 1 (y * x⁻¹)) := by
        funext y
        have hmem : y ∈ (fun z : G ↦ z * x⁻¹) ⁻¹' toMeasurable μ (U k)
            ↔ y * x⁻¹ ∈ toMeasurable μ (U k) := Set.mem_preimage
        by_cases hy : y * x⁻¹ ∈ toMeasurable μ (U k)
        · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy (1 : G → ℝ≥0∞),
            Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem (fun hc ↦ hy (hmem.mp hc)),
            Set.indicator_of_notMem hy (1 : G → ℝ≥0∞), mul_zero]
      rw [setLAverage_eq μ (fun y ↦ ‖g y‖ₑ) _, measure_smul μ x, hpre x,
        ← lintegral_indicator ((hVmeas k).preimage (measurable_mul_const (x⁻¹))), hfun]
    rw [funext hint]
    exact hW.lintegral_prod_right.div_const _
  -- The averages agree at every center.
  have hterm : ∀ (k : ℕ) (x : G),
      ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ
        = ⨍⁻ y in x • toMeasurable μ (U k), ‖g y‖ₑ ∂μ := by
    intro k x
    have hpre : x • toMeasurable μ (U k)
        = (fun y : G ↦ y * x⁻¹) ⁻¹' toMeasurable μ (U k) := by
      ext y
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage]
      simp only [smul_eq_mul, mul_comm]
    rw [setLAverage_congr (smul_ae_eq_mul_left x (hVae k)).symm, hpre]
    exact setLAverage_congr_fun_ae ((hVmeas k).preimage (measurable_mul_const (x⁻¹)))
      (by filter_upwards [hnorm] with y hy _; exact hy)
  change Measurable (fun x ↦ ⨆ k, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ)
  simp only [hterm]
  exact Measurable.iSup hmeas

/-- Paper: Theorem A.5.3.6, p. 702. The maximal function is measurable for
completed Haar measure. -/
theorem dSequenceMaximal_aemeasurable [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0))) {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    AEMeasurable (dSequenceMaximal μ U f) μ :=
  (measurable_dSequenceMaximal hU hcompact hf).aemeasurable

/-- Paper: Theorem A.5.3.6, p. 702. The upper limit of the absolute averages of a
locally integrable function along the same D-sequence is Haar measurable. -/
theorem dSequenceUpperDerivative_aemeasurable [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0))) {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    AEMeasurable (dSequenceUpperDerivative μ U f) μ := by
  have htail (N : ℕ) : Measurable (dSequenceMaximal μ (fun k ↦ U (k + N)) f) :=
    measurable_dSequenceMaximal (hU.tail N)
      (hcompact.of_isClosed_subset isClosed_closure
        (closure_mono (hU.2.1 (Nat.zero_le (0 + N))))) hf
  have heq : dSequenceUpperDerivative μ U f =
      fun x ↦ ⨅ N : ℕ, dSequenceMaximal μ (fun k ↦ U (k + N)) f x := by
    funext x
    rw [dSequenceUpperDerivative, limsup_eq_iInf_iSup_of_nat']
    rfl
  rw [heq]
  exact (Measurable.iInf htail).aemeasurable

/-- Paper: Theorem A.5.3.6, p. 702. Each member of a D-sequence contains a
full-measure σ-compact subset. The subsets form a Borel D-sequence with Borel difference sets. -/
private theorem exists_borel_dSequence [μ.IsHaarMeasure] (hU : IsDSequence μ U) :
    ∃ V : ℕ → Set G, IsDSequence μ V ∧
      (∀ k, MeasurableSet (V k)) ∧ (∀ k, V k ⊆ U k) ∧ (∀ k, V k =ᵐ[μ] U k) ∧
      (∀ k, MeasurableSet (V k * (V k)⁻¹)) ∧ (∀ k, IsSigmaCompact (V k)) := by
  choose B hBU hBm hBae using fun k ↦ (hU.1 k).2.1.exists_measurable_subset_ae_eq
  have hBfin (k : ℕ) : μ (B k) ≠ ∞ := by
    rw [measure_congr (hBae k)]
    exact (hU.1 k).2.2.2.ne
  choose K hKB hKc herr using fun k (n : ℕ) ↦
    (hBm k).exists_isCompact_sdiff_lt (hBfin k) (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  let P (i : ℕ × ℕ) := insert (1 : G) (K i.1 i.2)
  have hPc (i : ℕ × ℕ) : IsCompact (P i) := (hKc i.1 i.2).insert 1
  let V (k : ℕ) := ⋃ i : {i : ℕ × ℕ // k ≤ i.1}, P i.val
  have hPV (k n : ℕ) : P (k, n) ⊆ V k :=
    subset_iUnion (fun i : {i : ℕ × ℕ // k ≤ i.1} ↦ P i.val) ⟨(k, n), le_rfl⟩
  have hVone (k : ℕ) : (1 : G) ∈ V k := hPV k 0 (mem_insert _ _)
  have hVsigma (k : ℕ) : IsSigmaCompact (V k) :=
    isSigmaCompact_iUnion_of_isCompact _ fun i ↦ hPc i.val
  have hVmeas (k : ℕ) : MeasurableSet (V k) :=
    MeasurableSet.iUnion fun i ↦ (hPc i.val).measurableSet
  have hVdiff (k : ℕ) : MeasurableSet (V k * (V k)⁻¹) := by
    simp only [V, iUnion_inv, iUnion_mul, mul_iUnion]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
      ((hPc j.val).mul (hPc i.val).inv).measurableSet
  have hVsub (k : ℕ) : V k ⊆ U k := by
    apply iUnion_subset
    intro i
    exact insert_subset ((hU.1 k).1)
      ((hKB i.val.1 i.val.2).trans ((hBU i.val.1).trans (hU.2.1 i.property)))
  have hVae (k : ℕ) : V k =ᵐ[μ] U k := by
    have hBV : B k ≤ᵐ[μ] V k := by
      apply ae_subset.mpr
      by_contra hn
      obtain ⟨n, hn'⟩ := ENNReal.exists_inv_nat_lt hn
      have hKV : K k n ⊆ V k := (subset_insert _ _).trans (hPV k n)
      exact (measure_mono (sdiff_subset_sdiff_right hKV)).not_gt ((herr k n).trans hn')
    exact eventuallySubset_antisymm_iff.mpr
      ⟨.of_subset (hVsub k), (eventuallySubset_antisymm_iff.mp (hBae k)).2.trans hBV⟩
  obtain ⟨C, hC, hbound⟩ := IsDSequence.exists_doubling_bound hU
  refine ⟨V, ⟨fun k ↦ ⟨hVone k, (hVmeas k).nullMeasurableSet, ?_⟩,
    ?_, C, hC, fun k ↦ ?_⟩, hVmeas, hVsub, hVae, hVdiff, hVsigma⟩
  · rw [measure_congr (hVae k)]
    exact (hU.1 k).2.2
  · intro k l hkl
    apply iUnion_subset
    intro i
    exact subset_iUnion (fun j : {j : ℕ × ℕ // k ≤ j.1} ↦ P j.val)
      ⟨i.val, hkl.trans i.property⟩
  · have hpos : 0 < μ (V k * (V k)⁻¹) := calc
      0 < μ (V k) := by simpa only [measure_congr (hVae k)] using (hU.1 k).2.2.1
      _ ≤ μ (V k * (V k)⁻¹) := measure_mono (Set.subset_mul_left _ (by simpa using hVone k))
    have hlt : μ (V k * (V k)⁻¹) < ENNReal.ofReal C * μ (V k) := by
      rw [measure_congr (hVae k)]
      exact (measure_mono (Set.mul_subset_mul (hVsub k) (Set.inv_subset_inv.mpr (hVsub k)))).trans_lt
        (hbound k)
    exact ⟨(hVdiff k).nullMeasurableSet, hpos, hlt⟩

omit [T2Space G] in
/-- For Borel D-sequence members the function maximal operator is Borel measurable. -/
private theorem measurable_dSequenceMaximal_of_borel [μ.IsHaarMeasure]
    (hBorel : ∀ k, MeasurableSet (U k)) (f : G → ℂ) :
    Measurable (dSequenceMaximal μ U f) := by
  let ν := μ.withDensity (fun x ↦ ‖f x‖ₑ)
  apply Measurable.iSup
  intro k
  have htranslate (x : G) : x • U k = (fun y : G ↦ y * x⁻¹) ⁻¹' U k := by
    simpa only [smul_eq_mul, mul_comm x⁻¹] using (Set.preimage_smul_inv x (U k)).symm
  have heq (x : G) : (⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ) = ν (x • U k) / μ (U k) := by
    rw [setLAverage_eq, measure_smul, withDensity_apply _ ((hBorel k).const_smul x)]
  simp_rw [heq, htranslate]
  exact ((measurable_measure_mul_right ν (hBorel k)).comp measurable_inv).div_const _

/-- On a compact set, the maximal function above level `2 * t` is controlled by
the mass of the input above level `t` in any compact enlargement containing the translates. -/
private theorem dSequenceMaximal_tail_bound_on [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hBorel : ∀ k, MeasurableSet (U k))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {K L : Set G} (hK : IsCompact K) (hL : IsCompact L) (hKL : K * U 0 ⊆ L)
    {f : G → ℂ} (hfm : Measurable f) (hf : IntegrableOn f L μ) {t : ℝ} (ht : 0 < t) :
    let ν := (μ.restrict L).withDensity (fun x ↦ ‖f x‖ₑ)
    μ (K ∩ {x | ENNReal.ofReal (2 * t) < dSequenceMaximal μ U f x}) ≤
      ENNReal.ofReal (C / t) * ν {x | t < ‖f x‖} := by
  let ν := (μ.restrict L).withDensity (fun x ↦ ‖f x‖ₑ)
  let A : Set G := {x | t < ‖f x‖}
  let νt := ν.restrict A
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hfm.norm
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hf.hasFiniteIntegral.ne
  have hsub : K ∩ {x | ENNReal.ofReal (2 * t) < dSequenceMaximal μ U f x} ⊆
      K ∩ {x | ENNReal.ofReal t < dSequenceMeasureMaximal μ νt U x} := by
    rintro x ⟨hxK, hx⟩
    refine ⟨hxK, ?_⟩
    have havg (k : ℕ) : (⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ) ≤
        ENNReal.ofReal t + νt (x • U k) / μ (U k) := by
      let S := x • U k
      have hSm : MeasurableSet S := MeasurableSet.const_smul (hBorel k) x
      have hSL : S ⊆ L := by
        rintro y ⟨z, hz, rfl⟩
        exact hKL (Set.mul_mem_mul hxK (hU.2.1 (Nat.zero_le _) hz))
      have hνt : νt S = ∫⁻ y in S, A.indicator (fun y ↦ ‖f y‖ₑ) y ∂μ := by
        rw [Measure.restrict_apply hSm, withDensity_apply _ (hSm.inter hAm),
          Measure.restrict_restrict (hSm.inter hAm), inter_eq_left.mpr (inter_subset_left.trans hSL),
          lintegral_indicator hAm, Measure.restrict_restrict hAm, inter_comm A S]
      have hpoint (y : G) : ‖f y‖ₑ ≤ ENNReal.ofReal t + A.indicator (fun y ↦ ‖f y‖ₑ) y := by
        by_cases hy : y ∈ A
        · rw [indicator_of_mem hy]
          exact le_add_self
        · rw [indicator_of_notMem hy, add_zero, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (le_of_not_gt hy)
      change (⨍⁻ y in S, ‖f y‖ₑ ∂μ) ≤ _
      rw [setLAverage_eq, show μ S = μ (U k) from measure_smul _ _ _]
      calc
        (∫⁻ y in S, ‖f y‖ₑ ∂μ) / μ (U k) ≤
            (∫⁻ y in S, ENNReal.ofReal t + A.indicator (fun y ↦ ‖f y‖ₑ) y ∂μ) / μ (U k) :=
          ENNReal.div_le_div_right (lintegral_mono hpoint) _
        _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
            hνt.symm, show μ S = μ (U k) from measure_smul _ _ _, ENNReal.add_div,
            ENNReal.mul_div_cancel_right (hU.1 k).2.2.1.ne' (hU.1 k).2.2.2.ne]
    change ENNReal.ofReal (2 * t) < ⨆ k, ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ at hx
    obtain ⟨k, hk⟩ := lt_iSup_iff.mp hx
    have hlt := hk.trans_le (havg k)
    have hsum : ENNReal.ofReal (2 * t) = ENNReal.ofReal t + ENNReal.ofReal t := by
      rw [two_mul, ENNReal.ofReal_add ht.le ht.le]
    rw [hsum, ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top] at hlt
    exact hlt.trans_le (le_iSup (fun j ↦ νt (x • U j) / μ (U j)) k)
  have hBU : μ (K * U 0) < ∞ := (measure_mono hKL).trans_lt hL.measure_lt_top
  refine (measure_mono hsub).trans ((dSequenceMeasureMaximal_weak hU hBorel hC hbound
    hK.isClosed.measurableSet.nullMeasurableSet hBU ht).trans ?_)
  exact mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ A))

/-- Paper: Theorem A.5.3.6, p. 702. A truncation at level `t` controls the
maximal function above `3 * t` on a compact set by the weighted mass of the input
above `t` on the compact enlargement.
Deviation: This helper for the moment estimates uses Borel inputs and bounds the level
`3 * t` with cutoff `t`. The proof on p. 703 bounds level `t > 2` with cutoff `t / 2`. -/
private theorem dSequenceMaximal_tail_bound [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hBorel : ∀ k, MeasurableSet (U k)) (hcompact : IsCompact (closure (U 0)))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {K : Set G} (hK : IsCompact K) {f : G → ℂ} (hfm : Measurable f)
    (hf : IntegrableOn f (K * closure (U 0)) μ) {t : ℝ} (ht : 0 < t) :
    let ν := (μ.restrict (K * closure (U 0))).withDensity (fun x ↦ ‖f x‖ₑ)
    μ (K ∩ {x | ENNReal.ofReal (3 * t) < dSequenceMaximal μ U f x}) ≤
      ENNReal.ofReal (C / t) * ν {x | t < ‖f x‖} := by
  have htail := dSequenceMaximal_tail_bound_on hU hBorel hC hbound hK (hK.mul hcompact)
    (Set.mul_subset_mul Subset.rfl subset_closure) hfm hf ht
  refine (measure_mono ?_).trans htail
  exact fun _ hx ↦ ⟨hx.1, (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hx.2⟩

/-- Haar-almost-everywhere changes to the input and the averaging sets preserve
every translated absolute average and hence the maximal function. -/
private theorem dSequenceMaximal_congr_ae [μ.IsHaarMeasure] {V : ℕ → Set G} {f g : G → ℂ}
    (hUV : ∀ k, U k =ᵐ[μ] V k) (hfg : f =ᵐ[μ] g) :
    dSequenceMaximal μ U f = dSequenceMaximal μ V g := by
  funext x
  unfold dSequenceMaximal
  congr 1
  funext k
  have htranslate := (smul_set_ae_eq x).mpr (hUV k)
  have hnorm : (fun y ↦ ‖f y‖ₑ) =ᵐ[μ.restrict (x • U k)] (fun y ↦ ‖g y‖ₑ) :=
    ae_restrict_of_ae (hfg.fun_comp (fun z : ℂ ↦ ‖z‖ₑ))
  rw [setLAverage_eq, setLAverage_eq, lintegral_congr_ae hnorm,
    Measure.restrict_congr_set htranslate, measure_congr htranslate]

-- The extended integral estimate also holds when the logarithmic moment is infinite.
set_option linter.unusedVariables false in
/-- Paper: (A.5.3.11), p. 703. The integral of the maximal function on a compact
set is bounded by twice its Haar mass plus the logarithmic moment on its compact enlargement. -/
theorem dSequenceMaximal_integral_le_log [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0))) (hC : 0 < C)
    (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {f : G → ℂ} (hf : LocallyIntegrable f μ)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * max (Real.log ‖f x‖) 0) μ)
    {K : Set G} (hK : IsCompact K) :
    (∫⁻ x in K, dSequenceMaximal μ U f x ∂μ) ≤ 2 * μ K + ENNReal.ofReal (2 * C) *
      ∫⁻ x in K * closure (U 0), ENNReal.ofReal (‖f x‖ * max (Real.log ‖f x‖) 0) ∂μ := by
  obtain ⟨V, hV, hVm, hVU, hVae, _⟩ := exists_borel_dSequence hU
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable.aemeasurable
  have hfglog : (fun x ↦ ENNReal.ofReal (‖f x‖ * max (Real.log ‖f x‖) 0))
      =ᵐ[μ.restrict (K * closure (U 0))]
      (fun x ↦ ENNReal.ofReal (‖g x‖ * max (Real.log ‖g x‖) 0)) :=
    ae_restrict_of_ae (hfg.fun_comp (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ * max (Real.log ‖z‖) 0)))
  rw [dSequenceMaximal_congr_ae (fun k ↦ (hVae k).symm) hfg, lintegral_congr_ae hfglog]
  have hVbound (k : ℕ) : μ (V k * (V k)⁻¹) < ENNReal.ofReal C * μ (V k) := by
    rw [measure_congr (hVae k)]
    exact (measure_mono (Set.mul_subset_mul (hVU k) (Set.inv_subset_inv.mpr (hVU k)))).trans_lt
      (hbound k)
  let L := K * closure (U 0)
  have hL : IsCompact L := hK.mul hcompact
  have hKL : K * V 0 ⊆ L := Set.mul_subset_mul Subset.rfl ((hVU 0).trans subset_closure)
  have hg := (hf.congr hfg).integrableOn_isCompact hL
  let ν := (μ.restrict L).withDensity (fun x ↦ ‖g x‖ₑ)
  let tail (x : G) := max (‖g x‖ - 1) 0
  let weight (t : ℝ) := (t + 1)⁻¹
  have hweight (b : ℝ) (hb : 0 < b) : IntervalIntegrable weight volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.le]
    refine (continuous_id.add continuous_const).continuousOn.inv₀ fun t ht ↦ ?_
    exact (show 0 < t + 1 by linarith [ht.1]).ne'
  have hweight_nonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ weight t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (by linarith [show 0 < t from ht])
  have hlog_eq (x : G) :
      (∫ t in 0..tail x, weight t) = max (Real.log ‖g x‖) 0 := by
    change (∫ t in 0..tail x, (t + 1)⁻¹) = _
    rw [intervalIntegral.integral_comp_add_right (f := fun t : ℝ ↦ t⁻¹), zero_add,
      integral_inv_of_pos zero_lt_one (by dsimp [tail]; positivity), div_one]
    rcases le_or_gt ‖g x‖ 1 with hx | hx
    · simp [tail, max_eq_right (sub_nonpos.mpr hx), max_eq_right (Real.log_nonpos (norm_nonneg _) hx)]
    · rw [max_eq_left (Real.log_nonneg hx.le)]
      have htail : tail x + 1 = ‖g x‖ := by
        dsimp [tail]
        rw [max_eq_left (sub_nonneg.mpr hx.le), sub_add_cancel]
      rw [htail]
  let J := ∫⁻ x in L, ENNReal.ofReal (‖g x‖ * max (Real.log ‖g x‖) 0) ∂μ
  have hJ :
      (∫⁻ t in Ioi (0 : ℝ), ν {x | t < tail x} * ENNReal.ofReal (weight t)) = J := by
    have htailm : Measurable tail := (hgm.norm.sub_const 1).max measurable_const
    rw [← lintegral_comp_eq_lintegral_meas_lt_mul ν (f := tail)
      (.of_forall fun x ↦ le_max_right _ _) htailm.aemeasurable hweight hweight_nonneg]
    simp_rw [hlog_eq]
    rw [lintegral_withDensity_eq_lintegral_mul _ hgm.eNorm (by fun_prop)]
    apply lintegral_congr
    intro x
    dsimp only [Pi.mul_apply]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  let M := dSequenceMaximal μ V g
  let Q (x : G) := M x / 2 - 1
  have hQ : Measurable Q := ((measurable_dSequenceMaximal_of_borel hVm g).div_const 2).sub_const 1
  have hQlayer : (∫⁻ x in K, Q x ∂μ) =
      ∫⁻ t in Ioi (0 : ℝ), μ.restrict K {x | ENNReal.ofReal t < Q x} := by
    simpa only [ENNReal.rpow_one, ENNReal.ofReal_one, sub_self, Real.rpow_zero, mul_one, one_mul]
      using lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul (μ.restrict K) hQ.aemeasurable
        (p := 1) zero_lt_one
  have hQbound : (∫⁻ x in K, Q x ∂μ) ≤ ENNReal.ofReal C * J := by
    rw [hQlayer, ← hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t (ht : 0 < t)
    have ht₁ : 0 < t + 1 := by positivity
    have hlevel : {x | ENNReal.ofReal t < Q x} = {x | ENNReal.ofReal (2 * (t + 1)) < M x} := by
      ext x
      change ENNReal.ofReal t < M x / 2 - 1 ↔ ENNReal.ofReal (2 * (t + 1)) < M x
      rw [(ENNReal.cancel_of_ne ENNReal.one_ne_top).lt_tsub_iff_right,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add ht.le zero_le_one,
        ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hQ), inter_comm, hlevel]
    calc
      _ ≤ ENNReal.ofReal (C / (t + 1)) * ν {x | t + 1 < ‖g x‖} :=
        dSequenceMaximal_tail_bound_on hV hVm hC hVbound hK hL hKL hgm hg ht₁
      _ = _ := by
        have heq : {x | t + 1 < ‖g x‖} = {x | t < tail x} := by
          ext x
          simp only [mem_ofPred_eq, tail, lt_max_iff, ht.not_gt, or_false]
          exact lt_sub_iff_add_lt.symm
        rw [heq, ENNReal.ofReal_div_of_pos ht₁, div_eq_mul_inv,
          show weight t = (t + 1)⁻¹ from rfl, ENNReal.ofReal_inv_of_pos ht₁]
        ac_rfl
  have hpoint (x : G) : M x ≤ 2 * (1 + Q x) := by
    calc
      M x = 2 * (M x / 2) := by
        rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
      _ ≤ _ := mul_le_mul' le_rfl (by rw [add_comm]; exact le_tsub_add)
  calc
    _ ≤ ∫⁻ x in K, 2 * (1 + Q x) ∂μ := lintegral_mono hpoint
    _ = 2 * (μ K + ∫⁻ x in K, Q x ∂μ) := by
      rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
        lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ ≤ 2 * (μ K + ENNReal.ofReal C * J) :=
      mul_le_mul' le_rfl (add_le_add_right hQbound _)
    _ = _ := by
      rw [mul_add, ← mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

/-- Paper: Theorem A.5.3.6, p. 702. If `|f| log⁺ |f|` is also locally
integrable, the extended-valued maximal function is locally integrable. -/
theorem dSequenceMaximal_locallyIntegrable [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0))) {f : G → ℂ} (hf : LocallyIntegrable f μ)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * max (Real.log ‖f x‖) 0) μ) :
    LocallyIntegrable (dSequenceMaximal μ U f) μ := by
  obtain ⟨V, hV, hVm, hVU, hVae, _⟩ := exists_borel_dSequence hU
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable.aemeasurable
  have hg := hf.congr hfg
  have hglog : LocallyIntegrable (fun x ↦ ‖g x‖ * max (Real.log ‖g x‖) 0) μ :=
    hlog.congr (hfg.fun_comp fun z : ℂ ↦ ‖z‖ * max (Real.log ‖z‖) 0)
  have hmax : dSequenceMaximal μ U f = dSequenceMaximal μ V g := by
    funext x
    unfold dSequenceMaximal
    congr 1
    funext k
    have htranslate := (smul_set_ae_eq x).mpr (hVae k)
    have hfgk : f =ᵐ[μ.restrict (x • U k)] g := ae_mono Measure.restrict_le_self hfg
    have hnorm : (fun y ↦ ‖f y‖ₑ) =ᵐ[μ.restrict (x • U k)] (fun y ↦ ‖g y‖ₑ) :=
      hfgk.fun_comp (fun z : ℂ ↦ ‖z‖ₑ)
    rw [setLAverage_eq, setLAverage_eq, Measure.restrict_congr_set htranslate,
      measure_congr htranslate, lintegral_congr_ae hnorm]
  have hVcompact : IsCompact (closure (V 0)) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono (hVU 0))
  obtain ⟨C, hC, hbound⟩ := IsDSequence.exists_doubling_bound hV
  rw [hmax, locallyIntegrable_iff]
  intro K hK
  let M := dSequenceMaximal μ V g
  have hM : Measurable M := measurable_dSequenceMaximal_of_borel hVm g
  refine ⟨hM.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in K, M x ∂μ) < ∞
  let L := K * closure (V 0)
  have hL : IsCompact L := hK.mul hVcompact
  let ν := (μ.restrict L).withDensity (fun x ↦ ‖g x‖ₑ)
  let tail (x : G) := max (‖g x‖ - 1) 0
  let weight (t : ℝ) := (t + 1)⁻¹
  have hweight (b : ℝ) (hb : 0 < b) : IntervalIntegrable weight volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.le]
    refine (continuous_id.add continuous_const).continuousOn.inv₀ fun t ht ↦ ?_
    exact (show 0 < t + 1 by linarith [ht.1]).ne'
  have hweight_nonneg : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ weight t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (by linarith [show 0 < t from ht])
  have hlog_eq (x : G) :
      (∫ t in 0..tail x, weight t) = max (Real.log ‖g x‖) 0 := by
    change (∫ t in 0..tail x, (t + 1)⁻¹) = _
    rw [intervalIntegral.integral_comp_add_right (f := fun t : ℝ ↦ t⁻¹), zero_add,
      integral_inv_of_pos zero_lt_one (by dsimp [tail]; positivity), div_one]
    rcases le_or_gt ‖g x‖ 1 with hx | hx
    · simp [tail, max_eq_right (sub_nonpos.mpr hx), max_eq_right (Real.log_nonpos (norm_nonneg _) hx)]
    · rw [max_eq_left (Real.log_nonneg hx.le)]
      have htail : tail x + 1 = ‖g x‖ := by
        dsimp [tail]
        rw [max_eq_left (sub_nonneg.mpr hx.le), sub_add_cancel]
      rw [htail]
  have htail_integral :
      (∫⁻ t in Ioi (0 : ℝ), ν {x | t < tail x} * ENNReal.ofReal (weight t)) < ∞ := by
    have htailm : Measurable tail := (hgm.norm.sub_const 1).max measurable_const
    rw [← lintegral_comp_eq_lintegral_meas_lt_mul ν (f := tail)
      (.of_forall fun x ↦ le_max_right _ _) htailm.aemeasurable hweight hweight_nonneg]
    simp_rw [hlog_eq]
    rw [lintegral_withDensity_eq_lintegral_mul _ hgm.eNorm (by fun_prop)]
    have hfin := (hglog.integrableOn_isCompact hL).hasFiniteIntegral
    change (∫⁻ x in L, ‖‖g x‖ * max (Real.log ‖g x‖) 0‖ₑ ∂μ) < ∞ at hfin
    simpa only [Pi.mul_apply, eNorm_mul, eNorm_norm, Real.eNorm_eq_ofReal (le_max_right _ _)]
      using hfin
  -- Subtracting one from the scaled maximal function leaves the small levels
  -- bounded by a constant and lets the weighted layer-cake formula start at zero.
  let Q (x : G) := M x / 4 - 1
  have hQ : Measurable Q := (hM.div_const 4).sub_const 1
  have hQfin : (∫⁻ x in K, Q x ∂μ) < ∞ := by
    rw [lintegral_eq_lintegral_measure_ofReal_le _ hQ.aemeasurable]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal C * (ν {x | t < tail x} * ENNReal.ofReal (weight t)) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        have ht₀ : 0 < t := ht
        have ht₁ : 0 < t + 1 := by positivity
        rw [Measure.restrict_apply (measurableSet_le measurable_const hQ), inter_comm]
        calc
          _ ≤ μ (K ∩ {x | ENNReal.ofReal (3 * (t + 1)) < M x}) := by
            apply measure_mono
            rintro x ⟨hxK, hx⟩
            refine ⟨hxK, ?_⟩
            have hx' : ENNReal.ofReal t ≤ M x / 4 - 1 := hx
            have hxpos : 1 ≤ M x / 4 := by
              by_contra! h
              rw [tsub_eq_zero_of_le h.le] at hx'
              exact (ENNReal.ofReal_pos.mpr ht₀).not_ge hx'
            have hx4 : ENNReal.ofReal (t + 1) ≤ M x / 4 := by
              rw [ENNReal.ofReal_add ht₀.le zero_le_one, ENNReal.ofReal_one,
                ← tsub_add_cancel_of_le hxpos]
              exact add_le_add_left hx' _
            have hprod := (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mp hx4
            have hscale : ENNReal.ofReal (4 * (t + 1)) ≤ M x := by
              rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat, mul_comm]
              exact hprod
            exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
              (by linarith : 3 * (t + 1) < 4 * (t + 1))).trans_le hscale
          _ ≤ ENNReal.ofReal (C / (t + 1)) * ν {x | t + 1 < ‖g x‖} :=
            dSequenceMaximal_tail_bound hV hVm hVcompact hC hbound hK hgm
              (hg.integrableOn_isCompact hL) ht₁
          _ = _ := by
            have heq : {x | t + 1 < ‖g x‖} = {x | t < tail x} := by
              ext x
              simp only [mem_ofPred_eq, tail, lt_max_iff, ht₀.not_gt, or_false]
              exact lt_sub_iff_add_lt.symm
            rw [heq, ENNReal.ofReal_div_of_pos ht₁, div_eq_mul_inv,
              show weight t = (t + 1)⁻¹ from rfl, ENNReal.ofReal_inv_of_pos ht₁]
            ac_rfl
      _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail_integral
  have hpoint (x : G) : M x ≤ 4 * (Q x + 1) := by
    calc
      M x = 4 * (M x / 4) := by
        rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
      _ ≤ _ := mul_le_mul' le_rfl le_tsub_add
  calc
    _ ≤ ∫⁻ x in K, 4 * (Q x + 1) ∂μ := lintegral_mono hpoint
    _ < ∞ := by
      rw [lintegral_const_mul _ (hQ.add_const 1), lintegral_add_right _ measurable_const,
        lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hQfin, hK.measure_lt_top⟩)

/-- Paper: Theorem A.5.3.6, p. 702. The maximal function of every locally
integrable input is finite almost everywhere. -/
theorem ae_dSequenceMaximal_lt_top [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0))) {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, dSequenceMaximal μ U f x < ∞ := by
  obtain ⟨V, hV, hVm, hVU, hVae, _⟩ := exists_borel_dSequence hU
  obtain ⟨g, _, hfg⟩ := hf.aestronglyMeasurable.aemeasurable
  have hVcompact : IsCompact (closure (V 0)) :=
    hcompact.of_isClosed_subset isClosed_closure (closure_mono (hVU 0))
  rw [dSequenceMaximal_congr_ae (fun k ↦ (hVae k).symm) hfg]
  suffices h : ∀ᵐ x ∂μ.restrict (⋃ n, compactCovering G n), dSequenceMaximal μ V g x < ∞ by
    simpa only [iUnion_compactCovering, Measure.restrict_univ] using h
  rw [ae_restrict_iUnion_iff]
  intro n
  let K := compactCovering G n
  have hK : IsCompact K := isCompact_compactCovering G n
  let L := K * closure (V 0)
  have hL : IsCompact L := hK.mul hVcompact
  let ν := (μ.restrict L).withDensity (fun x ↦ ‖g x‖ₑ)
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity ((hf.congr hfg).integrableOn_isCompact hL).hasFiniteIntegral.ne
  have hae := ae_dSequenceMeasureMaximal_lt_top (ν := ν) hV hVm hVcompact
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hK.measurableSet] with x hx hxK
  have heq : dSequenceMaximal μ V g x = dSequenceMeasureMaximal μ ν V x := by
    unfold dSequenceMaximal dSequenceMeasureMaximal
    congr 1
    funext k
    have hSm : MeasurableSet (x • V k) := (hVm k).const_smul x
    have hSL : x • V k ⊆ L := by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mul_mem_mul hxK (subset_closure (hV.2.1 (Nat.zero_le _) hy))
    rw [setLAverage_eq, measure_smul, withDensity_apply _ hSm,
      Measure.restrict_restrict hSm, inter_eq_left.mpr hSL]
  exact heq ▸ hx

-- The covering estimate only needs finite mass of the enlargement.
set_option linter.unusedVariables false in
/-- Paper: Theorem A.5.3.6(1), p. 702. The mass of the strict level set on `B`
is bounded by the integral of `|f|` over the lower input level set in `B * U 0`,
with the factor in (A.5.3.9). -/
theorem dSequenceMaximal_weak_local [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0)))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {f : G → ℂ} (hf : LocallyIntegrable f μ) {B : Set G} (hB : NullMeasurableSet B μ)
    (hBU : NullMeasurableSet (B * U 0) μ) (hfin : μ (B * U 0) < ∞)
    {α δ : ℝ} (hα : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    μ (B ∩ {x | ENNReal.ofReal α < dSequenceMaximal μ U f x}) ≤
      ENNReal.ofReal (C / ((1 - δ) * α)) *
        ∫⁻ x in (B * U 0) ∩ {x | δ * α < ‖f x‖},
          ‖f x‖ₑ ∂μ := by
  let t := δ * α
  let a := (1 - δ) * α
  let A : Set G := {x | t < ‖f x‖}
  let w := A.indicator (fun x ↦ ‖f x‖ₑ)
  let ν := μ.withDensity w
  have ht : 0 ≤ t := mul_nonneg hδ₀.le hα.le
  have ha : 0 < a := mul_pos (sub_pos.mpr hδ₁) hα
  have hA : NullMeasurableSet A μ :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [withDensity_apply w hK.measurableSet]
    exact (lintegral_mono (indicator_le_self' (fun _ _ ↦ zero_le) (s := A))).trans_lt
      (hf.integrableOn_isCompact hK).hasFiniteIntegral⟩
  have hpoint (y : G) : ‖f y‖ₑ ≤ ENNReal.ofReal t + w y := by
    by_cases hy : y ∈ A
    · rw [show w y = ‖f y‖ₑ from indicator_of_mem hy _]
      exact le_add_self
    · exact (ofReal_norm (f y) ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt hy)).trans le_self_add
  have hcompare (x : G) :
      dSequenceMaximal μ U f x ≤ ENNReal.ofReal t + dSequenceMeasureMaximal μ ν U x := by
    refine iSup_le fun k ↦ le_trans ?_ (add_le_add le_rfl (le_iSup
      (fun j ↦ ν (x • U j) / μ (U j)) k))
    rw [setLAverage_eq, measure_smul]
    calc
      _ ≤ (∫⁻ y in x • U k, ENNReal.ofReal t + w y ∂μ) / μ (U k) :=
        ENNReal.div_le_div_right (lintegral_mono hpoint) _
      _ = _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          ← withDensity_apply₀ w ((hU.1 k).2.1.smul x), measure_smul, ENNReal.add_div,
          ENNReal.mul_div_cancel_right (hU.1 k).2.2.1.ne' (hU.1 k).2.2.2.ne]
  have hsum : ENNReal.ofReal t + ENNReal.ofReal a = ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_add ht ha.le]
    congr 1
    dsimp [t, a]
    ring
  let E := B ∩ {x | ENNReal.ofReal a < dSequenceMeasureMaximal μ ν U x}
  have hsub : B ∩ {x | ENNReal.ofReal α < dSequenceMaximal μ U f x} ⊆ E := by
    rintro x ⟨hxB, hx⟩
    have hlt := hx.trans_le (hcompare x)
    rw [← hsum] at hlt
    exact ⟨hxB, (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hlt⟩
  refine (measure_mono hsub).trans ((dSequenceMeasureMaximal_weak_null (ν := ν) hU
    hC hbound hB hfin ha).trans (mul_le_mul' le_rfl ?_))
  refine (measure_mono (Set.mul_subset_mul (show E ⊆ B from inter_subset_left)
    Subset.rfl)).trans_eq ?_
  rw [withDensity_apply₀ w hBU, lintegral_indicator₀ (hA.mono Measure.restrict_le_self),
    Measure.restrict_restrict₀ (hA.mono Measure.restrict_le_self), inter_comm]

/-- Paper: Theorem A.5.3.6(2), p. 702. The `p`-th moment on `B` of the maximal
function is bounded by the `p`-th moment of `|f|` on `B * U 0`, with the factor in (A.5.3.10). -/
theorem dSequenceMaximal_strong_local [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0)))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {f : G → ℂ} (hf : LocallyIntegrable f μ) {B : Set G} (hB : NullMeasurableSet B μ)
    (hBU : NullMeasurableSet (B * U 0) μ) (hfin : μ (B * U 0) < ∞)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ x in B, dSequenceMaximal μ U f x ^ p ∂μ) ≤
      ENNReal.ofReal (C * p ^ (p + 1) / (p - 1) ^ p) *
        ∫⁻ x in B * U 0, ‖f x‖ₑ ^ p ∂μ := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let q := p - 1
  have hq : 0 < q := sub_pos.mpr hp
  let d := p / q
  have hd : 0 < d := div_pos hp₀ hq
  let M (x : G) := dSequenceMaximal μ U f x / ENNReal.ofReal d
  have hM : AEMeasurable M μ := (dSequenceMaximal_aemeasurable hU hcompact hf).div_const _
  let ν := (μ.restrict (B * U 0)).withDensity (fun x ↦ ‖f x‖ₑ)
  let δ := q / p
  have hδ₀ : 0 < δ := div_pos hq hp₀
  have hδ₁ : δ < 1 := (div_lt_one hp₀).2 (by dsimp [q]; linarith)
  have htail (t : ℝ) (ht : 0 < t) :
      μ.restrict B {x | ENNReal.ofReal t < M x} ≤
        ENNReal.ofReal (C / (t / q)) * ν {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
    have hlevel : {x | ENNReal.ofReal t < M x} =
        {x | ENNReal.ofReal (t * d) < dSequenceMaximal μ U f x} := by
      ext x
      simp only [mem_ofPred_eq, M, ENNReal.lt_div_iff_mul_lt
        (Or.inl (ENNReal.ofReal_pos.mpr hd).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul ht.le]
    have hcut : δ * (t * d) = t := by
      dsimp [δ, d]
      field_simp [hp₀.ne', hq.ne']
    have hgap : (1 - δ) * (t * d) = t / q := by
      dsimp [δ, d, q]
      field_simp [sub_ne_zero.mpr hp.ne']
      ring
    have hnorm := hf.aestronglyMeasurable.norm.aemeasurable
    have hinput : {x | ENNReal.ofReal t < ‖f x‖ₑ} = {x | t < ‖f x‖} := by
      ext x
      simp only [mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    rw [hlevel, Measure.restrict_apply₀' hB, inter_comm, hinput,
      withDensity_apply₀ _ ((nullMeasurableSet_lt aemeasurable_const hnorm).mono
        Measure.restrict_le_self),
      Measure.restrict_restrict₀' hBU, inter_comm {x | t < ‖f x‖}]
    simpa only [hcut, hgap] using
      dSequenceMaximal_weak_local hU hcompact hC hbound hf hB hBU hfin (mul_pos ht hd) hδ₀ hδ₁
  have hfNorm := hf.aestronglyMeasurable.eNorm.mono_measure
    (μ := μ) (ν := μ.restrict (B * U 0)) Measure.restrict_le_self
  -- The density contributes one power of the norm to the `q`-th moment.
  have hweighted :
      ENNReal.ofReal q * (∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < ‖f x‖ₑ} *
        ENNReal.ofReal (t ^ (q - 1))) = ∫⁻ x in B * U 0, ‖f x‖ₑ ^ p ∂μ := by
    rw [← lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul ν
      (hfNorm.mono_ac (withDensity_absolutelyContinuous _ _)) hq,
      lintegral_withDensity_eq_lintegral_mul₀ hfNorm (hfNorm.pow_const _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply]
    calc
      ‖f x‖ₑ * ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (1 : ℝ) * ‖f x‖ₑ ^ q := by rw [ENNReal.rpow_one]
      _ = ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg 1 q zero_le_one hq.le, show 1 + q = p by dsimp [q]; ring]
  have hrescale (x : G) : dSequenceMaximal μ U f x ^ p =
      ENNReal.ofReal (d ^ p) * M x ^ p := by
    have heq : M x * ENNReal.ofReal d = dSequenceMaximal μ U f x :=
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top
    rw [← heq, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
      ← ENNReal.ofReal_rpow_of_nonneg hd.le hp₀.le, mul_comm]
  simp_rw [hrescale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul (μ.restrict B)
      (hM.mono_measure Measure.restrict_le_self) hp₀]
  calc
    _ ≤ ENNReal.ofReal (d ^ p) * (ENNReal.ofReal p *
          (ENNReal.ofReal C * (ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
            ν {x | ENNReal.ofReal t < ‖f x‖ₑ} * ENNReal.ofReal (t ^ (q - 1))))) := by
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)]
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have ht₀ : 0 < t := ht
      have hweight : ENNReal.ofReal (C / (t / q)) * ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal C * ENNReal.ofReal q * ENNReal.ofReal (t ^ (q - 1)) := by
        rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le hq.le),
          ← ENNReal.ofReal_mul (div_nonneg hC.le (div_nonneg ht₀.le hq.le))]
        congr 1
        change C / (t / q) * t ^ q = C * q * t ^ (q - 1)
        calc
          _ = C * q * (t ^ q / t) := by rw [div_div_eq_mul_div]; ring
          _ = _ := by rw [Real.rpow_sub ht₀ q 1, Real.rpow_one]
      calc
        _ ≤ (ENNReal.ofReal (C / (t / q)) * ν {x | ENNReal.ofReal t < ‖f x‖ₑ}) *
            ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul' (htail t ht₀) le_rfl
        _ = _ := by rw [mul_right_comm, hweight]; ac_rfl
    _ = _ := by
      rw [hweighted]
      have hconstant : d ^ p * (p * C) = C * p ^ (p + 1) / (p - 1) ^ p := by
        rw [show d = p / q from rfl, Real.div_rpow hp₀.le hq.le, Real.rpow_add hp₀,
          Real.rpow_one]
        change p ^ p / q ^ p * (p * C) = C * (p ^ p * p) / q ^ p
        ring
      rw [← hconstant, ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
        ENNReal.ofReal_mul hp₀.le]
      ac_rfl

/-- Paper: Theorem A.5.3.7(1), p. 704. The mass of the global strict level
set is bounded by the `L¹` norm times `C / α`. -/
theorem dSequenceMaximal_weak_global_of_covering [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    (hcompact : IsCompact (closure (U 0)))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {f : G → ℂ} (hf : Integrable f μ) {α : ℝ} (hα : 0 < α) :
    μ {x | ENNReal.ofReal α < dSequenceMaximal μ U f x} ≤
      ENNReal.ofReal (C / α) * eLpNorm f 1 μ := by
  let ν := μ.withDensity (fun y ↦ ‖f y‖ₑ)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hf.hasFiniteIntegral.ne
  have hν : ν univ = eLpNorm f 1 μ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  have hmax (x : G) : dSequenceMaximal μ U f x = dSequenceMeasureMaximal μ ν U x := by
    unfold dSequenceMaximal dSequenceMeasureMaximal
    congr 1
    funext k
    rw [setLAverage_eq, measure_smul, withDensity_apply₀ _ ((hU.1.1 k).2.1.smul x)]
  simp only [hmax]
  let E := {x | ENNReal.ofReal α < dSequenceMeasureMaximal μ ν U x}
  change μ E ≤ _
  have hweak : μ E ≤ ENNReal.ofReal (C / α) * ν univ := by
    have hmono : Monotone (fun n ↦ compactCovering G n ∩ E) :=
      fun _ _ hnm ↦ inter_subset_inter (compactCovering_subset G hnm) Subset.rfl
    have hcover : (⋃ n, compactCovering G n ∩ E) = E := by
      rw [← iUnion_inter, iUnion_compactCovering, univ_inter]
    rw [← hcover, hmono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    have hK := isCompact_compactCovering G n
    have hfin : μ (compactCovering G n * U 0) < ∞ :=
      (measure_mono (Set.mul_subset_mul Subset.rfl subset_closure)).trans_lt
        (hK.mul hcompact).measure_lt_top
    exact (dSequenceMeasureMaximal_weak_null (ν := ν) hU.1 hC hbound
      hK.isClosed.measurableSet.nullMeasurableSet hfin hα).trans
        (mul_le_mul' le_rfl (measure_mono (subset_univ _)))
  simpa only [hν] using hweak

/-- Paper: Theorem A.5.3.7(1), p. 704. The mass of the global strict level
set is bounded by the `L¹` norm times `2 * C / α`. -/
theorem dSequenceMaximal_weak_global [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    (hcompact : IsCompact (closure (U 0)))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {f : G → ℂ} (hf : Integrable f μ) {α : ℝ} (hα : 0 < α) :
    μ {x | ENNReal.ofReal α < dSequenceMaximal μ U f x} ≤
      ENNReal.ofReal (2 * C / α) * eLpNorm f 1 μ := by
  have hweak := dSequenceMaximal_weak_global_of_covering hU hcompact hC hbound hf hα
  refine hweak.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact div_le_div_of_nonneg_right (by linarith) hα.le

/-- Paper: Theorem A.5.3.7(2), p. 704. An `Lᵖ` input with `p > 1`
has an `Lᵖ` maximal function. -/
theorem dSequenceMaximal_memLp [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    (hcompact : IsCompact (closure (U 0)))
    {f : G → ℂ} {p : ℝ} (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (dSequenceMaximal μ U f) (ENNReal.ofReal p) μ := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hpne := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hpge : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨V, hV, hVm, hVU, hVae, _⟩ := exists_borel_dSequence hU.1
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable.aemeasurable
  have hg := hf.ae_eq hfg
  have hVcompact := hcompact.of_isClosed_subset isClosed_closure (closure_mono (hVU 0))
  obtain ⟨C, hC, hbound⟩ := IsDSequence.exists_doubling_bound hV
  have hmax : dSequenceMaximal μ U f = dSequenceMaximal μ V g := by
    funext x
    unfold dSequenceMaximal
    congr 1
    funext k
    have htranslate := (smul_set_ae_eq x).mpr (hVae k)
    have hnorm : (fun y ↦ ‖f y‖ₑ) =ᵐ[μ] (fun y ↦ ‖g y‖ₑ) :=
      hfg.fun_comp (fun z : ℂ ↦ ‖z‖ₑ)
    rw [setLAverage_eq, setLAverage_eq, Measure.restrict_congr_set htranslate,
      measure_congr htranslate, lintegral_congr_ae (ae_restrict_of_ae hnorm)]
  rw [hmax]
  have hmaxm := measurable_dSequenceMaximal_of_borel (μ := μ) hVm g
  apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpne ENNReal.ofReal_ne_top
    hmaxm.aestronglyMeasurable).mpr
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp₀.le]
  let M (x : G) := dSequenceMaximal μ V g x / 3
  have hM : Measurable M := hmaxm.div_const 3
  let ν := μ.withDensity (fun x ↦ ‖g x‖ₑ)
  -- Inner regularity extends the compact truncation estimate to each global level set.
  have htail (t : ℝ) (ht : 0 < t) :
      μ {x | ENNReal.ofReal t < M x} ≤ ENNReal.ofReal (C / t) *
        ν {x | ENNReal.ofReal t < ‖g x‖ₑ} := by
    have hlevel : {x | ENNReal.ofReal t < M x} =
        {x | ENNReal.ofReal (3 * t) < dSequenceMaximal μ V g x} := by
      ext x
      simp only [mem_ofPred_eq, M, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num : (3 : ℝ≥0∞) ≠ 0))
        (Or.inl ENNReal.ofNat_ne_top), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ENNReal.ofReal_ofNat, mul_comm (ENNReal.ofReal t) 3]
    rw [(measurableSet_lt measurable_const hM).measure_eq_iSup_isCompact μ]
    refine iSup_le fun K ↦ iSup_le fun hsub ↦ iSup_le fun hK ↦ ?_
    rw [hlevel] at hsub
    have htrunc := dSequenceMaximal_tail_bound hV hVm hVcompact hC hbound
      hK hgm ((hg.locallyIntegrable hpge).integrableOn_isCompact (hK.mul hVcompact)) ht
    rw [inter_eq_left.mpr hsub] at htrunc
    refine htrunc.trans (mul_le_mul' le_rfl ?_)
    have hcut : {x | ENNReal.ofReal t < ‖g x‖ₑ} = {x | t < ‖g x‖} := by
      ext x
      simp only [mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    rw [hcut]
    dsimp only [ν]
    rw [withDensity_apply _ (measurableSet_lt measurable_const hgm.norm),
      withDensity_apply _ (measurableSet_lt measurable_const hgm.norm)]
    exact lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl
  -- The weighted input tail has exponent p - 1 under the density ‖g‖.
  have hweighted :
      ENNReal.ofReal (p - 1) *
        (∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < ‖g x‖ₑ} *
          ENNReal.ofReal (t ^ (p - 2))) = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
    have h := lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul ν hgm.eNorm.aemeasurable hp₁
    rw [show p - 1 - 1 = p - 2 by ring] at h
    rw [← h, lintegral_withDensity_eq_lintegral_mul _ hgm.eNorm (hgm.eNorm.pow_const _)]
    refine lintegral_congr fun x ↦ ?_
    calc
      _ = ‖g x‖ₑ ^ (1 : ℝ) * ‖g x‖ₑ ^ (p - 1) := by
        rw [Pi.mul_apply, ENNReal.rpow_one]
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp₁.le,
          show 1 + (p - 1) = p by ring]
  have hgfin : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) < ∞ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hpne ENNReal.ofReal_ne_top hg.eLpNorm_lt_top
  have htailfin := ENNReal.lt_top_of_mul_ne_top_right (hweighted.trans_lt hgfin).ne
    (ENNReal.ofReal_pos.mpr hp₁).ne'
  have hMfin : (∫⁻ x, M x ^ p ∂μ) < ∞ := by
    rw [lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul μ hM.aemeasurable hp₀]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    calc
      _ ≤ ENNReal.ofReal C *
          ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < ‖g x‖ₑ} *
            ENNReal.ofReal (t ^ (p - 2)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
        have ht₀ : 0 < t := ht
        have hweight : ENNReal.ofReal (C / t) * ENNReal.ofReal (t ^ (p - 1)) =
            ENNReal.ofReal C * ENNReal.ofReal (t ^ (p - 2)) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hC.le ht₀.le), ← ENNReal.ofReal_mul hC.le,
            show p - 2 = p - 1 - 1 by ring, Real.rpow_sub ht₀ (p - 1) 1, Real.rpow_one]
          congr 1
          simp only [div_eq_mul_inv]
          ac_rfl
        calc
          _ ≤ (ENNReal.ofReal (C / t) * ν {x | ENNReal.ofReal t < ‖g x‖ₑ}) *
              ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul' (htail t ht₀) le_rfl
          _ = _ := by rw [mul_right_comm, hweight, mul_right_comm, mul_assoc]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htailfin
  have hscale (x : G) : dSequenceMaximal μ V g x ^ p = (3 : ℝ≥0∞) ^ p * M x ^ p := by
    dsimp only [M]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, mul_comm (3 : ℝ≥0∞),
      ENNReal.div_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]
  simp_rw [hscale]
  rw [lintegral_const_mul _ (hM.pow_const p)]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp₀.le ENNReal.ofNat_ne_top) hMfin

/-- Paper: (A.5.3.15), p. 704. Above level `t + a`, the global maximal
function is controlled by the weighted mass of the part of the input above `t`.
Deviation: This global variant is used in the proof of the global moment bound. -/
private theorem dSequenceMaximal_weak_truncation [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (hcompact : IsCompact (closure (U 0)))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {f : G → ℂ} (hf : LocallyIntegrable f μ) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) :
    μ {x | ENNReal.ofReal (t + a) < dSequenceMaximal μ U f x} ≤
      ENNReal.ofReal (C / a) *
        (μ.withDensity (fun x ↦ ‖f x‖ₑ)) {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
  let A : Set G := {x | ENNReal.ofReal t < ‖f x‖ₑ}
  let w := A.indicator (fun x ↦ ‖f x‖ₑ)
  let ν := μ.withDensity w
  have hA : NullMeasurableSet A μ :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.eNorm
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [withDensity_apply w hK.isClosed.measurableSet]
    exact (lintegral_mono (indicator_le_self' (fun _ _ ↦ zero_le) (s := A))).trans_lt
      (hf.integrableOn_isCompact hK).hasFiniteIntegral⟩
  have hpoint (y : G) : ‖f y‖ₑ ≤ ENNReal.ofReal t + w y := by
    by_cases hy : y ∈ A
    · rw [show w y = ‖f y‖ₑ from indicator_of_mem hy _]
      exact le_add_self
    · exact (le_of_not_gt hy).trans le_self_add
  have hcompare (x : G) :
      dSequenceMaximal μ U f x ≤ ENNReal.ofReal t + dSequenceMeasureMaximal μ ν U x := by
    have havg (k : ℕ) : (⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ) ≤
        ENNReal.ofReal t + ν (x • U k) / μ (U k) := by
      rw [setLAverage_eq, measure_smul]
      calc
        _ ≤ (∫⁻ y in x • U k, ENNReal.ofReal t + w y ∂μ) / μ (U k) :=
          ENNReal.div_le_div_right (lintegral_mono hpoint) _
        _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            ← withDensity_apply₀ w ((hU.1 k).2.1.smul x), measure_smul, ENNReal.add_div,
            ENNReal.mul_div_cancel_right (hU.1 k).2.2.1.ne' (hU.1 k).2.2.2.ne]
    exact iSup_le fun k ↦ (havg k).trans
      (add_le_add le_rfl (le_iSup (fun j ↦ ν (x • U j) / μ (U j)) k))
  let E : Set G := {x | ENNReal.ofReal a < dSequenceMeasureMaximal μ ν U x}
  have hsub : {x | ENNReal.ofReal (t + a) < dSequenceMaximal μ U f x} ⊆ E := by
    intro x hx
    have hlt := hx.trans_le (hcompare x)
    rw [ENNReal.ofReal_add ht ha.le] at hlt
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hlt
  refine (measure_mono hsub).trans ?_
  have hmass : ν univ = (μ.withDensity (fun x ↦ ‖f x‖ₑ)) A := by
    rw [withDensity_apply w MeasurableSet.univ, setLIntegral_univ, withDensity_apply₀ _ hA]
    exact lintegral_indicator₀ hA _
  rw [← hmass]
  have hmono : Monotone (fun n ↦ compactCovering G n ∩ E) :=
    fun _ _ hnm ↦ inter_subset_inter (compactCovering_subset G hnm) Subset.rfl
  have hcover : (⋃ n, compactCovering G n ∩ E) = E := by
    rw [← iUnion_inter, iUnion_compactCovering, univ_inter]
  rw [← hcover, hmono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  have hK := isCompact_compactCovering G n
  have hfin : μ (compactCovering G n * U 0) < ∞ :=
    (measure_mono (Set.mul_subset_mul Subset.rfl subset_closure)).trans_lt
      (hK.mul hcompact).measure_lt_top
  exact (dSequenceMeasureMaximal_weak_null (ν := ν) hU hC hbound
    hK.measurableSet.nullMeasurableSet hfin ha).trans
      (mul_le_mul' le_rfl (measure_mono (subset_univ _)))

/-- Paper: Theorem A.5.3.7(2), p. 704. On the entire group the `p`-th moment
of the maximal function is bounded by the `p`-th power of the `Lᵖ` norm times the printed factor. -/
theorem dSequenceMaximal_strong_global [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    (hcompact : IsCompact (closure (U 0)))
    (hC : 0 < C) (hbound : ∀ k, μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k))
    {f : G → ℂ} {p : ℝ} (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫⁻ x, dSequenceMaximal μ U f x ^ p ∂μ) ≤
      ENNReal.ofReal (C * p ^ (p + 1) / (p - 1) ^ p) *
        eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let q := p - 1
  have hq : 0 < q := sub_pos.mpr hp
  -- A cutoff at `t` for the scaled maximal function leaves a gap of `t / q`.
  let d := p / q
  have hd : 0 < d := div_pos hp₀ hq
  have hloc := hf.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)
  let M (x : G) := dSequenceMaximal μ U f x / ENNReal.ofReal d
  have hM : AEMeasurable M μ := (dSequenceMaximal_aemeasurable hU.1 hcompact hloc).div_const _
  let ν := μ.withDensity (fun x ↦ ‖f x‖ₑ)
  have htail (t : ℝ) (ht : 0 < t) :
      μ {x | ENNReal.ofReal t < M x} ≤
        ENNReal.ofReal (C / (t / q)) * ν {x | ENNReal.ofReal t < ‖f x‖ₑ} := by
    have hlevel : {x | ENNReal.ofReal t < M x} =
        {x | ENNReal.ofReal (t + t / q) < dSequenceMaximal μ U f x} := by
      have hscale : t * d = t + t / q := by
        dsimp [d, q]
        field_simp [sub_ne_zero.mpr hp.ne']
        ring
      ext x
      simp only [mem_ofPred_eq, M, ENNReal.lt_div_iff_mul_lt
        (Or.inl (ENNReal.ofReal_pos.mpr hd).ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul ht.le, hscale]
    rw [hlevel]
    exact dSequenceMaximal_weak_truncation hU.1 hcompact hC hbound hloc ht.le (div_pos ht hq)
  have hfNorm := hf.aestronglyMeasurable.eNorm
  -- The density contributes one power of the norm to the `q`-th moment.
  have hweighted :
      ENNReal.ofReal q * (∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < ‖f x‖ₑ} *
        ENNReal.ofReal (t ^ (q - 1))) = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [← lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul ν
      (hfNorm.mono_ac (withDensity_absolutelyContinuous _ _)) hq,
      lintegral_withDensity_eq_lintegral_mul₀ hfNorm (hfNorm.pow_const _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply]
    calc
      ‖f x‖ₑ * ‖f x‖ₑ ^ q = ‖f x‖ₑ ^ (1 : ℝ) * ‖f x‖ₑ ^ q := by rw [ENNReal.rpow_one]
      _ = ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg 1 q zero_le_one hq.le, show 1 + q = p by dsimp [q]; ring]
  have hrescale (x : G) : dSequenceMaximal μ U f x ^ p =
      ENNReal.ofReal (d ^ p) * M x ^ p := by
    have heq : M x * ENNReal.ofReal d = dSequenceMaximal μ U f x :=
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top
    rw [← heq, ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
      ← ENNReal.ofReal_rpow_of_nonneg hd.le hp₀.le, mul_comm]
  simp_rw [hrescale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_ennreal_rpow_eq_lintegral_meas_lt_mul μ hM hp₀]
  calc
    _ ≤ ENNReal.ofReal (d ^ p) * (ENNReal.ofReal p *
          (ENNReal.ofReal C * (ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
            ν {x | ENNReal.ofReal t < ‖f x‖ₑ} * ENNReal.ofReal (t ^ (q - 1))))) := by
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)]
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have ht₀ : 0 < t := ht
      have hweight : ENNReal.ofReal (C / (t / q)) * ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal C * ENNReal.ofReal q * ENNReal.ofReal (t ^ (q - 1)) := by
        rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le hq.le),
          ← ENNReal.ofReal_mul (div_nonneg hC.le (div_nonneg ht₀.le hq.le))]
        congr 1
        change C / (t / q) * t ^ q = C * q * t ^ (q - 1)
        calc
          _ = C * q * (t ^ q / t) := by rw [div_div_eq_mul_div]; ring
          _ = _ := by rw [Real.rpow_sub ht₀ q 1, Real.rpow_one]
      calc
        _ ≤ (ENNReal.ofReal (C / (t / q)) * ν {x | ENNReal.ofReal t < ‖f x‖ₑ}) *
            ENNReal.ofReal (t ^ (p - 1)) := mul_le_mul' (htail t ht₀) le_rfl
        _ = _ := by rw [mul_right_comm, hweight]; ac_rfl
    _ = _ := by
      rw [hweighted, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp₀,
        eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
          hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le]
      have hconstant : d ^ p * (p * C) = C * p ^ (p + 1) / (p - 1) ^ p := by
        rw [show d = p / q from rfl, Real.div_rpow hp₀.le hq.le, Real.rpow_add hp₀,
          Real.rpow_one]
        change p ^ p / q ^ p * (p * C) = C * (p ^ p * p) / q ^ p
        ring
      rw [← hconstant, ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _),
        ENNReal.ofReal_mul hp₀.le]
      ac_rfl

/-- Paper: (A.5.4.1), p. 705. Average a complex-valued function over the
left translate of a sequence member. Haar invariance equates the mass of the
translate used by the set average with the mass of the original member. -/
def dSequenceAverage (μ : Measure G) (V : Set G) (f : G → ℂ) (x : G) : ℂ :=
  ⨍ y in x • V, f y ∂μ

-- Retain the stated hypotheses; the proof needs only Haar invariance.
set_option linter.unusedSectionVars false in
/-- Paper: (A.5.4.1), p. 705. Averaging a constant over any sequence member
recovers the constant at every point. -/
theorem dSequenceAverage_const [μ.IsHaarMeasure] (hU : IsDSequence μ U)
    (c : ℂ) (k : ℕ) (x : G) : dSequenceAverage μ (U k) (fun _ ↦ c) x = c := by
  -- The translate `x • U k` has the positive finite mass of `U k` by Haar invariance.
  obtain ⟨-, -, hpos, hfin⟩ := hU.1 k
  rw [dSequenceAverage, setAverage_const] <;> rw [measure_smul]
  exacts [hpos.ne', hfin.ne]

/-- A fixed translate average of an integrable input is uniformly continuous. -/
private theorem uniformContinuous_dSequenceAverage_of_integrable [μ.IsHaarMeasure]
    {V : Set G} (hV : μ V < ∞) {f : G → ℂ} (hf : Integrable f μ) :
    letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    UniformContinuous (dSequenceAverage μ V f) := by
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  change UniformContinuous (dSequenceAverage μ V f)
  have : IsUniformGroup G := isUniformGroup_of_commGroup
  have hchange (g : G → ℂ) (x : G) :
      (∫ z in x • V, g z ∂μ) = ∫ z in V, g (x * z) ∂μ := by
    rw [← Set.image_smul (a := x) (t := V)]
    exact (measurePreserving_mul_left μ x).setIntegral_image_emb
      (MeasurableEquiv.mulLeft x).measurableEmbedding g V
  have hunif : UniformContinuous (fun x : G ↦ ∫ z in x • V, f z ∂μ) := by
    refine Metric.uniformity_basis_dist.tendsto_right_iff.mpr fun ε hε ↦ ?_
    obtain ⟨g, hgs, hfg, hgc, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le
      (show 0 < ε / 4 by positivity)
    have happ (x : G) : dist (∫ z in x • V, f z ∂μ) (∫ z in x • V, g z ∂μ) ≤ ε / 4 := by
      rw [dist_eq_norm, ← integral_sub hf.integrableOn hgi.integrableOn]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.sub hgi).norm).trans hfg)
    let δ := ε / (2 * (μ.real V + 1))
    have hδ : 0 < δ := div_pos hε (by have := measureReal_nonneg (μ := μ) (s := V); positivity)
    have hnear := Metric.uniformity_basis_dist.tendsto_right_iff.mp
      (hgs.uniformContinuous_of_continuous hgc) δ hδ
    rw [uniformity_eq_comap_mul_inv_nhds_one, eventually_comap] at hnear ⊢
    filter_upwards [hnear] with a ha p hp
    have hgg : dist (∫ z in p.1 • V, g z ∂μ) (∫ z in p.2 • V, g z ∂μ) < ε / 2 := by
      rw [hchange, hchange, dist_eq_norm]
      have hgi' (x : G) : Integrable (fun z ↦ g (x * z)) μ :=
        (measurePreserving_mul_left μ x).integrable_comp_of_integrable hgi
      rw [← integral_sub (hgi' p.1).integrableOn (hgi' p.2).integrableOn]
      refine (norm_setIntegral_le_of_norm_le_const (C := δ) hV (fun z _ ↦ ?_)).trans_lt ?_
      · rw [← dist_eq_norm]
        exact (ha (p.1 * z, p.2 * z) (by simpa [mul_inv_rev, mul_assoc] using hp)).le
      · have hmass : 0 < μ.real V + 1 := by
          have := measureReal_nonneg (μ := μ) (s := V)
          positivity
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (μ.real V + 1))]
        nlinarith
    change dist (∫ z in p.1 • V, f z ∂μ) (∫ z in p.2 • V, f z ∂μ) < ε
    refine (dist_triangle4 _ (∫ z in p.1 • V, g z ∂μ) (∫ z in p.2 • V, g z ∂μ) _).trans_lt ?_
    have hlast := happ p.2
    rw [dist_comm] at hlast
    linarith [happ p.1]
  have havg (x : G) : dSequenceAverage μ V f x =
      (μ.real V)⁻¹ • ∫ z in x • V, f z ∂μ := by
    rw [dSequenceAverage, setAverage_eq, Measure.real, measure_smul]
    rfl
  rw [funext havg]
  exact hunif.const_smul (μ.real V)⁻¹

/-- Paper: Theorem A.5.4.1(1), p. 705. Each fixed average of a locally integrable
function is continuous in its center. -/
theorem continuous_dSequenceAverage [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) (k : ℕ) :
    Continuous (dSequenceAverage μ (U k) f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  let L := K * closure (U k)
  have hL : IsCompact L := hK.mul (hU.1.isCompact_closure k)
  let g := L.indicator f
  have hg : Integrable g μ :=
    (hf.integrableOn_isCompact hL).integrable_indicator hL.measurableSet
  let : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have hc : Continuous (dSequenceAverage μ (U k) g) :=
    (uniformContinuous_dSequenceAverage_of_integrable (hU.1.1 k).2.2.2 hg).continuous
  have heq : dSequenceAverage μ (U k) g =ᶠ[𝓝 x] dSequenceAverage μ (U k) f := by
    filter_upwards [hxK] with y hy
    simp only [dSequenceAverage, setAverage_eq]
    rw [setIntegral_congr_fun₀ ((hU.1.1 k).2.1.smul y) (g := f) (fun z hz ↦ ?_)]
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
    exact indicator_of_mem (Set.mul_mem_mul hy (subset_closure hw)) _
  exact hc.continuousAt.congr heq

/-- Paper: Theorem A.5.4.1(1), p. 705. Each fixed average of a globally integrable
function is uniformly continuous for the group uniformity. -/
theorem uniformContinuous_dSequenceAverage [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : Integrable f μ) (k : ℕ) :
    letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    UniformContinuous (dSequenceAverage μ (U k) f) := by
  exact uniformContinuous_dSequenceAverage_of_integrable (hU.1.1 k).2.2.2 hf

/-- Paper: Theorem A.5.4.1(3), p. 705. A point is regular when the sequence of
averages at that point has a complex limit. -/
def dSequenceRegularSet (μ : Measure G) (U : ℕ → Set G) (f : G → ℂ) : Set G :=
  {x | ∃ l : ℂ, Tendsto (fun k ↦ dSequenceAverage μ (U k) f x) atTop (𝓝 l)}

/-- Paper: Theorem A.5.4.1(3), p. 705. Every point is regular for a constant
function. -/
theorem dSequenceRegularSet_const [μ.IsHaarMeasure] (hU : IsDSequence μ U) (c : ℂ) :
    dSequenceRegularSet μ U (fun _ ↦ c) = univ := by
  refine eq_univ_of_forall fun x ↦ ⟨c, ?_⟩
  simp only [dSequenceAverage_const hU, tendsto_const_nhds]

omit [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [SecondCountableTopology G] in
/-- Translates of a D′-sequence eventually lie in every neighborhood of their center. -/
private theorem eventually_dSequenceTranslate_subset (hU : IsDPrimeSequence μ U)
    {x : G} {W : Set G} (hW : W ∈ 𝓝 x) : ∀ᶠ k in atTop, x • U k ⊆ W := by
  have hpre : (fun y : G ↦ x * y) ⁻¹' W ∈ 𝓝 (1 : G) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨N, hN⟩ := hU.2 _ hpre
  filter_upwards [eventually_ge_atTop N] with k hk
  exact Set.smul_set_subset_iff.mpr fun _ hz ↦ hN (hU.1.2.1 hk hz)

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- The D′-sequence averages of an integrable continuous function tend to its value. -/
private theorem tendsto_dSequenceAverage_of_continuous [μ.IsHaarMeasure]
    (hU : IsDPrimeSequence μ U) {g : G → ℂ} (hg : Continuous g) (hgint : Integrable g μ)
    (x : G) : Tendsto (fun k ↦ dSequenceAverage μ (U k) g x) atTop (𝓝 (g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hW : g ⁻¹' Metric.ball (g x) (ε / 2) ∈ 𝓝 x :=
    hg.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [eventually_dSequenceTranslate_subset hU hW] with k hk
  let S := x • U k
  have h₀ : μ S ≠ 0 := by simpa only [S, measure_smul] using (hU.1.1 k).2.2.1.ne'
  have hfin : μ S ≠ ∞ := by simpa only [S, measure_smul] using (hU.1.1 k).2.2.2.ne
  have havg : (⨍ y in S, g y - g x ∂μ) = dSequenceAverage μ (U k) g x - g x := by
    simpa only [Pi.sub_apply, setAverage_const h₀ hfin, dSequenceAverage] using
      (setAverage_sub (s := S) hgint.integrableOn (integrableOn_const (C := g x) hfin))
  rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm, ← havg]
  calc
    ‖⨍ y in S, g y - g x ∂μ‖ₑ ≤ ⨍⁻ y in S, ‖g y - g x‖ₑ ∂μ := by
      rw [setAverage_eq', setLAverage_eq']
      exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ⨍⁻ _ in S, ENNReal.ofReal (ε / 2) ∂μ := by
      rw [setLAverage_eq', setLAverage_eq']
      apply lintegral_mono_ae
      have hS := (ae_restrict_mem₀ ((hU.1.1 k).2.1.smul x)).filter_mono
        (Measure.ae_smul_measure_le (μ S)⁻¹)
      filter_upwards [hS] with y hy
      have hy' : dist (g y) (g x) < ε / 2 := hk hy
      rw [← ofReal_norm, ← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal hy'.le
    _ < ENNReal.ofReal ε := by
      rw [setLAverage_const h₀ hfin, ENNReal.ofReal_lt_ofReal_iff hε]
      exact half_lt_self hε

/-- Continuous approximation and the weak maximal bound make the averages of an integrable
function Cauchy almost everywhere when the first D′-sequence member has compact closure. -/
private theorem ae_cauchySeq_dSequenceAverage_of_integrable [μ.IsHaarMeasure]
    (hU : IsDPrimeSequence μ U) (hcompact : IsCompact (closure (U 0)))
    {f : G → ℂ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, CauchySeq (fun k ↦ dSequenceAverage μ (U k) f x) := by
  obtain ⟨C, hC, hbound⟩ := IsDSequence.exists_doubling_bound hU.1
  have htail (t : ℝ) (ht : 0 < t) :
      ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
        dist (dSequenceAverage μ (U i) f x) (dSequenceAverage μ (U j) f x) < 6 * t := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    let c := ENNReal.ofReal (2 * C / t)
    have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hcfin : c ≠ ∞ := ENNReal.ofReal_ne_top
    have hδ : (ε : ℝ≥0∞) / c ≠ 0 := (ENNReal.div_pos (by exact_mod_cast hε.ne') hcfin).ne'
    obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_lintegral_sub_le hδ
    have herror := hf.sub hg
    have hweak := dSequenceMaximal_weak_global hU hcompact hC hbound
      herror ht
    rw [eLpNorm_one_eq_lintegral_eNorm herror.aestronglyMeasurable] at hweak
    refine (measure_mono ?_).trans (hweak.trans ?_)
    · intro x hx
      by_contra hxmax
      -- The maximal bound controls the error eventually, with room for the strict inequality.
      have hmax : dSequenceMaximal μ U (f - g) x < ENNReal.ofReal (2 * t) :=
        (le_of_not_gt hxmax).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith))
      have herr : ∀ᶠ k : ℕ in atTop, (⨍⁻ y in x • U k, ‖(f - g) y‖ₑ ∂μ) <
          ENNReal.ofReal (2 * t) := .of_forall fun k ↦ (le_iSup _ k).trans_lt hmax
      have hgavg := Metric.tendsto_nhds.mp
        (tendsto_dSequenceAverage_of_continuous hU g.continuous hg x) t ht
      have havg : ∀ᶠ k in atTop, dist (dSequenceAverage μ (U k) f x) (g x) < 3 * t := by
        filter_upwards [herr, hgavg] with k hk hgk
        have hb : ‖dSequenceAverage μ (U k) f x - dSequenceAverage μ (U k) g x‖ₑ ≤
            ⨍⁻ y in x • U k, ‖(f - g) y‖ₑ ∂μ := by
          simp only [dSequenceAverage, ← setAverage_sub hf.integrableOn hg.integrableOn]
          rw [setAverage_eq', setLAverage_eq']
          exact eNorm_integral_le_lintegral_eNorm _
        have hb' : dist (dSequenceAverage μ (U k) f x) (dSequenceAverage μ (U k) g x) <
            2 * t := by
          rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * t), ofReal_norm]
          exact hb.trans_lt hk
        exact (dist_triangle _ (dSequenceAverage μ (U k) g x) _).trans_lt (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.mp havg
      apply hx
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      have hj' := hN j hj
      rw [dist_comm] at hj'
      exact (dist_triangle _ (g x) _).trans_lt (by linarith [hN i hi])
    · change c * (∫⁻ x, ‖(f - g) x‖ₑ ∂μ) ≤ 0 + ↑ε
      rw [zero_add, ← ENNReal.mul_div_cancel hc₀ hcfin (b := (ε : ℝ≥0∞))]
      exact mul_le_mul' le_rfl hfg
  have hcount := ae_all_iff.mpr fun n : ℕ ↦ htail (1 / ((n : ℝ) + 1)) (by positivity)
  filter_upwards [hcount] with x hx
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 6 by positivity)
  obtain ⟨N, hN⟩ := hx n
  exact ⟨N, fun i hi j hj ↦ (hN i hi j hj).trans (by linarith)⟩

/-- Paper: Theorem A.5.4.1(2)–(3), p. 705. The complement of the regular set
is negligible, equivalently the averages converge almost everywhere. -/
theorem measure_compl_dSequenceRegularSet [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    μ (dSequenceRegularSet μ U f)ᶜ = 0 := by
  -- Start the sequence at a member with compact closure.
  obtain ⟨V, hV, hVnhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨N, hN⟩ := hU.2 V hVnhds
  let U' := fun k ↦ U (k + N)
  have hU' : IsDPrimeSequence μ U' := by
    refine ⟨hU.1.tail N, fun W hW ↦ ?_⟩
    obtain ⟨k, hk⟩ := hU.2 W hW
    exact ⟨k, (hU.1.2.1 (Nat.le_add_right k N)).trans hk⟩
  have hcompact : IsCompact (closure (U' 0)) := by
    apply hV.of_isClosed_subset isClosed_closure
    simpa only [U', Nat.zero_add] using closure_minimal hN hV.isClosed
  refine (measure_zero_of_locally_negligible (A := (dSequenceRegularSet μ U f)ᶜ) ?_).1
  intro x
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds x
  have hfK := (hf.integrableOn_isCompact hK).integrable_indicator hK.measurableSet
  have hconv := ae_cauchySeq_dSequenceAverage_of_integrable hU' hcompact hfK
  refine ⟨interior K, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hKnhds), ?_⟩
  have hregular : ∀ᵐ y ∂μ.restrict (interior K), y ∈ dSequenceRegularSet μ U f := by
    filter_upwards [hconv.filter_mono ae_restrict_le, ae_restrict_mem isOpen_interior.measurableSet]
      with y hy hyK
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hy
    refine ⟨l, (tendsto_add_atTop_iff_nat N).mp (hl.congr' ?_)⟩
    -- At an interior point, the translates eventually stay inside the cutoff.
    filter_upwards [eventually_dSequenceTranslate_subset hU'
      (mem_interior_iff_mem_nhds.mp hyK)] with k hk
    simp only [dSequenceAverage, setAverage_eq]
    rw [setIntegral_congr_fun₀ ((hU'.1.1 k).2.1.smul y)
      (fun _ hz ↦ indicator_of_mem (hk hz) _)]
  rwa [ae_iff, Measure.restrict_apply' isOpen_interior.measurableSet] at hregular

/-- For a Borel D′-sequence and a measurable, locally integrable function, almost every
point whose value is within `r` of `c` eventually has averages within `3 * r` of `c`. -/
private theorem ae_dSequenceAverage_close_of_borel [μ.IsHaarMeasure]
    (hU : IsDPrimeSequence μ U) (hBorel : ∀ k, MeasurableSet (U k))
    {f : G → ℂ} (hfm : Measurable f) (hf : LocallyIntegrable f μ) (c : ℂ)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂μ, ‖f x - c‖ ≤ r →
      ∀ᶠ k in atTop, ‖dSequenceAverage μ (U k) f x - c‖ < 3 * r := by
  let s : Set G := {x | ‖f x - c‖ ≤ r}
  let g : G → ℂ := sᶜ.indicator (fun y ↦ f y - c)
  let ν := μ.withDensity (fun y ↦ ‖g y‖ₑ)
  have hs : MeasurableSet s := measurableSet_le (hfm.sub_const c).norm measurable_const
  have hnorm (y : G) : ‖g y‖ₑ ≤ ‖f y - c‖ₑ := by
    by_cases hy : y ∈ s
    · simp [g, hy]
    · simp [g, hy]
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    exact (lintegral_mono hnorm).trans_lt
      ((hf.sub (locallyIntegrable_const c)).integrableOn_isCompact hK).hasFiniteIntegral⟩
  have hratio (x : G) (k : ℕ) :
      (⨍⁻ y in x • U k, ‖g y‖ₑ ∂μ) = ν (x • U k) / μ (U k) := by
    rw [setLAverage_eq, measure_smul, withDensity_apply _ ((hBorel k).const_smul x)]
  have hmax (x : G) : dSequenceUpperDerivative μ U g x = dSequenceMeasureUpperDerivative μ ν U x := by
    simp only [dSequenceUpperDerivative, dSequenceMeasureUpperDerivative, hratio]
  -- The truncation vanishes on s, so the compact maximal inequality makes its
  -- large maximal values a null set inside s.
  let E := s ∩ {x | ENNReal.ofReal r < dSequenceUpperDerivative μ U g x}
  have hE : MeasurableSet E := by
    simp only [E, hmax]
    exact hs.inter (measurableSet_lt measurable_const
      (measurable_dSequenceMeasureUpperDerivative (ν := ν) hU hBorel))
  have hnull : μ E = 0 := by
    rw [hE.measure_eq_iSup_isCompact μ]
    refine le_antisymm (iSup_le fun K ↦ iSup_le fun hsub ↦ iSup_le fun hK ↦ ?_) bot_le
    have hνK : ν K = 0 := by
      rw [withDensity_apply _ hK.isClosed.measurableSet]
      exact setLIntegral_eq_zero hK.isClosed.measurableSet fun y hy ↦ by
        simp [g, (hsub hy).1]
    obtain ⟨C, hC, hbound⟩ := IsDSequence.exists_doubling_bound hU.1
    have hweak := dSequenceMeasureUpperDerivative_weak_compact (ν := ν) hU hBorel hC
      hbound hK hr
    rw [hνK, mul_zero] at hweak
    have hKsub : K ⊆ K ∩ {y | ENNReal.ofReal r < dSequenceMeasureUpperDerivative μ ν U y} := by
      intro y hy
      refine ⟨hy, ?_⟩
      change ENNReal.ofReal r < dSequenceMeasureUpperDerivative μ ν U y
      rw [← hmax]
      exact (hsub hy).2
    exact (measure_mono hKsub).trans hweak
  have hae : ∀ᵐ x ∂μ, x ∉ E := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hnull
  filter_upwards [hae] with x hx hxs
  have hlim : dSequenceUpperDerivative μ U g x ≤ ENNReal.ofReal r :=
    le_of_not_gt fun h ↦ hx ⟨hxs, h⟩
  have hsmall : ∀ᶠ k in atTop, (⨍⁻ y in x • U k, ‖g y‖ₑ ∂μ) < ENNReal.ofReal (2 * r) :=
    eventually_lt_of_limsup_lt
      (hlim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  obtain ⟨W, hW, hWf⟩ := hf x
  obtain ⟨N, hN⟩ := hU.2 ((fun y : G ↦ x * y) ⁻¹' W) (by
    apply (continuous_const_mul x).continuousAt.preimage_mem_nhds
    simpa only [mul_one] using hW)
  filter_upwards [hsmall, eventually_ge_atTop N] with k hk hkN
  have hfk : IntegrableOn f (x • U k) μ := hWf.mono_set (by
    rintro _ ⟨y, hy, rfl⟩
    exact hN (hU.1.2.1 hkN hy))
  have hfin : μ (x • U k) ≠ ∞ := by rw [measure_smul]; exact (hU.1.1 k).2.2.2.ne
  have hpoint (y : G) : ‖f y - c‖ₑ ≤ ENNReal.ofReal r + ‖g y‖ₑ := by
    by_cases hy : y ∈ s
    · simpa [g, hy, ← ofReal_norm] using ENNReal.ofReal_le_ofReal (show ‖f y - c‖ ≤ r from hy)
    · simp [g, hy]
  have hsub :
      dSequenceAverage μ (U k) f x - c = ⨍ y in x • U k, (f y - c) ∂μ := by
    rw [setAverage_fun_sub hfk (integrableOn_const hfin)]
    exact congrArg (dSequenceAverage μ (U k) f x - ·) (dSequenceAverage_const hU.1 c k x).symm
  have hbound : ‖dSequenceAverage μ (U k) f x - c‖ₑ ≤
      ENNReal.ofReal r + (⨍⁻ y in x • U k, ‖g y‖ₑ ∂μ) := by
    calc
      _ ≤ ⨍⁻ y in x • U k, ‖f y - c‖ₑ ∂μ := by
        rw [hsub, setAverage_eq', setLAverage_eq']
        exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ⨍⁻ y in x • U k, ENNReal.ofReal r + ‖g y‖ₑ ∂μ :=
        lintegral_mono hpoint
      _ = _ := by
        rw [setLAverage_eq, setLAverage_eq, lintegral_add_left measurable_const, setLIntegral_const,
          measure_smul, ENNReal.add_div,
          ENNReal.mul_div_cancel_right (hU.1.1 k).2.2.1.ne' (hU.1.1 k).2.2.2.ne]
  have hlt := hbound.trans_lt ((ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).2 hk)
  rw [← ofReal_norm, ← ENNReal.ofReal_add hr.le (by positivity),
    show r + 2 * r = 3 * r by ring] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt

/-- Paper: Theorem A.5.4.1(3), p. 705. The averages tend to the value of the
function almost everywhere, which also gives the identity almost everywhere on the regular set. -/
theorem ae_tendsto_dSequenceAverage [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ dSequenceAverage μ (U k) f x) atTop (𝓝 (f x)) := by
  obtain ⟨V, hV, hVm, hVU, hVae, _⟩ := exists_borel_dSequence hU.1
  have hV' : IsDPrimeSequence μ V := ⟨hV, fun W hW ↦ by
    obtain ⟨k, hk⟩ := hU.2 W hW
    exact ⟨k, (hVU k).trans hk⟩⟩
  obtain ⟨g, hgm, hfg⟩ := hf.aestronglyMeasurable.aemeasurable
  have havg (x : G) (k : ℕ) : dSequenceAverage μ (U k) f x = dSequenceAverage μ (V k) g x := by
    rw [dSequenceAverage, dSequenceAverage, setAverage_congr ((smul_set_ae_eq x).mpr (hVae k).symm),
      setAverage_eq, setAverage_eq, integral_congr_ae (ae_restrict_of_ae hfg)]
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hae : ∀ᵐ x ∂μ, ∀ (n : ℕ) (q : ℚ), 0 < (q : ℝ) → ‖g x - c n‖ ≤ (q : ℝ) →
      ∀ᶠ k in atTop, ‖dSequenceAverage μ (V k) g x - c n‖ < 3 * (q : ℝ) := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q ↦ ?_
    by_cases hq : 0 < (q : ℝ)
    · exact (ae_dSequenceAverage_close_of_borel hV' hVm hgm (hf.congr hfg) (c n) hq).mono
        fun _ hx _ ↦ hx
    · exact Eventually.of_forall fun _ h ↦ (hq h).elim
  filter_upwards [hae, hfg] with x hx hxfg
  simp only [havg, hxfg]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨n, hn⟩ := hc.exists_dist_lt (g x) hq
  rw [dist_eq_norm] at hn
  filter_upwards [hx n q hq hn.le] with k hk
  refine (dist_triangle _ (c n) _).trans_lt ?_
  rw [dist_comm (c n), dist_eq_norm, dist_eq_norm]
  linarith

/-- Paper: Terminology A.5.4.1, p. 705. The smoothening at a regular point
is the complex limit of the sequence of averages. -/
def dSequenceSmoothening (μ : Measure G) (U : ℕ → Set G) (f : G → ℂ)
    (x : dSequenceRegularSet μ U f) : ℂ :=
  limUnder atTop (fun k ↦ dSequenceAverage μ (U k) f x)

/-- Paper: Terminology A.5.4.1, p. 705. A constant function smoothens to that
same constant on its regular set. -/
theorem dSequenceSmoothening_const [μ.IsHaarMeasure] (hU : IsDSequence μ U) (c : ℂ)
    (x : dSequenceRegularSet μ U (fun _ ↦ c)) :
    dSequenceSmoothening μ U (fun _ ↦ c) x = c := by
  simp only [dSequenceSmoothening, dSequenceAverage_const hU]
  exact tendsto_const_nhds.limUnder_eq

/-- Paper: Remark A.5.4.2, p. 705. Intersect the regular set with the domain where
the chosen representative is defined and finite. The function `f` supplies its total
extension for integration. Its values are specified on the conull domain `D`. -/
def dSequenceComparisonSet (μ : Measure G) (U : ℕ → Set G) (f : G → ℂ)
    (D : {s : Set G // s ∈ ae μ}) : Set G :=
  dSequenceRegularSet μ U f ∩ D.val

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
/-- Paper: Remark A.5.4.2, p. 705. For a representative defined everywhere, the
comparison set is the entire regular set. -/
theorem dSequenceComparisonSet_univ (μ : Measure G) (U : ℕ → Set G) (f : G → ℂ) :
    dSequenceComparisonSet μ U f ⟨univ, univ_mem⟩ = dSequenceRegularSet μ U f := inter_univ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [BorelSpace G] [SecondCountableTopology G] in
/-- The comparison set depends only on the values specified on the representative's domain. -/
theorem dSequenceComparisonSet_congr (μ : Measure G) (U : ℕ → Set G)
    (D : {s : Set G // s ∈ ae μ}) {f g : G → ℂ} (h : EqOn f g D.val) :
    dSequenceComparisonSet μ U f D = dSequenceComparisonSet μ U g D := by
  have hD : ∀ᵐ x ∂μ, x ∈ D.val := D.property
  have hfg : f =ᵐ[μ] g := hD.mono fun _ hx ↦ h hx
  have havg (k : ℕ) (x : G) : dSequenceAverage μ (U k) f x = dSequenceAverage μ (U k) g x := by
    simp only [dSequenceAverage, setAverage_eq, integral_congr_ae (ae_restrict_of_ae hfg)]
  simp only [dSequenceComparisonSet, dSequenceRegularSet, havg]

/-- Paper: Remark A.5.4.2, p. 705. For a constant representative with domain `D`,
the smoothening can be compared with its specified value at every point of `D`. -/
theorem dSequenceComparisonSet_const [μ.IsHaarMeasure] (hU : IsDSequence μ U) (c : ℂ)
    (D : {s : Set G // s ∈ ae μ}) :
    dSequenceComparisonSet μ U (fun _ ↦ c) D = D.val := by
  simp [dSequenceComparisonSet, dSequenceRegularSet_const hU]

/-- Paper: Remark A.5.4.2, p. 705. The representative equal to the reciprocal
square root of the absolute value on the punctured unit interval and zero elsewhere
has interval averages at zero tending to positive infinity. -/
theorem tendsto_centeredAverage_inv_sqrt_at_zero :
    let f : ℝ → ℝ := fun y ↦ if 0 < |y| ∧ |y| < 1 then (Real.sqrt |y|)⁻¹ else 0
    Tendsto (fun r : ℝ ↦ ⨍ y in Ioo (-r) r, f y) (𝓝[>] 0) atTop := by
  intro f
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
      exact Real.sqrt_pos.2 hr
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp hsqrt)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr₁
  have hr₀ : 0 < r := hr
  let S := Ioo (-r) r
  let g : ℝ → ℝ := fun y ↦ (Real.sqrt |y|)⁻¹
  have hab : -r < r := by linarith
  have hgi : IntervalIntegrable g volume (-r) r := by
    refine intervalIntegrable_of_even (fun y ↦ by simp [g]) fun t ht ↦ ?_
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ))
      (by norm_num : -1 < -(1 / 2 : ℝ))).congr_uIoo ?_
    rw [uIoo_of_lt ht]
    intro y hy
    change y ^ (-(1 / 2 : ℝ)) = (Real.sqrt |y|)⁻¹
    rw [abs_of_pos hy.1, Real.sqrt_eq_rpow, Real.rpow_neg hy.1.le]
  have hfg : EqOn f g S := by
    intro y hy
    by_cases hy₀ : y = 0
    · simp [hy₀, f, g]
    · exact ite_eq_left ⟨abs_pos.mpr hy₀, ((abs_lt.mpr hy : |y| < r)).trans hr₁⟩
  have hfi : IntegrableOn f S volume := by
    have hgS := hgi.1
    simp only [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc] at hgS
    exact hgS.congr ((ae_restrict_mem measurableSet_Ioo).mono fun _ hy ↦ (hfg hy).symm)
  have hfin : volume S ≠ ∞ := by simp [S, Real.volume_Ioo]
  have hpos : volume S ≠ 0 := by
    change volume (Ioo (-r) r) ≠ 0
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  change (Real.sqrt r)⁻¹ ≤ ⨍ y in S, f y
  rw [← setAverage_const hpos hfin ((Real.sqrt r)⁻¹), setAverage_eq, setAverage_eq, smul_eq_mul,
    smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (integrableOn_const hfin) hfi ?_)
    (inv_nonneg.mpr measureReal_nonneg)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))]
    with y hy hy₀
  rw [hfg hy]
  exact inv_anti₀ (Real.sqrt_pos.mpr (abs_pos.mpr hy₀))
    (Real.sqrt_le_sqrt (abs_lt.mpr hy).le)

/-- Paper: Remark A.5.4.2, p. 705. Almost everywhere on the comparison set, the
smoothening equals the chosen representative. -/
theorem ae_dSequenceSmoothening_eq [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) (D : {s : Set G // s ∈ ae μ}) :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ dSequenceComparisonSet μ U f D,
      dSequenceSmoothening μ U f ⟨x, hx.1⟩ = f x := by
  filter_upwards [ae_tendsto_dSequenceAverage hU hf] with x hx _
  exact hx.limUnder_eq

/-- Paper: Remark A.5.4.2, p. 705. For the chosen D′-sequence the normalized
mean absolute deviation from the value at the center tends to zero almost everywhere. -/
theorem ae_tendsto_dSequenceAverage_abs_sub [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq ℂ
  have hdist (n : ℕ) : ∀ᵐ x ∂μ, Tendsto
      (fun k ↦ ⨍⁻ y in x • U k, ‖f y - c n‖ₑ ∂μ) atTop (𝓝 ‖f x - c n‖ₑ) := by
    let g : G → ℂ := fun y ↦ (‖f y - c n‖ : ℂ)
    have hsub : LocallyIntegrable (fun y ↦ f y - c n) μ :=
      hf.sub (locallyIntegrable_const (c n))
    have hg : LocallyIntegrable g μ :=
      hsub.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hsub.aestronglyMeasurable.norm) (Eventually.of_forall fun y ↦ by simp [g])
    have havg (x : G) (k : ℕ) : ENNReal.ofReal (dSequenceAverage μ (U k) g x).re =
        ⨍⁻ y in x • U k, ‖f y - c n‖ₑ ∂μ := by
      have hcomp := (hU.1.isCompact_closure k).smul x
      have hi := (hsub.integrableOn_isCompact hcomp).mono_set (smul_set_mono subset_closure)
      simp only [dSequenceAverage, setAverage_eq', g, integral_complex_ofReal, Complex.ofReal_re]
      rw [← setAverage_eq', ofReal_setAverage hi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
        setLAverage_eq]
      simp only [ofReal_norm]
    filter_upwards [ae_tendsto_dSequenceAverage hU hg] with x hx
    have hcont := (ENNReal.continuous_ofReal.comp Complex.continuous_re).continuousAt (x := g x)
    simpa only [Function.comp_def, havg, g, Complex.ofReal_re, ofReal_norm] using
      hcont.tendsto.comp hx
  filter_upwards [ae_all_iff.mpr hdist] with x hx
  refine ENNReal.nhds_zero_basis.tendsto_right_iff.2 fun ε hε ↦ ?_
  obtain ⟨e, he₀, heε⟩ := exists_between hε
  have he_top := (heε.trans_le le_top).ne
  let δ := e.toReal / 2
  have hδ : 0 < δ := half_pos (ENNReal.toReal_pos he₀.ne' he_top)
  have hsum : ENNReal.ofReal δ + ENNReal.ofReal δ = e := by
    rw [← ENNReal.ofReal_add hδ.le hδ.le, show δ + δ = e.toReal by dsimp [δ]; ring,
      ENNReal.ofReal_toReal he_top]
  obtain ⟨n, hn⟩ := hc.exists_dist_lt (f x) hδ
  have hn' : ‖f x - c n‖ₑ < ENNReal.ofReal δ := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hδ, ← dist_eq_norm]
    exact hn
  filter_upwards [(tendsto_order.1 (hx n)).2 _ hn'] with k hk
  have hpoint (y : G) : ‖f y - f x‖ₑ ≤ ENNReal.ofReal δ + ‖f y - c n‖ₑ := by
    have htri := dist_triangle (f y) (c n) (f x)
    simp only [dist_eq_norm] at htri
    have h := ENNReal.ofReal_le_ofReal htri
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
      norm_sub_rev (c n) (f x), ofReal_norm, add_comm] at h
    exact h.trans (add_le_add hn'.le le_rfl)
  change (⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) < ε
  calc
    _ ≤ ⨍⁻ y in x • U k, ENNReal.ofReal δ + ‖f y - c n‖ₑ ∂μ :=
      setLAverage_mono_ae _ (Eventually.of_forall hpoint)
    _ = ENNReal.ofReal δ + (⨍⁻ y in x • U k, ‖f y - c n‖ₑ ∂μ) := by
      rw [setLAverage_eq, setLAverage_eq, lintegral_add_left measurable_const, setLIntegral_const,
        measure_smul, ENNReal.add_div,
        ENNReal.mul_div_cancel_right (hU.1.1 k).2.2.1.ne' (hU.1.1 k).2.2.2.ne]
    _ < e := hsum ▸ (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).2 hk
    _ < ε := heε

/-- Paper: Remark A.5.4.2, p. 705. Every symmetric interval centered at zero
has signed average zero for the sign function and absolute average one. -/
theorem centeredAverage_sign_at_zero {r : ℝ} (hr : 0 < r) :
    (⨍ y in Ioo (-r) r, Real.sign y) = 0 ∧ (⨍ y in Ioo (-r) r, |Real.sign y|) = 1 := by
  have hab : -r < r := by linarith
  constructor
  · have hneg := intervalIntegral.integral_comp_neg (a := -r) (b := r) Real.sign
    simp only [Real.sign_neg, intervalIntegral.integral_neg, neg_neg] at hneg
    have hzero : (∫ y in -r..r, Real.sign y) = 0 := by linarith
    rw [setAverage_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      hzero, smul_zero]
  · have hae : (fun y : ℝ ↦ |Real.sign y|) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
      filter_upwards [volume.ae_ne (0 : ℝ)] with y hy
      rcases lt_or_gt_of_ne hy with h | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_of_pos h]
    rw [setAverage_eq, integral_congr_ae (ae_restrict_of_ae hae), ← setAverage_eq]
    apply setAverage_const <;> rw [Real.volume_Ioo]
    · exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    · exact ENNReal.ofReal_ne_top

/-- The average of the product differs from the center value times the original
average by an error tending to zero, provided the absolute averages are eventually bounded. -/
private theorem tendsto_dSequenceAverage_mul_sub [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) (φ : CompactlySupportedContinuousMap G ℂ)
    {x : G} (habs : dSequenceUpperDerivative μ U f x < ∞) :
    Tendsto (fun k ↦ dSequenceAverage μ (U k) (fun y ↦ φ y * f y) x -
      φ x * dSequenceAverage μ (U k) f x) atTop (𝓝 0) := by
  obtain ⟨B, hB, hBfin⟩ := exists_between habs
  have hB₀ : 0 < B := bot_le.trans_lt hB
  have hBt : 0 < B.toReal := ENNReal.toReal_pos hB₀.ne' hBfin.ne
  have htail : ∀ᶠ k in atTop, (⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ) < B :=
    eventually_lt_of_limsup_lt hB
  have hprod : Integrable (fun y ↦ φ y * f y) μ :=
    hf.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let δ := ε / (2 * B.toReal)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hW : φ ⁻¹' Metric.ball (φ x) δ ∈ 𝓝 x :=
    φ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
  filter_upwards [htail, eventually_dSequenceTranslate_subset hU hW] with k hk hkW
  let S := x • U k
  have hS := (hU.1.1 k).2.1.smul x
  have hi : IntegrableOn f S μ :=
    (hf.integrableOn_isCompact ((hU.1.isCompact_closure k).smul x)).mono_set
      (smul_set_mono subset_closure)
  have herror : dSequenceAverage μ (U k) (fun y ↦ φ y * f y) x -
      φ x * dSequenceAverage μ (U k) f x = ⨍ y in S, (φ y - φ x) * f y ∂μ := by
    simp_rw [sub_mul]
    rw [setAverage_fun_sub hprod.integrableOn (hi.const_mul (φ x))]
    congr 1
    rw [dSequenceAverage, setAverage_eq', setAverage_eq', integral_const_mul]
  rw [dist_zero_right, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm, herror]
  calc
    _ ≤ ⨍⁻ y in S, ‖(φ y - φ x) * f y‖ₑ ∂μ := by
      rw [setAverage_eq', setLAverage_eq']
      exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ⨍⁻ y in S, ENNReal.ofReal δ * ‖f y‖ₑ ∂μ := by
      rw [setLAverage_eq', setLAverage_eq']
      apply lintegral_mono_ae
      filter_upwards [(ae_restrict_mem₀ hS).filter_mono (Measure.ae_smul_measure_le (μ S)⁻¹)]
        with y hy
      have hdist : dist (φ y) (φ x) < δ := hkW hy
      rw [eNorm_mul, ← ofReal_norm (φ y - φ x), ← dist_eq_norm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hdist.le) le_rfl
    _ = ENNReal.ofReal δ * (⨍⁻ y in S, ‖f y‖ₑ ∂μ) := by
      simp only [setLAverage_eq']
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal δ * B := mul_le_mul' le_rfl hk.le
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_toReal hBfin.ne, ← ENNReal.ofReal_mul hδ.le,
        show δ * B.toReal = ε / 2 by dsimp [δ]; field_simp,
        ENNReal.ofReal_lt_ofReal_iff hε]
      exact half_lt_self hε

/-- Paper: Corollary A.5.4.3, p. 709. At a point of convergence with finite upper
limit of the absolute averages, multiplication by a compactly supported continuous
function multiplies the limit by its value at the center. -/
theorem tendsto_dSequenceAverage_mul [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) (φ : CompactlySupportedContinuousMap G ℂ)
    {x : G} {l : ℂ} (hl : Tendsto (fun k ↦ dSequenceAverage μ (U k) f x) atTop (𝓝 l))
    (habs : dSequenceUpperDerivative μ U f x < ∞) :
    Tendsto (fun k ↦ dSequenceAverage μ (U k) (fun y ↦ φ y * f y) x) atTop (𝓝 (φ x * l)) := by
  have herror := tendsto_dSequenceAverage_mul_sub hU hf φ habs
  have hprod := herror.add (tendsto_const_nhds.mul hl : Tendsto
    (fun k ↦ φ x * dSequenceAverage μ (U k) f x) atTop (𝓝 (φ x * l)))
  simpa only [sub_add_cancel, zero_add] using hprod

/-- Paper: Corollary A.5.4.3, p. 709. Almost every center meets both pointwise
hypotheses of the multiplier identity. -/
theorem ae_dSequenceAverage_mul_hypotheses [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, x ∈ dSequenceRegularSet μ U f ∧ dSequenceUpperDerivative μ U f x < ∞ := by
  filter_upwards [ae_tendsto_dSequenceAverage hU hf,
    ae_dSequenceMaximal_lt_top hU.1 (hU.1.isCompact_closure 0) hf] with x hx hfin
  exact ⟨⟨f x, hx⟩, lt_of_le_of_lt limsup_le_iSup hfin⟩

/-- Paper: Corollary A.5.4.3, p. 709. With bounded absolute averages, convergence
of the product averages implies convergence of the original averages at a center
where the continuous multiplier is nonzero. -/
theorem mem_dSequenceRegularSet_of_mul [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) (φ : CompactlySupportedContinuousMap G ℂ)
    {x : G} (hφ : φ x ≠ 0) (habs : dSequenceUpperDerivative μ U f x < ∞)
    (hprod : x ∈ dSequenceRegularSet μ U (fun y ↦ φ y * f y)) :
    x ∈ dSequenceRegularSet μ U f := by
  obtain ⟨l, hl⟩ := hprod
  have herror := tendsto_dSequenceAverage_mul_sub hU hf φ habs
  have hscaled := hl.sub herror
  refine ⟨l / φ x, ?_⟩
  have hquot := hscaled.div_const (φ x)
  simpa only [sub_sub_cancel, sub_zero, mul_comm (φ x), mul_div_cancel_right₀ _ hφ] using hquot

/-- Paper: Corollary A.5.4.3, p. 709. If the continuous multiplier vanishes at the
center and the absolute averages have finite upper limit, the product averages tend to zero. -/
theorem tendsto_dSequenceAverage_mul_of_eq_zero [μ.IsHaarMeasure] (hU : IsDPrimeSequence μ U)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) (φ : CompactlySupportedContinuousMap G ℂ)
    {x : G} (hφ : φ x = 0) (habs : dSequenceUpperDerivative μ U f x < ∞) :
    Tendsto (fun k ↦ dSequenceAverage μ (U k) (fun y ↦ φ y * f y) x) atTop (𝓝 0) := by
  simpa only [hφ, zero_mul, sub_zero] using tendsto_dSequenceAverage_mul_sub hU hf φ habs

end RiemannMasullo
