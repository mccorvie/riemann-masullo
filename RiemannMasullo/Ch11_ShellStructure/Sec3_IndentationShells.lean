module

public import RiemannMasullo.Ch11_ShellStructure.Sec3
public import RiemannMasullo.Ch12_TraceGeometric.Sec2

/-! # Individual divisorial shell masses for normalized indentations -/

@[expose] public noncomputable section

namespace RiemannMasullo

open IsDedekindDomain MeasureTheory NumberField Set
open scoped Classical NNReal

section DiscreteShifts

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  (H : Subgroup G) [Countable H] [MeasurableSingletonClass H]
  {b : G → ℝ} (hb : IsIndentation H Measure.count b)

include hb

private theorem hasSum_indentation_sheets (x : G) :
    HasSum (fun r : H ↦ b ((r : G) * x)) 1 := by
  obtain ⟨hi, h1⟩ := hb.2.2.2 x
  have hs := (integrable_count_iff.mp hi).of_norm
  have ht : ∑' r : H, b ((r : G)⁻¹ * x) = 1 := by
    simpa [integral_countable hi] using h1
  apply (Equiv.inv H).hasSum_iff.mp
  simpa only [Function.comp_apply, Equiv.inv_apply, Subgroup.coe_inv] using ht ▸ hs.hasSum

/-- Reindex the two independent sheets by their relative shift and the translate
appearing in the definition of the overlap. -/
private theorem hasSum_indentation_overlap_mask (A : Set H) (x y : G) :
    HasSum (fun h : H ↦ A.indicator
        (fun h : H ↦ diagonalIndentationWeight H Measure.count b (x, (h : G) * y)) h)
      (∑' rs : H × H, if rs.2 / rs.1 ∈ A then b ((rs.1 : G) * x) * b ((rs.2 : G) * y) else 0) := by
  let raw (rs : H × H) :=
    if rs.2 / rs.1 ∈ A then b ((rs.1 : G) * x) * b ((rs.2 : G) * y) else 0
  let e : H × H ≃ H × H :=
    { toFun := fun p ↦ (p.2⁻¹, p.2⁻¹ * p.1)
      invFun := fun p ↦ (p.2 / p.1, p.1⁻¹)
      left_inv := fun p ↦ Prod.ext (mul_div_cancel_left _ _) (inv_inv _)
      right_inv := fun p ↦ Prod.ext (inv_inv _) (by simp) }
  have hprod := (hasSum_indentation_sheets H hb x).summable.mul_of_nonneg
    (hasSum_indentation_sheets H hb y).summable (fun _ ↦ hb.2.1 _) (fun _ ↦ hb.2.1 _)
  have hraw : Summable raw := by
    apply (hprod.indicator {rs : H × H | rs.2 / rs.1 ∈ A}).congr
    intro rs
    simp [raw, Set.indicator]
  have hpair := e.summable_iff.mpr hraw
  have htotal : ∑' p : H × H, raw p = ∑' (h : H) (r : H), raw (e (h, r)) :=
    (e.tsum_eq raw).symm.trans hpair.tsum_prod
  rw [show (∑' rs : H × H, if rs.2 / rs.1 ∈ A then _ else _) = ∑' rs, raw rs from rfl, htotal]
  apply hpair.prod.hasSum.congr_fun
  intro h
  by_cases ha : h ∈ A
  · rw [indicator_of_mem ha]
    let z := (h : G) * y
    have hx := (hb.2.2.2 x).1
    have hz := (hb.2.2.2 z).1
    have hi : Integrable (fun r : H ↦ b ((r : G)⁻¹ * x) * b ((r : G)⁻¹ * z)) Measure.count :=
      hx.mul_bdd hz.aestronglyMeasurable
        (ae_of_all _ fun r ↦ (integrable_count_iff.mp hz).le_tsum r fun _ _ ↦ norm_nonneg _)
    change (∫ r : H, b ((r : G)⁻¹ * x) * b ((r : G)⁻¹ * z) ∂Measure.count) = _
    rw [integral_countable hi]
    apply tsum_congr
    intro r
    simp [e, raw, ha, z, mul_assoc]
  · rw [indicator_of_notMem ha]
    simp [e, raw, ha]

/-- Summing a normalized two-point indentation weight over all translates of
the second input gives mass one for every pair. -/
theorem IsIndentation.hasSum_diagonalWeight (x y : G) :
    HasSum (fun h : H ↦ diagonalIndentationWeight H Measure.count b (x, (h : G) * y)) 1 := by
  have hall := hasSum_indentation_overlap_mask H hb univ x y
  have hx := hasSum_indentation_sheets H hb x
  have hy := hasSum_indentation_sheets H hb y
  have hp := hx.mul hy (hx.summable.mul_of_nonneg hy.summable (fun _ ↦ hb.2.1 _) (fun _ ↦ hb.2.1 _))
  simpa only [mem_univ, ↓reduceIte, indicator_univ, hp.tsum_eq, one_mul] using hall

section Mixture

variable {ι : Type*} [Fintype ι]

/-- Combine finitely many principal translates of an indentation with coefficients
depending only on the quotient class. -/
def translatedIndentationMixture (b : G → ℝ) (l : ι → H) (p : ι → (G ⧸ H) → ℝ)
    (y : G) : ℝ :=
  ∑ i, p i (QuotientGroup.mk' H y) * b (y / (l i : G))

/-- Paper: Definition 12.2.1.3, p. 506. A finite mixture of translated counting
indentations with continuous probability weights on the quotient is an indentation. -/
theorem isIndentation_translatedMixture [IsTopologicalGroup G] [T2Space (G ⧸ H)]
    (l : ι → H) (p : ι → (G ⧸ H) → ℝ) (hp : ∀ i, Continuous (p i))
    (hpos : ∀ i c, 0 ≤ p i c) (hone : ∀ c, ∑ i, p i c = 1) :
    IsIndentation H Measure.count (translatedIndentationMixture H b l p) := by
  classical
  let π := QuotientGroup.mk' H
  have hπ : Continuous π := QuotientGroup.continuous_mk
  have hl (i : ι) : π (l i : G) = 1 := (QuotientGroup.eq_one_iff _).mpr (l i).property
  refine ⟨continuous_finsetSum _ (fun i _ ↦ ((hp i).comp hπ).mul
    (hb.1.comp (continuous_id.div' continuous_const))), fun x ↦ Finset.sum_nonneg
      (fun i _ ↦ mul_nonneg (hpos i _) (hb.2.1 _)), ?_, ?_⟩
  · intro K hK
    let C := tsupport b ∩ π ⁻¹' (π '' K)
    have hC : IsCompact C := hb.2.2.1 K hK
    have hs : tsupport (translatedIndentationMixture H b l p) ⊆
        ⋃ i, (fun y : G ↦ y / (l i : G)) ⁻¹' tsupport b := by
      apply closure_minimal _ (isClosed_iUnion_of_finite fun i ↦
        (isClosed_tsupport b).preimage (continuous_id.div' continuous_const))
      intro y hy
      by_contra hn
      apply hy
      apply Finset.sum_eq_zero
      intro i _
      have h : y / (l i : G) ∉ tsupport b := fun h ↦ hn (mem_iUnion.mpr ⟨i, h⟩)
      simp [image_eq_zero_of_notMem_tsupport h]
    refine (isCompact_iUnion (fun i ↦ hC.image (continuous_mul_const (l i : G)))).of_isClosed_subset
      ((isClosed_tsupport _).inter ((hK.image hπ).isClosed.preimage hπ)) ?_
    rintro y ⟨hy, hq⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hy)
    refine mem_iUnion.mpr ⟨i, y / (l i : G), ⟨hi, ?_⟩, div_mul_cancel _ _⟩
    change π (y / (l i : G)) ∈ π '' K
    rw [map_div, hl, div_one]
    exact hq
  · intro x
    have he (h : H) : translatedIndentationMixture H b l p ((h : G)⁻¹ * x) =
        ∑ i, p i (π x) * b ((h : G)⁻¹ * (x / (l i : G))) := by
      have hh : π (h : G) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
      simp only [translatedIndentationMixture, ← mul_div_assoc, ← show π = QuotientGroup.mk' H from rfl,
        map_mul, map_inv, hh, inv_one, one_mul]
    simp only [he]
    have hi (i : ι) := (hb.2.2.2 (x / (l i : G))).1.const_mul (p i (π x))
    refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i), ?_⟩
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    simpa only [integral_const_mul, (hb.2.2.2 _).2, mul_one] using hone (π x)

/-- Paper: Theorem 11.3.2.1, p. 495, with (12.2.2.2), p. 508. For a finite
mixture supported on translates of a subgroup, the retained principal sum at
two distinct starting ideles pairs the probabilities of their respective classes.
The mask depends on the first representative and the relative label shift. -/
theorem hasSum_translatedMixture_cut_at_pair [IsTopologicalGroup G] [T2Space (G ⧸ H)]
    (K : Subgroup G) (hK : Function.support b ⊆ K) (l : ι → H)
    (p : ι → (G ⧸ H) → ℝ) (hp : ∀ i, Continuous (p i))
    (hpos : ∀ i c, 0 ≤ p i c) (hone : ∀ c, ∑ i, p i c = 1) (x y : G) :
    HasSum (fun h : H ↦ (K : Set G).indicator
      (fun z ↦ diagonalIndentationWeight H Measure.count
        (translatedIndentationMixture H b l p) (x, z)) ((h : G) * y))
      (∑ i, ∑ j, if (l j : G) / (l i : G) * x ∈ K then
        p i (QuotientGroup.mk' H x) * p j (QuotientGroup.mk' H y) else 0) := by
  classical
  let π := QuotientGroup.mk' H
  let a := fun (g : G) (i : ι) (r : H) ↦ p i (π g) * b ((r : G) * g / (l i : G))
  have ha (g : G) (i : ι) : HasSum (a g i) (p i (π g)) := by
    simpa only [a, mul_div_assoc, mul_one] using
      (hasSum_indentation_sheets H hb (g / (l i : G))).mul_left (p i (π g))
  have ha₀ (g : G) (i : ι) (r : H) : 0 ≤ a g i r := mul_nonneg (hpos _ _) (hb.2.1 _)
  let A : Set H := {h | (h : G) * y ∈ K}
  have pair (i j : ι) : HasSum
      (fun rs : H × H ↦ if rs.2 / rs.1 ∈ A then a x i rs.1 * a y j rs.2 else 0)
      (if (l j : G) / (l i : G) * x ∈ K then p i (π x) * p j (π y) else 0) := by
    have hm (r s : H) (hr : a x i r ≠ 0) (hs : a y j s ≠ 0) :
        s / r ∈ A ↔ (l j : G) / (l i : G) * x ∈ K := by
      have h₁ := hK (show (r : G) * x / (l i : G) ∈ Function.support b from
        (mul_ne_zero_iff.mp hr).2)
      have h₂ := hK (show (s : G) * y / (l j : G) ∈ Function.support b from
        (mul_ne_zero_iff.mp hs).2)
      have he : (s : G) / (r : G) * y =
          (((s : G) * y / (l j : G)) / ((r : G) * x / (l i : G))) *
            ((l j : G) / (l i : G) * x) := by
        simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      change (s : G) / (r : G) * y ∈ K ↔ _
      rw [he, K.mul_mem_cancel_left (K.div_mem h₂ h₁)]
    have he (r s : H) : (if s / r ∈ A then a x i r * a y j s else 0) =
        if (l j : G) / (l i : G) * x ∈ K then a x i r * a y j s else 0 := by
      by_cases hr : a x i r = 0
      · simp [hr]
      by_cases hs : a y j s = 0
      · simp [hs]
      simp only [hm r s hr hs]
    simp_rw [he]
    split_ifs
    · exact (ha x i).mul (ha y j) ((ha x i).summable.mul_of_nonneg (ha y j).summable (ha₀ x i) (ha₀ y j))
    · exact hasSum_zero
  have ht := hasSum_sum (s := Finset.univ) fun i _ ↦
    hasSum_sum (s := Finset.univ) fun j _ ↦ pair i j
  have hm := isIndentation_translatedMixture H hb l p hp hpos hone
  have hsum (g : G) (r : H) : translatedIndentationMixture H b l p ((r : G) * g) = ∑ i, a g i r := by
    have hr : π (r : G) = 1 := (QuotientGroup.eq_one_iff _).mpr r.property
    simp only [translatedIndentationMixture, ← show π = QuotientGroup.mk' H from rfl, map_mul, hr,
      one_mul, a]
  rw [← ht.tsum_eq]
  have hmask := hasSum_indentation_overlap_mask H hm A x y
  convert hmask using 1
  · funext h
    by_cases h' : (h : G) * y ∈ K <;> simp [A, h']
  · apply tsum_congr
    rintro ⟨r, s⟩
    by_cases h : s / r ∈ A <;> simp [h, hsum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm


/-- Paper: Proposition 12.2.2.2(2), (12.2.2.7), p. 508. Start with a normalized
indentation supported on a subgroup. For a finite mixture of its translates, the
retained skew-diagonal mass is a finite sum over the pairs of translate labels
whose relative shift brings the representative into the subgroup.
Reconstruction: the subgroup models the cut to the S-local idele stratum. -/
theorem hasSum_skewDiagonal_translatedMixture [IsTopologicalGroup G] [T2Space (G ⧸ H)]
    (K : Subgroup G) (hK : Function.support b ⊆ K) (l : ι → H)
    (p : ι → (G ⧸ H) → ℝ) (hp : ∀ i, Continuous (p i))
    (hpos : ∀ i c, 0 ≤ p i c) (hone : ∀ c, ∑ i, p i c = 1) (x : G) :
    HasSum (fun h : H ↦ (K : Set G).indicator
      (fun y ↦ diagonalIndentationWeight H Measure.count
        (translatedIndentationMixture H b l p) (x, y)) ((h : G) * x))
      (∑ i, ∑ j, if (l j : G) / (l i : G) * x ∈ K then
        p i (QuotientGroup.mk' H x) * p j (QuotientGroup.mk' H x) else 0) :=
  hasSum_translatedMixture_cut_at_pair H hb K hK l p hp hpos hone x x

/-- Paper: Proposition 12.2.2.2(2), (12.2.2.7), p. 508, used on p. 520.
For distinct cosets of the stage, a continuous profile on the quotient prescribes the
fraction of skew-diagonal mass lost at every stage representative, up to the factor
one minus the reciprocal of the number of cosets. A translation preserving the original
indentation and the profile also preserves the new indentation.
Reconstruction: this varies the normalized lift while fixing the stage. -/
theorem exists_indentation_skewDiagonal_cut_profile [IsTopologicalGroup G] [T2Space (G ⧸ H)]
    (K : Subgroup G) (hK : Function.support b ⊆ K) (l : ι → H) (i₀ : ι)
    (hsep : Pairwise fun i j ↦ (l j : G) / (l i : G) ∉ K)
    (f : (G ⧸ H) → ℝ) (hf : Continuous f) (hf₀ : ∀ c, 0 ≤ f c) (hf₁ : ∀ c, f c ≤ 1) :
    ∃ b' : G → ℝ, IsIndentation H Measure.count b' ∧
      (∀ L : Subgroup G, K ≤ L → (∀ i, (l i : G) ∈ L) → Function.support b' ⊆ L) ∧
      (∀ t : G, (∀ y, b (y * t) = b y) →
        (∀ c, f (c * QuotientGroup.mk' H t) = f c) → ∀ y, b' (y * t) = b' y) ∧
      ∀ x ∈ K, HasSum (fun h : H ↦ (K : Set G).indicator
        (fun y ↦ diagonalIndentationWeight H Measure.count b' (x, y)) ((h : G) * x))
        (1 - (1 - 1 / (Fintype.card ι : ℝ)) * f (QuotientGroup.mk' H x)) := by
  classical
  let π := QuotientGroup.mk' H
  let N : ℝ := Fintype.card ι
  have hn : 0 < N := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i₀⟩
  let z := fun c ↦ Real.sqrt (1 - f c)
  let a := fun c ↦ (1 - z c) / N
  let p := fun i c ↦ a c + if i = i₀ then z c else 0
  have hz (c) : z c ^ 2 = 1 - f c := Real.sq_sqrt (sub_nonneg.mpr (hf₁ c))
  have hz₀ (c) : 0 ≤ z c := Real.sqrt_nonneg _
  have ha₀ (c) : 0 ≤ a c := by
    apply div_nonneg _ hn.le
    nlinarith [hz c, hf₀ c, sq_nonneg (z c - 1)]
  have hp (i) : Continuous (p i) := by
    by_cases h : i = i₀ <;> simp only [p, h, ↓reduceIte, a, z] <;> fun_prop
  have hp₀ (i c) : 0 ≤ p i c := add_nonneg (ha₀ c) (by split_ifs <;> positivity)
  have hp₁ (c) : ∑ i, p i c = 1 := by
    simp [p, Finset.sum_add_distrib, nsmul_eq_mul, ← show N = (Fintype.card ι : ℝ) from rfl, a]
    field_simp
    ring
  refine ⟨_, isIndentation_translatedMixture H hb l p hp hp₀ hp₁, ?_, ?_, ?_⟩
  · intro L hKL hl y hy
    by_contra hn
    apply hy
    apply Finset.sum_eq_zero
    intro i _
    have h : b (y / (l i : G)) = 0 := by
      by_contra h
      exact hn (by simpa using L.mul_mem (hKL (hK h)) (hl i))
    simp [h]
  · intro t ht hft y
    have hfy : f (π y * π t) = f (π y) := hft (π y)
    have ep (i : ι) : p i (π (y * t)) = p i (π y) := by simp only [p, a, z, map_mul, hfy]
    unfold translatedIndentationMixture
    apply Finset.sum_congr rfl
    intro i _
    have ey : y * t / (l i : G) = y / (l i : G) * t := by simp [div_eq_mul_inv, mul_right_comm]
    rw [ey, ht, ep]
  · intro x hx
    have he (i j : ι) : (l j : G) / (l i : G) * x ∈ K ↔ j = i := by
      rw [K.mul_mem_cancel_right hx]
      by_cases h : j = i
      · simp [h]
      · simp [h, hsep (Ne.symm h)]
    have hm := hasSum_skewDiagonal_translatedMixture H hb K hK l p hp hp₀ hp₁ x
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
    convert hm using 1
    let c := π x
    have e (i : ι) : p i c * p i c =
        a c ^ 2 + if i = i₀ then 2 * a c * z c + z c ^ 2 else 0 := by
      by_cases h : i = i₀ <;> simp [p, h] <;> ring
    change 1 - (1 - 1 / N) * f c = ∑ i, p i c * p i c
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← show N = (Fintype.card ι : ℝ) from rfl]
    dsimp only [a]
    field_simp
    nlinarith [hz c, congrArg (fun u : ℝ ↦ N * u) (hz c)]

/-- Paper: (11.3.2.1), p. 495, with (12.2.2.2), p. 508. Two translates in
different cosets retain the dot product of their two class probability vectors
at the sampled pair. The same indentation works for every second representative. -/
theorem exists_indentation_two_sheet_cut_at_pair [IsTopologicalGroup G] [T2Space (G ⧸ H)]
    (K : Subgroup G) (hK : Function.support b ⊆ K) (g : H) (hg : (g : G) ∉ K)
    (f : (G ⧸ H) → ℝ) (hf : Continuous f) (hf₀ : ∀ c, 0 ≤ f c) (hf₁ : ∀ c, f c ≤ 1) :
    ∃ b' : G → ℝ, IsIndentation H Measure.count b' ∧
      (∀ t : G, (∀ y, b (y * t) = b y) →
        (∀ c, f (c * QuotientGroup.mk' H t) = f c) → ∀ y, b' (y * t) = b' y) ∧
      ∀ y, HasSum (fun h : H ↦ (K : Set G).indicator
        (fun z ↦ diagonalIndentationWeight H Measure.count b' (1, z)) ((h : G) * y))
        (f 1 * f (QuotientGroup.mk' H y) + (1 - f 1) * (1 - f (QuotientGroup.mk' H y))) := by
  classical
  let l : Bool → H := fun i ↦ if i then g else 1
  let p : Bool → (G ⧸ H) → ℝ := fun i c ↦ if i then 1 - f c else f c
  have hp (i) : Continuous (p i) := by
    cases i
    · exact hf
    · exact continuous_const.sub hf
  have hp₀ (i c) : 0 ≤ p i c := by cases i <;> simp [p, hf₀, sub_nonneg.mpr (hf₁ c)]
  have hp₁ (c) : ∑ i, p i c = 1 := by simp [p]
  refine ⟨_, isIndentation_translatedMixture H hb l p hp hp₀ hp₁, ?_, ?_⟩
  · intro t ht hft y
    unfold translatedIndentationMixture
    apply Finset.sum_congr rfl
    intro i _
    have ey : y * t / (l i : G) = y / (l i : G) * t := by simp [div_eq_mul_inv, mul_right_comm]
    simp only [p, map_mul, hft, ey, ht]
  · intro y
    have hm := hasSum_translatedMixture_cut_at_pair H hb K hK l p hp hp₀ hp₁ 1 y
    simpa [Fintype.sum_bool, l, p, hg, add_comm] using hm

end Mixture

end DiscreteShifts

/-- Equal masses on nested sets force every positive atom in the larger set to
belong to the smaller set. -/
private theorem tsum_indicator_eq_iff_of_subset {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) (hf₀ : ∀ i, 0 ≤ f i) {A B : Set ι} (hBA : B ⊆ A) :
    (∑' i, A.indicator f i) = ∑' i, B.indicator f i ↔
      ∀ i, 0 < f i → i ∈ A → i ∈ B := by
  have hle (i : ι) : B.indicator f i ≤ A.indicator f i := by
    by_cases hb : i ∈ B
    · simp [hb, hBA hb]
    · by_cases ha : i ∈ A <;> simp [ha, hb, hf₀]
  constructor
  · intro he i hi ha
    by_contra hb
    have hlt : B.indicator f i < A.indicator f i := by simpa [hb, ha] using hi
    have hlt' := (hf.indicator B).tsum_lt_tsum hle hlt (hf.indicator A)
    exact (ne_of_lt hlt') he.symm
  · intro h
    apply tsum_congr
    intro i
    by_cases hb : i ∈ B
    · simp [hb, hBA hb]
    · by_cases ha : i ∈ A
      · have hz : f i = 0 := le_antisymm (not_lt.mp fun hi ↦ hb (h i hi ha)) (hf₀ i)
        simp [ha, hb, hz]
      · simp [ha, hb]

section DivisorialShells

variable {F : Type*} [Field F] [NumberField F]

local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "H𝔽" => IdeleGroup.principalSubgroup (𝓞 F) F
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "prin" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "π𝔽" => QuotientGroup.mk' H𝔽
local instance instIdeleMeasurableSpaceShells : MeasurableSpace I𝔽 := borel _
local instance instIdeleT2Shells : T2Space I𝔽 := (ideleGroup_topology F).1
local instance instIdeleBorelShells : BorelSpace I𝔽 := ⟨rfl⟩
local instance instNumberFieldCountableShells : Countable F := Countable.of_moduleFinite (R := ℚ)
local instance instFieldUnitsCountableShells : Countable Fˣ := Units.val_injective.countable
local instance instPrincipalCountableShells : Countable H𝔽 :=
  (IdeleGroup.unitEmbedding (𝓞 F) F).rangeRestrict_surjective.countable

private def principalSheetEquiv : Fˣ ≃ H𝔽 :=
  (MonoidHom.ofInjective (f := prin) (ideleGroup_quotient.{_, 0} F).1).toEquiv

private theorem principalSheetEquiv_apply (r : Fˣ) :
    ((principalSheetEquiv r : H𝔽) : I𝔽) = prin r :=
  MonoidHom.ofInjective_apply (ideleGroup_quotient.{_, 0} F).1

/-- Paper: (11.3.1.4), p. 494, and (12.2.2.1), p. 508.
The probability that two independent principal translates carrying the indentation weights
pass the local unit tests at every place of a finite packet. The second valuation
includes the starting idele `y`, so this also applies to nonunit representatives.
Reconstruction: its successive differences give the actual shell masses by
`hasSum_divisorialKernelDifference_indentation_prefixMass`. -/
def divisorialIndentationPrefixMass (T : Finset V) (b : I𝔽 → ℝ) (x y : I𝔽) : ℝ :=
  ∑' rs : Fˣ × Fˣ, if ∀ v ∈ T, Valued.v ((prin rs.1).val.2 v) = Valued.v ((prin rs.2 * y).val.2 v)
    then b (prin rs.1 * x) * b (prin rs.2 * y) else 0

/-- Paper: Theorem 11.3.2.1, p. 495, with the normalized weight of Proposition
12.2.2.2, p. 508. A finite packet removes zero mass exactly when every pair of
positive sheets matching on the smaller packet also matches on the larger one. -/
theorem divisorialIndentationPrefixMass_eq_iff_of_subset {T U : Finset V} (hTU : T ⊆ U)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b) (x y : I𝔽) :
    divisorialIndentationPrefixMass T b x y = divisorialIndentationPrefixMass U b x y ↔
      ∀ r s : Fˣ, 0 < b (prin r * x) → 0 < b (prin s * y) →
        (∀ v ∈ T, Valued.v ((prin r).val.2 v) = Valued.v ((prin s * y).val.2 v)) →
        ∀ v ∈ U, Valued.v ((prin r).val.2 v) = Valued.v ((prin s * y).val.2 v) := by
  let A (P : Finset V) : Set (Fˣ × Fˣ) :=
    {rs | ∀ v ∈ P, Valued.v ((prin rs.1).val.2 v) = Valued.v ((prin rs.2 * y).val.2 v)}
  let w (rs : Fˣ × Fˣ) := b (prin rs.1 * x) * b (prin rs.2 * y)
  have hsum (z : I𝔽) : HasSum (fun r : Fˣ ↦ b (prin r * z)) 1 := by
    apply ((principalSheetEquiv (F := F)).hasSum_iff.mpr (hasSum_indentation_sheets H𝔽 hb z)).congr_fun
    intro r
    simp [principalSheetEquiv_apply]
  have hw : Summable w := (hsum x).summable.mul_of_nonneg (hsum y).summable
    (fun _ ↦ hb.2.1 _) (fun _ ↦ hb.2.1 _)
  have hA : A U ⊆ A T := fun _ hi v hv ↦ hi v (hTU hv)
  have hmass (P : Finset V) :
      divisorialIndentationPrefixMass P b x y = ∑' i, (A P).indicator w i := by
    apply tsum_congr
    intro i
    simp [A, w, Set.indicator]
  rw [hmass, hmass, tsum_indicator_eq_iff_of_subset hw (fun _ ↦ mul_nonneg (hb.2.1 _) (hb.2.1 _)) hA]
  constructor
  · intro h r s hr hs hm
    exact h (r, s) (mul_pos hr hs) hm
  · intro h ⟨r, s⟩ hp hm
    exact h r s (pos_of_mul_pos_left hp (hb.2.1 _)) (pos_of_mul_pos_right hp (hb.2.1 _)) hm

private theorem shellVal_mul (r s : I𝔽) (v : V) :
    Valued.v ((r * s).val.2 v) = Valued.v (r.val.2 v) * Valued.v (s.val.2 v) :=
  map_mul _ _ _

private theorem shellVal_ne_zero (r : I𝔽) (v : V) : Valued.v (r.val.2 v) ≠ 0 := by
  have h := congrArg (fun z : I𝔽 ↦ Valued.v (z.val.2 v)) (mul_inv_cancel r)
  change Valued.v (r.val.2 v * (r⁻¹).val.2 v) = Valued.v (1 : v.adicCompletion F) at h
  rw [map_mul, map_one] at h
  exact (mul_ne_zero_iff.mp (h.trans_ne one_ne_zero)).1

/-- The rational prime below a finite place has nonunit valuation precisely in its
own packet of places. -/
private theorem indentation_prime_unit_iff (v w : V) :
    let p := Rat.HeightOneSpectrum.natGenerator (v.under (𝓞 ℚ))
    let q := Units.mk0 (p : F) (Nat.cast_ne_zero.mpr
      (Rat.HeightOneSpectrum.prime_natGenerator _).ne_zero)
    Valued.v ((prin q).val.2 w) = 1 ↔ w.under (𝓞 ℚ) ≠ v.under (𝓞 ℚ) := by
  classical
  intro p q
  let u := w.under (𝓞 ℚ)
  let t := v.under (𝓞 ℚ)
  have he : (p : 𝓞 F) ∈ w.asIdeal ↔ (p : 𝓞 ℚ) ∈ u.asIdeal := by
    change _ ↔ algebraMap (𝓞 ℚ) (𝓞 F) (p : 𝓞 ℚ) ∈ w.asIdeal
    rw [map_natCast]
  have hdiv : (p : 𝓞 ℚ) ∈ u.asIdeal ↔ Rat.HeightOneSpectrum.natGenerator u ∣ p := by
    rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff, Ideal.mem_map_of_equiv]
    constructor
    · exact fun h ↦ ⟨p, h, map_natCast _ _⟩
    · rintro ⟨y, hy, heq⟩
      have hy' : y = (p : 𝓞 ℚ) := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective
        (heq.trans (map_natCast _ _).symm)
      rwa [← hy']
  have hpr : Rat.HeightOneSpectrum.natGenerator u ∣ p ↔ u = t := by
    rw [Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator u)
      (Rat.HeightOneSpectrum.prime_natGenerator t)]
    exact ⟨fun h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h), fun h ↦ congrArg Rat.HeightOneSpectrum.natGenerator h⟩
  change Valued.v (((p : F) : w.adicCompletion F)) = 1 ↔ u ≠ t
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hcast : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := (map_natCast _ _).symm
  rw [hcast, w.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff, he, hdiv, hpr]

/-- Paper: (11.3.2.1), p. 495. In the first prime packet, a two-sheet lift
has explicitly prescribed discarded mass at every angular representative. The
base contains the support of the initial indentation and is saturated over ℚ.
Reconstruction: the new lift may use both sheets after the base is fixed. -/
theorem exists_indentation_firstPacket_discardedMass (S : Finset V)
    (hS : ∀ v ∈ S, ∀ w : V, w.under (𝓞 ℚ) = v.under (𝓞 ℚ) → w ∈ S)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hsupp : Function.support b ⊆ sLocalDivisorialStratum F S)
    (f : (I𝔽 ⧸ H𝔽) → ℝ) (hf : Continuous f) (hf₀ : ∀ c, 0 ≤ f c) (hf₁ : ∀ c, f c ≤ 1) :
    ∃ b' : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b' ∧
      (∀ t : ℝ≥0ˣ, (∀ y, b (y * canonicalIdeleNormSection F t) = b y) →
        (∀ c, f (c * π𝔽 (canonicalIdeleNormSection F t)) = f c) →
          ∀ y, b' (y * canonicalIdeleNormSection F t) = b' y) ∧
      ∀ y : I𝔽, HasSum (fun ξ : Fˣ ↦
        (divisorialStratum F (primaryDivisorialPlaces F S 1))ᶜ.indicator
          (fun z ↦ diagonalIndentationWeight H𝔽 Measure.count b' (1, z)) (prin ξ * y))
        (1 - (f 1 * f (π𝔽 y) + (1 - f 1) * (1 - f (π𝔽 y)))) := by
  classical
  let := (ideleGroup_topology F).2.1
  let : T2Space (I𝔽 ⧸ H𝔽) := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let T := primaryDivisorialPlaces F S 1
  let p := primaryDivisorialPrime S 0
  have hp := p.isMaximal
  obtain ⟨P, hP, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p.asIdeal
  let v : V := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P⟩
  have hv : v ∈ T := by
    change v ∈ primaryDivisorialPlaces F S (0 + 1)
    rw [primaryDivisorialPlaces_succ]
    exact Finset.mem_union_right _ ((finite_nuclearityPlacesAbove p).mem_toFinset.mpr
      (HeightOneSpectrum.ext hOver.over.symm))
  let K : Subgroup I𝔽 := {
    carrier := divisorialStratum F T
    one_mem' := fun w _ ↦ map_one _
    mul_mem' := fun {x y} hx hy w hw ↦ by rw [shellVal_mul, hx w hw, hy w hw, one_mul]
    inv_mem' := fun {x} hx w hw ↦ by
      have hh := shellVal_mul x x⁻¹ w
      rw [mul_inv_cancel, hx w hw, one_mul] at hh
      exact hh.symm.trans (map_one _) }
  let q := Units.mk0 ((Rat.HeightOneSpectrum.natGenerator (v.under (𝓞 ℚ)) : ℕ) : F)
    (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator _).ne_zero)
  let g : H𝔽 := principalSheetEquiv q
  have hg : (g : I𝔽) ∉ K := by
    intro hg
    have hu := hg v hv
    change Valued.v (((principalSheetEquiv q : H𝔽) : I𝔽).val.2 v) = 1 at hu
    rw [principalSheetEquiv_apply] at hu
    exact (indentation_prime_unit_iff v v).mp hu rfl
  have hK : Function.support b ⊆ K := by
    intro x hx w hw
    apply hsupp hx w
    have hmem : w ∈ ⋃ k, (primaryDivisorialPlaces F S k : Set V) := mem_iUnion.mpr ⟨1, hw⟩
    rwa [iUnion_primaryDivisorialPlaces S hS] at hmem
  obtain ⟨b', hb', ht, hm⟩ := exists_indentation_two_sheet_cut_at_pair H𝔽 hb K hK g hg f hf hf₀ hf₁
  refine ⟨b', hb', fun t ↦ ht _, fun y ↦ ?_⟩
  have hall := IsIndentation.hasSum_diagonalWeight H𝔽 hb' 1 y
  have hdiff := (principalSheetEquiv (F := F)).hasSum_iff.mpr (hall.sub (hm y))
  apply hdiff.congr_fun
  intro ξ
  simp only [Function.comp_apply, principalSheetEquiv_apply]
  change ((divisorialStratum F T)ᶜ.indicator _ (prin ξ * y)) =
    _ - (divisorialStratum F T).indicator _ (prin ξ * y)
  by_cases h : prin ξ * y ∈ divisorialStratum F T
  · simp [h]
  · simp [h]

/-- Paper: Proposition 12.2.2.2(2), (12.2.2.7), p. 508, as used on p. 520.
At a fixed S-local stage with a normalized stage-supported indentation, any continuous
profile between zero and one on the idele class group can be realized as the loss of
the skew-diagonal cut, multiplied by one minus the reciprocal of the number of sheets.
The new indentation is supported in the stage enlarged by the single rational prime
below any chosen outside place. Norm dilation invariance is inherited when both the
initial indentation and the profile have it.
Reconstruction: the normalized lift is varied after the base and prime are fixed. -/
theorem exists_indentation_sLocal_skewDiagonal_profile (S : Finset V) {v : V} (hv : v ∉ S)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (hsupp : Function.support b ⊆ sLocalDivisorialStratum F S)
    (n : ℕ) (f : (I𝔽 ⧸ H𝔽) → ℝ) (hf : Continuous f)
    (hf₀ : ∀ c, 0 ≤ f c) (hf₁ : ∀ c, f c ≤ 1) :
    ∃ b' : I𝔽 → ℝ, IsIndentation H𝔽 Measure.count b' ∧
      Function.support b' ⊆ sLocalDivisorialStratum F
        (S ∪ (finite_nuclearityPlacesAbove (F := F) (v.under (𝓞 ℚ))).toFinset) ∧
      (∀ t : ℝ≥0ˣ, (∀ y, b (y * canonicalIdeleNormSection F t) = b y) →
        (∀ c, f (c * π𝔽 (canonicalIdeleNormSection F t)) = f c) →
          ∀ y, b' (y * canonicalIdeleNormSection F t) = b' y) ∧
      ∀ x ∈ sLocalDivisorialStratum F S, HasSum (fun h : H𝔽 ↦
        (sLocalDivisorialStratum F S).indicator
          (fun y ↦ diagonalIndentationWeight H𝔽 Measure.count b' (x, y)) ((h : I𝔽) * x))
        (1 - (1 - 1 / ((n + 1 : ℕ) : ℝ)) * f (π𝔽 x)) := by
  classical
  let := (ideleGroup_topology F).2.1
  let : T2Space (I𝔽 ⧸ H𝔽) := (ideleGroup_quotient.{_, 0} F).2.2.2.2.2.1
  let P := (finite_nuclearityPlacesAbove (F := F) (v.under (𝓞 ℚ))).toFinset
  let K := (integralIdeleInsertion F S).range
  let L := (integralIdeleInsertion F (S ∪ P)).range
  have hK : (K : Set I𝔽) = sLocalDivisorialStratum F S :=
    (sLocalDivisorialStratum_eq_range_integralIdeleInsertion S).symm
  have hL : (L : Set I𝔽) = sLocalDivisorialStratum F (S ∪ P) :=
    (sLocalDivisorialStratum_eq_range_integralIdeleInsertion (S ∪ P)).symm
  let p := Rat.HeightOneSpectrum.natGenerator (v.under (𝓞 ℚ))
  let q := Units.mk0 (p : F) (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator _).ne_zero)
  let g : H𝔽 := principalSheetEquiv q
  let l := fun i : Fin (n+1) ↦ g ^ i.val
  have hval (w : V) : Valued.v ((g : I𝔽).val.2 w) = 1 ↔ w.under (𝓞 ℚ) ≠ v.under (𝓞 ℚ) := by
    change Valued.v (((principalSheetEquiv q : H𝔽) : I𝔽).val.2 w) = 1 ↔ _
    rw [principalSheetEquiv_apply]
    exact indentation_prime_unit_iff v w
  let μ : I𝔽 →* WithZero (Multiplicative ℤ) := {
    toFun := fun y ↦ Valued.v (y.val.2 v)
    map_one' := map_one _
    map_mul' := fun y z ↦ shellVal_mul y z v }
  have hd : WithZero.log (μ g.val) ≠ 0 := by
    intro he
    apply (hval v).mp _ rfl
    change μ g.val = 1
    exact (WithZero.exp_log (show μ g.val ≠ 0 from shellVal_ne_zero g.val v)).symm.trans
      ((congrArg WithZero.exp he).trans WithZero.exp_zero)
  have hsep : Pairwise fun i j ↦ (l j : I𝔽) / (l i : I𝔽) ∉ K := by
    intro i j hij hm
    have hu := (hK ▸ (show (l j : I𝔽) / (l i : I𝔽) ∈ (K : Set I𝔽) from hm)) v hv
    have he : μ (l j : I𝔽) = μ (l i : I𝔽) := by
      calc
        _ = μ (((l j : I𝔽) / (l i : I𝔽)) * (l i : I𝔽)) := by rw [div_mul_cancel]
        _ = _ := by rw [map_mul, show μ _ = 1 from hu, one_mul]
    change μ ((g : I𝔽) ^ j.val) = μ ((g : I𝔽) ^ i.val) at he
    have hl := congrArg WithZero.log he
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul] at hl
    have hc := mul_right_cancel₀ hd hl
    exact hij (Fin.ext (by exact_mod_cast hc.symm))
  obtain ⟨b', hb', hs, ht, hm⟩ := exists_indentation_skewDiagonal_cut_profile H𝔽 hb K
    (hK.symm ▸ hsupp) l 0 hsep f hf hf₀ hf₁
  refine ⟨b', hb', ?_, fun t ↦ ht (canonicalIdeleNormSection F t), ?_⟩
  · rw [← hL]
    apply hs
    · intro y hy
      change y ∈ (L : Set I𝔽)
      rw [hL]
      intro w hw
      exact (hK ▸ (show y ∈ (K : Set I𝔽) from hy)) w (fun h ↦ hw (Finset.mem_union_left _ h))
    · intro i
      change (g : I𝔽) ^ i.val ∈ L
      apply L.pow_mem
      change (g : I𝔽) ∈ (L : Set I𝔽)
      rw [hL]
      intro w hw
      apply (hval w).mpr
      exact fun he ↦ hw (Finset.mem_union_right S ((finite_nuclearityPlacesAbove _).mem_toFinset.mpr he))
  · intro x hx
    have hxK : x ∈ (K : Set I𝔽) := by rwa [hK]
    simpa only [hK, Fintype.card_fin] using hm x hxK

private theorem shell_ratio_mem_iff (T : Finset V) (y : I𝔽) (r s : H𝔽) :
    ((s / r : H𝔽) : I𝔽) * y ∈ divisorialStratum F T ↔
      ∀ v ∈ T, Valued.v ((r : I𝔽).val.2 v) = Valued.v (((s : I𝔽) * y).val.2 v) := by
  have he : (r : I𝔽) * (((s / r : H𝔽) : I𝔽) * y) = (s : I𝔽) * y := by
    rw [Subgroup.coe_div, ← mul_assoc, mul_comm (r : I𝔽) ((s : I𝔽) / (r : I𝔽)), div_mul_cancel]
  have hval (v : V) :
      Valued.v ((r : I𝔽).val.2 v) * Valued.v (((((s / r : H𝔽) : I𝔽) * y).val).2 v) =
        Valued.v (((s : I𝔽) * y).val.2 v) := by
    have h := congrArg (fun z : I𝔽 ↦ Valued.v (z.val.2 v)) he
    change Valued.v (((r : I𝔽) * _).val.2 v) = Valued.v (((s : I𝔽) * y).val.2 v) at h
    rwa [shellVal_mul (r : I𝔽) _ v] at h
  constructor
  · intro h v hv
    simpa only [h v hv, mul_one] using hval v
  · intro h v hv
    apply mul_left_cancel₀ (shellVal_ne_zero (r : I𝔽) v)
    rw [mul_one, hval v, h v hv]

private theorem hasSum_divisorialIndicator_indentation_prefixMass (T : Finset V)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b)
    (x y : I𝔽) :
    HasSum (fun h : Fˣ ↦ divisorialIndicator T (prin h * y) *
        (diagonalIndentationWeight H𝔽 Measure.count b (x, prin h * y) : ℂ))
      (divisorialIndentationPrefixMass T b x y : ℂ) := by
  let e := principalSheetEquiv (F := F)
  have he (r : Fˣ) : ((e r : H𝔽) : I𝔽) = prin r := principalSheetEquiv_apply r
  let A : Set H𝔽 := {h | (h : I𝔽) * y ∈ divisorialStratum F T}
  let w (rs : H𝔽 × H𝔽) :=
    if rs.2 / rs.1 ∈ A then b ((rs.1 : I𝔽) * x) * b ((rs.2 : I𝔽) * y) else 0
  have hmass : (∑' rs, w rs) = divisorialIndentationPrefixMass T b x y := by
    rw [← (e.prodCongr e).tsum_eq w]
    apply tsum_congr
    rintro ⟨r, s⟩
    change (if (((e s / e r : H𝔽) : I𝔽) * y) ∈ divisorialStratum F T then _ else _) = _
    rw [shell_ratio_mem_iff T y]
    simp [he]
  have hshift := hasSum_indentation_overlap_mask H𝔽 hb A x y
  change HasSum _ (∑' rs, w rs) at hshift
  rw [hmass] at hshift
  apply (Complex.hasSum_ofReal.mpr (e.hasSum_iff.mpr hshift)).congr_fun
  intro h
  by_cases hunit : prin h * y ∈ divisorialStratum F T
  · have hA : e h ∈ A := hunit
    simp [divisorialIndicator_eq_indicator, hunit, Function.comp_apply, hA, he]
  · have hA : e h ∉ A := hunit
    simp [divisorialIndicator_eq_indicator, hunit, Function.comp_apply, hA]

/-- Paper: (11.3.1.4), p. 494, and (11.3.2.1), p. 495, with the normalized lift
(12.2.2.1–2), p. 508. The sum over the principal translates of one shell is the quotient
kernel times the change in the probability of matching valuations through that packet.
For arbitrary starting ideles the second sheet enters with the valuations of its translate.
Deviation: This determines the individual shell for any normalized indentation, before
angular or norm integration. The comparison with an orbital Poisson trace is separate. -/
theorem hasSum_divisorialKernelDifference_indentation_prefixMass (S : Finset V) (k : ℕ)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b) (K : (I𝔽 ⧸ H𝔽) × (I𝔽 ⧸ H𝔽) → ℂ)
    (x y : I𝔽) :
    HasSum (fun ξ : Fˣ ↦ divisorialKernelDifference S k (diagonalIndentationLift H𝔽 Measure.count b K)
        (x, prin ξ * y))
      (((divisorialIndentationPrefixMass (primaryDivisorialPlaces F S (k + 1)) b x y -
        divisorialIndentationPrefixMass (primaryDivisorialPlaces F S k) b x y : ℝ) : ℂ) *
        K (π𝔽 x, π𝔽 y)) := by
  have hn := hasSum_divisorialIndicator_indentation_prefixMass (primaryDivisorialPlaces F S (k + 1)) hb x y
  have ho := hasSum_divisorialIndicator_indentation_prefixMass (primaryDivisorialPlaces F S k) hb x y
  rw [Complex.ofReal_sub]
  apply ((hn.sub ho).mul_right (K (π𝔽 x, π𝔽 y))).congr_fun
  intro ξ
  have hπ : π𝔽 (prin ξ) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨ξ, rfl⟩
  simp only [divisorialKernelDifference, diagonalIndentationLift, Prod.map_apply, map_mul,
    hπ, one_mul, sub_mul, mul_assoc]

/-- Paper: Theorem 11.3.2.1, p. 495, and Proposition 12.2.2.2, p. 508.
At arbitrary starting ideles the signed shell vanishes exactly when the quotient kernel
vanishes or each positive sheet pair passing the old local tests also passes the new ones. -/
theorem divisorialKernelDifference_indentation_eq_zero_iff (S : Finset V) (k : ℕ)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b) (K : (I𝔽 ⧸ H𝔽) × (I𝔽 ⧸ H𝔽) → ℂ)
    (x y : I𝔽) :
    (∑' ξ : Fˣ, divisorialKernelDifference S k (diagonalIndentationLift H𝔽 Measure.count b K)
        (x, prin ξ * y)) = 0 ↔
      K (π𝔽 x, π𝔽 y) = 0 ∨ ∀ r s : Fˣ, 0 < b (prin r * x) → 0 < b (prin s * y) →
        (∀ v ∈ primaryDivisorialPlaces F S k,
          Valued.v ((prin r).val.2 v) = Valued.v ((prin s * y).val.2 v)) →
        ∀ v ∈ primaryDivisorialPlaces F S (k + 1),
          Valued.v ((prin r).val.2 v) = Valued.v ((prin s * y).val.2 v) := by
  rw [(hasSum_divisorialKernelDifference_indentation_prefixMass S k hb K x y).tsum_eq,
    mul_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero, or_comm]
  exact or_congr Iff.rfl (eq_comm.trans (divisorialIndentationPrefixMass_eq_iff_of_subset
    (primaryDivisorialPlaces_mono S (Nat.le_succ k)) hb _ _))

/-- Paper: Theorem 11.3.2.1, p. 495, and Proposition 12.2.2.2, p. 508.
The signed shell formula at the canonical norm section and a finite-unit angular representative.
Over the rationals these are the samples used before angular integration. -/
theorem hasSum_normSection_divisorialKernelDifference_indentation (S : Finset V) (k : ℕ)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b) (K : (I𝔽 ⧸ H𝔽) × (I𝔽 ⧸ H𝔽) → ℂ)
    (t : ℝ≥0ˣ) (u : outsideIntegralIdeleUnits F ∅) :
    let x := canonicalIdeleNormSection F t
    let y := u.val * x
    HasSum (fun ξ : Fˣ ↦ divisorialKernelDifference S k (diagonalIndentationLift H𝔽 Measure.count b K)
        (x, prin ξ * y))
      (((divisorialIndentationPrefixMass (primaryDivisorialPlaces F S (k + 1)) b x y -
        divisorialIndentationPrefixMass (primaryDivisorialPlaces F S k) b x y : ℝ) : ℂ) *
        K (π𝔽 x, π𝔽 y)) := by
  exact hasSum_divisorialKernelDifference_indentation_prefixMass S k hb K _ _

/-- Paper: Theorem 11.3.2.1, p. 495, and Proposition 12.2.2.2, p. 508.
On the sampled ideles, the principal sum of an individual normalized shell vanishes
exactly when the quotient kernel vanishes or the new packet separates no pair of
positive sheets whose valuations agreed through the preceding packet. -/
theorem normSection_divisorialKernelDifference_indentation_eq_zero_iff (S : Finset V) (k : ℕ)
    {b : I𝔽 → ℝ} (hb : IsIndentation H𝔽 Measure.count b) (K : (I𝔽 ⧸ H𝔽) × (I𝔽 ⧸ H𝔽) → ℂ)
    (t : ℝ≥0ˣ) (u : outsideIntegralIdeleUnits F ∅) :
    let x := canonicalIdeleNormSection F t
    let y := u.val * x
    (∑' ξ : Fˣ, divisorialKernelDifference S k (diagonalIndentationLift H𝔽 Measure.count b K)
        (x, prin ξ * y)) = 0 ↔
      K (π𝔽 x, π𝔽 y) = 0 ∨ ∀ r s : Fˣ, 0 < b (prin r * x) → 0 < b (prin s * y) →
        (∀ v ∈ primaryDivisorialPlaces F S k,
          Valued.v ((prin r).val.2 v) = Valued.v ((prin s).val.2 v)) →
        ∀ v ∈ primaryDivisorialPlaces F S (k + 1),
          Valued.v ((prin r).val.2 v) = Valued.v ((prin s).val.2 v) := by
  dsimp only
  let y := u.val * canonicalIdeleNormSection F t
  have hu : u.val ∈ sLocalDivisorialStratum F (∅ : Finset V) :=
    (mem_sLocalDivisorialStratum_iff ∅ _).2 ⟨1, u, by simp⟩
  have hy (v : V) : Valued.v (y.val.2 v) = 1 := by
    dsimp only [y]
    rw [shellVal_mul, hu v (by simp), canonicalIdeleNormSection_finite, one_mul]
    exact map_one _
  have he (s : Fˣ) (v : V) : Valued.v ((prin s * y).val.2 v) = Valued.v ((prin s).val.2 v) := by
    rw [shellVal_mul, hy, mul_one]
  simpa only [he] using divisorialKernelDifference_indentation_eq_zero_iff S k hb K
    (canonicalIdeleNormSection F t) y

end DivisorialShells

end RiemannMasullo
