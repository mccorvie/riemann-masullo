module

public import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_FiniteShellFourier
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Finite-place atom partitions for a norm cutoff

The bounded outer region splits into finitely many cosets of the period ball.
The central region is partitioned by consecutive uniformizer shells.
The sum of their absolute transforms decays uniformly in the chosen floor
and cutoff.
-/

open IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ENNReal NumberField.AdeleRing Topology WithZero

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "μv" => finiteLocalAdditiveTamagawaMeasure F v
local notation "ψ" => finiteLocalStandardCharacter F v
local notation "Qv" => (v.asIdeal.absNorm : ℝ)
local notation "Rv" => (Qv ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)))
local notation "disk(" a ")" => {x : K | ‖x‖ ≤ ‖a‖}
local notation "atom(" B ")" => (B : Set K).indicator (fun _ => (1 : ℂ))
local notation "shell(" a "," π "," j ")" => (disk(a * π ^ j) \ disk(a * π ^ (j + 1)))

local instance instLocalAtomsMeasurable : MeasurableSpace K := borel _
local instance instLocalAtomsBorel : BorelSpace K := ⟨rfl⟩
local instance instLocalAtomsProper : ProperSpace K := properSpace_adicCompletion v
local instance instLocalAtomsHaar : (μv).IsAddHaarMeasure :=
  finiteLocalAdditiveTamagawaMeasure_isAddHaar F v

private theorem finiteAtom_q_gt_one : (1 : ℝ) < Qv := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

private theorem finiteAtom_norm_eq_mul_pow {a π x : K} (ha : a ≠ 0)
    (hπ : (Valued.v : Valuation K ℤᵐ⁰).IsUniformizer π) (hx : x ≠ 0)
    (hxa : ‖x‖ ≤ ‖a‖) : ∃ k : ℕ, ‖x‖ = ‖a * π ^ k‖ := by
  let t := WithZero.log ((Valued.v : Valuation K ℤᵐ⁰) (x / a))
  have hval : (Valued.v : Valuation K ℤᵐ⁰) (x / a) ≠ 0 :=
    (map_ne_zero (Valued.v : Valuation K ℤᵐ⁰)).2 (div_ne_zero hx ha)
  have hd : ‖x / a‖ = Qv ^ t := by
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hval]
    push_cast
    rfl
  have ht : t ≤ 0 := (zpow_le_zpow_iff_right₀ (finiteAtom_q_gt_one v)).mp (by
    rw [zpow_zero, ← hd, norm_div]
    exact (div_le_one (norm_pos_iff.mpr ha)).mpr hxa)
  let k := (-t).toNat
  have hk : (k : ℤ) = -t := Int.toNat_of_nonneg (by omega)
  have hπn : ‖π‖ = Qv⁻¹ := norm_uniformizer_adicCompletion v π hπ
  have hpow : ‖π‖ ^ k = Qv ^ t := by
    rw [hπn, ← zpow_natCast, inv_zpow, hk, zpow_neg, inv_inv]
  refine ⟨k, ?_⟩
  rw [norm_mul, norm_pow, hpow, ← hd, norm_div, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr ha)]

private theorem finiteAtom_strictAnti_radius {a π : K} (ha : a ≠ 0)
    (hπ : (Valued.v : Valuation K ℤᵐ⁰).IsUniformizer π) :
    StrictAnti (fun k : ℕ => ‖a * π ^ k‖) := by
  have hπn : ‖π‖ = Qv⁻¹ := norm_uniformizer_adicCompletion v π hπ
  have hπ0 : 0 < ‖π‖ := by rw [hπn]; exact inv_pos.mpr (by linarith [finiteAtom_q_gt_one v])
  have hπ1 : ‖π‖ < 1 := by rw [hπn]; exact inv_lt_one_of_one_lt₀ (finiteAtom_q_gt_one v)
  intro k j hkj
  simp only [norm_mul, norm_pow]
  exact mul_lt_mul_of_pos_left ((pow_lt_pow_iff_right_of_lt_one₀ hπ0 hπ1).mpr hkj)
    (norm_pos_iff.mpr ha)

/-- Consecutive uniformizer shells give a finite disjoint partition of the
part of the period ball above any positive norm floor. -/
theorem exists_finite_uniformizer_shell_partition {a π : K} (ha : a ≠ 0)
    (hπ : (Valued.v : Valuation K ℤᵐ⁰).IsUniformizer π) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : Finset ℕ, (J : Set ℕ).PairwiseDisjoint (fun j => shell(a, π, j)) ∧
      (⋃ j ∈ J, shell(a, π, j)) = {x : K | δ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖a‖} ∧
      ∀ j ∈ J, ∀ x ∈ shell(a, π, j), ‖x‖ = ‖a * π ^ j‖ := by
  classical
  let r (j : ℕ) := ‖a * π ^ j‖
  have hr : StrictAnti r := finiteAtom_strictAnti_radius v ha hπ
  have hr0 : r 0 = ‖a‖ := by simp [r]
  have hπ1 : ‖π‖ < 1 := by
    rw [norm_uniformizer_adicCompletion v π hπ]
    exact inv_lt_one_of_one_lt₀ (finiteAtom_q_gt_one v)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos hδ (norm_pos_iff.mpr ha)) hπ1
  have hN' : r N < δ := by
    simp only [r, norm_mul, norm_pow, mul_comm ‖a‖]
    exact (lt_div_iff₀ (norm_pos_iff.mpr ha)).mp hN
  let J := (Finset.range N).filter (fun j => δ ≤ r j)
  have hcentral {j : ℕ} {x : K} (hx : x ∈ shell(a, π, j)) : ‖x‖ = r j := by
    have hu : ‖x‖ ≤ r j := hx.1
    have hl : r (j + 1) < ‖x‖ := lt_of_not_ge hx.2
    have hxa : ‖x‖ ≤ ‖a‖ := hu.trans (hr0 ▸ hr.antitone (Nat.zero_le j))
    obtain ⟨k, hk⟩ := finiteAtom_norm_eq_mul_pow v ha hπ
      (norm_pos_iff.mp ((norm_nonneg _).trans_lt hl)) hxa
    change ‖x‖ = r k at hk
    have hkj : j ≤ k := by
      by_contra! h
      exact (not_lt_of_ge (hk ▸ hu)) (hr h)
    have hkj' : k < j + 1 := by
      by_contra! h
      exact (not_lt_of_ge (hr.antitone h)) (hk ▸ hl)
    have he : k = j := by omega
    simpa only [he] using hk
  refine ⟨J, ?_, ?_, fun _ _ _ hx => hcentral hx⟩
  · intro j _ k _ hjk
    change Disjoint (shell(a, π, j)) (shell(a, π, k))
    rw [Set.disjoint_left]
    intro x h1 h2
    exact hjk (hr.injective ((hcentral h1).symm.trans (hcentral h2)))
  · ext x
    constructor
    · intro hx
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hx
      have hj' := (Finset.mem_filter.mp hj).2
      rw [mem_ofPred_eq, hcentral hjx]
      exact ⟨hj', hr0 ▸ hr.antitone (Nat.zero_le j)⟩
    · rintro ⟨hδx, hax⟩
      obtain ⟨k, hk⟩ := finiteAtom_norm_eq_mul_pow v ha hπ
        (norm_pos_iff.mp (hδ.trans_le hδx)) hax
      change ‖x‖ = r k at hk
      have hkN : k < N := by
        by_contra! h
        exact (not_lt_of_ge (hr.antitone h)) (hN'.trans_le (hk ▸ hδx))
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hk ▸ hδx⟩, ?_⟩
      exact ⟨hk.le, (hk ▸ hr (Nat.lt_succ_self k)).not_ge⟩

private theorem finiteAtom_norm_eq_of_mem_small_ball {a c x : K}
    (hc : ‖a‖ < ‖c‖) (hx : x ∈ Metric.closedBall c ‖a‖) : ‖x‖ = ‖c‖ := by
  have h : dist x c < ‖c‖ := hx.trans_lt hc
  have hEq := IsUltrametricDist.dist_eq_max_of_dist_ne_dist (x := x) (y := c) (z := (0 : K))
    (by simpa only [dist_zero_right] using h.ne)
  simpa only [dist_zero_right, max_eq_right h.le] using hEq

private def finiteAtom_openPeriodBall (a : K) (ha : a ≠ 0) : OpenAddSubgroup K where
  carrier := disk(a)
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy =>
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' := fun {x} hx => by simpa only [mem_ofPred_eq, norm_neg] using hx
  isOpen' := by
    convert IsUltrametricDist.isOpen_closedBall (x := (0 : K)) (norm_ne_zero_iff.mpr ha) using 1
    ext x
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]

/-- A fixed compact outer disc has only finitely many cosets of the smaller
period ball outside its central coset. -/
theorem exists_finite_outer_period_cosets (a d : K) (ha : a ≠ 0) :
    ∃ T : Finset K,
      (T : Set K) ⊆ disk(d) \ disk(a) ∧
      (T : Set K).PairwiseDisjoint (fun c => Metric.closedBall c ‖a‖) ∧
      (⋃ c ∈ T, Metric.closedBall c ‖a‖) = disk(d) \ disk(a) := by
  classical
  let H := finiteAtom_openPeriodBall v a ha
  let V := disk(d) \ disk(a)
  let Q := K ⧸ H.toAddSubgroup
  let q : K → Q := QuotientAddGroup.mk
  have hH : (H : Set K) = disk(a) := rfl
  have hD : IsCompact (disk(d)) := by
    convert isCompact_closedBall (0 : K) ‖d‖ using 1
    ext x
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  have hV : IsCompact V := hD.diff (hH ▸ H.isOpen)
  let : DiscreteTopology Q := QuotientAddGroup.discreteTopology H.isOpen
  have hq : Continuous q := QuotientAddGroup.continuous_mk
  let J := (isCompact_iff_finite.mp (hV.image hq)).toFinset
  have hJ (j : Q) : j ∈ J ↔ j ∈ q '' V := Set.Finite.mem_toFinset _
  choose c hcV hcQ using fun j : {j // j ∈ J} => (hJ j.val).mp j.property
  let T := J.attach.image c
  have hcenter (z : K) (hz : z ∈ T) : z ∈ V := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hcV j
  have hchar (x z : K) : q x = q z ↔ x ∈ Metric.closedBall z ‖a‖ := by
    rw [QuotientAddGroup.eq]
    change ‖-x + z‖ ≤ ‖a‖ ↔ dist x z ≤ ‖a‖
    rw [dist_eq_norm, show -x + z = -(x - z) by abel, norm_neg]
  refine ⟨T, fun z hz => hcenter z hz, ?_, ?_⟩
  · intro c₁ hc₁ c₂ hc₂ hneq
    change Disjoint (Metric.closedBall c₁ ‖a‖) (Metric.closedBall c₂ ‖a‖)
    rw [Set.disjoint_left]
    intro x h1 h2
    have hqeq : q c₁ = q c₂ := ((hchar x c₁).mpr h1).symm.trans ((hchar x c₂).mpr h2)
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    rw [hcQ, hcQ] at hqeq
    exact hneq (congrArg c (Subtype.ext hqeq))
  · ext x
    constructor
    · intro hx
      obtain ⟨c₀, hc₀, hx⟩ := mem_iUnion₂.mp hx
      have hcV := hcenter c₀ hc₀
      have hcOut : ‖a‖ < ‖c₀‖ := lt_of_not_ge hcV.2
      have hn := finiteAtom_norm_eq_of_mem_small_ball v hcOut hx
      refine ⟨hn.trans_le hcV.1, fun h => hcV.2 ?_⟩
      change ‖x‖ ≤ ‖a‖ at h
      change ‖c₀‖ ≤ ‖a‖
      exact hn ▸ h
    · intro hx
      have hj : q x ∈ J := (hJ _).mpr ⟨x, hx, rfl⟩
      let j : {j // j ∈ J} := ⟨q x, hj⟩
      have hjx : q x = q (c j) := (hcQ j).symm
      exact mem_iUnion₂.mpr ⟨c j, Finset.mem_image.mpr ⟨j, Finset.mem_attach J j, rfl⟩,
        (hchar x _).mp hjx⟩

/-- The portion of the fixed support disc lying between a positive floor
and a cutoff disc splits into outer cosets and consecutive central shells.
Both the local norm and the periodic coefficient are constant on each cell. -/
theorem exists_finite_local_cutoff_cells {a d π : K} (ha : a ≠ 0) (had : ‖a‖ ≤ ‖d‖)
    (hπ : (Valued.v : Valuation K ℤᵐ⁰).IsUniformizer π)
    (g : K → ℂ) (hPer : ∀ t : K, ‖t‖ ≤ ‖a‖ → ∀ x, g (t + x) = g x) :
    ∃ D : Finset K, (D : Set K) ⊆ disk(d) \ disk(a) ∧
      ∀ (R δ : ℝ), ‖a‖ ≤ R → 0 < δ →
        ∃ (T : Finset K) (J : Finset ℕ), T ⊆ D ∧
          (T : Set K).PairwiseDisjoint (fun c => Metric.closedBall c ‖a‖) ∧
          (J : Set ℕ).PairwiseDisjoint (fun j => shell(a, π, j)) ∧
          Disjoint (⋃ c ∈ T, Metric.closedBall c ‖a‖) (⋃ j ∈ J, shell(a, π, j)) ∧
          ((⋃ c ∈ T, Metric.closedBall c ‖a‖) ∪ (⋃ j ∈ J, shell(a, π, j))) =
            {x : K | δ ≤ ‖x‖ ∧ ‖x‖ ≤ R ∧ ‖x‖ ≤ ‖d‖} ∧
          (∀ c ∈ T, ∀ x ∈ Metric.closedBall c ‖a‖, ‖x‖ = ‖c‖ ∧ g x = g c) ∧
          (∀ j ∈ J, ∀ x ∈ shell(a, π, j), ‖x‖ = ‖a * π ^ j‖ ∧ g x = g 0) := by
  classical
  obtain ⟨D, hD, hDdisj, hDunion⟩ := exists_finite_outer_period_cosets v a d ha
  refine ⟨D, hD, fun R δ hae hδ => ?_⟩
  let T := D.filter (fun c => δ ≤ ‖c‖ ∧ ‖c‖ ≤ R)
  have hTD : T ⊆ D := Finset.filter_subset _ _
  have hDisj : (T : Set K).PairwiseDisjoint (fun c => Metric.closedBall c ‖a‖) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact hDdisj (hTD hc₁) (hTD hc₂) hne
  obtain ⟨J, hJdisj, hJunion, hJconst⟩ :=
    exists_finite_uniformizer_shell_partition v ha hπ hδ
  have houtNorm {c x : K} (hc : c ∈ D) (hx : x ∈ Metric.closedBall c ‖a‖) :
      ‖x‖ = ‖c‖ := finiteAtom_norm_eq_of_mem_small_ball v (lt_of_not_ge (hD hc).2) hx
  have houtside {x : K} (hx : x ∈ ⋃ c ∈ T, Metric.closedBall c ‖a‖) :
      ‖a‖ < ‖x‖ := by
    obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp hx
    rw [houtNorm (hTD hc) hcx]
    exact lt_of_not_ge (hD (hTD hc)).2
  have hcentral {x : K} (hx : x ∈ ⋃ j ∈ J, shell(a, π, j)) :
      δ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖a‖ := by rw [hJunion] at hx; exact hx
  refine ⟨T, J, hTD, hDisj, hJdisj, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    exact fun _ hT hJ => (houtside hT).not_ge (hcentral hJ).2
  · ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp hx
        have hnorm := houtNorm (hTD hc) hcx
        have hc' := (Finset.mem_filter.mp hc).2
        exact ⟨hnorm ▸ hc'.1, hnorm ▸ hc'.2, hnorm.trans_le (hD (hTD hc)).1⟩
      · obtain ⟨hδx, hax⟩ := hcentral hx
        exact ⟨hδx, hax.trans hae, hax.trans had⟩
    · rintro ⟨hδx, hex, hdx⟩
      by_cases hax : ‖x‖ ≤ ‖a‖
      · right
        rw [hJunion]
        exact ⟨hδx, hax⟩
      · left
        obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.mp
          (show x ∈ ⋃ c ∈ D, Metric.closedBall c ‖a‖ from hDunion ▸ ⟨hdx,hax⟩)
        have hnorm := houtNorm hc hcx
        exact mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hnorm ▸ hδx, hnorm ▸ hex⟩, hcx⟩
  · intro c hc x hx
    refine ⟨houtNorm (hTD hc) hx, ?_⟩
    have hc' : ‖x - c‖ ≤ ‖a‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    simpa only [sub_add_cancel] using hPer (x - c) hc' c
  · intro j hj x hx
    refine ⟨hJconst j hj x hx, ?_⟩
    have hax := (hcentral (mem_iUnion₂.mpr ⟨j, hj, hx⟩)).2
    simpa only [add_zero] using hPer x hax 0

private theorem finiteAtom_outer_ball_transform_le {a d c : K} (ha : a ≠ 0)
    (hc : c ∈ disk(d) \ disk(a)) (y : K) :
    ‖tamagawaFourier μv ψ atom(Metric.closedBall c ‖a‖) y‖ ≤
      (1 + Rv / ‖a‖) * (μv).real (disk(d)) / (1 + ‖y‖) := by
  let B := Metric.closedBall c ‖a‖
  have hc' : ‖a‖ < ‖c‖ := lt_of_not_ge hc.2
  have hBD : B ⊆ disk(d) := fun _ hx =>
    (finiteAtom_norm_eq_of_mem_small_ball v hc' hx).trans_le hc.1
  apply norm_finiteLocalTamagawaFourier_of_ball_period_le v a d y ha
  · intro t ht x
    have hdist : dist (t + x) x ≤ ‖a‖ := by simpa only [dist_eq_norm, add_sub_cancel_right] using ht
    have hBall : t + x ∈ B ↔ x ∈ B := by
      change dist (t + x) c ≤ ‖a‖ ↔ dist x c ≤ ‖a‖
      constructor
      · intro h
        exact (dist_triangle_max x (t + x) c).trans
          (max_le (by simpa only [dist_comm] using hdist) h)
      · intro h
        exact (dist_triangle_max (t + x) x c).trans (max_le hdist h)
    by_cases h : x ∈ B
    · rw [indicator_of_mem (hBall.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (fun hz => h (hBall.mp hz)), indicator_of_notMem h]
  · intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem (hBD hx), norm_one]
    · rw [indicator_of_notMem hx, norm_zero]
      by_cases hdx : x ∈ disk(d)
      · simpa only [indicator_of_mem hdx] using (zero_le_one : (0 : ℝ) ≤ 1)
      · simpa only [indicator_of_notMem hdx] using (le_refl (0 : ℝ))

/-- The sum of absolute transforms of the outer cosets and central shells has
one inverse-frequency bound. Its constant depends on the fixed support and
period balls and on the fixed outer representatives. -/
theorem sum_norm_finiteLocalTamagawaFourier_cutoff_cells_le {a d π : K} (ha : a ≠ 0)
    (had : ‖a‖ ≤ ‖d‖) (hπ : (Valued.v : Valuation K ℤᵐ⁰).IsUniformizer π)
    (D T : Finset K) (hTD : T ⊆ D) (hD : (D : Set K) ⊆ disk(d) \ disk(a))
    (J : Finset ℕ) (hJ : (J : Set ℕ).PairwiseDisjoint (fun j => shell(a, π, j))) (y : K) :
    (∑ c ∈ T, ‖tamagawaFourier μv ψ atom(Metric.closedBall c ‖a‖) y‖) +
        (∑ j ∈ J, ‖tamagawaFourier μv ψ atom(shell(a, π, j)) y‖) ≤
      ((D.card : ℝ) * ((1 + Rv / ‖a‖) * (μv).real (disk(d))) +
        ((μv).real (disk(d)) + Qv * Rv * (μv).real (O : Set K))) / (1 + ‖y‖) := by
  let A := (1 + Rv / ‖a‖) * (μv).real (disk(d))
  let C := (μv).real (disk(d)) + Qv * Rv * (μv).real (O : Set K)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hOuter : (∑ c ∈ T, ‖tamagawaFourier μv ψ atom(Metric.closedBall c ‖a‖) y‖) ≤
      (D.card : ℝ) * (A / (1 + ‖y‖)) := by
    calc
      _ ≤ ∑ _c ∈ T, A / (1 + ‖y‖) := Finset.sum_le_sum fun c hc =>
        finiteAtom_outer_ball_transform_le v ha (hD (hTD hc)) y
      _ = (T.card : ℝ) * (A / (1 + ‖y‖)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hTD) (by positivity)
  have hanti := finiteAtom_strictAnti_radius v ha hπ
  have hπn : ‖π‖ = Qv⁻¹ := norm_uniformizer_adicCompletion v π hπ
  have hQ : 0 < Qv := (zero_lt_one.trans (finiteAtom_q_gt_one v))
  have hπ0 : π ≠ 0 := norm_ne_zero_iff.mp (by rw [hπn]; exact inv_ne_zero hQ.ne')
  have hShell : (∑ j ∈ J, ‖tamagawaFourier μv ψ atom(shell(a, π, j)) y‖) ≤
      C / (1 + ‖y‖) := by
    apply sum_norm_finiteLocalTamagawaFourier_shell_le v J
      (fun j => a * π ^ j) (fun j => a * π ^ (j + 1)) d y
    · exact fun j _ => mul_ne_zero ha (pow_ne_zero _ hπ0)
    · exact fun j _ => mul_ne_zero ha (pow_ne_zero _ hπ0)
    · exact fun j _ => (hanti (Nat.lt_succ_self j)).le
    · intro j _
      exact (hanti.antitone (Nat.zero_le j)).trans (by simpa only [pow_zero, mul_one] using had)
    · intro j _
      rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_succ]
      rw [hπn]
      field_simp [hQ.ne']
      ring_nf
      exact le_rfl
    · exact hJ
  calc
    _ ≤ (D.card : ℝ) * (A / (1 + ‖y‖)) + C / (1 + ‖y‖) := add_le_add hOuter hShell
    _ = _ := by dsimp only [A, C]; ring

/-- The indicator of a measurable cell inside the fixed support disc is
integrable for the finite-place Tamagawa measure. -/
theorem integrable_finiteLocalTamagawa_cutoff_atom {d : K} {B : Set K} (hB : MeasurableSet B)
    (hSub : B ⊆ disk(d)) :
    Integrable atom(B) μv := by
  have hd : IsCompact (disk(d)) := by
    convert isCompact_closedBall (0 : K) ‖d‖ using 1
    ext x
    simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  exact (integrable_indicator_iff hB).mpr
    (integrableOn_const (ne_top_of_le_ne_top hd.measure_ne_top (measure_mono hSub)))

/-- A compactly supported locally constant function on a normed additive group
has one common neighborhood of additive periods. -/
private theorem finiteAtom_exists_period_ball
    {G E : Type*} [NormedAddCommGroup G] [Zero E]
    {f : G → E} (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : G, ‖t‖ ≤ r → ∀ x : G, f (t + x) = f x := by
  let U := {p : G × G | f (p.1 + p.2) = f p.1}
  have hU : IsOpen U := by
    convert ((hf.comp_continuous continuous_add).comp₂
      (hf.comp_continuous continuous_fst) Eq) {True} using 1
    ext p
    change (f (p.1 + p.2) = f p.1) ↔ (f (p.1 + p.2) = f p.1) = True
    simp
  have hcover : tsupport f ×ˢ ({0} : Set G) ⊆ U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    obtain rfl := mem_singleton_iff.mp hy
    simp [U]
  obtain ⟨W, V, _, hV, hW, hzero, hprod⟩ :=
    generalized_tube_lemma hc isCompact_singleton hU hcover
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hzero (mem_singleton 0)))
  refine ⟨ε / 2, by positivity, fun t ht x => ?_⟩
  have hstep (t' : G) (ht' : ‖t'‖ ≤ ε / 2) (z : G) (hz : f z ≠ 0) :
      f (t' + z) = f z := by
    have htV : t' ∈ V := hεV (by
      rw [Metric.mem_ball, dist_zero_right]
      exact ht'.trans_lt (by linarith))
    have hzW : z ∈ W := hW (subset_tsupport _ hz)
    have h := hprod (mk_mem_prod hzW htV)
    change f (z + t') = f z at h
    exact (congrArg f (add_comm t' z)).trans h
  by_cases hx : f x = 0
  · by_cases htx : f (t + x) = 0
    · exact htx.trans hx.symm
    · have h := hstep (-t) (by rwa [norm_neg]) (t + x) htx
      rw [← add_assoc, neg_add_cancel, zero_add] at h
      exact h.symm
  · exact hstep t ht x hx



/-- A finite-place Bruhat coefficient admits one selected grid of atoms at every
positive floor and real upper radius at least one. Its amplitude and the sum of
the absolute atom transforms have bounds independent of both cutoff radii. -/
theorem exists_selected_finiteLocal_cutoff_atoms
    (g : K → ℂ) (hg : IsLocallyConstant g) (hc : HasCompactSupport g) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ R δ : ℝ, 1 ≤ R → 0 < δ →
        ∃ (I : Finset (K ⊕ ℕ)) (D : K ⊕ ℕ → Set K) (l : K ⊕ ℕ → ℝ)
            (b : K ⊕ ℕ → ℂ),
          (I : Set (K ⊕ ℕ)).PairwiseDisjoint D ∧
          (∀ x : K, g x ≠ 0 → δ ≤ ‖x‖ → ‖x‖ ≤ R → ∃ j ∈ I, x ∈ D j) ∧
          (∀ j ∈ I, ∀ x ∈ D j, δ ≤ ‖x‖ ∧ ‖x‖ ≤ R ∧ ‖x‖ = l j ∧ g x = b j) ∧
          (∀ j ∈ I, 0 < l j ∧ ‖b j‖ ≤ B ∧ Integrable atom(D j) μv) ∧
          ∀ y : K, (∑ j ∈ I, ‖tamagawaFourier μv ψ atom(D j) y‖) ≤ C / (1 + ‖y‖) := by
  classical
  obtain ⟨π, hπ⟩ :=
    (Valued.v : Valuation K ℤᵐ⁰).exists_isUniformizer_of_isCyclic_of_nontrivial
  have hπn : ‖(π : K)‖ = Qv⁻¹ :=
    norm_uniformizer_adicCompletion v (π : K) hπ
  have hπ1 : ‖(π : K)‖ < 1 := by rw [hπn]; exact inv_lt_one_of_one_lt₀ (finiteAtom_q_gt_one v)
  obtain ⟨r, hr0, hPer⟩ := finiteAtom_exists_period_ball hg hc
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_min hr0 zero_lt_one) hπ1
  let a : K := (π : K) ^ m
  have ha : a ≠ 0 := pow_ne_zero m hπ.ne_zero
  have ham : ‖a‖ < min r 1 := by simpa only [a, norm_pow] using hm
  have ha1 : ‖a‖ ≤ 1 := ham.le.trans (min_le_right _ _)
  have haPer (t : K) (ht : ‖t‖ ≤ ‖a‖) (x : K) : g (t + x) = g x :=
    hPer t (ht.trans (ham.le.trans (min_le_left _ _))) x
  have hSupp : IsCompact (tsupport g) := hc
  obtain ⟨L, hL⟩ := (hSupp.image continuous_norm).bddAbove
  have hInvπ : 1 < ‖(π : K)⁻¹‖ := by
    rw [norm_inv, hπn, inv_inv]
    exact finiteAtom_q_gt_one v
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max ‖a‖ L) hInvπ
  let d : K := (π : K)⁻¹ ^ n
  have hd : max ‖a‖ L < ‖d‖ := by simpa only [d, norm_pow] using hn
  have had : ‖a‖ ≤ ‖d‖ := (le_max_left _ _).trans hd.le
  have hS (x : K) (hx : g x ≠ 0) : ‖x‖ ≤ ‖d‖ :=
    (hL ⟨x, subset_tsupport g hx, rfl⟩).trans ((le_max_right _ _).trans hd.le)
  obtain ⟨L', hL'⟩ := (hSupp.image hg.continuous.norm).bddAbove
  let B := max L' 0
  have hB (x : K) : ‖g x‖ ≤ B := by
    by_cases hx : g x = 0
    · simp [hx, B]
    · exact (hL' ⟨x, subset_tsupport g hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨E, hE, hCells⟩ := exists_finite_local_cutoff_cells v ha had hπ g haPer
  let C := (E.card : ℝ) * ((1 + Rv / ‖a‖) * (μv).real (disk(d))) +
    ((μv).real (disk(d)) + Qv * Rv * (μv).real (O : Set K))
  refine ⟨B, C, le_max_right _ _, by dsimp only [C]; positivity, fun R δ hR hδ => ?_⟩
  obtain ⟨T, J, hTE, hT, hJ, hCross, hUnion, hTconst, hJconst⟩ :=
    hCells R δ (ha1.trans hR) hδ
  let I := T.disjSum J
  let D : K ⊕ ℕ → Set K :=
    Sum.elim (fun c => Metric.closedBall c ‖a‖) (fun j => shell(a, π, j))
  let l : K ⊕ ℕ → ℝ := Sum.elim (fun c => ‖c‖) (fun j => ‖a * π ^ j‖)
  let b : K ⊕ ℕ → ℂ := Sum.elim g (fun _ => g 0)
  have hReg {i : K ⊕ ℕ} (hi : i ∈ I) {x : K} (hx : x ∈ D i) :
      δ ≤ ‖x‖ ∧ ‖x‖ ≤ R ∧ ‖x‖ ≤ ‖d‖ := by
    have hu : x ∈ (⋃ c ∈ T, Metric.closedBall c ‖a‖) ∪ (⋃ j ∈ J, shell(a, π, j)) := by
      cases i with
      | inl c => exact Or.inl (mem_iUnion₂.mpr ⟨c, Finset.inl_mem_disjSum.mp hi, hx⟩)
      | inr j => exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.inr_mem_disjSum.mp hi, hx⟩)
    rw [hUnion] at hu
    exact hu
  refine ⟨I, D, l, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hne
    change Disjoint (D i) (D j)
    cases i with
    | inl c =>
      have hcT := Finset.inl_mem_disjSum.mp hi
      cases j with
      | inl c' =>
        exact hT hcT (Finset.inl_mem_disjSum.mp hj) (fun he => hne (congrArg Sum.inl he))
      | inr k =>
        rw [Set.disjoint_left]
        exact fun _ hx hx' => Set.disjoint_left.mp hCross
          (mem_iUnion₂.mpr ⟨c, hcT, hx⟩)
          (mem_iUnion₂.mpr ⟨k, Finset.inr_mem_disjSum.mp hj, hx'⟩)
    | inr k =>
      have hkJ := Finset.inr_mem_disjSum.mp hi
      cases j with
      | inl c =>
        rw [Set.disjoint_left]
        exact fun _ hx hx' => Set.disjoint_left.mp hCross
          (mem_iUnion₂.mpr ⟨c, Finset.inl_mem_disjSum.mp hj, hx'⟩)
          (mem_iUnion₂.mpr ⟨k, hkJ, hx⟩)
      | inr k' =>
        exact hJ hkJ (Finset.inr_mem_disjSum.mp hj) (fun he => hne (congrArg Sum.inr he))
  · intro x hx hδx hRx
    have hu : x ∈ (⋃ c ∈ T, Metric.closedBall c ‖a‖) ∪ (⋃ j ∈ J, shell(a, π, j)) := by
      rw [hUnion]
      exact ⟨hδx, hRx, hS x hx⟩
    rcases hu with hu | hu
    · obtain ⟨c, hcT, hcx⟩ := mem_iUnion₂.mp hu
      exact ⟨.inl c, Finset.inl_mem_disjSum.mpr hcT, hcx⟩
    · obtain ⟨j, hjJ, hxj⟩ := mem_iUnion₂.mp hu
      exact ⟨.inr j, Finset.inr_mem_disjSum.mpr hjJ, hxj⟩
  · intro i hi x hx
    obtain ⟨hδx, hRx, _⟩ := hReg hi hx
    refine ⟨hδx, hRx, ?_⟩
    cases i with
    | inl c => exact hTconst c (Finset.inl_mem_disjSum.mp hi) x hx
    | inr j => exact hJconst j (Finset.inr_mem_disjSum.mp hi) x hx
  · intro i hi
    have hMeas : MeasurableSet (D i) := by
      cases i with
      | inl c => exact Metric.isClosed_closedBall.measurableSet
      | inr j =>
        exact (isClosed_le continuous_norm continuous_const).measurableSet.diff
          (isClosed_le continuous_norm continuous_const).measurableSet
    refine ⟨?_, ?_, integrable_finiteLocalTamagawa_cutoff_atom v hMeas
      (fun x hx => (hReg hi hx).2.2)⟩
    · cases i with
      | inl c =>
        exact (norm_pos_iff.mpr ha).trans
          (lt_of_not_ge (hE (hTE (Finset.inl_mem_disjSum.mp hi))).2)
      | inr j => exact norm_pos_iff.mpr (mul_ne_zero ha (pow_ne_zero _ hπ.ne_zero))
    · cases i with
      | inl c => exact hB c
      | inr j => exact hB 0
  · intro y
    change (∑ j ∈ T.disjSum J, ‖tamagawaFourier μv ψ atom(D j) y‖) ≤ C / (1 + ‖y‖)
    rw [Finset.sum_disjSum]
    exact sum_norm_finiteLocalTamagawaFourier_cutoff_cells_le v ha had hπ E T hTE hE J hJ y

end RiemannMasullo
