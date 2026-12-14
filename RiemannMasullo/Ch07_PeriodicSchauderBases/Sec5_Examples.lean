module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec5
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A ternary difference and the endpoint obstruction to a supported lift -/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped NNReal

namespace RiemannMasullo.TernaryDifference

local instance instSecondCountableSec5Examples : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

local notation "two" => Units.mk0 (2 : ℝ≥0) two_ne_zero
local notation "three" => Units.mk0 (3 : ℝ≥0) (by norm_num)
local notation "six" => Units.mk0 (6 : ℝ≥0) (by norm_num)
local notation "nine" => Units.mk0 (9 : ℝ≥0) (by norm_num)
local notation "μ" => ContinuousMonoidHom.id ℝ≥0ˣ
local notation "hμ" => (And.intro isProperMap_id (exists_ne (1 : ℝ≥0ˣ)) : IsModulation μ)
local notation "E" => ModulatedExponentialDecay μ (univ : Set ℝ)
local notation "Δ" => modulatedCyclicDifference μ three hμ surjective_id univ
  ordConnected_univ univ_nonempty
local notation "Φ" => modulatedPeriodization μ three hμ surjective_id (by norm_num)

private theorem three_mul_three : three * three = nine := by
  apply Units.ext
  change (3 : ℝ≥0) * 3 = 9
  norm_num

/-- Paper: Example 7.5.2.4, p. 367. For a = b = 3 the window is [1,9] and
the primitive window with its shifted left endpoint is [3,9]. -/
theorem windows :
    Icc (three / three) (three * three) = Icc 1 nine ∧
      Icc (three * (three / three)) (three * three) = Icc three nine := by
  simp only [div_self', mul_one, three_mul_three, and_self]

private theorem strictMono_log :
    StrictMono (fun x : ℝ≥0ˣ ↦ (positiveRealLogEquiv x).toAdd) := by
  intro x y hxy
  change (positiveRealLogEquiv x).toAdd < (positiveRealLogEquiv y).toAdd
  rw [positiveRealLogEquiv_apply, positiveRealLogEquiv_apply]
  exact Real.log_lt_log (NNReal.coe_pos.mpr x.zero_lt) (NNReal.coe_lt_coe.mpr hxy)

/-- Paper: Example 7.5.2.4, p. 367. One can choose a smooth test supported
strictly between three and nine with value one at six. -/
theorem exists_test : ∃ w : E, tsupport w.val ⊆ Ioo three nine ∧ w.val six = 1 := by
  let e : ℝ≥0ˣ ≃ₜ ℝ := positiveRealLogEquiv.toHomeomorph
  have he : StrictMono e := strictMono_log
  have h6 : e six ∈ Ioo (e three) (e nine) :=
    ⟨he (show (3 : ℝ≥0) < 6 by norm_num), he (show (6 : ℝ≥0) < 9 by norm_num)⟩
  obtain ⟨ρ, hρ, hc, hs, -, hρ6⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioo.mem_nhds h6)
  let ρc : ℝ → ℂ := Complex.ofRealCLM ∘ ρ
  have hc' : HasCompactSupport ρc := hc.comp_left Complex.ofReal_zero
  have hρ' : tsupport ρc ⊆ Ioo (e three) (e nine) :=
    (tsupport_comp_subset Complex.ofReal_zero ρ).trans hρ
  let b := hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)
  obtain ⟨S, hS⟩ := schwartzBruhat_realCoordinate_equiv positiveRealLogEquiv
  let f : ℝ≥0ˣ → ℂ := ρc ∘ e
  have hf : (S b).val = f := funext (hS b)
  have hfc : HasCompactSupport f :=
    (e.isCompact_preimage.mpr hc').of_isClosed_subset (isClosed_tsupport _) <|
      tsupport_comp_subset_preimage ρc e.continuous
  have hmem : f ∈ bruhatCompactSupportSubmodule ℝ≥0ˣ :=
    ⟨(mem_bruhatSmoothSubmodule_iff f).mpr (hf ▸ schwartzBruhat_isBruhatSmooth (S b)), hfc⟩
  refine ⟨⟨f, bruhatCompactSupport_le_modulatedExponentialDecay μ univ hμ surjective_id hmem⟩,
    fun x hx ↦ ?_, ?_⟩
  · have hp := hρ' (tsupport_comp_subset_preimage ρc e.continuous hx)
    exact ⟨he.lt_iff_lt.mp hp.1, he.lt_iff_lt.mp hp.2⟩
  · change ((ρ (e six) : ℝ) : ℂ) = 1
    rw [hρ6, Complex.ofReal_one]

variable (w : {w : E // tsupport w.val ⊆ Ioo three nine ∧ w.val six = 1})

/-- Paper: Example 7.5.2.4, p. 367. The example's function is the section's
cyclic difference at three. -/
theorem difference_apply (t : ℝ≥0ˣ) : (Δ w.val).val t = w.val.val t - w.val.val (three * t) := by
  exact modulatedCyclicDifference_apply μ three hμ surjective_id univ
    ordConnected_univ univ_nonempty w.val t

/-- Paper: Example 7.5.2.4, p. 367. The second term is supported in (1,3). -/
theorem translate_support : tsupport (fun t ↦ w.val.val (three * t)) ⊆ Ioo 1 three := by
  intro t ht
  have ht' : three * t ∈ Ioo three nine :=
    w.property.1 (tsupport_comp_subset_preimage w.val.val
      (continuous_const.mul continuous_id) ht)
  refine ⟨(mul_lt_mul_iff_left three).mp ?_, (mul_lt_mul_iff_left three).mp ?_⟩
  · simpa only [mul_one] using ht'.1
  · simpa only [three_mul_three] using ht'.2

private theorem one_lt_three : (1 : ℝ≥0ˣ) < three :=
  show (1 : ℝ≥0) < 3 by norm_num

private theorem mem_window_of_tsupport (l r : ℝ≥0ˣ) (f : E)
    (hf : tsupport f.val ⊆ Icc l r) : f ∈ modulatedCompactSupportSubmodule μ (Icc l r) := by
  let e : ℝ≥0ˣ ≃ₜ ℝ := positiveRealLogEquiv.toHomeomorph
  have he : StrictMono e := strictMono_log
  have hI : Icc l r = e ⁻¹' Icc (e l) (e r) :=
    Set.ext fun _ ↦ and_congr he.le_iff_le.symm he.le_iff_le.symm
  have hc : IsCompact (Icc l r) := hI ▸ e.isCompact_preimage.mpr isCompact_Icc
  exact (mem_modulatedCompactSupportSubmodule_iff μ _ hc.isClosed f).mpr
    ⟨hc.of_isClosed_subset (isClosed_tsupport _) hf, hf⟩

private theorem difference_tsupport : tsupport (Δ w.val).val ⊆ Icc 1 nine := by
  rw [show (Δ w.val).val = w.val.val - (fun t ↦ w.val.val (three * t)) from
    funext (difference_apply w)]
  have hw : tsupport w.val.val ⊆ Icc three nine := w.property.1.trans Ioo_subset_Icc_self
  refine (tsupport_sub _ _).trans (union_subset (hw.trans (Icc_subset_Icc_left one_lt_three.le)) ?_)
  have h39 : three ≤ nine := show (3 : ℝ≥0) ≤ 9 by norm_num
  exact (translate_support w).trans (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl h39))

/-- Paper: Example 7.5.2.4, p. 367. The difference belongs to the fixed-support
space for [1,9] and its primitive to that for [3,9]. -/
theorem supported_difference : Δ w.val ∈ modulatedCompactSupportSubmodule μ (Icc 1 nine) ∧
    w.val ∈ modulatedCompactSupportSubmodule μ (Icc three nine) := by
  exact ⟨mem_window_of_tsupport 1 nine _ (difference_tsupport w),
    mem_window_of_tsupport three nine _ (w.property.1.trans Ioo_subset_Icc_self)⟩

private theorem orbit_strictMono (t : ℝ≥0ˣ) : StrictMono (fun j : ℤ ↦ three ^ j * t) :=
  fun _ _ hij ↦ (mul_lt_mul_iff_right t).mpr (zpow_right_strictMono one_lt_three hij)

private theorem three_mul_zpow_mul (j : ℤ) (t : ℝ≥0ˣ) :
    three * (three ^ j * t) = three ^ (j + 1) * t := by
  rw [zpow_add_one, mul_comm (three ^ j) three, mul_assoc]

private theorem test_zero_of_notMem {t : ℝ≥0ˣ} (ht : t ∉ Ioo three nine) : w.val.val t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ ht (w.property.1 h)

/-- Paper: Example 7.5.2.4, p. 367. On the orbit of two the difference is minus
one at two, one at six, and zero at every other orbit point. -/
theorem orbit_of_two (t : ℝ≥0ˣ) (ht : ∃ j : ℤ, t = three ^ j * two) :
    (Δ w.val).val t = if t = two then -1 else if t = six then 1 else 0 := by
  obtain ⟨j, rfl⟩ := ht
  have h0 : three ^ (0 : ℤ) * two = two := by rw [zpow_zero, one_mul]
  have h1 : three ^ (1 : ℤ) * two = six := by
    rw [zpow_one]
    apply Units.ext
    change (3 : ℝ≥0) * 2 = 6
    norm_num
  have h2 : nine ≤ three ^ (2 : ℤ) * two := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, three_mul_three]
    change (9 : ℝ≥0) ≤ 9 * 2
    norm_num
  have hm := orbit_strictMono two
  have hw (i : ℤ) : w.val.val (three ^ i * two) = if i = 1 then 1 else 0 := by
    by_cases hi : i = 1
    · rw [ite_eq_left hi, hi, h1]
      exact w.property.2
    rw [ite_eq_right hi]
    apply test_zero_of_notMem w
    intro hx
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hle : three ^ i * two ≤ three ^ (0 : ℤ) * two := hm.monotone (by omega)
      rw [h0] at hle
      exact hx.1.not_ge (hle.trans (show (2 : ℝ≥0) ≤ 3 by norm_num))
    · have hle : three ^ (2 : ℤ) * two ≤ three ^ i * two := hm.monotone (by omega)
      exact hx.2.not_ge (h2.trans hle)
  have hj0 : three ^ j * two = two ↔ j = 0 := by
    simpa only [h0] using (hm.injective.eq_iff (a := j) (b := 0))
  have hj1 : three ^ j * two = six ↔ j = 1 := by
    simpa only [h1] using (hm.injective.eq_iff (a := j) (b := 1))
  rw [difference_apply, three_mul_zpow_mul, hw, hw]
  simp only [hj0, hj1]
  by_cases hj : j = 0
  · simp [hj]
  · have hnext : j + 1 ≠ 1 := by omega
    by_cases hj' : j = 1 <;> simp [hj, hj', hnext]

private theorem exists_orbit_above (t r : ℝ≥0ˣ) : ∃ n : ℕ, r < three ^ n * t := by
  obtain ⟨n, hn⟩ := exists_lt_pow one_lt_three (r / t)
  exact ⟨n, div_lt_iff_lt_mul.mp hn⟩

/-- Paper: Example 7.5.2.4, p. 367. Only finitely many terms on each orbit are nonzero. -/
theorem orbit_finite (t : ℝ≥0ˣ) :
    (support (fun j : ℤ ↦ (Δ w.val).val (three ^ j * t))).Finite := by
  obtain ⟨a, ha⟩ := exists_pow_lt (inv_lt_one'.mpr one_lt_three) (1 / t)
  obtain ⟨b, hb⟩ := exists_orbit_above t nine
  have hlo : three ^ (-(a : ℤ)) * t < 1 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact lt_div_iff_mul_lt.mp ha
  rw [← zpow_natCast] at hb
  refine (Set.finite_Icc (-(a : ℤ)) (b : ℤ)).subset fun j hj ↦ ?_
  have hx := difference_tsupport w (subset_tsupport (Δ w.val).val hj)
  have hm := orbit_strictMono t
  exact ⟨hm.le_iff_le.mp (hlo.le.trans hx.1), hm.le_iff_le.mp (hx.2.trans hb.le)⟩

/-- Paper: Example 7.5.2.4, p. 367. The orbit sums vanish on the whole quotient. -/
theorem periodization_zero : Φ (Δ w.val) = 0 := by
  refine Subtype.ext (funext fun z ↦ QuotientGroup.induction_on z fun t ↦ ?_)
  change Φ (Δ w.val) (QuotientGroup.mk t) = (0 : ℂ)
  have h3 : 1 < (μ three).val := one_lt_three
  have hs := modulatedPeriodization_hasSum μ three hμ surjective_id h3 w.val t
  have hshift := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hs
  have hz := hs.sub hshift
  rw [sub_self] at hz
  apply (modulatedPeriodization_hasSum μ three hμ surjective_id h3 (Δ w.val) t).unique
  exact hz.congr_fun fun j ↦ by
    rw [difference_apply, three_mul_zpow_mul]
    rfl

/-- Paper: Example 7.5.2.4, p. 367. The forward sum up to N leaves just the
two endpoint terms of the primitive. -/
theorem forward_partial_sum (t : ℝ≥0ˣ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (Δ w.val).val (three ^ j * t) =
      w.val.val t - w.val.val (three ^ (N + 1) * t) := by
  calc
    _ = ∑ j ∈ Finset.range (N + 1),
        (w.val.val (three ^ j * t) - w.val.val (three ^ (j + 1) * t)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [difference_apply, pow_succ', mul_assoc]
    _ = _ := by
      simpa only [pow_zero, one_mul] using
        Finset.sum_range_sub' (fun j : ℕ ↦ w.val.val (three ^ j * t)) (N + 1)

/-- Paper: Example 7.5.2.4, p. 367. The terminal term vanishes for all
sufficiently large N. -/
theorem terminal_eventually_zero (t : ℝ≥0ˣ) :
    ∀ᶠ N : ℕ in atTop, w.val.val (three ^ (N + 1) * t) = 0 := by
  obtain ⟨n, hn⟩ := exists_orbit_above t nine
  filter_upwards [eventually_ge_atTop n] with N hN
  apply test_zero_of_notMem w
  intro hx
  have hle : three ^ n * t ≤ three ^ (N + 1) * t :=
    (mul_le_mul_iff_right t).mpr (pow_le_pow_right' one_lt_three.le (hN.trans (Nat.le_succ N)))
  exact (hn.trans_le hle).not_gt hx.2

/-- Paper: Example 7.5.2.4, p. 367. The forward series gives the primitive at t. -/
theorem forward_sum (t : ℝ≥0ˣ) :
    HasSum (fun j : ℕ ↦ (Δ w.val).val (three ^ j * t)) (w.val.val t) := by
  have hs : Summable (fun j : ℕ ↦ (Δ w.val).val (three ^ j * t)) := by
    have h := modulatedPeriodization_hasSum μ three hμ surjective_id (by norm_num) (Δ w.val) t
    simpa only [Function.comp_def, zpow_natCast] using
      h.summable.comp_injective (show Injective (fun n : ℕ ↦ (n : ℤ)) from Int.ofNat_injective)
  have hlimit : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1),
      (Δ w.val).val (three ^ j * t)) atTop (𝓝 (w.val.val t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [terminal_eventually_zero w t] with N hN
    rw [forward_partial_sum, hN, sub_zero]
  have hsum := hs.hasSum
  have heq := tendsto_nhds_unique (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hlimit
  exact heq ▸ hsum

/-- Paper: Example 7.5.2.4, p. 367. The forward sum at two is zero. -/
theorem forward_sum_two : HasSum (fun j : ℕ ↦ (Δ w.val).val (three ^ j * two)) 0 := by
  have htwo : w.val.val two = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hlt := (w.property.1 h).1
    norm_num [← Units.val_lt_val, Units.val_mk0] at hlt
  simpa only [htwo] using forward_sum w two

/-- Paper: Example 7.5.2.4, p. 367. The forward sum at six is one. -/
theorem forward_sum_six : HasSum (fun j : ℕ ↦ (Δ w.val).val (three ^ j * six)) 1 := by
  simpa only [w.property.2] using forward_sum w six

/-- Paper: Example 7.5.2.4, p. 367. The orbit of one meets [1,3] exactly
at its two endpoints. -/
theorem orbit_window : (Subgroup.zpowers three : Set ℝ≥0ˣ) ∩ Icc 1 three = {1, three} := by
  have hthree : (1 : ℝ≥0ˣ) < three := by
    norm_num [← Units.val_lt_val, Units.val_mk0]
  ext t
  constructor
  · rintro ⟨ht, hI⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    have hmono := zpow_right_strictMono hthree
    have h₀ : 0 ≤ j := hmono.le_iff_le.mp (by simpa only [zpow_zero] using hI.1)
    have h₁ : j ≤ 1 := hmono.le_iff_le.mp (by simpa only [zpow_one] using hI.2)
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> simp
  · intro ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact ⟨Subgroup.one_mem _, le_rfl, hthree.le⟩
    · rw [Set.mem_singleton_iff] at ht
      subst t
      exact ⟨Subgroup.mem_zpowers _, hthree.le, le_rfl⟩

local notation "shortWindow" => modulatedCompactSupportSubmodule μ (Icc 1 three)

private theorem shortWindow_support_subset (f : shortWindow) :
    support f.val.val ⊆ Icc 1 three := by
  have hclosed : IsClosed (Icc (1 : ℝ≥0ˣ) three) :=
    (isClosed_Icc (a := (1 : ℝ≥0)) (b := 3)).preimage Units.continuous_val
  have hs := ((mem_modulatedCompactSupportSubmodule_iff μ _ hclosed f.val).mp f.property).2
  exact (subset_tsupport _).trans hs

/-- Paper: Example 7.5.2.4, p. 367. A smooth test supported in the shorter
window vanishes at both endpoints. -/
theorem endpoints_zero (f : shortWindow) : f.val.val 1 = 0 ∧ f.val.val three = 0 := by
  let e : ℝ≥0ˣ ≃ₜ Ioi (0 : ℝ) := Nonneg.unitsHomeomorphPos ℝ
  let : OrderTopology ℝ≥0ˣ := ⟨e.isInducing.eq_induced.trans
    ((show StrictMono e from fun _ _ h ↦ h).induced_topology_eq_preorder
      (e.surjective.range_eq ▸ ordConnected_univ))⟩
  have hf := modulationWeight_mem_schwartzBruhat μ univ ⟨0, mem_univ _⟩ f.val
  rw [modulationWeight_zero] at hf
  have hc : Continuous f.val.val := schwartzBruhat_continuous ⟨f.val.val, hf⟩
  have hs := interior_maximal (shortWindow_support_subset f) hc.isOpen_support
  rw [interior_Icc] at hs
  exact ⟨notMem_support.mp fun h ↦ lt_irrefl _ (hs h).1,
    notMem_support.mp fun h ↦ lt_irrefl _ (hs h).2⟩

/-- Paper: Example 7.5.2.4, p. 367. Every periodization from the shorter window
vanishes at the quotient point representing the orbit of one. -/
theorem short_periodization_zero (f : shortWindow) : Φ f.val 1 = 0 := by
  have hend := endpoints_zero f
  have hz (j : ℤ) : f.val.val (three ^ j * (1 : ℝ≥0ˣ)) = 0 := by
    rw [mul_one]
    apply notMem_support.mp
    intro h
    have hj : three ^ j ∈ (Subgroup.zpowers three : Set ℝ≥0ˣ) ∩ Icc 1 three :=
      ⟨Subgroup.zpow_mem_zpowers three j, shortWindow_support_subset f h⟩
    rw [orbit_window, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with hj | hj
    · exact h ((congrArg f.val.val hj).trans hend.1)
    · exact h ((congrArg f.val.val hj).trans hend.2)
  have hsum := modulatedPeriodization_hasSum μ three hμ surjective_id (by norm_num) f.val 1
  exact hsum.unique (hasSum_zero.congr_fun hz)

/-- Paper: Example 7.5.2.4, p. 367. The constant one on the quotient has no
smooth lift supported in [1,3]. -/
theorem no_supported_lift_one : ¬ ∃ f : shortWindow, ∀ q, Φ f.val q = 1 := by
  rintro ⟨f, hf⟩
  exact zero_ne_one ((short_periodization_zero f).symm.trans (hf 1))

end RiemannMasullo.TernaryDifference
