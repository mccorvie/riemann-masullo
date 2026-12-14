module

public import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec6
public import Mathlib.Analysis.Analytic.Order
public import RiemannMasullo.ForMathlib.MeasureTheory.Group.Arithmetic

/-! # Mellin coordinates for the differences at two and four -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped NNReal

set_option quotPrecheck false

namespace RiemannMasullo.TwoFourDifferences

local instance instSecondCountableSec6Examples : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
local instance instBorelSpaceSec6Examples : BorelSpace ℝ≥0ˣ :=
  borelSpace_units_of_continuousInv₀ ℝ≥0
local instance instPositiveRealHaarSec6Examples : positiveRealHaar.IsHaarMeasure :=
  positiveRealHaar_isHaarMeasure_of_lebesgue

local notation "p" => ContinuousMonoidHom.id ℝ≥0ˣ
local notation "hp" => (And.intro isProperMap_id (exists_ne (1 : ℝ≥0ˣ)) : IsModulation p)
local notation "E" => ModulatedExponentialDecay p (univ : Set ℝ)
local notation "two" => Units.mk0 (2 : ℝ≥0) two_ne_zero
local notation "four" => Units.mk0 (4 : ℝ≥0) (by norm_num)
local notation "P" => modulatedDifferenceProduct p hp surjective_id univ ordConnected_univ
  univ_nonempty [two, four]
local notation "logProfile" => (identityModulationExponentialDecay_equiv univ ordConnected_univ
  univ_nonempty).choose.symm
local notation "M" => ((logProfile).trans
  (positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty))

/-- Paper: Example 7.6.1.7, p. 379. The Mellin multiplier is the product of the
two simple difference factors. -/
def multiplier (s : ℂ) : ℂ := (1 - (2 : ℂ) ^ (-s)) * (1 - (4 : ℂ) ^ (-s))

/-- The inverse of the identity-modulation equivalence gives the logarithmic profile. -/
private theorem logProfile_apply (h : E) (r : ℝ≥0ˣ) :
    (logProfile h).val (Real.log (r.val : ℝ)) = h.val r := by
  let he := identityModulationExponentialDecay_equiv univ ordConnected_univ univ_nonempty
  have hr := he.choose_spec (he.choose.symm h) r
  rw [he.choose.apply_symm_apply] at hr
  exact hr.symm

private theorem neg_cpow_eq_exp {a : ℝ} (ha : 0 < a) (s : ℂ) :
    (a : ℂ) ^ (-s) = Complex.exp (-((Real.log a : ℂ) * s)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log ha.le, mul_neg]

private theorem mellin_single_difference (a : ℝ≥0ˣ) (ha : 1 < a.val) (h : E) (s : ℂ) :
    (M (modulatedDifferenceProduct p hp surjective_id univ ordConnected_univ
      univ_nonempty [a] h)).val s =
      (1 - ((a.val : ℝ) : ℂ) ^ (-s)) * (M h).val s := by
  obtain ⟨e, T, he, hT, hΔ, _, _⟩ := repeatedCyclicDifference_mellin a ha hp surjective_id
  have hprofile (f : E) : logProfile f = e.symm f := by
    apply Subtype.ext
    funext x
    let t := positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
    have ht : Real.log (t.val : ℝ) = x := by
      rw [← positiveRealLogEquiv_apply, positiveRealLogEquiv.apply_symm_apply]
      rfl
    rw [← ht, logProfile_apply, ← he, e.apply_symm_apply]
  let A := positiveRealFourierMellin univ isOpen_univ ordConnected_univ univ_nonempty
  change (A (logProfile _)).val s = _ * (A (logProfile h)).val s
  rw [hprofile, hprofile, hΔ, hT]
  rw [neg_cpow_eq_exp (NNReal.coe_pos.mpr (Units.zero_lt a))]

/-- Paper: Example 7.6.1.7, p. 379. The Mellin transform of the product of the
two differences acts by this multiplier on the transform of h. -/
theorem mellin_product (h : E) (s : ℂ) : (M (P h)).val s = multiplier s * (M h).val s := by
  let Δ (a : ℝ≥0ˣ) := modulatedDifferenceProduct p hp surjective_id univ ordConnected_univ
    univ_nonempty [a]
  change (M (Δ two (Δ four h))).val s = _
  rw [mellin_single_difference two (by change (1 : ℝ≥0) < 2; norm_num),
    mellin_single_difference four (by change (1 : ℝ≥0) < 4; norm_num)]
  change (1 - (2 : ℂ) ^ (-s)) * ((1 - (4 : ℂ) ^ (-s)) * (M h).val s) = _
  exact (mul_assoc _ _ _).symm

/-- Paper: Example 7.6.1.7, p. 379. The node indexed by k is pi i k divided by log two. -/
def node (k : ℤ) : ℂ := Real.pi * Complex.I * k / Real.log 2

private theorem log_two_ne_zero : (Real.log 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'

private theorem log_two_mul_node (k : ℤ) :
    (Real.log 2 : ℂ) * node k = Real.pi * Complex.I * k := by
  change (Real.log 2 : ℂ) * ((Real.pi : ℂ) * Complex.I * k / Real.log 2) = _
  rw [mul_comm, div_mul_cancel₀ _ log_two_ne_zero]

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero, two_mul]

private theorem four_cpow_eq_sq (s : ℂ) : (4 : ℂ) ^ (-s) = ((2 : ℂ) ^ (-s)) ^ 2 := by
  change ((4 : ℝ) : ℂ) ^ (-s) = (((2 : ℝ) : ℂ) ^ (-s)) ^ 2
  rw [neg_cpow_eq_exp (by norm_num : (0 : ℝ) < 4),
    neg_cpow_eq_exp (by norm_num : (0 : ℝ) < 2), log_four, pow_two, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem four_cpow_eq_one_iff (s : ℂ) :
    (4 : ℂ) ^ (-s) = 1 ↔ ∃ k : ℤ, s = node k := by
  change ((4 : ℝ) : ℂ) ^ (-s) = 1 ↔ _
  rw [neg_cpow_eq_exp (by norm_num : (0 : ℝ) < 4), log_four, Complex.exp_eq_one_iff]
  push_cast
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    unfold node
    push_cast
    apply (eq_div_iff log_two_ne_zero).mpr
    linear_combination -hk / 2
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    rw [mul_assoc, log_two_mul_node]
    push_cast
    ring

/-- Paper: Example 7.6.1.7, p. 379. The indicated nodes exhaust the zeros of the multiplier. -/
theorem zeros (s : ℂ) : multiplier s = 0 ↔ ∃ k : ℤ, s = node k := by
  change (1 - (2 : ℂ) ^ (-s)) * (1 - (4 : ℂ) ^ (-s)) = 0 ↔ _
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have himp : 1 = (2 : ℂ) ^ (-s) → 1 = (4 : ℂ) ^ (-s) := by
    intro h
    rw [four_cpow_eq_sq, ← h, one_pow]
  rw [or_iff_right_of_imp himp, eq_comm (a := (1 : ℂ)), four_cpow_eq_one_iff]

/-- Paper: Example 7.6.1.7, p. 379. At every node the power of four is one. -/
theorem four_at_node (k : ℤ) : (4 : ℂ) ^ (-node k) = 1 := by
  exact (four_cpow_eq_one_iff _).mpr ⟨k, rfl⟩

/-- Paper: Example 7.6.1.7, p. 379. The corresponding power of two alternates in sign. -/
theorem two_at_node (k : ℤ) : (2 : ℂ) ^ (-node k) = (-1 : ℂ) ^ k := by
  change ((2 : ℝ) : ℂ) ^ (-node k) = _
  rw [neg_cpow_eq_exp (by norm_num : (0 : ℝ) < 2), log_two_mul_node,
    show -((Real.pi : ℂ) * Complex.I * k) = (k : ℂ) * -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private theorem factor_analyticAt {a : ℝ} (ha : 0 < a) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ 1 - (a : ℂ) ^ (-w)) s := by
  simp_rw [neg_cpow_eq_exp ha]
  exact (show Differentiable ℂ (fun w : ℂ ↦ 1 - Complex.exp (-((Real.log a : ℂ) * w))) by
    fun_prop).analyticAt s

private theorem factor_order_of_cpow_eq_one {a : ℝ} (ha : 1 < a) {s : ℂ}
    (hs : (a : ℂ) ^ (-s) = 1) : analyticOrderAt (fun w : ℂ ↦ 1 - (a : ℂ) ^ (-w)) s = 1 := by
  have ha' : 0 < a := zero_lt_one.trans ha
  apply (factor_analyticAt ha' s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · exact sub_eq_zero.mpr hs.symm
  · simp_rw [neg_cpow_eq_exp ha']
    have hd := (((hasDerivAt_id s).const_mul (Real.log a : ℂ)).neg.cexp).const_sub 1
    apply hd.deriv.trans_ne
    have hlog : (Real.log a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos ha).ne'
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.exp_ne_zero _)
      (neg_ne_zero.mpr (mul_ne_zero hlog one_ne_zero)))

/-- Paper: Example 7.6.1.7, p. 379. The second factor has a simple zero at every node. -/
theorem four_factor_order (k : ℤ) :
    analyticOrderAt (fun s : ℂ ↦ 1 - (4 : ℂ) ^ (-s)) (node k) = 1 := by
  exact factor_order_of_cpow_eq_one (by norm_num : (1 : ℝ) < 4) (four_at_node k)

private theorem two_at_node_eq_one_iff (k : ℤ) : (2 : ℂ) ^ (-node k) = 1 ↔ Even k := by
  rw [two_at_node, neg_one_zpow_eq_ite]
  by_cases hk : Even k <;> norm_num [hk]

/-- Paper: Example 7.6.1.7, p. 379. The first factor has a simple zero at even
nodes and is nonzero at odd nodes. -/
theorem two_factor_order (k : ℤ) :
    analyticOrderAt (fun s : ℂ ↦ 1 - (2 : ℂ) ^ (-s)) (node k) = if Even k then 1 else 0 := by
  split_ifs with hk
  · exact factor_order_of_cpow_eq_one (by norm_num : (1 : ℝ) < 2)
      ((two_at_node_eq_one_iff k).mpr hk)
  · apply (factor_analyticAt (by norm_num : (0 : ℝ) < 2) (node k)).analyticOrderAt_eq_zero.mpr
    exact fun h ↦ hk ((two_at_node_eq_one_iff k).mp (sub_eq_zero.mp h).symm)

/-- Paper: Example 7.6.1.7, p. 379. The product has a double zero at each even
node and a simple zero at each odd node. -/
theorem multiplier_order (k : ℤ) :
    analyticOrderAt multiplier (node k) = if Even k then 2 else 1 := by
  have htwo : AnalyticAt ℂ (fun s : ℂ ↦ 1 - (2 : ℂ) ^ (-s)) (node k) :=
    factor_analyticAt (by norm_num : (0 : ℝ) < 2) (node k)
  have hfour : AnalyticAt ℂ (fun s : ℂ ↦ 1 - (4 : ℂ) ^ (-s)) (node k) :=
    factor_analyticAt (by norm_num : (0 : ℝ) < 4) (node k)
  change analyticOrderAt (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (-s)) * (1 - (4 : ℂ) ^ (-s))) (node k) = _
  rw [analyticOrderAt_fun_mul htwo hfour, two_factor_order, four_factor_order]
  by_cases hk : Even k <;> simp [hk, one_add_one_eq_two]

local notation "generators" => (![two, four] : Fin 2 → ℝ≥0ˣ)
local notation "ξ" => (fun k : ℤ ↦ modulationFrequency p (Real.pi * k / Real.log 2))
local notation "mult" => modulatedPeriodicMultiplicity p 1 generators

private theorem frequency_apply (k : ℤ) (r : ℝ≥0ˣ) :
    ((ξ k r : Circle) : ℂ) = ((r.val : ℝ) : ℂ) ^ node k := by
  change (Circle.exp ((Real.pi * k / Real.log 2) * Real.log (r.val : ℝ)) : ℂ) = _
  rw [coe_circleExp_mul_log]
  congr 1
  unfold node
  push_cast
  ring

private theorem mem_fiber_iff_at_node (k : ℤ) (r : ℝ≥0ˣ) :
    ξ k ∈ modulatedCyclicAnnihilatorFiber p 1 r ↔ ((r.val : ℝ) : ℂ) ^ (-node k) = 1 := by
  have hres (u : (p).toMonoidHom.ker) : ξ k u.val = (1 : PontryaginDual (p).toMonoidHom.ker) u := by
    have hu : u.val = 1 := u.property
    change ξ k u.val = 1
    rw [hu, map_one]
  rw [mem_modulatedCyclicAnnihilatorFiber_iff, and_iff_left hres, ← Circle.coe_eq_one,
    frequency_apply, Complex.cpow_neg, inv_eq_one]

/-- Paper: Example 7.6.1.7, p. 379. The section's multiplicity counts one
coordinate at odd k and two at even k. -/
theorem coordinate_count (k : ℤ) : mult (ξ k) = if Even k then 2 else 1 := by
  classical
  have htwo : ξ k ∈ modulatedCyclicAnnihilatorFiber p 1 two ↔ Even k :=
    (mem_fiber_iff_at_node k two).trans (two_at_node_eq_one_iff k)
  have hfour : ξ k ∈ modulatedCyclicAnnihilatorFiber p 1 four :=
    (mem_fiber_iff_at_node k four).mpr (four_at_node k)
  calc
    mult (ξ k) = ∑ i : Fin 2,
        if ξ k ∈ modulatedCyclicAnnihilatorFiber p 1 (generators i) then 1 else 0 :=
      Finset.natCast_card_filter (R := ℕ) _ _
    _ = _ := by
      rw [Fin.sum_univ_two]
      change ((if ξ k ∈ modulatedCyclicAnnihilatorFiber p 1 two then 1 else 0) +
        (if ξ k ∈ modulatedCyclicAnnihilatorFiber p 1 four then 1 else 0) : ℕ) = _
      by_cases hk : Even k <;> simp [htwo, hfour, hk]

local notation "H" => modulatedDecayIsotype p univ (mem_univ (0 : ℝ)) 1
local notation "R" => (modulatedIsotypicDifferenceProduct p hp surjective_id 1 univ
  ordConnected_univ (mem_univ (0 : ℝ)) (List.ofFn generators)).range
local notation "coord" => modulatedQuotientLogMoment p hp surjective_id 1 generators
  (by intro i; fin_cases i <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  positiveRealHaar

private theorem mellin_log_moment_haar (h : E) (r : ℕ) (s : ℂ) :
    mellin (fun t : ℝ ↦ (Real.log t : ℂ) ^ r * (logProfile h).val (Real.log t)) s =
      ∫ t : ℝ≥0ˣ, h.val t * ((t.val : ℝ) : ℂ) ^ s * (Real.log (t.val : ℝ) : ℂ) ^ r
        ∂positiveRealHaar := by
  let e (x : ℝ) : ℝ≥0ˣ := Units.mk0 (Real.exp x).toNNReal (by positivity)
  have hexp (x : ℝ) : ((e x).val : ℝ) = Real.exp x :=
    Real.coe_toNNReal _ (Real.exp_pos x).le
  have hlog (x : ℝ) : Real.log ((e x).val : ℝ) = x := by rw [hexp, Real.log_exp]
  have he : e = fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x) := by
    funext x
    apply positiveRealLogEquiv.injective
    rw [positiveRealLogEquiv.apply_symm_apply]
    exact Multiplicative.toAdd.injective ((positiveRealLogEquiv_apply (e x)).trans (hlog x))
  have hemb : Topology.IsClosedEmbedding e := by
    rw [he]
    exact positiveRealLogEquiv.symm.toHomeomorph.isClosedEmbedding
  change _ = ∫ t : ℝ≥0ˣ, _ ∂volume.map e
  rw [hemb.integral_map, mellin, ← integral_comp_exp]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hh := logProfile_apply h (e x)
  rw [hlog] at hh
  have hpow : (Real.exp x : ℂ) * (Real.exp x : ℂ) ^ (s - 1) = (Real.exp x : ℂ) ^ s := by
    simpa only [Complex.cpow_one, show (1 : ℂ) + (s - 1) = s by ring] using
      (Complex.cpow_add (1 : ℂ) (s - 1) (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne')).symm
  simp only [Complex.real_smul, smul_eq_mul, Real.log_exp, hh, hexp]
  rw [← mul_assoc, hpow]
  ring

private theorem mellin_value_haar (h : E) (s : ℂ) :
    (M h).val s = ∫ t : ℝ≥0ˣ, h.val t * ((t.val : ℝ) : ℂ) ^ s ∂positiveRealHaar := by
  exact (positiveRealFourierMellin_apply univ isOpen_univ ordConnected_univ univ_nonempty
    (logProfile h) s (mem_univ _)).trans (by
      simpa only [pow_zero, one_mul, mul_one] using mellin_log_moment_haar h 0 s)

/-- Paper: Example 7.6.1.7, p. 379. The value coordinate on the quotient at
every k is the Mellin sample of a representative. -/
theorem value_coordinate (k : ℤ) (h : H) :
    coord ⟨(ξ k, 0), by change 0 < mult (ξ k); rw [coordinate_count]; split <;> decide⟩ ((R).mkQ h) =
      (M h.val).val (node k) := by
  refine (modulatedQuotientLogMoment_mkQ p hp surjective_id 1 generators _
    positiveRealHaar _ h).trans ?_
  rw [mellin_value_haar]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  change h.val.val r * ((ξ k r : Circle) : ℂ) * (Real.log (r.val : ℝ) : ℂ) ^ (0 : ℕ) =
    h.val.val r * ((r.val : ℝ) : ℂ) ^ node k
  rw [frequency_apply, pow_zero, mul_one]

private theorem log_profile_isBigO (f : logExponentialDecaySubmodule (univ : Set ℝ)) (a : ℝ)
    (l : Filter ℝ) (hl : ∀ᶠ t in l, 0 < t) :
    Asymptotics.IsBigO l (fun t ↦ f.val (Real.log t)) (fun t ↦ t ^ (-a)) := by
  let twist := logExponentialDecayTwist univ ⟨a, mem_univ _⟩ f
  refine Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℂ 0 0 twist) ?_
  filter_upwards [hl] with t ht
  have hb := SchwartzMap.norm_le_seminorm ℂ twist (Real.log t)
  change ‖logExponentialDecayTwist univ ⟨a, mem_univ _⟩ f (Real.log t)‖ ≤ _ at hb
  have he : Real.exp (a * Real.log t) = t ^ a := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  rw [logExponentialDecayTwist_apply, norm_mul, Complex.norm_real, he,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hb
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos ht a), mul_comm]
  exact hb

private theorem mellin_derivative_haar (h : E) (s : ℂ) :
    deriv (M h).val s = ∫ r : ℝ≥0ˣ,
      h.val r * ((r.val : ℝ) : ℂ) ^ s * (Real.log (r.val : ℝ) : ℂ) ∂positiveRealHaar := by
  let f := logProfile h
  have hfun : (M h).val = mellin (fun t ↦ f.val (Real.log t)) := funext fun w ↦
    positiveRealFourierMellin_apply univ isOpen_univ ordConnected_univ univ_nonempty f w (mem_univ _)
  obtain ⟨T, _, hT⟩ := positiveRealExponentialDecay_continuous_inclusion univ (mem_univ (0 : ℝ))
  have hc : Continuous f.val := (T f).continuous.congr (hT f)
  have hloc : LocallyIntegrableOn (fun t ↦ f.val (Real.log t)) (Ioi 0) :=
    (hc.comp_continuousOn (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht)).locallyIntegrableOn
      measurableSet_Ioi
  have htop : ∀ᶠ t : ℝ in Filter.atTop, 0 < t := Filter.eventually_gt_atTop 0
  have hbot : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t := self_mem_nhdsWithin
  have hd := (mellin_hasDerivAt_of_isBigO_rpow (s := s) hloc
    (log_profile_isBigO f (s.re + 1) _ htop) (by linarith)
    (log_profile_isBigO f (s.re - 1) _ hbot) (by linarith)).2
  rw [hfun, hd.deriv]
  simpa only [pow_one, Complex.real_smul] using mellin_log_moment_haar h 1 s

/-- Paper: Example 7.6.1.7, p. 379. At each even k the second quotient
coordinate evaluates the first derivative of the Mellin transform. -/
theorem derivative_coordinate (k : ℤ) (hk : Even k) (h : H) :
    coord ⟨(ξ k, 1), by change 1 < mult (ξ k); simp [coordinate_count, hk]⟩ ((R).mkQ h) =
      deriv (M h.val).val (node k) := by
  refine (modulatedQuotientLogMoment_mkQ p hp surjective_id 1 generators _
    positiveRealHaar _ h).trans ?_
  rw [mellin_derivative_haar]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  change h.val.val r * ((ξ k r : Circle) : ℂ) * (Real.log (r.val : ℝ) : ℂ) ^ (1 : ℕ) = _
  rw [frequency_apply, pow_one]

/-- The transform of a modulated function is the ordinary Mellin transform of its profile. -/
private theorem mellin_logProfile (h : E) :
    (M h).val = mellin (fun t ↦ (logProfile h).val (Real.log t)) := by
  funext s
  exact positiveRealFourierMellin_apply univ isOpen_univ ordConnected_univ univ_nonempty
    (logProfile h) s (mem_univ _)

/-- At zero the Mellin integral of a logarithmic profile uses multiplicative Haar measure. -/
private theorem mellin_zero_eq_haar (f : ℝ → ℂ) (v : ℝ≥0ˣ → ℂ)
    (hv : ∀ r : ℝ≥0ˣ, f (Real.log (r.val : ℝ)) = v r) :
    mellin (fun t ↦ f (Real.log t)) 0 = ∫ r, v r ∂positiveRealHaar := by
  let e : ℝ ≃ₜ ℝ≥0ˣ := Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  have he (x : ℝ) : (e x).val = (Real.exp x).toNNReal := by
    exact NNReal.eq (Real.coe_toNNReal _ (Real.exp_pos x).le).symm
  have hμ : positiveRealHaar = volume.map e := by
    apply congrArg (fun g : ℝ → ℝ≥0ˣ ↦ volume.map g)
    exact funext fun x ↦ Units.ext (he x).symm
  rw [mellin, hμ, e.measurableEmbedding.integral_map,
    ← integral_comp_log_Ioi_zero (fun x ↦ v (e x))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hval : ((e (Real.log t)).val : ℝ) = t := by
    rw [he, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.exp_log (mem_Ioi.mp ht)]
  change (t : ℂ) ^ (0 - 1 : ℂ) • f (Real.log t) = t⁻¹ • v (e (Real.log t))
  rw [← hv (e (Real.log t)), hval, zero_sub, Complex.cpow_neg_one,
    Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]

/-- Paper: Example 7.6.1.7, p. 379. At zero the Mellin value integrates h against dr/r. -/
theorem value_at_zero (h : E) : (M h).val 0 = ∫ r, h.val r ∂positiveRealHaar := by
  rw [mellin_logProfile]
  exact mellin_zero_eq_haar _ _ (logProfile_apply h)

/-- Paper: Example 7.6.1.7, p. 379. At zero the derivative inserts the weight log r
in the same multiplicative Haar integral. -/
theorem derivative_at_zero (h : E) : deriv (M h).val 0 =
    ∫ r : ℝ≥0ˣ, h.val r * (Real.log (r.val : ℝ) : ℂ) ∂positiveRealHaar := by
  let g : logExponentialDecaySubmodule (univ : Set ℝ) := logProfile h
  let f (t : ℝ) := g.val (Real.log t)
  let u := logExponentialDecayTwist univ ⟨0, mem_univ _⟩ g
  have hcont : Continuous g.val := u.continuous.congr fun x ↦ by
    change logExponentialDecayTwist univ ⟨0, mem_univ _⟩ g x = _
    rw [logExponentialDecayTwist_apply]
    simp
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun _ ht ↦ (mem_Ioi.mp ht).ne'
  have hloc : LocallyIntegrableOn f (Ioi 0) :=
    (hcont.comp_continuousOn hlog).locallyIntegrableOn measurableSet_Ioi
  have hbound (a : ℝ) (l : Filter ℝ) (hl : ∀ᶠ t in l, 0 < t) :
      Asymptotics.IsBigO l f (fun t : ℝ ↦ t ^ (-a)) := by
    let w := logExponentialDecayTwist univ ⟨a, mem_univ _⟩ g
    refine Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℂ 0 0 w) ?_
    filter_upwards [hl] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), Real.rpow_neg ht.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _), Real.rpow_def_of_pos ht]
    have hw := w.norm_le_seminorm ℂ (Real.log t)
    change ‖logExponentialDecayTwist univ ⟨a, mem_univ _⟩ g (Real.log t)‖ ≤ _ at hw
    rw [logExponentialDecayTwist_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hw
    simpa only [f, mul_comm] using hw
  have hd := (mellin_hasDerivAt_of_isBigO_rpow (s := 0) hloc
    (hbound 1 _ (Filter.eventually_gt_atTop 0)) (by norm_num)
    (hbound (-1) _ self_mem_nhdsWithin) (by norm_num)).2
  rw [mellin_logProfile, hd.deriv]
  apply mellin_zero_eq_haar (fun x : ℝ ↦ x • g.val x)
  intro r
  change Real.log (r.val : ℝ) • (logProfile h).val (Real.log (r.val : ℝ)) = _
  rw [logProfile_apply, Complex.real_smul, mul_comm]

/-- Paper: Example 7.6.1.7, p. 379. The example's transform is the first
difference factor times the strip-decaying Gaussian. -/
def witnessTransform (s : ℂ) : ℂ := (1 - (2 : ℂ) ^ (-s)) * Complex.exp (s ^ 2)

/-- A difference factor with nonzero base is entire. -/
private theorem differenceFactor_differentiable {a : ℂ} (ha : a ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ 1 - a ^ (-s)) := by
  simp only [Complex.cpow_def_of_ne_zero ha]
  fun_prop

/-- Paper: Example 7.6.1.7, p. 379. The chosen transform belongs to the entire
Schwartz–Bergman space. -/
theorem witness_mem : witnessTransform ∈ schwartzBergmanSubmodule univ := by
  have hGaussian : (fun s : ℂ ↦ Complex.exp (s ^ 2)) ∈ schwartzBergmanSubmodule univ := by
    simpa using gaussian_mem_schwartzBergmanSubmodule univ isOpen_univ
  have hExp : Differentiable ℂ (fun s : ℂ ↦ Complex.exp (s ^ 2)) := by fun_prop
  refine ⟨by simp, ((differenceFactor_differentiable two_ne_zero).mul hExp).differentiableOn, ?_⟩
  intro a b hab hI N
  obtain ⟨C, hC⟩ := hGaussian.2.2 a b hab hI N
  refine ⟨(1 + (2 : ℝ) ^ (-a)) * C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z.re ∈ Icc a b := hz
  have hfactor : ‖1 - (2 : ℂ) ^ (-z)‖ ≤ 1 + (2 : ℝ) ^ (-a) := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖((2 : ℝ) : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
        exact add_le_add_right
          ((Real.rpow_le_rpow_left_iff (by norm_num : 1 < (2 : ℝ))).mpr (neg_le_neg hz'.1)) 1
  have hweight : ‖z ^ N * Complex.exp (z ^ 2)‖ ≤ C := hC ⟨z, hz, rfl⟩
  change ‖z ^ N * ((1 - (2 : ℂ) ^ (-z)) * Complex.exp (z ^ 2))‖ ≤ _
  rw [mul_left_comm, norm_mul]
  exact mul_le_mul hfactor hweight (norm_nonneg _) (by positivity)

/-- Paper: Example 7.6.1.7, p. 379. Choose h by inverse Mellin transformation
of the specified element of the Schwartz–Bergman space. -/
def witness : E := (M).symm ⟨witnessTransform, witness_mem⟩

/-- Paper: Example 7.6.1.7, p. 379. The witness has the prescribed Mellin transform. -/
theorem witness_mellin (s : ℂ) : (M witness).val s = (1 - (2 : ℂ) ^ (-s)) * Complex.exp (s ^ 2) := by
  exact congrArg (fun F : SchwartzBergman univ ↦ F.val s)
    ((M).apply_symm_apply ⟨witnessTransform, witness_mem⟩)

/-- Paper: Example 7.6.1.7, p. 379. The witness has Mellin value zero at zero. -/
theorem witness_value : (M witness).val 0 = 0 := by
  simp only [witness_mellin, neg_zero, Complex.cpow_zero, sub_self, zero_mul]

/-- Paper: Example 7.6.1.7, p. 379. The witness has Mellin derivative log two at zero. -/
theorem witness_derivative : deriv (M witness).val 0 = (Real.log 2 : ℂ) := by
  rw [show (M witness).val = witnessTransform from funext witness_mellin]
  have hfactor : HasDerivAt (fun s : ℂ ↦ 1 - (2 : ℂ) ^ (-s)) (Real.log 2 : ℂ) 0 := by
    simp only [Complex.cpow_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)]
    have hd := ((hasDerivAt_const_mul (-Complex.log 2) (x := 0)).cexp).const_sub (1 : ℂ)
    have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
      (Complex.ofReal_log (by norm_num : 0 ≤ (2 : ℝ))).symm
    simpa only [hlog, neg_mul, mul_neg, mul_zero, neg_zero, Complex.exp_zero, one_mul, neg_neg]
      using hd
  have hGaussian : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.exp (s ^ 2)) 0 := by fun_prop
  change deriv (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (-s)) * Complex.exp (s ^ 2)) 0 = _
  simpa only [neg_zero, Complex.cpow_zero, sub_self, zero_mul, zero_pow two_ne_zero,
    Complex.exp_zero, mul_one, add_zero] using (hfactor.fun_mul hGaussian.hasDerivAt).deriv

/-- The Mellin transform of a function with decay for every real weight is entire. -/
private theorem mellin_analyticAt (h : E) (s : ℂ) : AnalyticAt ℂ (M h).val s := by
  have hd : DifferentiableOn ℂ (M h).val univ := by
    simpa only [preimage_univ] using (M h).property.2.1
  exact (differentiableOn_univ.mp hd).analyticAt s

/-- Paper: Example 7.6.1.7, p. 379. The Mellin transform of every element in the
image of the product has a zero of order at least two at zero. -/
theorem range_order (h : E) (hh : h ∈ (P).range) : 2 ≤ analyticOrderAt (M h).val 0 := by
  obtain ⟨g, hg⟩ := hh
  change P g = h at hg
  subst h
  have hm : AnalyticAt ℂ multiplier 0 :=
    ((differenceFactor_differentiable (a := 2) two_ne_zero).mul
      (differenceFactor_differentiable (a := 4) (by norm_num))).analyticAt 0
  have hnode : node 0 = 0 := by
    change (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) / (Real.log 2 : ℂ) = 0
    simp
  have horder : analyticOrderAt multiplier 0 = 2 := by
    simpa [hnode] using multiplier_order 0
  rw [funext (mellin_product g), analyticOrderAt_fun_mul hm (mellin_analyticAt g 0), horder]
  exact le_self_add

/-- Paper: Example 7.6.1.7, p. 379. The class of h modulo the range of the
product of the two differences is nonzero. -/
theorem witness_class_ne_zero : (P).range.mkQ witness ≠ 0 := by
  intro hw
  have hmem : witness ∈ (P).range := (Submodule.Quotient.mk_eq_zero _).mp hw
  have hderiv := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (mellin_analyticAt witness 0) (n := 2)).mp (range_order witness hmem) 1 (by decide)
  rw [iteratedDeriv_one, witness_derivative] at hderiv
  exact (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne') hderiv

end RiemannMasullo.TwoFourDifferences
