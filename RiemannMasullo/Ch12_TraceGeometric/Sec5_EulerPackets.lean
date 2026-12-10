module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_WeightedOrbitalShells
import RiemannMasullo.Ch12_TraceGeometric.Sec5_MellinInterpolation

/-! # The half-shifted Euler sums on radial packet probes

The printed unweighted orbit sums on p. 494 and the corrected Poisson sums involve
different powers of the idelic norm. A pair of probes in a single rational-prime
packet separates the two evaluations, even after imposing finitely many strip traces.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleMeasurableSpaceSec1a instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "Pℚ" => HeightOneSpectrum (𝓞 ℚ)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ₁" => normOneIdeleClassTamagawaMeasure F
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "nrm(" x ")" => (((ideleClassNorm F x).val : ℝ≥0) : ℝ)
local notation "pt(" v ", " u ", " n ")" => (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u ^ (n : ℤ))
local notation "radial(" φ ")" => (∀ x y : C𝔽, ideleClassNorm F x = ideleClassNorm F y →
  (φ : 𝒟).val x = (φ : 𝒟).val y)
local notation "aboveOne(" φ ")" => (tsupport (φ : 𝒟).val ⊆ {x | 1 < nrm(x)})
local notation "packet(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "logq(" v ")" => (Real.log ((v : V).asIdeal.absNorm : ℝ))
local notation "factor(" v ")" => (logq(v) / (finiteLocalMultiplicativeTamagawaMeasure F v).real
  ((v : V).adicCompletionIntegers F).units : ℂ)
local notation "halfWeight(" v ", " n ")" => (((v : V).asIdeal.absNorm : ℂ) ^ ((n : ℂ) / 2))
local notation "volF" => ((μ₁).real univ : ℂ)
local notation "Z(" q ")" => {z : ℂ // reciprocalPartialHeckeEulerProduct (1 : PontryaginDual C𝔽) packet(q) z = 0}
local notation "M(" q ", " φ ", " z ")" =>
  ((orbitalEulerMultiplicity (1 : PontryaginDual C𝔽) packet(q) (z : Z(q)).val : ℂ) *
    nuclearityTestMellin 1 (φ : 𝒟) ((z : Z(q)).val - 1 / 2))

private theorem norm_uniformizer_power (v : V) (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v.IsUniformizer (u : v.adicCompletion F)) (n : ℤ) :
    nrm(pt(v, u, n)) = (v.asIdeal.absNorm : ℝ) ^ (-n) := by
  rw [map_zpow, ideleClassNorm_ofAdicCompletion, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, Units.coe_map]
  change ‖u.val‖ ^ n = _
  rw [norm_uniformizer_adicCompletion v _ hu, inv_zpow', zpow_neg]

private theorem finite_uniformizer_samples (v : V) (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v.IsUniformizer (u : v.adicCompletion F)) (φ : 𝒟) :
    (Function.support (fun n : ℤ ↦ φ.val (pt(v, u, n)))).Finite := by
  let f (x : C𝔽) := |Real.log (nrm(x))|
  have hc : Continuous f := ((NNReal.continuous_coe.comp (Units.continuous_val.comp
    (isProperMap_ideleClassNorm F).continuous)).log
    (fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne')).abs
  obtain ⟨B, hB⟩ := φ.property.2.bddAbove_image hc.continuousOn
  have hq : 0 < logq(v) := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  obtain ⟨N, hN⟩ := exists_nat_gt (B / logq(v))
  refine (Set.finite_Icc (-(N : ℤ)) N).subset ?_
  intro n hn
  have hb := hB ⟨_, subset_tsupport _ hn, rfl⟩
  change |Real.log (nrm(pt(v, u, n)))| ≤ B at hb
  rw [norm_uniformizer_power v u hu, Real.log_zpow, Int.cast_neg, abs_mul, abs_neg, abs_of_pos hq] at hb
  have h : |(n : ℝ)| < N := ((le_div_iff₀ hq).mpr hb).trans_lt hN
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  constructor
  · exact_mod_cast hl.le
  · exact_mod_cast hr.le

private theorem summable_weighted_samples (v : V) (u : (v.adicCompletion F)ˣ)
    (hu : Valued.v.IsUniformizer (u : v.adicCompletion F)) (φ : 𝒟) (w : ℤ → ℂ) :
    Summable fun n : ℤ ↦ w n * φ.val (pt(v, u, n)) :=
  summable_of_hasFiniteSupport ((finite_uniformizer_samples v u hu φ).subset
    (fun _ hn hzero ↦ hn ((congrArg (w _ * ·) hzero).trans (mul_zero _))))

private def weightedPacket (q : Pℚ) (u : ∀ v : V, (v.adicCompletion F)ˣ)
    (hu : ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) (w : V → ℤ → ℂ) : 𝒟 →ₗ[ℂ] ℂ where
  toFun φ := ∑ v ∈ packet(q), ∑' n : ℤ, w v n * φ.val (pt(v, u v, n))
  map_add' φ ψ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hv (x : C𝔽) : (φ + ψ).val x = φ.val x + ψ.val x := rfl
    simp_rw [hv, mul_add]
    exact (summable_weighted_samples v _ (hu v) φ _).tsum_add (summable_weighted_samples v _ (hu v) ψ _)
  map_smul' c φ := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hv (x : C𝔽) : (c • φ).val x = c * φ.val x := rfl
    simp_rw [hv, mul_left_comm (w v _) c, tsum_mul_left]

private theorem halfWeight_eq {v : V} {m N : ℕ} (hm : v.asIdeal.absNorm ^ m = N) :
    halfWeight(v, (-(m : ℤ))) = ((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) := by
  have hx : (0 : ℝ) ≤ v.asIdeal.absNorm := Nat.cast_nonneg _
  rw [← hm, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx, Complex.ofReal_cpow hx]
  push_cast
  congr 1
  ring

private theorem trivial_euler_poisson (q : Pℚ) (φ : 𝒟) (hrad : radial(φ))
    (u : ∀ v : V, (v.adicCompletion F)ˣ) (hu : ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) :
    HasSum (fun z : Z(q) ↦ M(q, φ, z)) (weightedPacket q u hu (fun v n ↦ volF * logq(v) * halfWeight(v, n)) φ) := by
  have hone : ideleClassNormTwist (1 : PontryaginDual C𝔽) 0 = 1 := by
    ext x
    change (1 : ℂ) * _ ^ (0 : ℂ) = 1
    simp
  have hur (v : V) : (ideleClassNormTwist (1 : PontryaginDual C𝔽) 0).IsUnramifiedAt v := by
    rw [hone, HeckeCharacter.isUnramifiedAt_iff]
    intro x
    simp
  have h := orbitalEulerSum_eq_poisson (F := F) 1 φ q (fun v _ ↦ hur v) u (fun v _ ↦ hu v)
  convert h using 1
  symm
  apply Finset.sum_congr rfl
  intro v _
  apply tsum_congr
  intro n
  have he (h : C₁) : φ.val (pt(v, u v, n) * h.val) = φ.val (pt(v, u v, n)) :=
    hrad _ _ (by rw [map_mul, MonoidHom.mem_ker.mp h.property, mul_one])
  simp only [orbitalPlacePoissonTerm, he, PontryaginDual.one_apply, Circle.coe_one, mul_one, integral_const, Complex.real_smul]
  ring

local notation "rawRow(" q ", " u ", " hu ")" => weightedPacket q u hu (fun v _ ↦ factor(v))
local notation "eulerRow(" q ", " u ", " hu ")" => weightedPacket q u hu (fun v n ↦ volF * logq(v) * halfWeight(v, n))
local notation "A(" p ")" => (∑ v ∈ packet(p), factor(v))
local notation "G(" p ")" => (∑ v ∈ packet(p), volF * (logq(v) : ℂ))
local notation "tw(" N ")" => ((((N : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

open Classical in
private theorem exists_common_power_test (p : Pℚ) (N : ℕ) (hN : 1 < N)
    (hcover : ∀ (q : Pℚ) (v : V), v ∈ packet(q) → ((∃ m : ℕ, v.asIdeal.absNorm ^ m = N) ↔ q = p)) :
    ∃ φ : 𝒟, aboveOne(φ) ∧ radial(φ) ∧ ∀ (q : Pℚ) (u : ∀ v : V, (v.adicCompletion F)ˣ)
      (hu : ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)),
      rawRow(q, u, hu) φ = (if q = p then A(p) else 0) ∧
      eulerRow(q, u, hu) φ = (if q = p then G(p) * tw(N) else 0) := by
  classical
  obtain ⟨φ, hb, hr, _, hval⟩ := exists_radial_orbital_probe_at_powers (F := F) N hN
  refine ⟨φ, hb, hr, fun q u hu ↦ ?_⟩
  have hw (v : V) (w : ℤ → ℂ) {m : ℕ} (hm : v.asIdeal.absNorm ^ m = N) :
      (∑' n : ℤ, w n * φ.val (pt(v, u v, n))) = w (-(m : ℤ)) := by
    have he (n : ℤ) : (∃ i : ℕ, (i : ℤ) = -n ∧ v.asIdeal.absNorm ^ i = N) ↔ n = -(m : ℤ) := by
      constructor
      · rintro ⟨i, hi, hh⟩
        have := Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) (hh.trans hm.symm)
        omega
      · rintro rfl
        exact ⟨m, (neg_neg _).symm, hm⟩
    rw [tsum_eq_single (-(m : ℤ))]
    · rw [hval v _ (hu v), ite_eq_left ((he _).mpr rfl), mul_one]
    · intro n hn
      rw [hval v _ (hu v), ite_eq_right (mt (he n).mp hn), mul_zero]
  by_cases hp : q = p
  · subst q
    simp only [↓reduceIte]
    constructor
    · apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨m, hm⟩ := (hcover p v hv).mpr rfl
      exact hw v _ hm
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨m, hm⟩ := (hcover p v hv).mpr rfl
      exact (hw v _ hm).trans (congrArg (volF * (logq(v) : ℂ) * ·) (by simpa only [Int.cast_neg] using halfWeight_eq hm))
  · have zero (w : V → ℤ → ℂ) : weightedPacket q u hu w φ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      have off := mt (hcover q v hv).mp hp
      apply (hasSum_zero.congr_fun ?_).tsum_eq
      intro n
      rw [hval v _ (hu v), ite_eq_right (fun ⟨m, _, hm⟩ ↦ off ⟨m, hm⟩), mul_zero]
    simp only [ite_eq_right hp]
    exact ⟨zero _, zero _⟩

private theorem packet_masses_ne_zero (p : Pℚ) (hne : packet(p).Nonempty) : A(p) ≠ 0 ∧ G(p) ≠ 0 := by
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (μ₁).IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  have hl (v : V) : 0 < logq(v) := Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  have hv : 0 < (μ₁).real univ := measureReal_univ_pos
  have hm (v : V) : 0 < (finiteLocalMultiplicativeTamagawaMeasure F v).real (v.adicCompletionIntegers F).units := by
    rw [Measure.real, finiteLocalMultiplicativeTamagawaMeasure_integerUnits, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).trans' zero_lt_one) _))
  constructor
  · simp_rw [← Complex.ofReal_div, ← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos (fun v _ ↦ div_pos (hl v) (hm v)) hne).ne'
  · simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos (fun v _ ↦ mul_pos hv (hl v)) hne).ne'

private def radialAboveOne : Submodule ℂ 𝒟 where
  carrier := {φ | aboveOne(φ) ∧ radial(φ)}
  zero_mem' := by
    have hz : (0 : 𝒟).val = (fun _ ↦ 0) := rfl
    simp [hz, tsupport]
  add_mem' {φ ψ} hf hg := by
    have hv (x : C𝔽) : (φ + ψ).val x = φ.val x + ψ.val x := rfl
    exact ⟨(tsupport_binop_subset (· + ·) (zero_add (0 : ℂ)) _ _).trans (union_subset hf.1 hg.1),
      fun x y h ↦ by rw [hv, hv, hf.2 x y h, hg.2 x y h]⟩
  smul_mem' c φ h := by
    have hv (x : C𝔽) : (c • φ).val x = c * φ.val x := rfl
    exact ⟨(tsupport_smul_subset_right (fun _ : C𝔽 ↦ c) _).trans h.1,
      fun x y he ↦ by rw [hv, hv, h.2 x y he]⟩

open Classical in
private theorem exists_dual_packet_probes (p : Pℚ) :
    ∃ f g : radialAboveOne (F := F), ∀ (q : Pℚ) (u : ∀ v : V, (v.adicCompletion F)ˣ)
      (hu : ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)),
      (rawRow(q, u, hu) f.val = (if q = p then 1 else 0) ∧ eulerRow(q, u, hu) f.val = 0) ∧
      (rawRow(q, u, hu) g.val = 0 ∧ eulerRow(q, u, hu) g.val = (if q = p then 1 else 0)) := by
  classical
  obtain ⟨hne, N, hN, hp⟩ := exists_common_orbitalPacket_power (F := F) p
  obtain ⟨hA, hG⟩ := packet_masses_ne_zero p hne
  obtain ⟨a, ha, hra, hrowa⟩ := exists_common_power_test (F := F) p N hN
    (by simpa only [pow_one] using hp 1 one_ne_zero)
  obtain ⟨b, hb, hrb, hrowb⟩ := exists_common_power_test (F := F) p (N ^ 2)
    (one_lt_pow₀ hN (by decide)) (hp 2 (by decide))
  have hd : tw(N) ≠ tw(N ^ 2) := by
    apply Complex.ofReal_injective.ne
    have hn : (1 : ℝ) < N := by exact_mod_cast hN
    apply (Real.rpow_lt_rpow_of_neg (zero_lt_one.trans hn) _ (by norm_num : -(1 / 2 : ℝ) < 0)).ne'
    rw [Nat.cast_pow]
    nlinarith
  let c := G(p) * (tw(N) - tw(N ^ 2))
  have hc : c ≠ 0 := mul_ne_zero hG (sub_ne_zero.mpr hd)
  let A₁ : radialAboveOne (F := F) := ⟨a, ha, hra⟩
  let A₂ : radialAboveOne (F := F) := ⟨b, hb, hrb⟩
  let g := c⁻¹ • (A₁ - A₂)
  let f := A(p)⁻¹ • (A₁ - (G(p) * tw(N)) • g)
  refine ⟨f, g, fun q u hu ↦ ?_⟩
  obtain ⟨ra, ea⟩ := hrowa q u hu
  obtain ⟨rb, eb⟩ := hrowb q u hu
  have rg : rawRow(q, u, hu) g.val = 0 := by
    change rawRow(q, u, hu) (c⁻¹ • (a - b)) = 0
    simp only [map_smul, map_sub, ra, rb, sub_self, smul_zero]
  have eg : eulerRow(q, u, hu) g.val = if q = p then 1 else 0 := by
    change eulerRow(q, u, hu) (c⁻¹ • (a - b)) = _
    simp only [map_smul, map_sub, ea, eb, smul_eq_mul]
    split_ifs
    · rw [← mul_sub]
      exact inv_mul_cancel₀ hc
    · simp
  refine ⟨⟨?_, ?_⟩, rg, eg⟩
  · change rawRow(q, u, hu) (A(p)⁻¹ • (a - (G(p) * tw(N)) • g.val)) = _
    simp only [map_smul, map_sub, ra, rg, smul_eq_mul, mul_zero, sub_zero]
    split_ifs
    · exact inv_mul_cancel₀ hA
    · exact mul_zero _
  · change eulerRow(q, u, hu) (A(p)⁻¹ • (a - (G(p) * tw(N)) • g.val)) = 0
    simp only [map_smul, map_sub, ea, eg, smul_eq_mul]
    split_ifs <;> simp

private theorem exists_uniformizer_family :
    ∃ u : ∀ v : V, (v.adicCompletion F)ˣ, ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F) := by
  have pick (v : V) : ∃ z : (v.adicCompletion F)ˣ, Valued.v.IsUniformizer (z : v.adicCompletion F) := by
    let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    obtain ⟨z, hz⟩ : ∃ z : v.adicCompletionIntegers F, val.IsUniformizer (z : v.adicCompletion F) :=
      val.exists_isUniformizer_of_isCyclic_of_nontrivial
    exact ⟨Units.mk0 z.val hz.ne_zero, hz⟩
  exact Classical.axiomOfChoice pick

local notation "printedRow(" q ", " u ", " φ ")" =>
  (∑ v ∈ packet(q), factor(v) * ∑' n : ℤ, (φ : 𝒟).val (pt(v, u v, n)))

private theorem rawRow_eq (q : Pℚ) (u : ∀ v : V, (v.adicCompletion F)ˣ)
    (hu : ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) (φ : 𝒟) :
    rawRow(q, u, hu) φ = printedRow(q, u, φ) :=
  Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left

open Classical in
/-- Paper: §11.3.1.1(2), p. 494, and (11.3.2.5), p. 496. The printed unweighted
uniformizer sums and the actual half-shifted Mellin sums over zeros of local Euler
products can be prescribed independently on all rational-prime packets. There is one
complex-linear choice of compact radial tests supported strictly above norm one.
Reconstruction: take the trivial character and sum all places above each rational prime. -/
theorem exists_linear_joint_orbital_eulerPacket_interpolator :
    ∃ L : ((Pℚ →₀ ℂ) × (Pℚ →₀ ℂ)) →ₗ[ℂ] 𝒟, ∀ a b,
      aboveOne(L (a, b)) ∧ radial(L (a, b)) ∧ ∀ q : Pℚ,
        (∀ (u : ∀ v : V, (v.adicCompletion F)ˣ), (∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) →
          printedRow(q, u, L (a, b)) = a q) ∧ HasSum (fun z : Z(q) ↦ M(q, L (a, b), z)) (b q) := by
  classical
  choose f g h using exists_dual_packet_probes (F := F)
  let T := radialAboveOne (F := F)
  let A := Finsupp.linearCombination ℂ f
  let B := Finsupp.linearCombination ℂ g
  let L : ((Pℚ →₀ ℂ) × (Pℚ →₀ ℂ)) →ₗ[ℂ] 𝒟 := T.subtype.comp (A.coprod B)
  have evaluate (q : Pℚ) (u : ∀ v : V, (v.adicCompletion F)ˣ)
      (hu : ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) (a : Pℚ →₀ ℂ) :
      (rawRow(q, u, hu) (A a).val = a q ∧ eulerRow(q, u, hu) (A a).val = 0) ∧
      (rawRow(q, u, hu) (B a).val = 0 ∧ eulerRow(q, u, hu) (B a).val = a q) := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, Submodule.coe_add, Finsupp.add_apply, ha.1.1, ha.1.2, ha.2.1, ha.2.2,
        hb.1.1, hb.1.2, hb.2.1, hb.2.2, add_zero, and_self]
    | single p c =>
      obtain ⟨⟨hf, hf'⟩, hg, hg'⟩ := h p q u hu
      simp only [A, B, Finsupp.linearCombination_single, Submodule.coe_smul_of_tower, map_smul,
        smul_eq_mul, hf, hf', hg, hg', Finsupp.single_apply, mul_zero]
      by_cases he : q = p <;> simp [he, eq_comm]
  refine ⟨L, fun a b ↦ ?_⟩
  have hb : L (a, b) ∈ T := (A a + B b).property
  refine ⟨hb.1, hb.2, fun q ↦ ⟨?_, ?_⟩⟩
  · intro u hu
    rw [← rawRow_eq q u hu]
    change rawRow(q, u, hu) ((A a).val + (B b).val) = a q
    rw [map_add, (evaluate q u hu a).1.1, (evaluate q u hu b).2.1, add_zero]
  · obtain ⟨u, hu⟩ := exists_uniformizer_family (F := F)
    have hrow : eulerRow(q, u, hu) (L (a, b)) = b q := by
      change eulerRow(q, u, hu) ((A a).val + (B b).val) = b q
      rw [map_add, (evaluate q u hu a).1.2, (evaluate q u hu b).2.2, zero_add]
    exact hrow ▸ trivial_euler_poisson q _ hb.2 u hu

local instance ideleT2EulerPackets : T2Space (IdeleGroup (𝓞 F) F) := (ideleGroup_topology F).1
local instance ideleLocallyCompactEulerPackets : LocallyCompactSpace (IdeleGroup (𝓞 F) F) :=
  (ideleGroup_topology F).2.1
attribute [local instance] idele_secondCountable

set_option maxHeartbeats 1000000 in
open Classical in
/-- Paper: §11.3.1.1(2), p. 494. Even on tests invisible to every normalized invariant
partial shell on a prescribed finite family of strips, the printed uniformizer sums
and the corrected Euler-zero sums can be specified independently. At most one tagged
coordinate per strip is reserved across both families combined. A left tag denotes a
printed packet and a right tag a half-shifted spectral packet.
Reconstruction: the raw partial kernels are formed before smoothing and the character is trivial. -/
theorem exists_linear_joint_packet_interpolator_vanishing_partialShells
    (n : ℕ) (α s : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hs : ∀ i, 3 ≤ s i) :
    ∃ (R : Finset (Pℚ ⊕ Pℚ)) (L : ((Pℚ →₀ ℂ) × (Pℚ →₀ ℂ)) →ₗ[ℂ] 𝒟),
      R.card ≤ n ∧ ∀ a b, aboveOne(L (a, b)) ∧ radial(L (a, b)) ∧
        (∀ i, HasVanishingInvariantPartialShells (hα i) (hs i) (L (a, b))) ∧ ∀ q,
          (Sum.inl q ∉ R → ∀ (u : ∀ v : V, (v.adicCompletion F)ˣ),
            (∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) → printedRow(q, u, L (a, b)) = a q) ∧
          (Sum.inr q ∉ R → HasSum (fun z : Z(q) ↦ M(q, L (a, b), z)) (b q)) := by
  obtain ⟨B, hB⟩ := exists_linear_joint_orbital_eulerPacket_interpolator (F := F)
  let e : (Pℚ ⊕ Pℚ →₀ ℂ) ≃ₗ[ℂ] (Pℚ →₀ ℂ) × (Pℚ →₀ ℂ) := Finsupp.sumFinsuppLEquivProdFinsupp ℂ
  let T := B.comp e.toLinearMap
  obtain ⟨R, P, hcard, hkeep, hnull⟩ :=
    exists_stripTrace_coordinate_correction T n α s (fun i ↦ (hα i).le) hs
  refine ⟨R, T.comp (P.comp e.symm.toLinearMap), hcard, fun a b ↦ ?_⟩
  let d := e.symm (a, b)
  obtain ⟨hb, hr, hrow⟩ := hB (e (P d)).1 (e (P d)).2
  refine ⟨hb, hr, fun i ↦ hasVanishingInvariantPartialShells_of_trace_zero
    (hα i) (hs i) _ hb hr (hnull d i), fun q ↦ ⟨?_, ?_⟩⟩
  · intro hq u hu
    exact ((hrow q).1 u hu).trans (hkeep d (Sum.inl q) hq)
  · intro hq
    have he : (e (P d)).2 q = b q := hkeep d (Sum.inr q) hq
    exact he ▸ (hrow q).2

set_option maxHeartbeats 1000000 in
/-- Paper: §11.3.1.1(2), p. 494. All printed unweighted sums and all normalized
invariant shell samples on finitely many strips can vanish identically, while the
corrected Euler-zero sums interpolate arbitrary finite data outside at most one fixed
rational prime per strip. The printed sums vanish even at the reserved primes. -/
theorem exists_linear_eulerPacket_interpolator_vanishing_unweighted_and_shells
    (n : ℕ) (α s : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hs : ∀ i, 3 ≤ s i) :
    ∃ (R : Finset Pℚ) (L : (Pℚ →₀ ℂ) →ₗ[ℂ] 𝒟), R.card ≤ n ∧ ∀ a,
      aboveOne(L a) ∧ radial(L a) ∧
        (∀ i, HasVanishingInvariantPartialShells (hα i) (hs i) (L a)) ∧ ∀ q,
          (∀ (u : ∀ v : V, (v.adicCompletion F)ˣ), (∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) →
            printedRow(q, u, L a) = 0) ∧ (q ∉ R → HasSum (fun z : Z(q) ↦ M(q, L a, z)) (a q)) := by
  obtain ⟨B, hB⟩ := exists_linear_joint_orbital_eulerPacket_interpolator (F := F)
  let T := B.comp (LinearMap.inr ℂ (Pℚ →₀ ℂ) (Pℚ →₀ ℂ))
  obtain ⟨R, P, hc, hkeep, hnull⟩ := exists_stripTrace_coordinate_correction T n α s
    (fun i ↦ (hα i).le) hs
  refine ⟨R, T.comp P, hc, fun a ↦ ?_⟩
  obtain ⟨hb, hr, hrow⟩ := hB 0 (P a)
  refine ⟨hb, hr, fun i ↦ hasVanishingInvariantPartialShells_of_trace_zero
    (hα i) (hs i) _ hb hr (hnull a i), fun q ↦ ⟨(hrow q).1, ?_⟩⟩
  intro hq
  exact hkeep a q hq ▸ (hrow q).2

set_option maxHeartbeats 1000000 in
/-- Paper: pp. 494 and 520. Imposing any finite list of vanishing global Mellin values,
including the two polar terms, still leaves arbitrary half-shifted Euler packet values
outside at most one fixed rational prime per strip. All printed unweighted packets
and all normalized invariant shell readings on the chosen strips vanish.
Reconstruction: correct the global Mellin moments within the norm band (1,2), which
no finite-place uniformizer power meets, before imposing the strip traces. -/
theorem exists_linear_eulerPacket_interpolator_vanishing_mellin_and_shells
    (Z : Finset ℂ) (n : ℕ) (α s : Fin n → ℝ) (hα : ∀ i, 0 < α i) (hs : ∀ i, 3 ≤ s i) :
    ∃ (R : Finset Pℚ) (L : (Pℚ →₀ ℂ) →ₗ[ℂ] 𝒟), R.card ≤ n ∧ ∀ a,
      aboveOne(L a) ∧ radial(L a) ∧ (∀ z : Z, nuclearityTestMellin 1 (L a) z.val = 0) ∧
        (∀ i, HasVanishingInvariantPartialShells (hα i) (hs i) (L a)) ∧ ∀ q,
          (∀ (u : ∀ v : V, (v.adicCompletion F)ˣ), (∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) →
            printedRow(q, u, L a) = 0) ∧ (q ∉ R → HasSum (fun z : Z(q) ↦ M(q, L a, z)) (a q)) := by
  obtain ⟨B, hB⟩ := exists_linear_joint_orbital_eulerPacket_interpolator (F := F)
  obtain ⟨C, hC⟩ := exists_linear_mellin_interpolator_with_zero_eulerPackets (F := F) Z
  let J := B.comp (LinearMap.inr ℂ (Pℚ →₀ ℂ) (Pℚ →₀ ℂ))
  let M : 𝒟 →ₗ[ℂ] (Z → ℂ) := LinearMap.pi fun z ↦ nuclearityTestMellinLinear z.val
  let T := J - C.comp (M.comp J)
  obtain ⟨R, P, hc, hkeep, hnull⟩ := exists_stripTrace_coordinate_correction T n α s
    (fun i ↦ (hα i).le) hs
  refine ⟨R, T.comp P, hc, fun a ↦ ?_⟩
  let x := J (P a)
  let y := C (M x)
  obtain ⟨hxB, hxR, hxrow⟩ := hB 0 (P a)
  obtain ⟨hyB, hyR, hyM, hy0, _⟩ := hC (M x)
  have hyBand : aboveOne(y) := fun z hz ↦ (hyB z hz).1
  have hx : x ∈ radialAboveOne (F := F) := ⟨hxB, hxR⟩
  have hy : y ∈ radialAboveOne (F := F) := ⟨hyBand, hyR⟩
  have hxy := (radialAboveOne (F := F)).sub_mem hx hy
  have vanish (q : Pℚ) (u : ∀ v : V, (v.adicCompletion F)ˣ)
      (hu : ∀ v, Valued.v.IsUniformizer (u v : v.adicCompletion F)) (w : V → ℤ → ℂ) :
      weightedPacket q u hu w y = 0 := by
    change (∑ v ∈ packet(q), ∑' k : ℤ, w v k * y.val (pt(v, u v, k))) = 0
    have hz (v : V) (k : ℤ) : y.val (pt(v, u v, k)) = 0 := hy0 v (u v) (hu v) k
    simp only [hz, mul_zero, tsum_zero, Finset.sum_const_zero]
  refine ⟨hxy.1, hxy.2, ?_, fun i ↦ hasVanishingInvariantPartialShells_of_trace_zero
    (hα i) (hs i) _ hxy.1 hxy.2 (hnull a i), fun q ↦ ⟨?_, ?_⟩⟩
  · intro z
    change nuclearityTestMellinLinear z.val (x - y) = 0
    rw [map_sub, nuclearityTestMellinLinear_apply _ y, hyM z]
    exact sub_self _
  · intro u hu
    change printedRow(q, u, x - y) = 0
    have hzero : printedRow(q, u, x) = 0 := (hxrow q).1 u hu
    rw [← rawRow_eq q u hu, map_sub, rawRow_eq q u hu x, hzero, vanish q u hu, sub_self]
  · intro hq
    obtain ⟨u, hu⟩ := exists_uniformizer_family (F := F)
    have ex : eulerRow(q, u, hu) x = P a q :=
      (trivial_euler_poisson q _ hx.2 u hu).unique (hxrow q).2
    have hh : eulerRow(q, u, hu) (x - y) = a q := by rw [map_sub, ex, vanish q u hu, sub_zero, hkeep _ _ hq]
    exact hh ▸ trivial_euler_poisson q _ hxy.2 u hu

end RiemannMasullo
