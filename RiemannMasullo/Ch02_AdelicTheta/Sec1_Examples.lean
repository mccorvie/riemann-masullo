module

public import RiemannMasullo.Ch02_AdelicTheta.Sec1
public import RiemannMasullo.AppA_AlgebraicNT.Sec3
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.LocallyConstant.Algebra
import RiemannMasullo.Ch02_AdelicTheta.Sec2a
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Rational local and adelic examples of Schwartz–Bruhat functions -/

@[expose] public noncomputable section

open Bornology IsDedekindDomain NumberField Set
open scoped Classical NumberField.AdeleRing

namespace RiemannMasullo

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- Paper: Example 2.1.1.8, p. 18. The additive lattice of scale `a` is the
image of the p-adic integers under multiplication by `p ^ a`. -/
def padicPowerLattice (a : ℤ) : AddSubgroup ℚ_[p] :=
  (PadicInt.subring p).toAddSubgroup.map (AddMonoidHom.mulLeft ((p : ℚ_[p]) ^ a))

variable (m n : ℕ)

local notation "Γ" => padicPowerLattice p (-(m : ℤ))
local notation "k" => padicPowerLattice p (n : ℤ)
set_option quotPrecheck false in
local notation "Q" => Γ ⧸ ((k).comap (Γ).subtype)

private theorem padicPrime_ne_zero : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem padicPowerLattice_mem_iff (a : ℤ) (x : ℚ_[p]) :
    x ∈ padicPowerLattice p a ↔ (p : ℚ_[p]) ^ (-a) * x ∈ PadicInt.subring p := by
  have cancel (b : ℤ) (z : ℚ_[p]) :
      (p : ℚ_[p]) ^ (-b) * ((p : ℚ_[p]) ^ b * z) = z := by
    rw [← mul_assoc, ← zpow_add₀ (padicPrime_ne_zero p), neg_add_cancel, zpow_zero, one_mul]
  change (∃ z ∈ PadicInt.subring p, (p : ℚ_[p]) ^ a * z = x) ↔ _
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [cancel]
  · intro hx
    exact ⟨_, hx, by simpa only [neg_neg] using cancel (-a) x⟩

/-- Paper: Example 2.1.1.8, p. 18. The quotient of the support lattice by the
period lattice has exactly `p ^ (m + n)` classes. -/
theorem padicPowerLattice_quotient_card : Nat.card Q = p ^ (m + n) := by
  let scale : Γ →+ ℤ_[p] :=
    { toFun := fun x ↦ ⟨(p : ℚ_[p]) ^ (m : ℤ) * x.val, by
        simpa only [neg_neg] using (padicPowerLattice_mem_iff p _ _).mp x.property⟩
      map_zero' := Subtype.ext (mul_zero _)
      map_add' := fun x y ↦ Subtype.ext (mul_add _ x.val y.val) }
  have hscale : Function.Surjective scale := by
    intro z
    refine ⟨⟨(p : ℚ_[p]) ^ (-(m : ℤ)) * z, ⟨z, z.property, rfl⟩⟩, Subtype.ext ?_⟩
    change (p : ℚ_[p]) ^ (m : ℤ) * ((p : ℚ_[p]) ^ (-(m : ℤ)) * z) = z
    rw [← mul_assoc, ← zpow_add₀ (padicPrime_ne_zero p), add_neg_cancel, zpow_zero, one_mul]
  let r : ℤ_[p] →+* ZMod (p ^ (m + n)) := PadicInt.toZModPow (m + n)
  let f := r.toAddMonoidHom.comp scale
  have hker : (k).comap (Γ).subtype = f.ker := by
    ext x
    change x.val ∈ k ↔ r (scale x) = 0
    rw [← RingHom.mem_ker, show RingHom.ker r = _ from PadicInt.ker_toZModPow (m + n),
      ← PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.norm_coe,
      padicPowerLattice_mem_iff p]
    change (p : ℚ_[p]) ^ (-(n : ℤ)) * x.val ∈ PadicInt.subring p ↔
      ‖(p : ℚ_[p]) ^ (m : ℤ) * x.val‖ ≤ (p : ℝ) ^ (-(↑(m + n) : ℤ))
    simp only [PadicInt.mem_subring_iff, norm_mul, Padic.norm_p_zpow, neg_neg, Nat.cast_add]
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [show -(↑m + ↑n : ℤ) = -↑m - ↑n by omega, zpow_sub₀ hp.ne', div_eq_mul_inv,
      mul_le_mul_iff_right₀ (zpow_pos hp _),
      ← one_div, le_div_iff₀ (zpow_pos hp _), mul_comm ‖x.val‖]
  let : NeZero (p ^ (m + n)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact (Nat.card_congr ((AddSubgroup.quotientEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f
      ((ZMod.ringHom_surjective r).comp hscale)).toEquiv)).trans (Nat.card_zmod _)

/-- Paper: Example 2.1.1.8, p. 18. In the pairing given by a character with
kernel the integers, the annihilator of the period lattice has reciprocal scale. -/
theorem padicPowerLattice_annihilator (ψ : PontryaginDual (Multiplicative ℚ_[p]))
    (hψ : ∀ x : ℚ_[p], ψ (Multiplicative.ofAdd x) = 1 ↔ x ∈ PadicInt.subring p) :
    {y : ℚ_[p] | ∀ x ∈ k, ψ (Multiplicative.ofAdd (x * y)) = 1} =
      (padicPowerLattice p (-(n : ℤ)) : Set ℚ_[p]) := by
  ext y
  change (∀ x ∈ k, ψ (Multiplicative.ofAdd (x * y)) = 1) ↔
    y ∈ padicPowerLattice p (-(n : ℤ))
  rw [padicPowerLattice_mem_iff p, neg_neg]
  constructor
  · intro hy
    exact (hψ _).mp (hy _ ⟨1, (PadicInt.subring p).one_mem, mul_one _⟩)
  · rintro hy x ⟨z, hz, rfl⟩
    apply (hψ _).mpr
    change ((p : ℚ_[p]) ^ (n : ℤ) * z) * y ∈ PadicInt.subring p
    rw [mul_comm _ z, mul_assoc]
    exact mul_mem hz hy

private theorem padicPowerLattice_mem_norm (a : ℤ) (x : ℚ_[p]) :
    x ∈ padicPowerLattice p a ↔ ‖x‖ ≤ (p : ℝ) ^ (-a) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [padicPowerLattice_mem_iff, PadicInt.mem_subring_iff, norm_mul, Padic.norm_p_zpow,
    zpow_neg, inv_mul_le_one₀ (zpow_pos hp _)]

private theorem padicPowerLattice_eq_closedBall (a : ℤ) :
    (padicPowerLattice p a : Set ℚ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-a)) := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right]
  exact padicPowerLattice_mem_norm p a x

private theorem padicPowerLattice_isOpen (a : ℤ) :
    IsOpen (padicPowerLattice p a : Set ℚ_[p]) := by
  rw [padicPowerLattice_eq_closedBall]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact (IsUltrametricDist.isClopen_closedBall (0 : ℚ_[p]) (zpow_pos hp _).ne').2

/-- Paper: Example 2.1.1.8, p. 18. The annihilator of the period subgroup is compact. -/
theorem padicPowerLattice_annihilator_compact :
    IsCompact (lcaAnnihilator (k).toSubgroup : Set (PontryaginDual (Multiplicative ℚ_[p]))) := by
  exact isCompact_lcaAnnihilator _ (padicPowerLattice_isOpen p n)

/-- Paper: Example 2.1.1.8, p. 18. The period subgroup is good in the sense of Bruhat. -/
theorem padicPowerLattice_good : IsBruhatGoodSubgroup (k).toSubgroup := by
  have hc : IsCompact (k : Set ℚ_[p]) := by
    rw [padicPowerLattice_eq_closedBall]
    exact isCompact_closedBall _ _
  let : CompactSpace (lcaAnnihilator (k).toSubgroup) :=
    isCompact_iff_compactSpace.mp (padicPowerLattice_annihilator_compact p n)
  exact ⟨hc.isClosed, isOpen_lcaAnnihilator _ hc, isCompactlyGeneratedGroup_of_compact⟩

/-- Paper: Example 2.1.1.8, p. 18. A quotient function pulls back along the
quotient map on the support lattice and extends by zero on its complement. -/
def padicStageExtension (f : Q → ℂ) (x : ℚ_[p]) : ℂ :=
  if hx : x ∈ Γ then f (QuotientAddGroup.mk (⟨x, hx⟩ : Γ)) else 0

/-- Paper: Example 2.1.1.8, p. 18. The extension is the sum of the indicators
of the quotient cosets, each weighted by the value on that class. -/
theorem padicStageExtension_coset_sum (f : Q → ℂ) (x : ℚ_[p]) :
    HasSum (fun q : Q ↦
      (Subtype.val '' {y : Γ | (QuotientAddGroup.mk y : Q) = q}).indicator (fun _ ↦ f q) x)
      (padicStageExtension p m n f x) := by
  by_cases hx : x ∈ Γ
  · let qx : Q := QuotientAddGroup.mk (⟨x, hx⟩ : Γ)
    rw [padicStageExtension, dite_eq_left hx]
    convert hasSum_ite_eq qx (f qx) using 1
    ext q
    have hq : x ∈ Subtype.val '' {y : Γ | (QuotientAddGroup.mk y : Q) = q} ↔ q = qx := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy.symm
      · rintro rfl
        exact ⟨⟨x, hx⟩, rfl, rfl⟩
    by_cases heq : q = qx
    · subst q
      rw [Set.indicator_of_mem (hq.mpr rfl), ite_eq_left rfl]
    · rw [Set.indicator_of_notMem (fun h ↦ heq (hq.mp h)), ite_eq_right heq]
  · rw [padicStageExtension, dite_eq_right hx]
    convert (hasSum_zero (α := ℂ) (β := Q)) using 1
    funext q
    have hnot : x ∉ Subtype.val '' {y : Γ | (QuotientAddGroup.mk y : Q) = q} := by
      rintro ⟨y, _, rfl⟩
      exact hx y.property
    exact Set.indicator_of_notMem hnot _

private theorem padicPowerLattice_antitone : Antitone (padicPowerLattice p) := by
  intro a b hab x hx
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact (padicPowerLattice_mem_norm p a x).mpr
    ((padicPowerLattice_mem_norm p b x).mp hx |>.trans
      (zpow_le_zpow_right₀ hp (neg_le_neg hab)))

private theorem padicStageExtension_elementary_mem {F : Type} [AddCommGroup F]
    [TopologicalSpace F] [DiscreteTopology F] [Finite F] (f : ElementaryLieGroup 0 0 0 F → ℂ) :
    f ∈ elementarySchwartzSubmodule 0 0 0 F := by
  refine ⟨fun a b ↦ ?_, fun i ↦ ?_⟩
  · have h : (fun xt ↦ f (elementaryCover xt a b)) = fun _ ↦ f (elementaryCover 0 a b) :=
      funext fun xt ↦ congrArg (fun t ↦ f (elementaryCover t a b)) (Subsingleton.elim xt 0)
    rw [h]
    exact contDiff_const
  · rw [Subsingleton.elim i (0, 0, 0, 0), elementarySchwartzBound_zero]
    exact lt_top_iff_ne_top.mpr (iSup_ne_top fun _ ↦ ENNReal.coe_ne_top)

/-- Paper: Example 2.1.1.8, p. 18. The extensions of all quotient functions form
the realized Schwartz–Bruhat stage with support Γ and period k. -/
theorem padicStageExtension_range :
    ∃ (a : BruhatStructuralPair (Multiplicative ℚ_[p])) (e : ElementaryLCAPresentation a.quotient),
      a.val.1 = (Γ).toSubgroup ∧ OrderDual.ofDual a.val.2 = (k).toSubgroup ∧
        Set.range (fun (f : Q → ℂ) (x : Multiplicative ℚ_[p]) ↦
          padicStageExtension p m n f x.toAdd) = (schwartzBruhatStageRealization a e).range := by
  have hc : IsCompact (Γ : Set ℚ_[p]) := by
    rw [padicPowerLattice_eq_closedBall]
    exact isCompact_closedBall _ _
  let : CompactSpace (Γ).toSubgroup := isCompact_iff_compactSpace.mp hc
  let a : BruhatStructuralPair (Multiplicative ℚ_[p]) :=
    ⟨((Γ).toSubgroup, OrderDual.toDual (k).toSubgroup),
      padicPowerLattice_isOpen p _, isCompactlyGeneratedGroup_of_compact,
      padicPowerLattice_good p n, padicPowerLattice_antitone p (by omega)⟩
  let : Finite Q := Nat.finite_of_card_ne_zero (by
    rw [padicPowerLattice_quotient_card]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Fintype Q := Fintype.ofFinite Q
  let : DiscreteTopology Q :=
    QuotientAddGroup.discreteTopology ((padicPowerLattice_isOpen p n).preimage continuous_subtype_val)
  let E := ElementaryLieGroup 0 0 0 Q
  let c : Q ≃+ E :=
    { toFun := fun q ↦ (0, 0, 0, q)
      invFun := fun z ↦ z.2.2.2
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl))
      map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)) }
  let : DiscreteTopology a.quotient := ‹DiscreteTopology Q›
  let e : ElementaryLCAPresentation a.quotient :=
    ⟨0, 0, 0, Q, c.toMultiplicative.toContinuousMulEquiv
      (fun U ↦ iff_of_true (isOpen_discrete _) (isOpen_discrete _))⟩
  have he (s : SchwartzBruhatStage e) (x : Multiplicative ℚ_[p]) :
      schwartzBruhatStageRealization a e s x =
        padicStageExtension p m n (fun q ↦ s (c q)) x.toAdd := by
    rw [schwartzBruhatStageRealization_apply, padicStageExtension]
    rfl
  refine ⟨a, e, rfl, rfl, Set.ext fun g ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    let s : SchwartzBruhatStage e :=
      ⟨fun z ↦ f (c.symm z), padicStageExtension_elementary_mem _⟩
    have hs : (fun q ↦ s (c q)) = f :=
      funext fun q ↦ congrArg f (c.symm_apply_apply q)
    exact ⟨s, funext fun x ↦ by rw [he, hs]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨fun q ↦ s (c q), funext fun x ↦ (he s x).symm⟩

private theorem padicPowerLattice_strictAnti : StrictAnti (padicPowerLattice p) := by
  intro a b hab
  refine lt_of_le_not_ge (padicPowerLattice_antitone p hab.le) fun h ↦ ?_
  have ha : (p : ℚ_[p]) ^ a ∈ padicPowerLattice p a :=
    (padicPowerLattice_mem_norm p _ _).mpr (Padic.norm_p_zpow a).le
  have hb := (padicPowerLattice_mem_norm p _ _).mp (h ha)
  rw [Padic.norm_p_zpow] at hb
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (zpow_lt_zpow_right₀ hp (neg_lt_neg hab)).not_ge hb

/-- Paper: Example 2.1.1.8, p. 18. Increasing the support index strictly
enlarges the lattice on which functions may be supported. -/
theorem padicPowerLattice_support_lt {m' : ℕ} (hm : m < m') :
    Γ < padicPowerLattice p (-(m' : ℤ)) := by
  exact padicPowerLattice_strictAnti p (by omega)

/-- Paper: Example 2.1.1.8, p. 18. Increasing the period index strictly
shrinks the period subgroup, so its cosets refine the old partition. -/
theorem padicPowerLattice_period_lt {n' : ℕ} (hn : n < n') :
    padicPowerLattice p n' < k := by
  exact padicPowerLattice_strictAnti p (by omega)

/-- Paper: Example 2.1.1.8, p. 18. The old function is constant on its cosets
and on each of their refinements. -/
theorem padicStageExtension_period (f : Q → ℂ) {n' : ℕ} (hn : n ≤ n') (x y : ℚ_[p])
    (hy : y ∈ padicPowerLattice p n') :
    padicStageExtension p m n f (x + y) = padicStageExtension p m n f x := by
  have hyk : y ∈ k := padicPowerLattice_antitone p (by exact_mod_cast hn) hy
  have hyΓ : y ∈ Γ := padicPowerLattice_antitone p (by omega) hyk
  unfold padicStageExtension
  by_cases hx : x ∈ Γ
  · have hxy := (Γ).add_mem hx hyΓ
    rw [dite_eq_left hxy, dite_eq_left hx]
    congr 1
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change x + y - x ∈ k
    rwa [add_sub_cancel_left]
  · have hxy : x + y ∉ Γ := fun h ↦ hx (by
      simpa only [add_sub_cancel_right] using (Γ).sub_mem h hyΓ)
    rw [dite_eq_right hxy, dite_eq_right hx]

end Padic

/-- Paper: Example 2.1.2.5, p. 21. At the common period of four the even ball
splits into the classes of zero and two, and the class of one keeps coefficient two. -/
theorem padicTwo_commonPeriod_four (x : ℚ_[2]) :
    let I (a : ℚ_[2]) (n : ℤ) :=
      (padicPowerLattice 2 n : Set ℚ_[2]).indicator (fun _ ↦ (1 : ℂ)) (x - a)
    I 0 1 + 2 * I 1 2 = I 0 2 + I 2 2 + 2 * I 1 2 := by
  dsimp only
  simp only [sub_zero]
  congr 1
  let r : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow 1
  have hfour (z : ℤ_[2]) :
      (2 : ℚ_[2]) * z ∈ padicPowerLattice 2 2 ↔ r z = 0 := by
    rw [← RingHom.mem_ker, show RingHom.ker r = _ from PadicInt.ker_toZModPow 1,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, padicPowerLattice_mem_norm,
      norm_mul, PadicInt.norm_coe, show ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ from Padic.norm_p]
    norm_num
    constructor <;> intro h <;> linarith
  have hle : padicPowerLattice 2 2 ≤ padicPowerLattice 2 1 :=
    padicPowerLattice_antitone 2 (by decide)
  by_cases hx : x ∈ padicPowerLattice 2 1
  · obtain ⟨z, hz, rfl⟩ := hx
    let u : ℤ_[2] := ⟨z, hz⟩
    simp only [AddMonoidHom.coe_mulLeft, zpow_one, Nat.cast_ofNat]
    have heven : (2 : ℚ_[2]) * u ∈ padicPowerLattice 2 1 :=
      ⟨u, u.property, by simp only [AddMonoidHom.coe_mulLeft, zpow_one, Nat.cast_ofNat]⟩
    have hsub : (2 : ℚ_[2]) * (u : ℚ_[2]) - 2 = 2 * ((u - 1 : ℤ_[2]) : ℚ_[2]) := by
      push_cast
      ring
    have htwo : (2 : ℚ_[2]) * (u : ℚ_[2]) - 2 ∈ padicPowerLattice 2 2 ↔ r u = 1 := by
      rw [hsub, hfour, map_sub, map_one, sub_eq_zero]
    change (padicPowerLattice 2 1 : Set ℚ_[2]).indicator (fun _ ↦ (1 : ℂ)) (2 * (u : ℚ_[2])) =
      (padicPowerLattice 2 2 : Set ℚ_[2]).indicator (fun _ ↦ (1 : ℂ)) (2 * (u : ℚ_[2])) +
        (padicPowerLattice 2 2 : Set ℚ_[2]).indicator (fun _ ↦ (1 : ℂ)) (2 * (u : ℚ_[2]) - 2)
    rw [Set.indicator_of_mem heven]
    rcases (show ∀ j : ZMod 2, j = 0 ∨ j = 1 by decide) (r u) with h | h
    · rw [Set.indicator_of_mem ((hfour u).mpr h),
        Set.indicator_of_notMem (fun h' ↦ zero_ne_one (h.symm.trans (htwo.mp h'))), add_zero]
    · rw [Set.indicator_of_notMem (fun h' ↦ one_ne_zero (h.symm.trans ((hfour u).mp h'))),
        Set.indicator_of_mem (htwo.mpr h), zero_add]
  · have h₂ : (2 : ℚ_[2]) ∈ padicPowerLattice 2 1 :=
      ⟨1, (PadicInt.subring 2).one_mem, by simp only [AddMonoidHom.coe_mulLeft, zpow_one, Nat.cast_ofNat, mul_one]⟩
    have hshift : x - 2 ∉ padicPowerLattice 2 2 := fun h ↦ hx (by
      simpa only [sub_add_cancel] using (padicPowerLattice 2 1).add_mem (hle h) h₂)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx (hle h)),
      Set.indicator_of_notMem hshift, add_zero]

section Rational

variable (p : Nat.Primes)

set_option quotPrecheck false in
local notation "v" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "RatTest" => SchwartzBruhat (Multiplicative 𝔸[ℚ])

set_option quotPrecheck false in
local notation "tensorValue" => fun (h : SchwartzMap ℝ ℂ) (x : 𝔸[ℚ]) ↦
  (integralAdelesOutside ℚ {v} : Set 𝔸[ℚ]).indicator (fun a ↦
    (((p.val : (v).adicCompletion ℚ) * ·) '' ((v).adicCompletionIntegers ℚ : Set _)).indicator
      (fun _ ↦ h (ratRealPart a)) (a.2 v)) x

private theorem ratPrimeTestInsertion_real_factor :
    ∃ A : SchwartzMap ℝ ℂ →L[ℂ] SchwartzBruhat (Multiplicative (InfiniteAdeleRing ℚ)),
      ∀ (h : SchwartzMap ℝ ℂ) (x : InfiniteAdeleRing ℚ),
        A h (Multiplicative.ofAdd x) =
          h (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
            (x Rat.infinitePlace)) := by
  let : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun w ↦ Subsingleton.elim w _⟩
  let r := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  let i := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
  let j := AddEquiv.piUnique (fun w : InfinitePlace ℚ ↦ w.Completion)
  let d : Multiplicative (InfiniteAdeleRing ℚ) ≃ₜ* Multiplicative ℝ :=
    { (j.trans r.toAddEquiv).toMultiplicative with
      continuous_toFun := i.continuous.comp (continuous_apply Rat.infinitePlace)
      continuous_invFun :=
        (Homeomorph.piUnique (fun w : InfinitePlace ℚ ↦ w.Completion)).symm.continuous.comp
          i.symm.continuous }
  let : LocallyCompactSpace (Multiplicative (InfiniteAdeleRing ℚ)) :=
    d.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : T2Space (Multiplicative (InfiniteAdeleRing ℚ)) := d.toHomeomorph.isEmbedding.t2Space
  obtain ⟨T, hT⟩ := exists_schwartzBruhat_comp_equivCLM d
  obtain ⟨E, hE⟩ := realSchwartzBruhat_equiv
  exact ⟨T.comp E.toContinuousLinearMap, fun h x ↦ (hT (E h) _).trans (hE h _)⟩

open scoped TensorProduct in
private theorem ratPrimeTestInsertion_singleton_stage :
    ∃ L : SchwartzMap ℝ ℂ →L[ℂ]
        SchwartzBruhat (Multiplicative (SAdeleRing ℚ ({v} : Finset _))),
      ∀ h x, sAdeleSchwartzToGlobal ℚ {v} (L h) (Multiplicative.ofAdd x) = tensorValue h x := by
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := {v}
  let w₀ : S := ⟨v, Finset.mem_singleton_self _⟩
  let : Unique S := ⟨⟨w₀⟩, fun w ↦ Subtype.ext (Finset.mem_singleton.mp w.property)⟩
  let O : Set ((v).adicCompletion ℚ) := (v).adicCompletionIntegers ℚ
  let c : (v).adicCompletion ℚ := p.val
  let U := (c * ·) '' O
  have hc : IsCompact U :=
    (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v)).image
      (continuous_const.mul continuous_id)
  have hc₀ : c ≠ 0 := by
    change (p.val : (v).adicCompletion ℚ) ≠ 0
    rw [← map_natCast (algebraMap ℚ ((v).adicCompletion ℚ))]
    intro h
    exact Nat.cast_ne_zero.mpr p.property.ne_zero
      ((algebraMap ℚ ((v).adicCompletion ℚ)).injective (h.trans (map_zero _).symm))
  have ho : IsOpen U :=
    (Homeomorph.mulLeft₀ c hc₀).isOpenMap O
      (Valued.isOpen_valuationSubring _)
  obtain ⟨g, hg⟩ := (mem_finitePlaceSchwartz_iff ℚ v (U.indicator (fun _ ↦ 1))).mpr
    ⟨(LocallyConstant.charFn ℂ ⟨hc.isClosed, ho⟩).isLocallyConstant,
      hc.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hc.isClosed)⟩
  let gs (w : S) : SchwartzBruhat (Multiplicative (w.val.adicCompletion ℚ)) :=
    (Finset.mem_singleton.mp w.property).symm ▸ g
  obtain ⟨A, hA⟩ := ratPrimeTestInsertion_real_factor
  obtain ⟨E, hE⟩ := sAdeleSchwartz_inductiveTensor_equiv ℚ S
  let V := FinestLocallyConvex (⨂[ℂ] w : S, SchwartzBruhat (Multiplicative (w.val.adicCompletion ℚ)))
  let t : V := ⨂ₜ[ℂ] w, gs w
  let B := SchwartzBruhat (Multiplicative (InfiniteAdeleRing ℚ))
  let : T2Space B := schwartzBruhat_t2_of_stages
  let : T2Space V := finestLocallyConvex_t2 _
  let L : B →ₗ[ℂ] SchwartzBruhat (Multiplicative (SAdeleRing ℚ S)) :=
    E.toLinearMap.comp ((TensorProduct.mk ℂ B V).flip t)
  have hL : Continuous L := ((continuous_inductiveTensor_iff E.toLinearMap).mp E.continuous).2 t
  refine ⟨(⟨L, hL⟩ : B →L[ℂ] _).comp A, fun h x ↦ ?_⟩
  have hOutside : x ∈ integralAdelesOutside ℚ S ↔
      ∀ w, w ∉ S → x.2 w ∈ w.adicCompletionIntegers ℚ := by
    simp only [integralAdelesOutside, Subring.mem_iInf]
    rfl
  change sAdeleSchwartzToGlobal ℚ S (L (A h)) (Multiplicative.ofAdd x) =
    (integralAdelesOutside ℚ S : Set 𝔸[ℚ]).indicator
      (fun a ↦ U.indicator (fun _ ↦ h (ratRealPart a)) (a.2 v)) x
  rw [sAdeleSchwartzToGlobal_apply]
  by_cases hx : ∀ w, w ∉ S → x.2 w ∈ w.adicCompletionIntegers ℚ
  · rw [ite_eq_left hx, Set.indicator_of_mem (hOutside.mpr hx)]
    change E (A h ⊗ₜ[ℂ] t) (Multiplicative.ofAdd (adeleProjection ℚ S x)) = _
    rw [hE, Fintype.prod_unique, hA]
    change h (ratRealPart x) * g (Multiplicative.ofAdd (x.2 v)) =
      U.indicator (fun _ ↦ h (ratRealPart x)) (x.2 v)
    rw [hg]
    by_cases hU : x.2 v ∈ U
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, mul_one]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, mul_zero]
  · rw [ite_eq_right hx, Set.indicator_of_notMem (fun h ↦ hx (hOutside.mp h))]

/-- Paper: Example 2.1.4.5, p. 33. Inserting the two specified kinds of finite
indicator gives a rational adelic Schwartz–Bruhat function. -/
theorem ratPrimeTestInsertion_mem (h : SchwartzMap ℝ ℂ) :
    (fun x : Multiplicative 𝔸[ℚ] ↦ tensorValue h x.toAdd) ∈
      schwartzBruhatSubmodule (Multiplicative 𝔸[ℚ]) := by
  obtain ⟨L, hL⟩ := ratPrimeTestInsertion_singleton_stage p
  have he : (fun x : Multiplicative 𝔸[ℚ] ↦ tensorValue h x.toAdd) =
      (sAdeleSchwartzToGlobal ℚ {v} (L h)).val :=
    funext fun x ↦ (hL h x.toAdd).symm
  rw [he]
  exact (sAdeleSchwartzToGlobal ℚ {v} (L h)).property

/-- Paper: Example 2.1.4.5, p. 33. Insert the fixed finite factors of the rational tensor. -/
def ratPrimeTestInsertion (h : SchwartzMap ℝ ℂ) : RatTest :=
  ⟨fun x ↦ tensorValue h x.toAdd, ratPrimeTestInsertion_mem p h⟩

/-- Paper: Example 2.1.4.5, p. 33. The value is the real Schwartz factor times
the indicator of `p ℤₚ` and the integrality indicators away from `p`. -/
theorem ratPrimeTestInsertion_apply (h : SchwartzMap ℝ ℂ) (x : 𝔸[ℚ]) :
    ratPrimeTestInsertion p h (Multiplicative.ofAdd x) = tensorValue h x := by
  rfl

private theorem ratPrimeTestInsertion_exists_clm :
    ∃ T : SchwartzMap ℝ ℂ →L[ℂ] RatTest, (T : SchwartzMap ℝ ℂ → RatTest) =
      ratPrimeTestInsertion p := by
  obtain ⟨L, hL⟩ := ratPrimeTestInsertion_singleton_stage p
  let I : SchwartzBruhat (Multiplicative (SAdeleRing ℚ ({v} : Finset _))) →L[ℂ] RatTest :=
    ⟨sAdeleSchwartzToGlobal ℚ {v}, (sAdeleSchwartzToGlobal_isEmbedding ℚ {v}).continuous⟩
  refine ⟨I.comp L, funext fun h ↦ Subtype.ext (funext fun x ↦ ?_)⟩
  exact hL h x.toAdd

/-- Paper: Example 2.1.4.5, p. 33. Insertion with these fixed finite factors is continuous. -/
theorem ratPrimeTestInsertion_continuous : Continuous (ratPrimeTestInsertion p) := by
  obtain ⟨T, hT⟩ := ratPrimeTestInsertion_exists_clm p
  rw [← hT]
  exact T.continuous

/-- Paper: Example 2.1.4.5, p. 33. A bounded family of real factors gives a
bounded family of rational adelic tests. -/
theorem ratPrimeTestInsertion_bounded (B : Set (SchwartzMap ℝ ℂ)) (hB : IsVonNBounded ℂ B) :
    IsVonNBounded ℂ (ratPrimeTestInsertion p '' B) := by
  obtain ⟨T, hT⟩ := ratPrimeTestInsertion_exists_clm p
  rw [← hT]
  exact hB.image T

/-- Paper: Example 2.1.4.5, p. 33. Every stage containing the prime contains
all the tensors in its image. The real place is implicit in every stage. -/
theorem ratPrimeTestInsertion_mem_range (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hp : v ∈ S)
    (h : SchwartzMap ℝ ℂ) :
    ratPrimeTestInsertion p h ∈ (sAdeleSchwartzToGlobal ℚ S).range := by
  obtain ⟨L, hL⟩ := ratPrimeTestInsertion_singleton_stage p
  have hsub : ({v} : Finset _) ⊆ S := Finset.singleton_subset_iff.mpr hp
  refine ⟨sAdeleSchwartzTransition ℚ hsub (L h), ?_⟩
  change ((sAdeleSchwartzToGlobal ℚ S).comp (sAdeleSchwartzTransition ℚ hsub)) (L h) = _
  rw [sAdeleSchwartzToGlobal_comp ℚ hsub]
  exact Subtype.ext (funext fun x ↦ hL h x.toAdd)

/-- Paper: Example 2.1.4.5, p. 33. Every projection onto a stage containing
`p` fixes the entire family with this one cutoff. -/
theorem ratPrimeTestInsertion_projection (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hp : v ∈ S)
    (P : RatTest →L[ℂ] RatTest)
    (hRange : P.toLinearMap.range = (sAdeleSchwartzToGlobal ℚ S).range) (hP : P.comp P = P)
    (h : SchwartzMap ℝ ℂ) : P (ratPrimeTestInsertion p h) = ratPrimeTestInsertion p h := by
  have hmem : ratPrimeTestInsertion p h ∈ P.toLinearMap.range :=
    hRange.symm ▸ ratPrimeTestInsertion_mem_range p S hp h
  obtain ⟨f, hf⟩ := hmem
  change P f = ratPrimeTestInsertion p h at hf
  rw [← hf]
  exact DFunLike.congr_fun hP f

end Rational

end RiemannMasullo
