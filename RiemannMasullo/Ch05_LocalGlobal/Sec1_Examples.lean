module

public import RiemannMasullo.Ch05_LocalGlobal.Sec1
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The rational theta transition at two finite primes -/

@[expose] public noncomputable section

open IsDedekindDomain NumberField
open scoped Classical

namespace RiemannMasullo

set_option quotPrecheck false

local notation "place(" p ")" => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
local notation "stage(" p ", " q ")" => ({place(p), place(q)} : Finset (HeightOneSpectrum (𝓞 ℚ)))
local notation "project(" S ")" => Units.map (adeleProjection ℚ S).toMonoidHom
local notation "atInfinity(" x ")" => IdeleGroup.ofCompletion (𝓞 ℚ) ℚ Rat.infinitePlace
  (Units.map (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).symm.toMonoidHom x)
local notation "primeUnit(" p ", " K ")" =>
  Units.mk0 ((p : Nat.Primes).val : K) (Nat.cast_ne_zero.mpr (p : Nat.Primes).property.ne_zero)
local notation "atPrime(" p ")" => IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ place(p)
  (Units.map (algebraMap ℚ ((place(p)).adicCompletion ℚ)).toMonoidHom (primeUnit(p, ℚ)))
local notation "evalAt(" S ", " x ")" =>
  thetaQuotientEval (sLocalAdelicTheta ℚ S) x (sLocalAdelicTheta_continuous_eval x)
local notation "sourceAt(" x ")" => evalAt(∅, project(∅) (atInfinity(x)))

/-- Paper: Example 5.1.1.2, p. 243. For distinct p and q the target idele has real coordinate x,
coordinate p at p and coordinate q⁻¹ at q. -/
def ratTwoPrimeTransitionIdele (p q : Nat.Primes) (_hpq : p ≠ q) (x : ℝˣ) : (SAdeleRing ℚ stage(p, q))ˣ :=
  project(stage(p, q)) (atInfinity(x) * atPrime(p) * (atPrime(q))⁻¹)

/-- Paper: Example 5.1.1.2, p. 243. Evaluating the target idele in its three
coordinates gives (x,p,q⁻¹), in the indicated order. -/
theorem ratTwoPrimeTransitionIdele_coordinates (p q : Nat.Primes) (hpq : p ≠ q) (x : ℝˣ) :
    let g := (ratTwoPrimeTransitionIdele p q hpq x).val
    let vp : stage(p, q) := ⟨place(p), Finset.mem_insert_self ..⟩
    let vq : stage(p, q) := ⟨place(q), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace (g.1 Rat.infinitePlace) =
        x.val ∧
      g.2 vp = p.val ∧ g.2 vq = (q.val : (place(q)).adicCompletion ℚ)⁻¹ := by
  let realEquiv := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  let qUnit := Units.map (algebraMap ℚ ((place(q)).adicCompletion ℚ)).toMonoidHom
    (primeUnit(q, ℚ))
  have hne : place(p) ≠ place(q) :=
    fun h ↦ hpq ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h)
  have hqInv : (atPrime(q))⁻¹ =
      IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ place(q) qUnit⁻¹ :=
    (map_inv (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ place(q)) qUnit).symm
  let a := atInfinity(x) * atPrime(p) * (atPrime(q))⁻¹
  change realEquiv (a.val.1 Rat.infinitePlace) = x.val ∧
    a.val.2 place(p) = p.val ∧ a.val.2 place(q) = (q.val : (place(q)).adicCompletion ℚ)⁻¹
  dsimp only [a]
  rw [hqInv]
  refine ⟨?_, ?_, ?_⟩
  · change realEquiv
      (InfiniteAdeleRing.ofCompletion Rat.infinitePlace (realEquiv.symm x.val)
        Rat.infinitePlace * 1 * 1) = x.val
    rw [mul_one, mul_one, InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same,
      RingEquiv.apply_symm_apply]
  · have hp := FiniteAdeleRing.ofAdicCompletion_apply_coe ℚ place(p)
      (algebraMap ℚ _ (p.val : ℚ)) place(p)
    have hq := FiniteAdeleRing.ofAdicCompletion_apply_coe ℚ place(q) (qUnit⁻¹).val place(p)
    refine (congrArg₂ (fun a b ↦ 1 * a * b) hp hq).trans ?_
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, one_mul, mul_one, map_natCast]
  · have hp := FiniteAdeleRing.ofAdicCompletion_apply_coe ℚ place(p)
      (algebraMap ℚ _ (p.val : ℚ)) place(q)
    have hq := FiniteAdeleRing.ofAdicCompletion_apply_coe ℚ place(q) (qUnit⁻¹).val place(q)
    refine (congrArg₂ (fun a b ↦ 1 * a * b) hp hq).trans ?_
    rw [Pi.mulSingle_eq_of_ne hne.symm, Pi.mulSingle_eq_same, one_mul, one_mul,
      Units.val_inv_eq_inv_val]
    exact congrArg Inv.inv (map_natCast (algebraMap ℚ ((place(q)).adicCompletion ℚ)) q.val)

/-- The rational prime has normalized valuation `exp (-1)` at its own place. -/
private theorem ratPrime_valuation (p : Nat.Primes) (w : HeightOneSpectrum (𝓞 ℚ)) :
    w.valuation ℚ (p.val : ℚ) = if w = place(p) then WithZero.exp (-1 : ℤ) else 1 := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hp : (Rat.HeightOneSpectrum.primesEquiv place(p)).val = p.val :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ)]
  split_ifs with hw
  · subst w
    have hspan : (place(p)).asIdeal = Ideal.span {(p.val : 𝓞 ℚ)} := by
      apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
      change Ideal.map e.toRingHom _ = Ideal.map e.toRingHom _
      rw [Ideal.map_span, Set.image_singleton, map_natCast, ← hp]
      exact (Rat.HeightOneSpectrum.span_natGenerator place(p)).symm
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (place(p)).intValuation_singleton (Nat.cast_ne_zero.mpr p.property.ne_zero) hspan
  · apply w.valuation_eq_one_iff_notMem.mpr
    intro hmem
    have hd : (Rat.HeightOneSpectrum.primesEquiv w).val ∣ p.val :=
      (Rat.HeightOneSpectrum.natGenerator_dvd_iff w).mpr (by
        rw [← map_natCast e]
        exact Ideal.mem_map_of_mem e hmem)
    rcases (Nat.dvd_prime p.property).mp hd with hone | heq
    · exact (Rat.HeightOneSpectrum.primesEquiv w).property.ne_one hone
    · exact hw (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext (heq.trans hp.symm)))

/-- Paper: Example 5.1.1.2, p. 243. The chosen prime generators are the positive rational
primes themselves. -/
theorem ratPrime_isExteriorPrimeGenerator (p : Nat.Primes) :
    IsExteriorPrimeGenerator ∅ place(p) (primeUnit(p, ℚ)) := by
  refine ⟨Finset.notMem_empty _, fun w _ ↦ ?_⟩
  change -WithZero.log (w.valuation ℚ (p.val : ℚ)) = _
  rw [ratPrime_valuation]
  split_ifs <;> simp

/-- A rational prime power has order `k` at its own completion and order zero elsewhere. -/
private theorem ratPrime_completion_valuation (p : Nat.Primes) (w : HeightOneSpectrum (𝓞 ℚ))
    (k : ℤ) :
    Valued.v ((p.val : w.adicCompletion ℚ) ^ k) =
      if w = place(p) then WithZero.exp (-k) else 1 := by
  have h : Valued.v (p.val : w.adicCompletion ℚ) =
      if w = place(p) then WithZero.exp (-1 : ℤ) else 1 := by
    calc
      _ = Valued.v (algebraMap ℚ (w.adicCompletion ℚ) (p.val : ℚ)) :=
        congrArg Valued.v (map_natCast (algebraMap ℚ (w.adicCompletion ℚ)) p.val).symm
      _ = w.valuation ℚ (p.val : ℚ) := w.valuedAdicCompletion_eq_valuation' _
      _ = _ := ratPrime_valuation p w
  rw [map_zpow₀, h]
  split_ifs <;> simp [← WithZero.exp_zsmul]

/-- The two finite coordinates of the transition idele have orders `1` and `-1`. -/
private theorem ratTwoPrimeTransitionIdele_valuations (p q : Nat.Primes) (hpq : p ≠ q)
    (x : ℝˣ) :
    let g := ratTwoPrimeTransitionIdele p q hpq x
    let vp : stage(p, q) := ⟨place(p), Finset.mem_insert_self ..⟩
    let vq : stage(p, q) := ⟨place(q), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    Valued.v (g.val.2 vp) = WithZero.exp (-1 : ℤ) ∧
      Valued.v (g.val.2 vq) = WithZero.exp (1 : ℤ) := by
  intro g vp vq
  obtain ⟨_, hp, hq⟩ := ratTwoPrimeTransitionIdele_coordinates p q hpq x
  constructor
  · rw [show g.val.2 vp = _ from hp, ← zpow_one (p.val : (place(p)).adicCompletion ℚ),
      ratPrime_completion_valuation, ite_eq_left rfl]
  · rw [show g.val.2 vq = _ from hq, ← zpow_neg_one (q.val : (place(q)).adicCompletion ℚ),
      ratPrime_completion_valuation, ite_eq_left rfl]
    rfl

/-- Paper: Example 5.1.1.2, p. 243. The finite coordinates of the inverse diagonal translate
pass the two integer-ring indicators exactly for kp ≤ 1 and kq ≤ −1. -/
theorem ratTwoPrimeTransition_integral_iff (p q : Nat.Primes) (hpq : p ≠ q)
    (x : ℝˣ) (kp kq : ℤ) :
    let g := ratTwoPrimeTransitionIdele p q hpq x
    let a := (p.val : ℚ) ^ kp * (q.val : ℚ) ^ kq
    (∀ v : stage(p, q), (algebraMap ℚ (v.val.adicCompletion ℚ) a)⁻¹ * g.val.2 v ∈
      v.val.adicCompletionIntegers ℚ) ↔ kp ≤ 1 ∧ kq ≤ -1 := by
  intro g a
  let vp : stage(p, q) := ⟨place(p), Finset.mem_insert_self ..⟩
  let vq : stage(p, q) := ⟨place(q), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne : place(p) ≠ place(q) :=
    fun h ↦ hpq ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective h)
  have hval (v : stage(p, q)) :
      Valued.v (algebraMap ℚ (v.val.adicCompletion ℚ) a) =
        (if v.val = place(p) then WithZero.exp (-kp) else 1) *
        (if v.val = place(q) then WithZero.exp (-kq) else 1) := by
    simp only [a, map_mul, map_zpow₀ (algebraMap ℚ (v.val.adicCompletion ℚ)), map_natCast]
    exact congrArg₂ (· * ·) (ratPrime_completion_valuation p v.val kp)
      (ratPrime_completion_valuation q v.val kq)
  have hlocal (v : stage(p, q)) (k m : ℤ)
      (ha : Valued.v (algebraMap ℚ (v.val.adicCompletion ℚ) a) = WithZero.exp (-k))
      (hg : Valued.v (g.val.2 v) = WithZero.exp (-m)) :
      (algebraMap ℚ (v.val.adicCompletion ℚ) a)⁻¹ * g.val.2 v ∈
        v.val.adicCompletionIntegers ℚ ↔ k ≤ m := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, ha, hg,
      ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_one_iff]
    omega
  obtain ⟨hp, hq⟩ := ratTwoPrimeTransitionIdele_valuations p q hpq x
  have hleft := hlocal vp kp 1
    (by simpa only [vp, hne, ite_eq_left, ite_false, mul_one] using hval vp) hp
  have hright := hlocal vq kq (-1)
    (by simpa only [vq, hne.symm, ite_eq_left, ite_false, one_mul] using hval vq)
    (by
      rw [neg_neg]
      exact hq)
  refine ⟨fun h ↦ ⟨hleft.mp (h vp), hright.mp (h vq)⟩, fun h v ↦ ?_⟩
  have hv : v.val = place(p) ∨ v.val = place(q) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using v.property
  rcases hv with hv | hv
  · rw [show v = vp from Subtype.ext hv]
    exact hleft.mpr h.1
  · rw [show v = vq from Subtype.ext hv]
    exact hright.mpr h.2

/-- Paper: Example 5.1.1.2, p. 243. The source argument at valuation index (kp,kq)
is the real component of the inverse diagonal translate. -/
def ratTwoPrimeThetaArgument (p q : Nat.Primes) (_hpq : p ≠ q) (x : ℝˣ) (kp kq : ℤ) : ℝˣ :=
  (primeUnit(p, ℝ) ^ kp * primeUnit(q, ℝ) ^ kq)⁻¹ * x

/-- Paper: Example 5.1.1.2, p. 243. With j = 1 − kp and l = −1 − kq,
the argument is pʲ qˡ (q/p)x. -/
theorem ratTwoPrimeThetaArgument_reindex (p q : Nat.Primes) (hpq : p ≠ q)
    (x : ℝˣ) (j l : ℕ) :
    ratTwoPrimeThetaArgument p q hpq x (1 - j) (-1 - l) =
      primeUnit(p, ℝ) ^ j * primeUnit(q, ℝ) ^ l * (primeUnit(q, ℝ) / primeUnit(p, ℝ)) * x := by
  let a := primeUnit(p, ℝ)
  let b := primeUnit(q, ℝ)
  change (a ^ (1 - (j : ℤ)) * b ^ (-1 - (l : ℤ)))⁻¹ * x =
    a ^ j * b ^ l * (b / a) * x
  simp only [zpow_sub, zpow_one, zpow_neg_one, zpow_natCast, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

/-- The two nonnegative differences parametrize the bounded exterior orders. -/
private theorem exists_twoPrimeIndexEquiv {D : Type} (vp vq : D) (hne : vp ≠ vq)
    (hcases : ∀ w : D, w = vp ∨ w = vq)
    (m : D →₀ ℤ) (hp : m vp = 1) (hq : m vq = -1) :
    ∃ e : (ℕ × ℕ) ≃ Set.Iic m, ∀ jl, (e jl).val =
      Finsupp.single vp (1 - (jl.1 : ℤ)) + Finsupp.single vq (-1 - (jl.2 : ℤ)) := by
  let e : (ℕ × ℕ) ≃ Set.Iic m :=
    { toFun := fun jl ↦
        ⟨Finsupp.single vp (1 - (jl.1 : ℤ)) + Finsupp.single vq (-1 - (jl.2 : ℤ)), by
          intro w
          rcases hcases w with rfl | rfl
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
              add_zero, hp]
            exact sub_le_self _ (Int.natCast_nonneg jl.1)
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same,
              zero_add, hq]
            exact sub_le_self _ (Int.natCast_nonneg jl.2)⟩
      invFun := fun k ↦ ((1 - k.val vp).toNat, (-1 - k.val vq).toNat)
      left_inv := fun jl ↦ by
        apply Prod.ext
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
            add_zero, sub_sub_cancel, Int.toNat_natCast]
        · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same,
            zero_add, sub_sub_cancel, Int.toNat_natCast]
      right_inv := fun k ↦ by
        have hleft : 0 ≤ 1 - k.val vp := sub_nonneg.mpr ((k.property vp).trans_eq hp)
        have hright : 0 ≤ -1 - k.val vq := sub_nonneg.mpr ((k.property vq).trans_eq hq)
        apply Subtype.ext
        ext w
        rcases hcases w with rfl | rfl
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
            add_zero, Int.toNat_of_nonneg hleft, sub_sub_cancel]
        · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same,
            zero_add, Int.toNat_of_nonneg hright, sub_sub_cancel] }
  exact ⟨e, fun _ ↦ rfl⟩

/-- At the empty finite stage, a rational diagonal translate acts through its real value. -/
private theorem rat_project_inverse_diagonal (g : IdeleGroup (𝓞 ℚ) ℚ) (a : ℚˣ) (x : ℝˣ)
    (hx : InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
      (g.val.1 Rat.infinitePlace) = x.val) :
    project(∅) ((IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ a)⁻¹ * g) =
      project(∅) (atInfinity((Units.map (algebraMap ℚ ℝ).toMonoidHom a)⁻¹ * x)) := by
  rw [← map_inv (IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ),
    ← map_inv (Units.map (algebraMap ℚ ℝ).toMonoidHom)]
  apply Units.ext
  refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ (Finset.notMem_empty _ v.property).elim)
  have hw : w = Rat.infinitePlace := Subsingleton.elim _ _
  subst w
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  apply e.injective
  change e (algebraMap ℚ Rat.infinitePlace.Completion (a⁻¹).val * g.val.1 Rat.infinitePlace) =
    e (InfiniteAdeleRing.ofCompletion Rat.infinitePlace
      (e.symm (algebraMap ℚ ℝ (a⁻¹).val * x.val)) Rat.infinitePlace)
  rw [InfiniteAdeleRing.ofCompletion_apply, Pi.mulSingle_eq_same, e.apply_symm_apply, map_mul, hx]
  exact congrArg (fun r : ℝ ↦ r * x.val) (DFunLike.congr_fun
    (RingHom.ext_rat (e.toRingHom.comp (algebraMap ℚ Rat.infinitePlace.Completion))
      (algebraMap ℚ ℝ)) (a⁻¹).val)

/-- Paper: Example 5.1.1.2, p. 243. The double geometric series sums to the theta
transition evaluated at (x,p,q⁻¹). -/
theorem ratTwoPrimeThetaTransition_hasSum (p q : Nat.Primes) (hpq : p ≠ q)
    (Θ : SLocalAdelicThetaSpace ℚ ∅) (x : ℝˣ) :
    HasSum (fun jl : ℕ × ℕ ↦ sourceAt(primeUnit(p, ℝ) ^ jl.1 * primeUnit(q, ℝ) ^ jl.2 *
        (primeUnit(q, ℝ) / primeUnit(p, ℝ)) * x) Θ)
      (evalAt(stage(p, q), ratTwoPrimeTransitionIdele p q hpq x)
        (sLocalThetaTransition (Finset.empty_subset stage(p, q)) Θ)) := by
  let g := ratTwoPrimeTransitionIdele p q hpq x
  let g' := sIdeleInsertion ℚ stage(p, q) g
  let D := ↥(stage(p, q) \ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))))
  let vp : stage(p, q) := ⟨place(p), Finset.mem_insert_self ..⟩
  let vq : stage(p, q) := ⟨place(q), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let dp : D := ⟨vp.val, Finset.mem_sdiff.mpr ⟨vp.property, Finset.notMem_empty _⟩⟩
  let dq : D := ⟨vq.val, Finset.mem_sdiff.mpr ⟨vq.property, Finset.notMem_empty _⟩⟩
  have hne : dp ≠ dq := fun h ↦ hpq
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective (congrArg Subtype.val h))
  have hcases (w : D) : w = dp ∨ w = dq := by
    have hw : w.val = place(p) ∨ w.val = place(q) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (Finset.mem_sdiff.mp w.property).1
    exact hw.imp Subtype.ext Subtype.ext
  let m := exteriorIdeleOrders (↑(stage(p, q) \ ∅) : Set (HeightOneSpectrum (𝓞 ℚ))) g'
  have hcoords := sIdeleInsertion_apply ℚ stage(p, q) g
  obtain ⟨hp, hq⟩ := ratTwoPrimeTransitionIdele_valuations p q hpq x
  have hmp : m dp = 1 := by
    rw [show m dp = _ from exteriorIdeleOrders_apply _ g' dp, hcoords.2.1 vp, hp, WithZero.log_exp]
    rfl
  have hmq : m dq = -1 := by
    rw [show m dq = _ from exteriorIdeleOrders_apply _ g' dq, hcoords.2.1 vq, hq, WithZero.log_exp]
  let α (w : D) := primeUnit(Rat.HeightOneSpectrum.primesEquiv w.val, ℚ)
  have hα (w : D) : IsExteriorPrimeGenerator ∅ w.val (α w) := by
    have h := ratPrime_isExteriorPrimeGenerator (Rat.HeightOneSpectrum.primesEquiv w.val)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hPic : Subsingleton (CommRing.Pic
      (((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ)) := by
    rw [Finset.coe_empty, integer_empty]
    let e := (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ)).toRingEquiv.trans
      Rat.ringOfIntegersEquiv
    let : IsPrincipalIdealRing (⊥ : Subalgebra (𝓞 ℚ) ℚ) :=
      IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
    infer_instance
  have hsum := sLocalThetaTransition_hasSum_valuation
    (Finset.empty_subset stage(p, q)) hPic α hα Θ g
  obtain ⟨e, he⟩ := exists_twoPrimeIndexEquiv dp dq hne hcases m hmp hmq
  change HasSum (fun k : Set.Iic m ↦ exteriorThetaTerm α k.val Θ g') _ at hsum
  refine (e.hasSum_iff.mpr hsum).congr_fun fun jl ↦ ?_
  change _ = exteriorThetaTerm α (e jl).val Θ g'
  rw [← ratTwoPrimeThetaArgument_reindex p q hpq x jl.1 jl.2]
  let kp : ℤ := 1 - (jl.1 : ℤ)
  let kq : ℤ := -1 - (jl.2 : ℤ)
  let a := primeUnit(p, ℚ) ^ kp * primeUnit(q, ℚ) ^ kq
  have ha : (e jl).val.prod (fun v j ↦ α v ^ j) = a := by
    rw [he jl, Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ ↦ zpow_add _),
      Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _)]
    have hαp : α dp = primeUnit(p, ℚ) := by
      change primeUnit(Rat.HeightOneSpectrum.primesEquiv place(p), ℚ) = _
      rw [Equiv.apply_symm_apply]
    have hαq : α dq = primeUnit(q, ℚ) := by
      change primeUnit(Rat.HeightOneSpectrum.primesEquiv place(q), ℚ) = _
      rw [Equiv.apply_symm_apply]
    rw [hαp, hαq]
  have hx : InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
      (g'.val.1 Rat.infinitePlace) = x.val := by
    rw [hcoords.1]
    exact (ratTwoPrimeTransitionIdele_coordinates p q hpq x).1
  let realUnits := Units.map (algebraMap ℚ ℝ).toMonoidHom
  have hprime (r : Nat.Primes) : realUnits (primeUnit(r, ℚ)) = primeUnit(r, ℝ) :=
    Units.ext (map_natCast (algebraMap ℚ ℝ) r.val)
  have harg : (realUnits a)⁻¹ * x = ratTwoPrimeThetaArgument p q hpq x kp kq := by
    change (realUnits (primeUnit(p, ℚ) ^ kp * primeUnit(q, ℚ) ^ kq))⁻¹ * x = _
    rw [map_mul, map_zpow, map_zpow, hprime, hprime]
    rfl
  change _ = evalAt(∅, project(∅) ((IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ
    ((e jl).val.prod (fun v j ↦ α v ^ j)))⁻¹ * g')) Θ
  rw [ha, rat_project_inverse_diagonal g' a x hx, harg]

/-- Paper: Example 5.1.1.2, p. 243. The common initial term at j = l = 0 is Θ(qx/p). -/
theorem ratTwoPrimeThetaTransition_initial (p q : Nat.Primes) (hpq : p ≠ q)
    (Θ : SLocalAdelicThetaSpace ℚ ∅)
    (x : ℝˣ) :
    sourceAt(ratTwoPrimeThetaArgument p q hpq x 1 (-1)) Θ =
      sourceAt(primeUnit(q, ℝ) * x / primeUnit(p, ℝ)) Θ := by
  have h := ratTwoPrimeThetaArgument_reindex p q hpq x 0 0
  rw [Nat.cast_zero, sub_zero, sub_zero, pow_zero, pow_zero, one_mul, one_mul] at h
  have heq : (primeUnit(q, ℝ) / primeUnit(p, ℝ)) * x =
      primeUnit(q, ℝ) * x / primeUnit(p, ℝ) := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [h, heq]

/-- Paper: Example 5.1.1.2, p. 243. Decreasing the first valuation index multiplies
the argument by p. -/
theorem ratTwoPrimeThetaArgument_pred_left (p q : Nat.Primes) (hpq : p ≠ q)
    (x : ℝˣ) (kp kq : ℤ) :
    ratTwoPrimeThetaArgument p q hpq x (kp - 1) kq =
      primeUnit(p, ℝ) * ratTwoPrimeThetaArgument p q hpq x kp kq := by
  let a := primeUnit(p, ℝ)
  let b := primeUnit(q, ℝ)
  change (a ^ (kp - 1) * b ^ kq)⁻¹ * x = a * ((a ^ kp * b ^ kq)⁻¹ * x)
  simp only [zpow_sub, zpow_one, mul_inv_rev, inv_inv]
  ac_rfl

/-- Paper: Example 5.1.1.2, p. 243. Decreasing the second valuation index multiplies
the argument by q. -/
theorem ratTwoPrimeThetaArgument_pred_right (p q : Nat.Primes) (hpq : p ≠ q)
    (x : ℝˣ) (kp kq : ℤ) :
    ratTwoPrimeThetaArgument p q hpq x kp (kq - 1) =
      primeUnit(q, ℝ) * ratTwoPrimeThetaArgument p q hpq x kp kq := by
  let a := primeUnit(p, ℝ)
  let b := primeUnit(q, ℝ)
  change (a ^ kp * b ^ (kq - 1))⁻¹ * x = b * ((a ^ kp * b ^ kq)⁻¹ * x)
  simp only [zpow_sub, zpow_one, mul_inv_rev, inv_inv, mul_assoc]

end RiemannMasullo
