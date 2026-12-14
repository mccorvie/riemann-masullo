module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec2
public import RiemannMasullo.AppA_AlgebraicNT.Sec3
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Pi

import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Barrelled
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Data.Pi.Interval
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import RiemannMasullo.AppD_SchwartzBruhat.Sec1b
import all RiemannMasullo.AppD_SchwartzBruhat.Sec1d
import all RiemannMasullo.Ch02_AdelicTheta.Sec1

/-! # Structure Theorem IV: local within global

Masullo, §5.1, p. 241. The finite sets index finite places. The
archimedean places are included in every S-adelic ring.
-/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped CompactlySupported MonoidAlgebra NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S T : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Places" => HeightOneSpectrum (𝓞 F)
local notation "ℬ(" R ")" => SchwartzBruhat (Multiplicative R)
local notation "Θ𝔽" => GlobalAdelicThetaSpace F
local notation "Θₛ(" S ")" => SLocalAdelicThetaSpace F S
local notation "L(" w ")" => (HeightOneSpectrum.adicCompletion (R := 𝓞 F) F w)
local notation "ℬᵥ(" w ")" => (SchwartzBruhat (Multiplicative (L(w))))
local notation "O(" w ")" => (HeightOneSpectrum.adicCompletionIntegers (R := 𝓞 F) F w)
local notation "U(" w ")" =>
  (Submonoid.units (Subsemiring.toSubmonoid (Subring.toSubsemiring (ValuationSubring.toSubring (O(w))))))

section ValuationExpansion

open scoped Classical

local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "Iₛ(" A ")" => (SAdeleRing F A)ˣ
local notation "proj(" A ")" => Units.map (adeleProjection F A).toMonoidHom
local notation "diag" => IdeleGroup.unitEmbedding (𝓞 F) F
local notation "Dₜ" => ↥(T \ S)
local notation "D∞" => ↥((S : Set Places)ᶜ)
local notation "evalₛ(" A ", " g ")" =>
  thetaQuotientEval (sLocalAdelicTheta F A) g (sLocalAdelicTheta_continuous_eval g)
local notation "eval𝔽(" g ")" => thetaQuotientEval (adelicThetaLinearMap F)
  (QuotientGroup.mk g) (adelicTheta_eval_continuous (QuotientGroup.mk g))

/-- Paper: Proposition 5.1.1.1, p. 241.
A generator of an exterior prime in the S-integers has order one at that prime
and order zero at every other place outside S. -/
def IsExteriorPrimeGenerator (S : Finset Places) (v : Places) (a : Fˣ) : Prop :=
  v ∉ S ∧ ∀ w ∉ S, -WithZero.log (w.valuation F a.val) = if w = v then 1 else 0

/-- Paper: Proposition 5.1.1.1, p. 241.
Triviality of the Picard group of the S-integers supplies a generator for each exterior prime. -/
theorem exists_exteriorPrimeGenerator
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F))) (v : Places) (hv : v ∉ S) :
    ∃ a : Fˣ, IsExteriorPrimeGenerator S v a := by
  let n : Places →₀ ℤ := Finsupp.single v 1
  obtain ⟨a, ha⟩ := (sInteger_divisorPic_eq_one_iff F S n).mp (hPic.elim _ _)
  refine ⟨a, hv, fun w hw ↦ (ha w hw).symm.trans ?_⟩
  simp only [n, Finsupp.single_apply, eq_comm]

/-- Paper: Proposition 5.1.1.1, p. 241.
The exterior valuation vector of an idele restricts its finite exponents to D. -/
def exteriorIdeleOrders (D : Set Places) (g : I𝔽) : D →₀ ℤ :=
  Finsupp.subtypeDomain (· ∈ D) (Finsupp.ofSupportFinite (ideleExponent F g)
    (Filter.eventually_cofinite.mp (eventually_ideleExponent_eq_zero F g)))

/-- Paper: Proposition 5.1.1.1, p. 241.
Each coordinate of the exterior vector is the order of the corresponding local component. -/
theorem exteriorIdeleOrders_apply (D : Set Places) (g : I𝔽) (v : D) :
    exteriorIdeleOrders D g v = -WithZero.log (Valued.v (g.val.2 v.val)) := by
  rfl

/-- Paper: Proposition 5.1.1.1, p. 241.
The summand of index k evaluates the source theta class after inverse dilation by α^k. -/
def exteriorThetaTerm {D : Set Places} (α : D → Fˣ) (k : D →₀ ℤ) (Θ : Θₛ(S)) (g : I𝔽) : ℂ :=
  let a := k.prod fun v j ↦ α v ^ j
  evalₛ(S, proj(S) ((diag a)⁻¹ * g)) Θ

private def exteriorOrdersHom (D : Set Places) : I𝔽 →* Multiplicative (D →₀ ℤ) where
  toFun g := Multiplicative.ofAdd (exteriorIdeleOrders D g)
  map_one' := by
    change exteriorIdeleOrders D 1 = 0
    ext v
    rw [exteriorIdeleOrders_apply]
    change -WithZero.log (Valued.v (1 : L(v.val))) = 0
    simp
  map_mul' g h := by
    change exteriorIdeleOrders D (g * h) = exteriorIdeleOrders D g + exteriorIdeleOrders D h
    ext v
    simp only [Finsupp.add_apply, exteriorIdeleOrders_apply]
    change -WithZero.log (Valued.v (g.val.2 v.val * h.val.2 v.val)) = _
    rw [map_mul, WithZero.log_mul, neg_add]
    · exact (Valuation.ne_zero_iff _).mpr ((AdeleRing.isUnit_iff.mp g.isUnit).2.1 v.val)
    · exact (Valuation.ne_zero_iff _).mpr ((AdeleRing.isUnit_iff.mp h.isUnit).2.1 v.val)

private def fieldOrder (w : Places) : Fˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (-WithZero.log (w.valuation F a.val))
  map_one' := by change -WithZero.log (w.valuation F 1) = 0; simp
  map_mul' a b := by
    change -WithZero.log (w.valuation F (a.val * b.val)) =
      -WithZero.log (w.valuation F a.val) + -WithZero.log (w.valuation F b.val)
    rw [map_mul, WithZero.log_mul, neg_add]
    · exact (Valuation.ne_zero_iff _).mpr a.ne_zero
    · exact (Valuation.ne_zero_iff _).mpr b.ne_zero

private theorem fieldOrder_eq_one_iff (w : Places) (a : Fˣ) :
    fieldOrder w a = 1 ↔ w.valuation F a.val = 1 := by
  change -WithZero.log (w.valuation F a.val) = 0 ↔ w.valuation F a.val = 1
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hv := (Valuation.ne_zero_iff (w.valuation F)).mpr a.ne_zero
  rw [neg_eq_zero] at h
  simpa [h] using (WithZero.exp_log hv).symm

private def exteriorFieldOrders (D : Set Places) : Fˣ →* Multiplicative (D →₀ ℤ) :=
  (exteriorOrdersHom D).comp diag

private theorem exteriorFieldOrders_apply (D : Set Places) (a : Fˣ) (w : D) :
    (exteriorFieldOrders D a).toAdd w = (fieldOrder w.val a).toAdd := by
  change exteriorIdeleOrders D (diag a) w = -WithZero.log (w.val.valuation F a.val)
  rw [exteriorIdeleOrders_apply]
  exact congrArg (fun x ↦ -WithZero.log x)
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.val a.val)

private def exteriorPrimePowers {D : Set Places} (α : D → Fˣ) :
    Multiplicative (D →₀ ℤ) →* Fˣ where
  toFun k := k.toAdd.prod fun w n ↦ α w ^ n
  map_one' := Finsupp.prod_zero_index
  map_mul' _ _ := Finsupp.prod_add_index (fun _ _ ↦ zpow_zero _) (fun _ _ ↦ zpow_add _)

private theorem fieldOrder_primePowers {D : Set Places} (α : D → Fˣ)
    (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (k : Multiplicative (D →₀ ℤ)) (w : Places) (hw : w ∉ S) :
    (fieldOrder w (exteriorPrimePowers α k)).toAdd =
      k.toAdd.sum (fun v n ↦ if w = v.val then n else 0) := by
  let o := MonoidHom.toAdditiveLeft (fieldOrder w)
  change o (Additive.ofMul (k.toAdd.prod fun v n ↦ α v ^ n)) = _
  rw [show (Additive.ofMul (k.toAdd.prod fun v n ↦ α v ^ n)) =
    k.toAdd.sum (fun v n ↦ Additive.ofMul (α v ^ n)) from rfl, map_finsuppSum]
  apply Finset.sum_congr rfl
  intro v _
  change o (Additive.ofMul (α v ^ k.toAdd v)) = _
  rw [show o (Additive.ofMul (α v ^ k.toAdd v)) =
    k.toAdd v * (fieldOrder w (α v)).toAdd from (map_zsmul o _ _)]
  change k.toAdd v * -WithZero.log (w.valuation F (α v).val) = _
  rw [(hα v).2 w hw]
  by_cases h : w = v.val <;> simp [h]

private theorem exteriorFieldOrders_primePowers {D : Set Places} (α : D → Fˣ)
    (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (k : Multiplicative (D →₀ ℤ)) :
    exteriorFieldOrders D (exteriorPrimePowers α k) = k := by
  change (exteriorFieldOrders D (exteriorPrimePowers α k)).toAdd = k.toAdd
  ext w
  rw [exteriorFieldOrders_apply, fieldOrder_primePowers α hα k w.val (hα w).1]
  rw [Finsupp.sum_eq_single w]
  · simp
  · intro v _ hv
    exact ite_eq_right (fun e ↦ hv (Subtype.ext e.symm))
  · simp

private theorem exteriorPrimePowers_mem_unit {D A : Set Places} (α : D → Fˣ)
    (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (hSA : (S : Set Places) ⊆ A) (hDA : D ⊆ A)
    (k : Multiplicative (D →₀ ℤ)) :
    exteriorPrimePowers α k ∈ A.unit F := by
  intro w hw
  apply (fieldOrder_eq_one_iff w _).mp
  change (fieldOrder w (exteriorPrimePowers α k)).toAdd = 0
  rw [fieldOrder_primePowers α hα k w (fun h ↦ hw (hSA h))]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  change (if w = v.val then k.toAdd v else 0) = 0
  have hne : w ≠ v.val := fun h ↦ hw (h ▸ hDA v.property)
  exact ite_eq_right hne

private theorem mem_sUnit_iff_exteriorFieldOrders_eq_one {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (a : A.unit F) :
    a.val ∈ (S : Set Places).unit F ↔ exteriorFieldOrders D a.val = 1 := by
  constructor
  · intro ha
    change (exteriorFieldOrders D a.val).toAdd = 0
    ext w
    rw [exteriorFieldOrders_apply]
    exact (fieldOrder_eq_one_iff w.val a.val).mpr (ha w.val ((hD w.val).mp w.property).2)
  · intro ha w hw
    by_cases hA : w ∈ A
    · let v : D := ⟨w, (hD w).mpr ⟨hA, hw⟩⟩
      apply (fieldOrder_eq_one_iff w a.val).mp
      change (fieldOrder v.val a.val).toAdd = 0
      rw [← exteriorFieldOrders_apply D a.val v, ha]
      rfl
    · exact a.property w hA

private def exteriorStageEquiv {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w)) :
    ((D →₀ ℤ) × (S : Set Places).unit F) ≃ A.unit F := by
  let o := exteriorFieldOrders D
  let p := exteriorPrimePowers α
  have hp (k : Multiplicative (D →₀ ℤ)) : p k ∈ A.unit F :=
    exteriorPrimePowers_mem_unit α hα hSA (fun w hw ↦ ((hD w).mp hw).1) k
  have hu (u : (S : Set Places).unit F) : u.val ∈ A.unit F :=
    fun w hw ↦ u.property w (fun h ↦ hw (hSA h))
  let e (q : (D →₀ ℤ) × (S : Set Places).unit F) : A.unit F :=
    ⟨p (Multiplicative.ofAdd q.1) / q.2.val, (A.unit F).div_mem (hp _) (hu _)⟩
  have he (q : (D →₀ ℤ) × (S : Set Places).unit F) :
      o (e q).val = Multiplicative.ofAdd q.1 := by
    have h := (mem_sUnit_iff_exteriorFieldOrders_eq_one hD ⟨q.2.val, hu q.2⟩).mp q.2.property
    change o (p (Multiplicative.ofAdd q.1) / q.2.val) = Multiplicative.ofAdd q.1
    rw [map_div, exteriorFieldOrders_primePowers α hα, show o q.2.val = 1 from h, div_one]
  refine ⟨e, fun a ↦ ( (o a.val).toAdd, ⟨p (o a.val) / a.val, ?_⟩), ?_, ?_⟩
  · let u : A.unit F := ⟨p (o a.val) / a.val, (A.unit F).div_mem (hp _) a.property⟩
    apply (mem_sUnit_iff_exteriorFieldOrders_eq_one hD u).mpr
    change o (p (o a.val) / a.val) = 1
    rw [map_div, exteriorFieldOrders_primePowers α hα, div_self']
  · intro q
    refine Prod.ext (congrArg Multiplicative.toAdd (he q)) (Subtype.ext ?_)
    change p (o (e q).val) / (e q).val = q.2.val
    rw [he]
    exact div_div_cancel _ _
  · intro a
    apply Subtype.ext
    change p (o a.val) / (p (o a.val) / a.val) = a.val
    exact div_div_cancel _ _

private theorem exteriorStageEquiv_order {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (q : (D →₀ ℤ) × (S : Set Places).unit F) :
    (exteriorFieldOrders D (exteriorStageEquiv hD hSA α hα q).val).toAdd = q.1 := by
  exact congrArg Prod.fst ((exteriorStageEquiv hD hSA α hα).symm_apply_apply q)

private theorem stageTheta_hasSum_inverse (A : Finset Places)
    (f : ℬ(SAdeleRing F A)) (x : Iₛ(A)) :
    HasSum (fun a : (A : Set Places).unit F ↦
      f (Multiplicative.ofAdd ((proj(A) (diag a.val⁻¹) * x).val)))
      (sLocalAdelicTheta F A f x) := by
  let e := (Equiv.inv ((A : Set Places).unit F)).trans
    (Set.unitEquivUnitsInteger (A : Set Places) F).toEquiv
  exact e.hasSum_iff.mpr
    ((sLocalAdelicTheta_hasSumUniformlyOn F A f {x} isCompact_singleton).hasSum rfl)

private theorem stageTheta_hasSum (A : Finset Places)
    (f : ℬ(SAdeleRing F A)) (x : Iₛ(A)) :
    HasSum (fun a : (A : Set Places).unit F ↦
      f (Multiplicative.ofAdd ((proj(A) (diag a.val) * x).val)))
      (sLocalAdelicTheta F A f x) :=
  ((Equiv.inv ((A : Set Places).unit F)).hasSum_iff.mpr (stageTheta_hasSum_inverse A f x))

private theorem hasSum_exteriorThetaTerm {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (f : ℬ(SAdeleRing F S)) (g : I𝔽) (z : ℂ)
    (h : HasSum (fun a : A.unit F ↦
      if (exteriorFieldOrders D a.val).toAdd ≤ exteriorIdeleOrders D g then
        f (Multiplicative.ofAdd ((proj(S) ((diag a.val⁻¹) * g)).val)) else 0) z) :
    HasSum (fun k : Set.Iic (exteriorIdeleOrders D g) ↦
      exteriorThetaTerm α k.val (Submodule.Quotient.mk f) g) z := by
  refine (hasSum_subtype_iff_indicator (s := Set.Iic (exteriorIdeleOrders D g))
    (f := fun k ↦ exteriorThetaTerm α k (Submodule.Quotient.mk f) g)).mpr ?_
  refine ((exteriorStageEquiv hD hSA α hα).hasSum_iff.mpr h).prod_fiberwise (fun k ↦ ?_)
  simp only [Set.indicator, Set.mem_Iic]
  by_cases hk : k ≤ exteriorIdeleOrders D g
  · rw [ite_eq_left hk]
    let y := proj(S) ((diag (exteriorPrimePowers α (Multiplicative.ofAdd k)))⁻¹ * g)
    refine (stageTheta_hasSum S f y).congr_fun fun u ↦ ?_
    dsimp only [Function.comp_apply]
    rw [exteriorStageEquiv_order, ite_eq_left hk]
    symm
    apply congrArg (fun x : Iₛ(S) ↦ f (Multiplicative.ofAdd x.val))
    change proj(S) (diag u.val) * y =
      proj(S) ((diag (exteriorPrimePowers α (Multiplicative.ofAdd k) / u.val)⁻¹) * g)
    simp only [y, div_eq_mul_inv, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc]
  · rw [ite_eq_right hk]
    refine hasSum_zero.congr_fun fun u ↦ ?_
    dsimp only [Function.comp_apply]
    rw [exteriorStageEquiv_order, ite_eq_right hk]

private theorem exteriorIntegrality_iff (D : Set Places) (a : Fˣ) (g : I𝔽) :
    (∀ w : D, (diag a⁻¹ * g).val.2 w.val ∈ O(w.val)) ↔
      (exteriorFieldOrders D a).toAdd ≤ exteriorIdeleOrders D g := by
  have h (x : I𝔽) (w : D) :
      x.val.2 w.val ∈ O(w.val) ↔ 0 ≤ exteriorIdeleOrders D x w := by
    rw [exteriorIdeleOrders_apply]
    change Valued.v (x.val.2 w.val) ≤ 1 ↔ _
    have hn := (Valuation.ne_zero_iff (Valued.v : Valuation (L(w.val)) _)).mpr
      ((AdeleRing.isUnit_iff.mp x.isUnit).2.1 w.val)
    have he : WithZero.exp (0 : ℤ) = 1 := rfl
    have hlog : Valued.v (x.val.2 w.val) ≤ 1 ↔ WithZero.log (Valued.v (x.val.2 w.val)) ≤ 0 := by
      simpa only [WithZero.exp_log hn, he] using
        (WithZero.exp_le_exp (a := WithZero.log (Valued.v (x.val.2 w.val))) (b := 0))
    exact hlog.trans neg_nonneg.symm
  simp only [h]
  have hm := (exteriorOrdersHom D).map_mul (diag a⁻¹) g
  rw [map_inv, map_inv] at hm
  change exteriorIdeleOrders D (diag a⁻¹ * g) =
    -(exteriorFieldOrders D a).toAdd + exteriorIdeleOrders D g at hm
  rw [hm]
  change (∀ w : D, 0 ≤ (-(exteriorFieldOrders D a).toAdd + exteriorIdeleOrders D g) w) ↔ _
  simp only [← sub_eq_neg_add, Finsupp.sub_apply, sub_nonneg, Finsupp.le_def]

private theorem project_sIdeleInsertion (T : Finset Places) (g : Iₛ(T)) :
    proj(T) (sIdeleInsertion F T g) = g := by
  apply Units.ext
  exact Prod.ext (sIdeleInsertion_apply F T g).1 (funext (sIdeleInsertion_apply F T g).2.1)

/-- Paper: Proposition 5.1.1.1, p. 241.
At a finite target stage the transition value is the sum over exterior valuations k ≤ ord(g). -/
theorem sLocalThetaTransition_hasSum_valuation (hST : S ⊆ T)
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : Dₜ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (Θ : Θₛ(S)) (g : Iₛ(T)) :
    let g' := sIdeleInsertion F T g
    let m := exteriorIdeleOrders (↑(T \ S) : Set Places) g'
    HasSum (fun k : Set.Iic m ↦ exteriorThetaTerm α k.val Θ g')
      (evalₛ(T, g) (sLocalThetaTransition hST Θ)) := by
  rcases Submodule.Quotient.mk_surjective _ Θ with ⟨f, rfl⟩
  let g' := sIdeleInsertion F T g
  have hs := stageTheta_hasSum_inverse T (sAdeleSchwartzTransition F hST f) g
  refine hasSum_exteriorThetaTerm (A := (T : Set Places))
    (fun w ↦ Finset.mem_sdiff) hST α hα f g' _ (hs.congr_fun fun a ↦ ?_)
  let x := (diag a.val⁻¹ * g').val
  have hp : proj(T) (diag a.val⁻¹) * g = proj(T) (diag a.val⁻¹ * g') := by
    rw [map_mul, project_sIdeleInsertion]
  have hcut :
      (∀ w : T, w.val ∉ S → ((adeleProjection F T x).2 w) ∈ O(w.val)) ↔
        (exteriorFieldOrders (↑(T \ S) : Set Places) a.val).toAdd ≤
          exteriorIdeleOrders (↑(T \ S) : Set Places) g' := by
    refine Iff.trans ?_ (exteriorIntegrality_iff _ a.val g')
    exact ⟨fun h w ↦ h ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
        (Finset.mem_sdiff.mp w.property).2,
      fun h w hw ↦ h ⟨w.val, Finset.mem_sdiff.mpr ⟨w.property, hw⟩⟩⟩
  rw [hp]
  exact ((sAdeleSchwartzTransition_apply F hST f (adeleProjection F T x)).trans
    (if_congr hcut rfl rfl)).symm

private def allFieldUnitsEquiv : (univ : Set Places).unit F ≃ Fˣ where
  toFun := Subtype.val
  invFun a := ⟨a, fun _ h ↦ (h trivial).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem globalTheta_hasSum_inverse (f : ℬ(𝔸[𝓞 F, F])) (g : I𝔽) :
    HasSum (fun a : Fˣ ↦ f (Multiplicative.ofAdd (diag a⁻¹ * g).val))
      (adelicTheta f (QuotientGroup.mk g)) := by
  rw [adelicTheta_mk]
  have h := ((adelicAverage_summableUniformlyOn f {(g, 0)} isCompact_singleton).summable
    (Set.mem_singleton (g, 0))).of_norm
  have hs : Summable (fun a : Fˣ ↦ f (Multiplicative.ofAdd
      (algebraMap F 𝔸[𝓞 F, F] a.val * g.val))) := by
    simpa only [add_zero, mul_comm g.val] using h
  exact (Equiv.inv Fˣ).hasSum_iff.mpr hs.hasSum

/-- Paper: Proposition 5.1.1.1, p. 241.
The global transition value is the sum over finitely supported exterior valuations k ≤ ord(g). -/
theorem sLocalThetaToGlobal_hasSum_valuation
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : D∞ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (Θ : Θₛ(S)) (g : I𝔽) :
    let m := exteriorIdeleOrders (S : Set Places)ᶜ g
    HasSum (fun k : Set.Iic m ↦ exteriorThetaTerm α k.val Θ g)
      (eval𝔽(g) (sLocalThetaToGlobal F S Θ)) := by
  rcases Submodule.Quotient.mk_surjective _ Θ with ⟨f, rfl⟩
  let f' := sAdeleSchwartzToGlobal F S f
  have hs := (allFieldUnitsEquiv (F := F)).hasSum_iff.mpr (globalTheta_hasSum_inverse f' g)
  refine hasSum_exteriorThetaTerm (A := univ) (fun w ↦ by simp)
    (subset_univ _) α hα f g _ (hs.congr_fun fun a ↦ ?_)
  let x := (diag a.val⁻¹ * g).val
  have hcut : (∀ w : Places, w ∉ S → x.2 w ∈ O(w)) ↔
      (exteriorFieldOrders (S : Set Places)ᶜ a.val).toAdd ≤
        exteriorIdeleOrders (S : Set Places)ᶜ g :=
    (show (∀ w : Places, w ∉ S → x.2 w ∈ O(w)) ↔ ∀ w : D∞, x.2 w.val ∈ O(w.val) from
      ⟨fun h w ↦ h w.val w.property, fun h w hw ↦ h ⟨w, hw⟩⟩).trans
        (exteriorIntegrality_iff _ a.val g)
  exact ((sAdeleSchwartzToGlobal_apply F S f x).trans (if_congr hcut rfl rfl)).symm

private def exteriorGeometricIndex {D : Type*} (m : D →₀ ℤ) : (D →₀ ℕ) ≃ Set.Iic m where
  toFun n := ⟨m - n.mapRange Int.ofNat rfl, fun w ↦ by
    rw [Finsupp.sub_apply, Finsupp.mapRange_apply]
    exact sub_le_self _ (Int.natCast_nonneg _)⟩
  invFun k := (m - k.val).mapRange Int.toNat rfl
  left_inv n := by
    ext w
    simp
  right_inv k := by
    apply Subtype.ext
    ext w
    simp only [Finsupp.sub_apply, Finsupp.mapRange_apply]
    change m w - ((m w - k.val w).toNat : ℤ) = k.val w
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (k.property w)), sub_sub_cancel]

/-- Paper: Proposition 5.1.1.1, p. 241.
With exterior components one, the global expansion evaluates Θ at the positive powers α^n g_S. -/
theorem sLocalThetaToGlobal_hasSum_at_insertion
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : D∞ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (Θ : Θₛ(S)) (g : Iₛ(S)) :
    HasSum (fun n : D∞ →₀ ℕ ↦ evalₛ(S, proj(S) (diag (n.prod fun v j ↦ α v ^ j)) * g) Θ)
      (eval𝔽(sIdeleInsertion F S g) (sLocalThetaToGlobal F S Θ)) := by
  let g' := sIdeleInsertion F S g
  let m := exteriorIdeleOrders (S : Set Places)ᶜ g'
  have hm : m = 0 := by
    ext w
    rw [show m w = exteriorIdeleOrders (S : Set Places)ᶜ g' w from rfl,
      exteriorIdeleOrders_apply, (sIdeleInsertion_apply F S g).2.2 w.val w.property]
    simp
  have hsum := sLocalThetaToGlobal_hasSum_valuation hPic α hα Θ g'
  change HasSum (fun k : Set.Iic m ↦ exteriorThetaTerm α k.val Θ g') _ at hsum
  refine ((exteriorGeometricIndex m).hasSum_iff.mpr hsum).congr_fun fun n ↦ ?_
  have hk : ((exteriorGeometricIndex m) n).val = -(n.mapRange Int.ofNat rfl) := by
    change m - n.mapRange Int.ofNat rfl = _
    rw [hm, zero_sub]
  change _ = exteriorThetaTerm α ((exteriorGeometricIndex m) n).val Θ g'
  rw [hk]
  have hep : ((-(n.mapRange Int.ofNat rfl)).prod fun v j ↦ α v ^ j)⁻¹ =
      n.prod (fun v j ↦ α v ^ j) := by
    change (exteriorPrimePowers α (Multiplicative.ofAdd (n.mapRange Int.ofNat rfl))⁻¹)⁻¹ = _
    rw [map_inv, inv_inv]
    change (n.mapRange Int.ofNat rfl).prod (fun v j ↦ α v ^ j) = _
    rw [Finsupp.prod_mapRange_index (fun _ ↦ zpow_zero _)]
    exact Finset.prod_congr rfl fun v _ ↦ zpow_natCast _ _
  unfold exteriorThetaTerm
  refine congrArg (fun x : Iₛ(S) ↦ evalₛ(S, x) Θ) ?_
  simp only [← map_inv, hep, map_mul, show proj(S) g' = g from project_sIdeleInsertion S g]

private theorem existsUnique_exteriorPrimeExponents {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v)) (a : A.unit F) :
    ∃! k : D →₀ ℤ, a.val / (k.prod fun v j ↦ (α v)⁻¹ ^ j) ∈ (S : Set Places).unit F := by
  let o := exteriorFieldOrders D
  let p := exteriorPrimePowers α
  have hk (k : D →₀ ℤ) :
      a.val / (k.prod fun v j ↦ (α v)⁻¹ ^ j) ∈ (S : Set Places).unit F ↔
        o a.val = (Multiplicative.ofAdd k)⁻¹ := by
    have heq : (k.prod fun v j ↦ (α v)⁻¹ ^ j) = p (Multiplicative.ofAdd k)⁻¹ := by
      change _ = (-k).prod fun v j ↦ α v ^ j
      rw [Finsupp.prod_neg_index (fun _ ↦ zpow_zero _)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      exact (inv_zpow _ _).trans (zpow_neg _ _).symm
    rw [heq]
    let b : A.unit F := ⟨a.val / p (Multiplicative.ofAdd k)⁻¹,
      (A.unit F).div_mem a.property
        (exteriorPrimePowers_mem_unit α hα hSA (fun w hw ↦ ((hD w).mp hw).1)
          (Multiplicative.ofAdd k)⁻¹)⟩
    change b.val ∈ (S : Set Places).unit F ↔ _
    rw [mem_sUnit_iff_exteriorFieldOrders_eq_one hD b]
    change o (a.val / p (Multiplicative.ofAdd k)⁻¹) = 1 ↔ _
    rw [map_div, exteriorFieldOrders_primePowers α hα, div_eq_one]
  refine ⟨-(o a.val).toAdd, (hk _).mpr (inv_inv _).symm, fun k h ↦ ?_⟩
  change k = (o a.val)⁻¹.toAdd
  rw [(hk _).mp h, inv_inv]
  rfl

/-- Paper: Proposition 5.1.1.1, p. 242.
The classes of the inverse prime generators form an integral basis of the T-units modulo
the S-units. Every T-unit has unique coordinates in this basis. -/
theorem sUnit_existsUnique_exteriorPrimeExponents (hST : S ⊆ T)
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : Dₜ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (a : (T : Set Places).unit F) :
    ∃! k : Dₜ →₀ ℤ, a.val / (k.prod fun v j ↦ (α v)⁻¹ ^ j) ∈ (S : Set Places).unit F := by
  exact existsUnique_exteriorPrimeExponents (A := (T : Set Places))
    (fun w ↦ Finset.mem_sdiff) hST α hα a

/-- Paper: Proposition 5.1.1.1, p. 242.
The classes of the inverse prime generators form an integral basis of the field units
modulo the S-units, with finitely supported coordinates. -/
theorem fieldUnit_existsUnique_exteriorPrimeExponents
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : D∞ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (a : Fˣ) :
    ∃! k : D∞ →₀ ℤ, a / (k.prod fun v j ↦ (α v)⁻¹ ^ j) ∈ (S : Set Places).unit F := by
  exact existsUnique_exteriorPrimeExponents (A := univ) (fun w ↦ by simp) (subset_univ _)
    α hα ((allFieldUnitsEquiv (F := F)).symm a)

/-- Paper: Proposition 5.1.1.1, p. 242.
For the basis ξᵥ = αᵥ⁻¹ the n-th geometric term has valuation index m(g) − n. -/
def exteriorThetaGeometricTerm {D : Set Places} (α : D → Fˣ) (n : D →₀ ℕ)
    (Θ : Θₛ(S)) (g : I𝔽) : ℂ :=
  exteriorThetaTerm α (exteriorIdeleOrders D g - n.mapRange Int.ofNat rfl) Θ g

/-- The open subgroup of integral ideles lies in the kernel of every exterior order map. -/
private theorem eventually_exteriorIdeleOrders_eq (D : Set Places) (g : I𝔽) :
    ∀ᶠ x in 𝓝 g, exteriorIdeleOrders D x = exteriorIdeleOrders D g := by
  let j := Units.map (integralAdelesOutside F ∅).subtype.toMonoidHom
  have hj : IsOpen (Set.range j) := (isOpenEmbedding_integralAdeleUnits F ∅).isOpen_range
  have h1 : (1 : I𝔽) ∈ Set.range j := ⟨1, map_one j⟩
  have hJ : ∀ a ∈ Set.range j, exteriorIdeleOrders D a = 0 := by
    rintro _ ⟨a, rfl⟩
    have hmem (b : (integralAdelesOutside F ∅)ˣ) (w : Places) :
        Valued.v ((j b).val.2 w) ≤ 1 := by
      have h := b.val.property
      simp only [integralAdelesOutside, Subring.mem_iInf] at h
      exact h w (Finset.notMem_empty w)
    ext w
    rw [exteriorIdeleOrders_apply]
    have hmul : (j a).val.2 w.val * (j a⁻¹).val.2 w.val = 1 := by
      change ((j a * j a⁻¹).val.2 w.val) = _
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have hv : Valued.v ((j a).val.2 w.val) = 1 :=
      eq_one_of_one_le_mul_left (hmem a w.val) (hmem a⁻¹ w.val) (by rw [← map_mul, hmul, map_one])
    simp [hv]
  have hnear : ∀ᶠ x in 𝓝 g, g⁻¹ * x ∈ Set.range j := by
    refine (continuous_const.mul continuous_id : Continuous fun x : I𝔽 ↦ g⁻¹ * x).continuousAt
      (hj.mem_nhds ?_)
    change g⁻¹ * g ∈ Set.range j
    rwa [inv_mul_cancel]
  filter_upwards [hnear] with x hx
  have h := (exteriorOrdersHom D).map_mul g⁻¹ x
  rw [map_inv] at h
  change exteriorIdeleOrders D (g⁻¹ * x) =
    -exteriorIdeleOrders D g + exteriorIdeleOrders D x at h
  rw [hJ _ hx, ← sub_eq_neg_add] at h
  exact sub_eq_zero.mp h.symm

private theorem summableUniformlyOn_iff_vanishing_norm {ι X E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {b : ι → X → E} {K : Set X} :
    SummableUniformlyOn b K ↔
      ∀ ε > 0, ∃ R : Finset ι, ∀ J, Disjoint J R → ∀ x ∈ K, ‖∑ i ∈ J, b i x‖ < ε := by
  let V (ε : ℝ) : Set (UniformOnFun X E {K}) :=
    {b | ∀ x ∈ K, ‖UniformOnFun.toFun {K} b x‖ < ε}
  have hV (ε : ℝ) (hε : 0 < ε) : V ε ∈ 𝓝 0 := by
    have h := (UniformOnFun.hasBasis_nhds X E {K} (0 : UniformOnFun X E {K})
      (singleton_nonempty K) (directedOn_singleton K)).mem_of_mem
        (i := (K, {p : E × E | dist p.1 p.2 < ε})) ⟨mem_singleton _, Metric.dist_mem_uniformity hε⟩
    refine Filter.mem_of_superset h fun z hz x hx ↦ ?_
    have hdist : dist (UniformOnFun.toFun {K} z x) 0 < ε := hz x hx
    simpa only [dist_zero_right] using hdist
  have hV' (U : Set (UniformOnFun X E {K})) (hU : U ∈ 𝓝 0) :
      ∃ ε > 0, V ε ⊆ U := by
    obtain ⟨⟨K', W⟩, ⟨hK', hW⟩, hsub⟩ :=
      (UniformOnFun.hasBasis_nhds X E {K} (0 : UniformOnFun X E {K})
        (singleton_nonempty K) (directedOn_singleton K)).mem_iff.mp hU
    have hKK : K' = K := mem_singleton_iff.mp hK'
    subst K'
    obtain ⟨ε, hε, hsub'⟩ := Metric.mem_uniformity_dist.mp hW
    refine ⟨ε, hε, fun z hz ↦ hsub (fun x hx ↦ hsub' ?_)⟩
    change dist (UniformOnFun.toFun {K} z x) 0 < ε
    rw [dist_zero_right]
    exact hz x hx
  have hsum (J : Finset ι) :
      UniformOnFun.toFun {K} (∑ i ∈ J, (UniformOnFun.ofFun {K} ∘ b) i) =
        fun x ↦ ∑ i ∈ J, b i x := by
    simp only [Function.comp_apply, ← UniformOnFun.ofFun_sum, UniformOnFun.toFun_ofFun]
    funext x
    exact Finset.sum_apply x J b
  rw [SummableUniformlyOn, summable_iff_vanishing]
  exact ⟨fun h ε hε ↦ by simpa only [V, mem_ofPred, hsum] using h (V ε) (hV ε hε),
    fun h U hU ↦ by
      obtain ⟨ε, hε, hsub⟩ := hV' U hU
      obtain ⟨R, hR⟩ := h ε hε
      exact ⟨R, fun J hJ ↦ hsub (by simpa only [V, mem_ofPred, hsum] using hR J hJ)⟩⟩

private theorem sum_norm_le_tsum_of_fibers {ι U V : Type*} (J : Finset ι)
    (b : V → ℂ) (hb : Summable fun a ↦ ‖b a‖) (e : (↥J × U) → V) (he : Injective e)
    (c : ι → ℂ) (hc : ∀ n : J, HasSum (fun u ↦ b (e (n, u))) (c n.val)) :
    ∑ n ∈ J, ‖c n‖ ≤ ∑' a, ‖b a‖ := by
  have hs : Summable (fun p : ↥J × U ↦ ‖b (e p)‖) := hb.comp_injective he
  calc
    ∑ n ∈ J, ‖c n‖ = ∑ n : J, ‖c n.val‖ := (Finset.sum_coe_sort J _).symm
    _ ≤ ∑ n : J, ∑' u, ‖b (e (n, u))‖ := Finset.sum_le_sum fun n _ ↦
      (congrArg norm (hc n).tsum_eq).ge.trans (norm_tsum_le_tsum_norm (hs.prod_factor n))
    _ = ∑' p : ↥J × U, ‖b (e p)‖ := by
      rw [hs.tsum_prod', tsum_fintype]
      exact fun n ↦ hs.prod_factor n
    _ ≤ ∑' a, ‖b a‖ := tsum_comp_le_tsum_of_inj hb (fun _ ↦ norm_nonneg _) he

private theorem sum_norm_le_tsum_of_avoiding_fibers {ι U V : Type*} (J : Finset ι) (R : Finset V)
    (b : V → ℂ) (hb : Summable fun a ↦ ‖b a‖) (j : (ι × U) ↪ V)
    (hR : ∀ n ∈ J, ∀ u, j (n, u) ∉ R)
    (c : ι → ℂ) (hc : ∀ n ∈ J, HasSum (fun u ↦ b (j (n, u))) (c n)) :
    ∑ n ∈ J, ‖c n‖ ≤ ∑' a : {a : V // a ∉ R}, ‖b a.val‖ := by
  let p : (↥J × U) ↪ (ι × U) :=
    (Function.Embedding.subtype (fun n ↦ n ∈ J)).prodMap (Function.Embedding.refl U)
  let e (q : ↥J × U) : {a : V // a ∉ R} := ⟨j (p q), hR q.1.val q.1.property q.2⟩
  have he : Injective e := fun _ _ h ↦ p.injective (j.injective (congrArg Subtype.val h))
  exact sum_norm_le_tsum_of_fibers J (fun a ↦ b a.val) (hb.subtype _) e he c
    (fun n ↦ hc n.val n.property)

/-- In a nonnegative geometric index the inserted integral indicator is one on
the whole corresponding valuation fiber. -/
private theorem geometric_fiber_hasSum {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (f : ℬ(SAdeleRing F S)) (g : I𝔽) (hout : ∀ w ∉ A, g.val.2 w = 1) (n : D →₀ ℕ) :
    let k := (exteriorGeometricIndex (exteriorIdeleOrders D g) n).val
    HasSum (fun u : (S : Set Places).unit F ↦
      let a := exteriorStageEquiv hD hSA α hα (k, u)
      sAdeleSchwartzToGlobal F S f
        (Multiplicative.ofAdd (g.val * algebraMap F 𝔸[𝓞 F, F] (a.val⁻¹).val)))
      (exteriorThetaGeometricTerm α n (Submodule.Quotient.mk f) g) := by
  let kn := exteriorGeometricIndex (exteriorIdeleOrders D g) n
  let y := proj(S) ((diag (exteriorPrimePowers α (Multiplicative.ofAdd kn.val)))⁻¹ * g)
  refine (stageTheta_hasSum S f y).congr_fun fun u ↦ ?_
  let a := exteriorStageEquiv hD hSA α hα (kn.val, u)
  let x := (diag a.val⁻¹ * g).val
  have hmul : g.val * algebraMap F 𝔸[𝓞 F, F] (a.val⁻¹).val = x := mul_comm _ _
  have hcut : ∀ w : Places, w ∉ S → x.2 w ∈ O(w) := by
    intro w hw
    by_cases hwA : w ∈ A
    · apply (exteriorIntegrality_iff D a.val g).mpr _ ⟨w, (hD w).mpr ⟨hwA, hw⟩⟩
      rw [exteriorStageEquiv_order]
      exact kn.property
    · change ((diag a.val⁻¹).val.2 w * g.val.2 w) ∈ O(w)
      rw [hout w hwA, mul_one]
      change Valued.v (((a⁻¹ : A.unit F).val : F) : L(w)) ≤ 1
      exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).trans_le
        (((a⁻¹ : A.unit F).property w hwA).le)
  change sAdeleSchwartzToGlobal F S f
    (Multiplicative.ofAdd (g.val * algebraMap F 𝔸[𝓞 F, F] (a.val⁻¹).val)) = _
  rw [hmul, sAdeleSchwartzToGlobal_apply, ite_eq_left hcut]
  have hproj : proj(S) ((diag (exteriorPrimePowers α (Multiplicative.ofAdd kn.val) / u.val)⁻¹) * g) =
      proj(S) (diag u.val) * y := by
    simp only [y, div_eq_mul_inv, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc]
  exact congrArg (fun v : Iₛ(S) ↦ f (Multiplicative.ofAdd v.val)) hproj

private def geometricArithmeticEmbedding {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w)) (m : D →₀ ℤ) :
    ((D →₀ ℕ) × (S : Set Places).unit F) ↪ Fˣ where
  toFun q := (exteriorStageEquiv hD hSA α hα (((exteriorGeometricIndex m) q.1).val, q.2)).val⁻¹
  inj' := by
    intro p q hp
    have h₁ := (exteriorStageEquiv hD hSA α hα).injective (Subtype.ext (inv_injective hp))
    have h₂ := congrArg (fun v : (D →₀ ℤ) × (S : Set Places).unit F ↦ v.1) h₁
    have h₃ := congrArg (fun v : (D →₀ ℤ) × (S : Set Places).unit F ↦ v.2) h₁
    exact Prod.ext ((exteriorGeometricIndex m).injective (Subtype.ext h₂)) h₃

private theorem geometricArithmeticEmbedding_index {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w)) (m : D →₀ ℤ)
    (q : (D →₀ ℕ) × (S : Set Places).unit F) :
    (m - (exteriorFieldOrders D (geometricArithmeticEmbedding hD hSA α hα m q)⁻¹).toAdd).mapRange
      Int.toNat rfl = q.1 := by
  let k := exteriorGeometricIndex m q.1
  change (m - (exteriorFieldOrders D (exteriorStageEquiv hD hSA α hα (k.val, q.2)).val⁻¹⁻¹).toAdd).mapRange
    Int.toNat rfl = q.1
  rw [inv_inv, exteriorStageEquiv_order]
  exact (exteriorGeometricIndex m).symm_apply_apply _

private theorem geometric_sum_le_arithmetic_tail {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (f : ℬ(SAdeleRing F S)) (g : I𝔽) (hout : ∀ w ∉ A, g.val.2 w = 1)
    (J : Finset (D →₀ ℕ)) (R : Finset Fˣ)
    (havoid : ∀ n ∈ J, ∀ a ∈ R,
      (exteriorIdeleOrders D g - (exteriorFieldOrders D a⁻¹).toAdd).mapRange Int.toNat rfl ≠ n)
    (hs : Summable (fun a : Fˣ ↦ ‖sAdeleSchwartzToGlobal F S f
      (Multiplicative.ofAdd (g.val * algebraMap F 𝔸[𝓞 F, F] a.val))‖)) :
    (∑ n ∈ J, ‖exteriorThetaGeometricTerm α n (Submodule.Quotient.mk f) g‖) ≤
      ∑' a : {a : Fˣ // a ∉ R}, ‖sAdeleSchwartzToGlobal F S f
        (Multiplicative.ofAdd (g.val * algebraMap F 𝔸[𝓞 F, F] a.val.val))‖ := by
  let m := exteriorIdeleOrders D g
  let b (a : Fˣ) :=
    sAdeleSchwartzToGlobal F S f (Multiplicative.ofAdd (g.val * algebraMap F 𝔸[𝓞 F, F] a.val))
  let j := geometricArithmeticEmbedding hD hSA α hα m
  have hj (n : D →₀ ℕ) (hn : n ∈ J) (u : (S : Set Places).unit F) : j (n, u) ∉ R :=
    fun ha ↦ havoid n hn _ ha (geometricArithmeticEmbedding_index hD hSA α hα m (n, u))
  let c (n : D →₀ ℕ) := exteriorThetaGeometricTerm α n (Submodule.Quotient.mk f) g
  have hc (n : D →₀ ℕ) : HasSum (fun u ↦ b (j (n, u))) (c n) :=
    geometric_fiber_hasSum hD hSA α hα f g hout n
  change (∑ n ∈ J, ‖c n‖) ≤ ∑' a : {a : Fˣ // a ∉ R}, ‖b a.val‖
  exact sum_norm_le_tsum_of_avoiding_fibers J R b hs j hj c (fun n _ ↦ hc n)

/-- On compact sets of ideles there are only finitely many geometric indices
coming from a fixed finite set of arithmetic summands. -/
private theorem geometric_pointwise_uniform_tails {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (Θ : Θₛ(S)) (K : Set I𝔽) (hK : IsCompact K)
    (hout : ∀ g ∈ K, ∀ w ∉ A, g.val.2 w = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : Finset (D →₀ ℕ), ∀ J, Disjoint J R → ∀ g ∈ K,
      (∑ n ∈ J, ‖exteriorThetaGeometricTerm α n Θ g‖) < ε := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ Θ
  have hu := adelicAverage_summableUniformlyOn (sAdeleSchwartzToGlobal F S f)
    ((fun g : I𝔽 ↦ (g, (0 : 𝔸[𝓞 F, F]))) '' K) (hK.image (continuous_id.prodMk continuous_const))
  obtain ⟨R, hR⟩ := summableUniformlyOn_iff_vanishing_norm.mp hu (ε / 2) (half_pos hε)
  have hM : (exteriorIdeleOrders D '' K).Finite := by
    let : TopologicalSpace (D →₀ ℤ) := ⊥
    let : DiscreteTopology (D →₀ ℤ) := ⟨rfl⟩
    have hc : Continuous (exteriorIdeleOrders D) := by
      apply continuous_iff_continuousAt.mpr
      intro g
      exact continuous_const.continuousAt.congr ((eventually_exteriorIdeleOrders_eq D g).mono
        fun _ h ↦ h.symm)
    exact (hK.image hc).finite_of_discrete
  let index (m : D →₀ ℤ) (a : Fˣ) :=
    (m - (exteriorFieldOrders D a⁻¹).toAdd).mapRange Int.toNat rfl
  let Q := (hM.toFinset ×ˢ R).image fun p ↦ index p.1 p.2
  refine ⟨Q, fun J hJ g hg ↦ ?_⟩
  let m := exteriorIdeleOrders D g
  let b (a : Fˣ) :=
    sAdeleSchwartzToGlobal F S f (Multiplicative.ofAdd (g.val * algebraMap F 𝔸[𝓞 F, F] a.val))
  have hs : Summable (fun a ↦ ‖b a‖) := by
    simpa only [add_zero] using hu.summable (x := (g, 0)) ⟨g, hg, rfl⟩
  have havoid : ∀ n ∈ J, ∀ a ∈ R, index m a ≠ n := by
    intro n hn a ha heq
    exact Finset.disjoint_left.mp hJ hn (Finset.mem_image.mpr
      ⟨(m, a), Finset.mem_product.mpr ⟨hM.mem_toFinset.mpr ⟨g, hg, rfl⟩, ha⟩, heq⟩)
  apply (geometric_sum_le_arithmetic_tail hD hSA α hα f g (hout g hg) J R havoid hs).trans_lt
  refine (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) (fun L ↦ ?_)).trans_lt (half_lt_self hε)
  let L' := L.map (Function.Embedding.subtype (fun a : Fˣ ↦ a ∉ R))
  have hd : Disjoint L' R := by
    simp only [Finset.disjoint_left, L', Finset.mem_map]
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have hL := hR L' hd (g, 0) ⟨g, hg, rfl⟩
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hL
  simpa only [L', b, Finset.sum_map, Function.Embedding.subtype_apply, add_zero] using hL.le

private theorem continuous_projectIdele (A : Finset Places) :
    Continuous (proj(A) : I𝔽 → Iₛ(A)) := by
  apply Continuous.units_map
  exact continuous_fst.prodMk (continuous_pi fun v ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)

private theorem exteriorThetaGeometricTerm_continuous {D : Set Places} (α : D → Fˣ)
    (n : D →₀ ℕ) (Θ : Θₛ(S)) : Continuous (exteriorThetaGeometricTerm α n Θ) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ Θ
  apply continuous_iff_continuousAt.mpr
  intro g
  let k := exteriorIdeleOrders D g - n.mapRange Int.ofNat rfl
  let a := k.prod fun v j ↦ α v ^ j
  have hc : Continuous (fun x : I𝔽 ↦ sLocalAdelicTheta F S f (proj(S) ((diag a)⁻¹ * x))) :=
    (sLocalAdelicTheta F S f).continuous.comp ((continuous_projectIdele S).comp
      (continuous_const.mul continuous_id))
  apply hc.continuousAt.congr
  filter_upwards [eventually_exteriorIdeleOrders_eq D g] with x hx
  change _ = sLocalAdelicTheta F S f
    (proj(S) ((diag ((exteriorIdeleOrders D x - n.mapRange Int.ofNat rfl).prod
      fun v j ↦ α v ^ j))⁻¹ * x))
  rw [hx]

private def exteriorThetaGeometricEval {D : Set Places} (α : D → Fˣ) (n : D →₀ ℕ) (g : I𝔽) :
    Θₛ(S) →L[ℂ] ℂ :=
  let k := exteriorIdeleOrders D g - n.mapRange Int.ofNat rfl
  let y := proj(S) ((diag (k.prod fun v j ↦ α v ^ j))⁻¹ * g)
  thetaQuotientEval (sLocalAdelicTheta F S) y (sLocalAdelicTheta_continuous_eval y)

/-- The supremum of the partial absolute sums is a continuous seminorm, so a
finite net in a totally bounded family controls its uniform tails. -/
private theorem summableUniformlyOn_norm_of_totallyBounded {E X ι : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [BarrelledSpace ℂ E]
    (L : ι → X → E →L[ℂ] ℂ) (B : Set E) (hB : TotallyBounded B) (K : Set X)
    (hbounded : ∀ z : E, ∃ M : ℝ, ∀ J : Finset ι, ∀ x ∈ K, ∑ i ∈ J, ‖L i x z‖ ≤ M)
    (htail : ∀ (z : E) (ε : ℝ), 0 < ε → ∃ R : Finset ι,
      ∀ J, Disjoint J R → ∀ x ∈ K, ∑ i ∈ J, ‖L i x z‖ < ε) :
    SummableUniformlyOn (fun i (p : E × X) ↦ ‖L i p.2 p.1‖) (B ×ˢ K) := by
  let p (j : K × Finset ι) : Seminorm ℂ E :=
    ∑ i ∈ j.2, (normSeminorm ℂ ℂ).comp (L i j.1.val).toLinearMap
  have hp (j : K × Finset ι) (z : E) : p j z = ∑ i ∈ j.2, ‖L i j.1.val z‖ := by
    simp only [p, FunLike.coe_sum, Finset.sum_apply]
    rfl
  have hbd : BddAbove (range p) :=
    Seminorm.bddAbove_range_iff.mpr fun z ↦ by
      obtain ⟨M, hM⟩ := hbounded z
      exact ⟨M, forall_mem_range.mpr fun j ↦ (hp j z).trans_le (hM j.2 j.1.val j.1.property)⟩
  have hcont : Continuous ((⨆ j, p j) : Seminorm ℂ E) := by
    rw [Seminorm.coe_iSup_eq hbd]
    exact Seminorm.continuous_iSup p
      (fun j ↦ Seminorm.continuous_finsetSum fun i _ ↦ continuous_norm.comp (L i j.1.val).continuous) hbd
  refine summableUniformlyOn_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  let W := (⨆ j, p j).ball 0 (ε / 2)
  obtain ⟨U, hU, hcover⟩ := totallyBounded_iff_subset_finite_iUnion_nhds_zero.mp hB W
    (Seminorm.ball_mem_nhds hcont (half_pos hε))
  choose R hR using (fun z : E ↦ htail z (ε / 2) (half_pos hε))
  refine ⟨hU.toFinset.biUnion R, fun J hJ ⟨z, x⟩ ⟨hz, hx⟩ ↦ ?_⟩
  obtain ⟨z₀, hz₀, hzz₀⟩ := mem_iUnion₂.mp (hcover hz)
  have hW : z - z₀ ∈ W := by
    obtain ⟨w, hw, hzw⟩ := hzz₀
    change z₀ + w = z at hzw
    rwa [← hzw, add_sub_cancel_left]
  have hpW : p (⟨x, hx⟩, J) (z - z₀) < ε / 2 :=
    (le_ciSup hbd (⟨x, hx⟩, J) (z - z₀)).trans_lt ((Seminorm.mem_ball_zero _).mp hW)
  have hJR : Disjoint J (R z₀) := hJ.mono_right
    (Finset.subset_biUnion_of_mem R (hU.mem_toFinset.mpr hz₀))
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  calc
    ∑ i ∈ J, ‖L i x z‖ = p (⟨x, hx⟩, J) z := (hp (⟨x, hx⟩, J) z).symm
    _ ≤ p (⟨x, hx⟩, J) (z - z₀) + p (⟨x, hx⟩, J) z₀ := by
      have h := map_add_le_add (p (⟨x, hx⟩, J)) (z - z₀) z₀
      rwa [sub_add_cancel] at h
    _ < ε := by
      have h := hR z₀ J hJR x hx
      rw [← hp (⟨x, hx⟩, J) z₀] at h
      linarith

private theorem geometric_summableUniformlyOn_compact {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (B : Set Θₛ(S)) (hB : Bornology.IsVonNBounded ℂ B)
    (K : Set I𝔽) (hK : IsCompact K) (hout : ∀ g ∈ K, ∀ w ∉ A, g.val.2 w = 1) :
    SummableUniformlyOn (fun n (p : Θₛ(S) × I𝔽) ↦ ‖exteriorThetaGeometricTerm α n p.1 p.2‖)
      (B ×ˢ K) := by
  let : UniformSpace Θₛ(S) := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup Θₛ(S) := isUniformAddGroup_of_addCommGroup
  let : BarrelledSpace ℂ Θₛ(S) := sLocalAdelicThetaSpace_barrelled
  have htail := fun z ε hε ↦ geometric_pointwise_uniform_tails hD hSA α hα z K hK hout ε hε
  change SummableUniformlyOn (fun n (p : Θₛ(S) × I𝔽) ↦
    ‖exteriorThetaGeometricEval α n p.2 p.1‖) (B ×ˢ K)
  refine summableUniformlyOn_norm_of_totallyBounded (E := Θₛ(S)) (X := I𝔽) (ι := D →₀ ℕ)
    (exteriorThetaGeometricEval α) B (sLocalAdelicThetaSpace_bounded_totallyBounded hB) K
    (fun z ↦ ?_) htail
  obtain ⟨R, hR⟩ := htail z 1 zero_lt_one
  have hcont : Continuous (fun g : I𝔽 ↦ ∑ n ∈ R, ‖exteriorThetaGeometricTerm α n z g‖) :=
    continuous_finsetSum R fun n _ ↦ (exteriorThetaGeometricTerm_continuous α n z).norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨1 + M, fun J g hg ↦ ?_⟩
  let v n := ‖exteriorThetaGeometricTerm α n z g‖
  change ∑ n ∈ J, v n ≤ _
  have hsplit : ∑ n ∈ J, v n = (∑ n ∈ J \ R, v n) + ∑ n ∈ J ∩ R, v n := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [hsplit]
  exact add_le_add (hR _ Finset.sdiff_disjoint g hg).le
    ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ ↦ norm_nonneg _)).trans ((Real.le_norm_self _).trans (hM g hg)))

private theorem exteriorThetaGeometricTerm_congr {D : Set Places} (α : D → Fˣ)
    (n : D →₀ ℕ) (Θ : Θₛ(S)) {g h : I𝔽}
    (hm : exteriorIdeleOrders D g = exteriorIdeleOrders D h) (hp : proj(S) g = proj(S) h) :
    exteriorThetaGeometricTerm α n Θ g = exteriorThetaGeometricTerm α n Θ h := by
  unfold exteriorThetaGeometricTerm exteriorThetaTerm
  refine congrArg (fun x : Iₛ(S) ↦ evalₛ(S, x) Θ) ?_
  simp only [hm, map_mul, hp]

private theorem sTheta_eval_mul_diag_unit (u : (S : Set Places).unit F) (x : Iₛ(S)) (Θ : Θₛ(S)) :
    evalₛ(S, proj(S) (diag u.val) * x) Θ = evalₛ(S, x) Θ := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ Θ
  change sLocalAdelicTheta F S f (proj(S) (diag u.val) * x) = sLocalAdelicTheta F S f x
  apply sLocalAdelicTheta_factorsThrough F S f
  let y : Iₛ(S) := proj(S) (diag u.val)
  have hy : y ∈ sProjectedDiagonal F S := by
    let v := Set.unitEquivUnitsInteger (S : Set Places) F u
    refine ⟨Units.map (integralAdeleDiagonal F S).toMonoidHom v, ⟨v, rfl⟩, ?_⟩
    rfl
  change (QuotientGroup.mk (y * x) : SIdeleQuotient F S) = QuotientGroup.mk x
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y).mpr hy, one_mul]

/-- Paper: Proposition 5.1.1.1, p. 242.
Changing the generator at any exterior prime by an S-unit leaves each summand unchanged. -/
theorem exteriorThetaTerm_eq_of_generators {D : Set Places} (α β : D → Fˣ)
    (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (hβ : ∀ v, IsExteriorPrimeGenerator S v.val (β v))
    (k : D →₀ ℤ) (Θ : Θₛ(S)) (g : I𝔽) :
    exteriorThetaTerm α k Θ g = exteriorThetaTerm β k Θ g := by
  let a := exteriorPrimePowers α (Multiplicative.ofAdd k)
  let b := exteriorPrimePowers β (Multiplicative.ofAdd k)
  have hu : b / a ∈ (S : Set Places).unit F := by
    intro w hw
    apply (fieldOrder_eq_one_iff w (b / a)).mp
    rw [map_div, div_eq_one]
    change (fieldOrder w b).toAdd = (fieldOrder w a).toAdd
    exact (fieldOrder_primePowers β hβ _ w hw).trans (fieldOrder_primePowers α hα _ w hw).symm
  let x := proj(S) ((diag b)⁻¹ * g)
  change evalₛ(S, proj(S) ((diag a)⁻¹ * g)) Θ = evalₛ(S, x) Θ
  have hx : proj(S) ((diag a)⁻¹ * g) = proj(S) (diag (b / a)) * x := by
    simp only [x, map_mul, map_inv, map_div, inv_mul_eq_div]
    exact div_eq_div_mul_div _ _ _
  exact (congrArg (fun y : Iₛ(S) ↦ evalₛ(S, y) Θ) hx).trans
    (sTheta_eval_mul_diag_unit ⟨b / a, hu⟩ x Θ)

/-- The diagonal translation shifts the valuation index and changes the normalized
argument by an S-unit. -/
private theorem exteriorThetaGeometricTerm_mul_diag {D A : Set Places}
    (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (a : A.unit F) (n : D →₀ ℕ) (Θ : Θₛ(S)) (g : I𝔽) :
    exteriorThetaGeometricTerm α n Θ (diag a.val * g) = exteriorThetaGeometricTerm α n Θ g := by
  let p := exteriorPrimePowers α
  let o := exteriorFieldOrders D
  let k := exteriorIdeleOrders D g - n.mapRange Int.ofNat rfl
  let b : A.unit F := ⟨a.val / p (o a.val), (A.unit F).div_mem a.property
    (exteriorPrimePowers_mem_unit α hα hSA (fun w hw ↦ ((hD w).mp hw).1) (o a.val))⟩
  have hb : b.val ∈ (S : Set Places).unit F := by
    apply (mem_sUnit_iff_exteriorFieldOrders_eq_one hD b).mpr
    change o (a.val / p (o a.val)) = 1
    rw [map_div, exteriorFieldOrders_primePowers α hα, div_self']
  have hm : exteriorIdeleOrders D (diag a.val * g) - n.mapRange Int.ofNat rfl =
      (o a.val).toAdd + k := by
    have hh := (exteriorOrdersHom D).map_mul (diag a.val) g
    change exteriorIdeleOrders D (diag a.val * g) = (o a.val).toAdd + exteriorIdeleOrders D g at hh
    rw [hh, add_sub_assoc]
  have hp : p (Multiplicative.ofAdd
      (exteriorIdeleOrders D (diag a.val * g) - n.mapRange Int.ofNat rfl)) =
      p (o a.val) * p (Multiplicative.ofAdd k) := by
    rw [hm]
    exact p.map_mul _ _
  unfold exteriorThetaGeometricTerm exteriorThetaTerm
  change evalₛ(S, proj(S) ((diag (p (Multiplicative.ofAdd
    (exteriorIdeleOrders D (diag a.val * g) - n.mapRange Int.ofNat rfl))))⁻¹ * (diag a.val * g))) Θ =
      evalₛ(S, proj(S) ((diag (p (Multiplicative.ofAdd k)))⁻¹ * g)) Θ
  rw [hp]
  let z := proj(S) ((diag (p (Multiplicative.ofAdd k)))⁻¹ * g)
  have hz : proj(S) ((diag (p (o a.val) * p (Multiplicative.ofAdd k)))⁻¹ * (diag a.val * g)) =
      proj(S) (diag b.val) * z := by
    simp only [z, b, map_mul, map_inv, mul_inv_rev, div_eq_mul_inv]
    ac_rfl
  exact (congrArg (fun x : Iₛ(S) ↦ evalₛ(S, x) Θ) hz).trans
    (sTheta_eval_mul_diag_unit ⟨b.val, hb⟩ z Θ)

private theorem geometric_factorsThrough_finite (hST : S ⊆ T)
    (α : Dₜ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (n : Dₜ →₀ ℕ) (Θ : Θₛ(S)) :
    FactorsThrough (fun g : Iₛ(T) ↦ exteriorThetaGeometricTerm α n Θ (sIdeleInsertion F T g))
      (QuotientGroup.mk : Iₛ(T) → SIdeleQuotient F T) := by
  intro g h heq
  have hh := QuotientGroup.eq.mp heq
  rw [sProjectedDiagonal, MonoidHom.map_range, MonoidHom.mem_range] at hh
  obtain ⟨u, hu⟩ := hh
  let a := (Set.unitEquivUnitsInteger (T : Set Places) F).symm u
  have ha₀ : proj(T) (diag a.val) = sUnitEmbedding F T u := Units.ext rfl
  have ha : proj(T) (diag a.val) = g⁻¹ * h := ha₀.trans hu
  have hh' : h = proj(T) (diag a.val) * g := by
    rw [ha, mul_comm (g⁻¹ * h), ← mul_assoc, mul_inv_cancel, one_mul]
  let y := diag a.val * sIdeleInsertion F T g
  let z := sIdeleInsertion F T h
  have hp : proj(T) z = proj(T) y := by
    change proj(T) (sIdeleInsertion F T h) = proj(T) (diag a.val * sIdeleInsertion F T g)
    rw [map_mul, project_sIdeleInsertion, project_sIdeleInsertion]
    exact hh'
  have hval := congrArg Units.val hp
  have hf (w : T) : z.val.2 w.val = y.val.2 w.val :=
    congrArg (fun x : SAdeleRing F T ↦ x.2 w) hval
  have hS : proj(S) z = proj(S) y := by
    apply Units.ext
    exact Prod.ext (congrArg (fun x : SAdeleRing F T ↦ x.1) hval)
      (funext fun w ↦ hf ⟨w.val, hST w.property⟩)
  have hm : exteriorIdeleOrders (↑(T \ S) : Set Places) z =
      exteriorIdeleOrders (↑(T \ S) : Set Places) y := by
    ext w
    simp only [exteriorIdeleOrders_apply, hf ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩]
  exact ((exteriorThetaGeometricTerm_congr α n Θ hm hS).trans
    (exteriorThetaGeometricTerm_mul_diag (A := (T : Set Places)) (fun w ↦ Finset.mem_sdiff)
      hST α hα a n Θ (sIdeleInsertion F T g))).symm

private theorem compact_lifts_of_open_surjection {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [TopologicalSpace Y] {q : X → Y}
    (ho : IsOpenMap q) (hs : Surjective q) {C : Set Y} (hC : IsCompact C) :
    ∃ K : Set X, IsCompact K ∧ C ⊆ q '' K := by
  choose g hg using hs
  choose K hK hKn using fun x : Y ↦ exists_compact_mem_nhds (g x)
  obtain ⟨t, _, ht⟩ := hC.elim_nhds_subcover (fun y ↦ q '' K y)
    (fun y _ ↦ by simpa only [hg y] using ho.image_mem_nhds (hKn y))
  refine ⟨⋃ y ∈ t, K y, t.isCompact_biUnion fun y _ ↦ hK y, ?_⟩
  intro y hy
  obtain ⟨z, hz, x, hx, rfl⟩ := mem_iUnion₂.mp (ht hy)
  exact ⟨x, mem_iUnion₂.mpr ⟨z, hz, hx⟩, rfl⟩

private theorem geometric_summableUniformlyOn_quotient {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [TopologicalSpace Y] {q : X → Y}
    (ho : IsOpenMap q) (hs : Surjective q) (j : X → I𝔽) (hj : Continuous j)
    {D A : Set Places} (hD : ∀ w, w ∈ D ↔ w ∈ A ∧ w ∉ S) (hSA : (S : Set Places) ⊆ A)
    (α : D → Fˣ) (hα : ∀ w, IsExteriorPrimeGenerator S w.val (α w))
    (hout : ∀ x w, w ∉ A → (j x).val.2 w = 1)
    (hfac : ∀ n (Θ : Θₛ(S)), FactorsThrough (fun x ↦ exteriorThetaGeometricTerm α n Θ (j x)) q)
    (B : Set Θₛ(S)) (hB : Bornology.IsVonNBounded ℂ B) (C : Set Y) (hC : IsCompact C) :
    SummableUniformlyOn (fun n (p : Θₛ(S) × X) ↦ ‖exteriorThetaGeometricTerm α n p.1 (j p.2)‖)
      (B ×ˢ (q ⁻¹' C)) := by
  obtain ⟨K, hK, hKq⟩ := compact_lifts_of_open_surjection ho hs hC
  have hu := geometric_summableUniformlyOn_compact hD hSA α hα B hB (j '' K) (hK.image hj)
    (fun _ ⟨x, _, hx⟩ w hw ↦ hx ▸ hout x w hw)
  refine summableUniformlyOn_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := summableUniformlyOn_iff_vanishing_norm.mp hu ε hε
  refine ⟨R, fun J hJ ⟨Θ, x⟩ ⟨hΘ, hx⟩ ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hKq hx
  have hsum := hR J hJ (Θ, j y) ⟨hΘ, ⟨y, hy, rfl⟩⟩
  exact (show ‖∑ n ∈ J, ‖exteriorThetaGeometricTerm α n Θ (j x)‖‖ =
      ‖∑ n ∈ J, ‖exteriorThetaGeometricTerm α n Θ (j y)‖‖ from
    congrArg norm (Finset.sum_congr rfl fun n _ ↦ congrArg norm (hfac n Θ hxy.symm))).trans_lt hsum

/-- Paper: Proposition 5.1.1.1, p. 242.
The geometric terms at a finite stage are absolutely summable uniformly on bounded source
families and all representatives of compact sets of target idele classes. -/
theorem sLocalThetaTransition_summableUniformlyOn_norm (hST : S ⊆ T)
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : Dₜ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (B : Set Θₛ(S)) (hB : Bornology.IsVonNBounded ℂ B)
    (C : Set (SIdeleQuotient F T)) (hC : IsCompact C) :
    SummableUniformlyOn (fun (n : Dₜ →₀ ℕ) (p : Θₛ(S) × Iₛ(T)) ↦
      ‖exteriorThetaGeometricTerm α n p.1 (sIdeleInsertion F T p.2)‖)
      (B ×ˢ (QuotientGroup.mk ⁻¹' C)) := by
  let : LocallyCompactSpace (Iₛ(T)) := (sIdeleGroup_description F T).2.2.1
  exact geometric_summableUniformlyOn_quotient
    (q := (QuotientGroup.mk : Iₛ(T) → SIdeleQuotient F T))
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
    (sIdeleInsertion F T) (isClosedEmbedding_sIdeleInsertion F T).continuous
    (A := (T : Set Places)) (fun w ↦ Finset.mem_sdiff) hST α hα
    (fun g w hw ↦ (sIdeleInsertion_apply F T g).2.2 w hw)
    (geometric_factorsThrough_finite hST α hα) B hB C hC

private theorem exists_geometric_partial_sum_clm {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (hq : Topology.IsQuotientMap q) (j : X → I𝔽) (hj : Continuous j)
    {D : Set Places} (α : D → Fˣ) (J : Finset (D →₀ ℕ))
    (hfac : ∀ n (Θ : Θₛ(S)), FactorsThrough (fun x ↦ exteriorThetaGeometricTerm α n Θ (j x)) q) :
    ∃ L : Θₛ(S) →L[ℂ] C(Y, ℂ), ∀ Θ x, L Θ (q x) =
      ∑ n ∈ J, exteriorThetaGeometricTerm α n Θ (j x) := by
  let : UniformSpace Θₛ(S) := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup Θₛ(S) := isUniformAddGroup_of_addCommGroup
  let : BarrelledSpace ℂ Θₛ(S) := sLocalAdelicThetaSpace_barrelled
  let A (x : X) : Θₛ(S) →L[ℂ] ℂ := ∑ n ∈ J, exteriorThetaGeometricEval α n (j x)
  have hA (x : X) (Θ : Θₛ(S)) : A x Θ = ∑ n ∈ J, exteriorThetaGeometricTerm α n Θ (j x) := by
    simp only [A, FunLike.coe_sum, Finset.sum_apply]
    rfl
  let f (Θ : Θₛ(S)) : C(X, ℂ) :=
    ⟨fun x ↦ A x Θ, by
      simp only [hA]
      exact continuous_finsetSum J fun n _ ↦ (exteriorThetaGeometricTerm_continuous α n Θ).comp hj⟩
  have hf (Θ : Θₛ(S)) : FactorsThrough (f Θ) q := fun g h hg ↦ by
    change A g Θ = A h Θ
    simp only [hA]
    exact Finset.sum_congr rfl fun n _ ↦ hfac n Θ hg
  let L (Θ : Θₛ(S)) : C(Y, ℂ) := hq.lift (f := ⟨q, hq.continuous⟩) (f Θ) (hf Θ)
  have hL (Θ : Θₛ(S)) (x : X) : L Θ (q x) = A x Θ :=
    DFunLike.congr_fun (hq.lift_comp (f := ⟨q, hq.continuous⟩) (f Θ) (hf Θ)) x
  let L' : Θₛ(S) →ₗ[ℂ] C(Y, ℂ) :=
    { toFun := L
      map_add' := fun a b ↦ ContinuousMap.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hq.surjective y
        exact (hL _ x).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (hL _ x).symm (hL _ x).symm))
      map_smul' := fun c a ↦ ContinuousMap.ext fun y ↦ by
        obtain ⟨x, rfl⟩ := hq.surjective y
        exact (hL _ x).trans ((map_smul _ _ _).trans (congrArg (c • ·) (hL _ x).symm)) }
  have hcont : Continuous L := continuous_of_continuous_eval_barrelled L fun y ↦ by
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact ⟨A x, fun Θ ↦ (hL Θ x).symm⟩
  exact ⟨⟨L', hcont⟩, fun Θ x ↦ (hL Θ x).trans (hA x Θ)⟩

private theorem exists_geometric_box_maps {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (hq : Topology.IsQuotientMap q) (j : X → I𝔽) (hj : Continuous j)
    {D : Set Places} [DecidableEq D] (α : D → Fˣ)
    (hfac : ∀ n (Θ : Θₛ(S)), FactorsThrough (fun x ↦ exteriorThetaGeometricTerm α n Θ (j x)) q) :
    ∃ P : (D →₀ ℕ) → Θₛ(S) →L[ℂ] C(Y, ℂ), ∀ N Θ x, P N Θ (q x) =
      ∑ n ∈ Finset.Iic N, exteriorThetaGeometricTerm α n Θ (j x) := by
  choose P hP using fun N : D →₀ ℕ ↦ exists_geometric_partial_sum_clm hq j hj α (Finset.Iic N) hfac
  exact ⟨P, hP⟩

/-- The boxes are cofinal in the finite subsets. The decidable equality parameter
shares the interval instance with the callers. -/
private theorem tendstoUniformlyOn_geometric_boxes {D X : Type*} [DecidableEq D]
    {K : Set X} {f : (D →₀ ℕ) → X → ℂ} {v : X → ℂ}
    (hn : SummableUniformlyOn (fun n x ↦ ‖f n x‖) K)
    (hs : ∀ x ∈ K, HasSum (fun n ↦ f n x) (v x)) :
    TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.Iic N, f n x) v Filter.atTop K := by
  have hf : SummableUniformlyOn f K :=
    summableUniformlyOn_iff_vanishing_norm.mpr fun ε hε ↦ by
      obtain ⟨R, hR⟩ := summableUniformlyOn_iff_vanishing_norm.mp hn ε hε
      refine ⟨R, fun J hJ x hx ↦ (norm_sum_le _ _).trans_lt ?_⟩
      exact (Real.le_norm_self _).trans_lt (hR J hJ x hx)
  have H := (hf.hasSumUniformlyOn.congr_right (fun x hx ↦ (hs x hx).tsum_eq)).tendstoUniformlyOn
  have hbox : Filter.Tendsto (Finset.Iic : (D →₀ ℕ) → Finset (D →₀ ℕ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun J ↦ Filter.eventually_atTop.mpr ⟨J.sup id, fun N hN n hn ↦ ?_⟩
    exact Finset.mem_Iic.mpr ((Finset.le_sup (f := id) hn).trans hN)
  exact fun u hu ↦ hbox.eventually (H u hu)

private theorem exteriorThetaGeometricTerm_hasSum {D : Set Places} (α : D → Fˣ)
    (Θ : Θₛ(S)) (g : I𝔽) {z : ℂ}
    (h : HasSum (fun k : Set.Iic (exteriorIdeleOrders D g) ↦ exteriorThetaTerm α k.val Θ g) z) :
    HasSum (fun n ↦ exteriorThetaGeometricTerm α n Θ g) z :=
  (exteriorGeometricIndex (exteriorIdeleOrders D g)).hasSum_iff.mpr h

/-- Paper: Proposition 5.1.1.1, p. 242.
Each finite-stage box sum defines a continuous linear map into continuous functions on idele
classes. The sums converge uniformly on bounded source families and compact target sets. -/
theorem sLocalThetaTransition_tendstoUniformlyOn_boxes (hST : S ⊆ T)
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : Dₜ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v)) :
    ∃ P : (Dₜ →₀ ℕ) → Θₛ(S) →L[ℂ] C(SIdeleQuotient F T, ℂ),
      (∀ N Θ (g : Iₛ(T)), P N Θ (QuotientGroup.mk g) =
        ∑ n ∈ Finset.Iic N, exteriorThetaGeometricTerm α n Θ (sIdeleInsertion F T g)) ∧
      ∀ (B : Set Θₛ(S)), Bornology.IsVonNBounded ℂ B →
        ∀ (C : Set (SIdeleQuotient F T)), IsCompact C →
          TendstoUniformlyOn (fun N (p : Θₛ(S) × Iₛ(T)) ↦ P N p.1 (QuotientGroup.mk p.2))
            (fun p ↦ evalₛ(T, p.2) (sLocalThetaTransition hST p.1))
            Filter.atTop (B ×ˢ (QuotientGroup.mk ⁻¹' C)) := by
  let q : Iₛ(T) → SIdeleQuotient F T := QuotientGroup.mk
  let j := sIdeleInsertion F T
  obtain ⟨P, hP⟩ := exists_geometric_box_maps (q := q)
    (QuotientGroup.isQuotientMap_mk (sProjectedDiagonal F T)) j
    (isClosedEmbedding_sIdeleInsertion F T).continuous α (geometric_factorsThrough_finite hST α hα)
  refine ⟨P, hP, fun B hB C hC ↦ ?_⟩
  let v (p : Θₛ(S) × Iₛ(T)) := evalₛ(T, p.2) (sLocalThetaTransition hST p.1)
  let f (n : Dₜ →₀ ℕ) (p : Θₛ(S) × Iₛ(T)) := exteriorThetaGeometricTerm α n p.1 (j p.2)
  have H := tendstoUniformlyOn_geometric_boxes (f := f) (v := v)
    (sLocalThetaTransition_summableUniformlyOn_norm hST hPic α hα B hB C hC)
    (fun p _ ↦ exteriorThetaGeometricTerm_hasSum α p.1 (j p.2)
      (sLocalThetaTransition_hasSum_valuation hST hPic α hα p.1 p.2))
  exact H.congr (Filter.Eventually.of_forall fun N p _ ↦ (hP N p.1 p.2).symm)

private theorem geometric_factorsThrough_global
    (α : D∞ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (n : D∞ →₀ ℕ) (Θ : Θₛ(S)) :
    FactorsThrough (exteriorThetaGeometricTerm α n Θ)
      (QuotientGroup.mk : I𝔽 → IdeleClassGroup (𝓞 F) F) := by
  intro g h heq
  obtain ⟨u, hu⟩ := QuotientGroup.eq.mp heq
  have hh : h = diag u * g := by
    rw [hu, mul_comm (g⁻¹ * h), ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hh]
  exact (exteriorThetaGeometricTerm_mul_diag (A := univ) (fun w ↦ by simp)
    (subset_univ _) α hα ((allFieldUnitsEquiv (F := F)).symm u) n Θ g).symm

/-- Paper: Proposition 5.1.1.1, p. 242.
The global geometric terms are absolutely summable uniformly on bounded source families
and all representatives of compact sets of idele classes. -/
theorem sLocalThetaToGlobal_summableUniformlyOn_norm
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : D∞ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v))
    (B : Set Θₛ(S)) (hB : Bornology.IsVonNBounded ℂ B)
    (C : Set (IdeleClassGroup (𝓞 F) F)) (hC : IsCompact C) :
    SummableUniformlyOn (fun (n : D∞ →₀ ℕ) (p : Θₛ(S) × I𝔽) ↦
      ‖exteriorThetaGeometricTerm α n p.1 p.2‖)
      (B ×ˢ (QuotientGroup.mk ⁻¹' C)) := by
  let : LocallyCompactSpace I𝔽 := (ideleGroup_topology F).2.1
  exact geometric_summableUniformlyOn_quotient
    (q := (QuotientGroup.mk : I𝔽 → IdeleClassGroup (𝓞 F) F))
    QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective id continuous_id
    (A := univ) (fun w ↦ by simp) (subset_univ _) α hα (fun _ _ hw ↦ (hw trivial).elim)
    (geometric_factorsThrough_global α hα) B hB C hC

/-- Paper: Proposition 5.1.1.1, p. 242.
Each global box sum defines a continuous linear map into continuous functions on idele
classes. The sums converge uniformly on bounded source families and compact target sets. -/
theorem sLocalThetaToGlobal_tendstoUniformlyOn_boxes
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F)))
    (α : D∞ → Fˣ) (hα : ∀ v, IsExteriorPrimeGenerator S v.val (α v)) :
    ∃ P : (D∞ →₀ ℕ) → Θₛ(S) →L[ℂ] C(IdeleClassGroup (𝓞 F) F, ℂ),
      (∀ N Θ (g : I𝔽), P N Θ (QuotientGroup.mk g) =
        ∑ n ∈ Finset.Iic N, exteriorThetaGeometricTerm α n Θ g) ∧
      ∀ (B : Set Θₛ(S)), Bornology.IsVonNBounded ℂ B →
        ∀ (C : Set (IdeleClassGroup (𝓞 F) F)), IsCompact C →
          TendstoUniformlyOn (fun N (p : Θₛ(S) × IdeleClassGroup (𝓞 F) F) ↦ P N p.1 p.2)
            (fun p ↦ thetaQuotientEval (adelicThetaLinearMap F) p.2 (adelicTheta_eval_continuous p.2)
              (sLocalThetaToGlobal F S p.1)) Filter.atTop (B ×ˢ C) := by
  let q : I𝔽 → IdeleClassGroup (𝓞 F) F := QuotientGroup.mk
  obtain ⟨P, hP⟩ := exists_geometric_box_maps (q := q)
    (QuotientGroup.isQuotientMap_mk (IdeleGroup.principalSubgroup (𝓞 F) F)) id continuous_id
    α (geometric_factorsThrough_global α hα)
  refine ⟨P, hP, fun B hB C hC ↦ ?_⟩
  let v (p : Θₛ(S) × I𝔽) := eval𝔽(p.2) (sLocalThetaToGlobal F S p.1)
  let f (n : D∞ →₀ ℕ) (p : Θₛ(S) × I𝔽) := exteriorThetaGeometricTerm α n p.1 p.2
  have H := tendstoUniformlyOn_geometric_boxes (f := f) (v := v)
    (sLocalThetaToGlobal_summableUniformlyOn_norm hPic α hα B hB C hC)
    (fun p _ ↦ exteriorThetaGeometricTerm_hasSum α p.1 p.2
      (sLocalThetaToGlobal_hasSum_valuation hPic α hα p.1 p.2))
  intro u hu
  filter_upwards [H u hu] with N hN
  rintro ⟨Θ, c⟩ ⟨hΘ, hc⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  exact (hP N Θ g).symm ▸ hN (Θ, g) ⟨hΘ, hc⟩

end ValuationExpansion

section Ranges

private theorem mem_ker_adeleProjection_units_iff (T : Finset (HeightOneSpectrum (𝓞 F)))
    (g : IdeleGroup (𝓞 F) F) :
    g ∈ (Units.map (adeleProjection F T).toMonoidHom).ker ↔
      g.val.1 = 1 ∧ ∀ w : T, g.val.2 w.val = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff]
  simp only [Units.coe_map, Units.val_one]
  rw [Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun w ↦ congrFun h2 w⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, funext fun w ↦ h2 w⟩

variable (F S) in
/-- Paper: (5.1.2.2), p. 244.
The complementary integral ideles are the ideles integral and invertible outside S
whose S-adelic projection is the identity. -/
def outsideIntegralIdeleUnits : Subgroup (IdeleGroup (𝓞 F) F) :=
  (integralIdeleInsertion F S).range ⊓ (Units.map (adeleProjection F S).toMonoidHom).ker

/-- Paper: (5.1.2.2), p. 244.
An idele belongs to the complementary group exactly when its archimedean and S coordinates
are one and its other coordinates are local integer units. -/
theorem mem_outsideIntegralIdeleUnits_iff (g : IdeleGroup (𝓞 F) F) :
    g ∈ outsideIntegralIdeleUnits F S ↔
      g.val.1 = 1 ∧ (∀ w ∈ S, g.val.2 w = 1) ∧
        ∀ w ∉ S, g.val.2 w ∈ O(w) ∧ (g⁻¹).val.2 w ∈ O(w) := by
  unfold outsideIntegralIdeleUnits
  rw [Subgroup.mem_inf, mem_ker_adeleProjection_units_iff,
    show g ∈ (integralIdeleInsertion F S).range ↔ g ∈ Set.range (integralIdeleInsertion F S) from
      Iff.rfl,
    mem_range_integralIdeleInsertion]
  constructor
  · rintro ⟨h2, h1, h3⟩
    exact ⟨h1, fun w hw ↦ h3 ⟨w, hw⟩, h2⟩
  · rintro ⟨h1, h3, h2⟩
    exact ⟨h2, h1, fun w ↦ h3 w.1 w.2⟩

variable (F S T) in
/-- Paper: (5.1.2.1), p. 243.
Projecting the complementary integral ideles to T inserts the integer units at T minus S. -/
def relativeIntegralIdeleUnits : Subgroup (SAdeleRing F T)ˣ :=
  (outsideIntegralIdeleUnits F S).map (Units.map (adeleProjection F T).toMonoidHom)

/-- Paper: (5.1.2.1), p. 243.
The relative group has identity coordinates on the archimedean factor and S, and
arbitrary integer-unit coordinates on T minus S. -/
theorem mem_relativeIntegralIdeleUnits_iff (g : (SAdeleRing F T)ˣ) :
    g ∈ relativeIntegralIdeleUnits F S T ↔
      g.val.1 = 1 ∧ (∀ w : T, w.val ∈ S → g.val.2 w = 1) ∧
        ∀ w : T, w.val ∉ S → g.val.2 w ∈ O(w.val) ∧ (g⁻¹).val.2 w ∈ O(w.val) := by
  classical
  unfold relativeIntegralIdeleUnits
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (mem_outsideIntegralIdeleUnits_iff h).1 hh
    refine ⟨h1, fun w hw ↦ h2 w.val hw, fun w hw ↦ h3 w.val hw⟩
  · rintro ⟨h1, h2, h3⟩
    let e (x : (w : T) → HeightOneSpectrum.adicCompletion F w.val) :
        RestrictedProduct (fun w : HeightOneSpectrum (𝓞 F) ↦ HeightOneSpectrum.adicCompletion F w)
          (fun w ↦ HeightOneSpectrum.adicCompletionIntegers F w) Filter.cofinite :=
      RestrictedProduct.mk
        (fun w : HeightOneSpectrum (𝓞 F) ↦ if hw : w ∈ T then x ⟨w, hw⟩ else 1)
        (by
          filter_upwards [T.eventually_cofinite_notMem] with w hw
          simp only [hw, dite_false]
          exact one_mem _)
    have he (x) (w : HeightOneSpectrum (𝓞 F)) (hw : w ∈ T) : e x w = x ⟨w, hw⟩ := by
      exact dif_pos hw
    have he' (x) (w : HeightOneSpectrum (𝓞 F)) (hw : w ∉ T) : e x w = 1 := by
      exact dif_neg hw
    have hmul : ∀ w : T, g.val.2 w * (g⁻¹).val.2 w = 1 := fun w ↦
      congrFun (congrArg Prod.snd g.val_inv) w
    have hmul' : ∀ w : T, (g⁻¹).val.2 w * g.val.2 w = 1 := fun w ↦
      congrFun (congrArg Prod.snd g.inv_val) w
    have hm1 : e g.val.2 * e (g⁻¹).val.2 = 1 := Subtype.ext (funext fun w ↦ by
      by_cases hw : w ∈ T
      · change e _ w * e _ w = 1
        rw [he _ _ hw, he _ _ hw]; exact hmul ⟨w, hw⟩
      · change e _ w * e _ w = 1
        rw [he' _ _ hw, he' _ _ hw]; exact mul_one _)
    have hm2 : e (g⁻¹).val.2 * e g.val.2 = 1 := Subtype.ext (funext fun w ↦ by
      by_cases hw : w ∈ T
      · change e _ w * e _ w = 1
        rw [he _ _ hw, he _ _ hw]; exact hmul' ⟨w, hw⟩
      · change e _ w * e _ w = 1
        rw [he' _ _ hw, he' _ _ hw]; exact mul_one _)
    let h : IdeleGroup (𝓞 F) F :=
      ⟨(1, e g.val.2), (1, e (g⁻¹).val.2), Prod.ext (mul_one 1) hm1, Prod.ext (mul_one 1) hm2⟩
    refine ⟨h, ?_, ?_⟩
    · rw [mem_outsideIntegralIdeleUnits_iff]
      refine ⟨rfl, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · by_cases hT : w ∈ T
        · exact (he _ _ hT).trans (h2 ⟨w, hT⟩ hw)
        · exact he' _ _ hT
      · by_cases hT : w ∈ T
        · exact ⟨(he _ _ hT).symm ▸ (h3 ⟨w, hT⟩ hw).1, (he _ _ hT).symm ▸ (h3 ⟨w, hT⟩ hw).2⟩
        · exact ⟨(he' _ _ hT).symm ▸ one_mem _, (he' _ _ hT).symm ▸ one_mem _⟩
    · refine Units.ext (Prod.ext h1.symm (funext fun w ↦ ?_))
      exact he _ _ w.2

open scoped RestrictedProduct in
/-- The local integer rings form a compact subset of the finite adeles. -/
private theorem outsideIntegralIdeleUnits_isCompact_integral :
    IsCompact {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ HeightOneSpectrum.adicCompletionIntegers F v} := by
  let K := fun v : Places ↦ v.adicCompletion F
  let O := fun v : Places ↦ (v.adicCompletionIntegers F : Set (K v))
  have (v : Places) : CompactSpace (v.adicCompletionIntegers F) :=
    compactSpace_adicCompletionIntegers v
  let j : (∀ v : Places, v.adicCompletionIntegers F) → Πʳ v, [K v, O v]_[Filter.principal Set.univ] :=
    fun x ↦ ⟨fun v ↦ x v, Filter.Eventually.of_forall fun v ↦ (x v).property⟩
  let i := RestrictedProduct.inclusion K O
    (show Filter.cofinite ≤ Filter.principal (Set.univ : Set Places) by simp)
  have hj : Continuous j := RestrictedProduct.continuous_rng_of_principal.mpr
    (continuous_pi fun v ↦ continuous_subtype_val.comp (continuous_apply v))
  have hc := isCompact_range ((RestrictedProduct.continuous_inclusion _).comp hj :
    Continuous (i ∘ j))
  have h : Set.range (i ∘ j) =
      {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ v.adicCompletionIntegers F} := by
    apply Set.ext
    intro a
    exact ⟨fun ⟨x, hx⟩ v ↦ hx ▸ (x v).property,
      fun ha ↦ ⟨fun v ↦ ⟨a v, ha v⟩, rfl⟩⟩
  rwa [← h]

/-- Paper: (5.1.2.2), p. 244.
The group of integral idelic units outside S is compact in the global ideles. -/
theorem outsideIntegralIdeleUnits_isCompact :
    IsCompact (outsideIntegralIdeleUnits F S : Set (IdeleGroup (𝓞 F) F)) := by
  classical
  let K : Submonoid (AdeleRing (𝓞 F) F) :=
    { carrier := {a | a.1 = 1 ∧ (∀ w ∈ S, a.2 w = 1) ∧ ∀ w, a.2 w ∈ O(w)}
      mul_mem' := fun {a b} ha hb ↦ ⟨by rw [Prod.fst_mul, ha.1, hb.1, one_mul],
        fun w hw ↦ by
          change a.2 w * b.2 w = 1
          rw [ha.2.1 w hw, hb.2.1 w hw, one_mul],
        fun w ↦ by
          change a.2 w * b.2 w ∈ O(w)
          exact mul_mem (ha.2.2 w) (hb.2.2 w)⟩
      one_mem' := ⟨rfl, fun _ _ ↦ rfl, fun w ↦ one_mem (O(w))⟩ }
  have hK : IsCompact (K : Set (AdeleRing (𝓞 F) F)) := by
    have hcl : IsClosed {a : FiniteAdeleRing (𝓞 F) F | ∀ w ∈ S, a w = 1} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
        isClosed_eq (RestrictedProduct.continuous_eval w) continuous_const
    have h1 := (isCompact_singleton (x := (1 : InfiniteAdeleRing F))).prod
      (outsideIntegralIdeleUnits_isCompact_integral.inter_right hcl)
    have he : (K : Set (AdeleRing (𝓞 F) F)) = ({1} : Set (InfiniteAdeleRing F)) ×ˢ
        ({a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ HeightOneSpectrum.adicCompletionIntegers F v} ∩
          {a : FiniteAdeleRing (𝓞 F) F | ∀ w ∈ S, a w = 1}) := by
      ext a
      change (a.1 = 1 ∧ (∀ w ∈ S, a.2 w = 1) ∧ ∀ w, a.2 w ∈ O(w)) ↔
        a.1 = 1 ∧ ((∀ v, a.2 v ∈ O(v)) ∧ ∀ w ∈ S, a.2 w = 1)
      tauto
    exact he ▸ h1
  have hinv (g : IdeleGroup (𝓞 F) F) : (g⁻¹).val * g.val = 1 := Units.inv_mul g
  have heq : (outsideIntegralIdeleUnits F S : Set (IdeleGroup (𝓞 F) F)) = K.units := by
    ext g
    rw [SetLike.mem_coe, mem_outsideIntegralIdeleUnits_iff, SetLike.mem_coe,
      Submonoid.mem_units_iff]
    have h1 := congrArg Prod.fst (hinv g)
    have h2 := fun w ↦ congrFun (congrArg (fun a : AdeleRing (𝓞 F) F ↦ ⇑a.2) (hinv g)) w
    change (g⁻¹).val.1 * g.val.1 = 1 at h1
    change ∀ w, (g⁻¹).val.2 w * g.val.2 w = 1 at h2
    constructor
    · rintro ⟨ha, hS, hO⟩
      refine ⟨⟨ha, hS, fun w ↦ ?_⟩, ⟨?_, fun w hw ↦ ?_, fun w ↦ ?_⟩⟩
      · by_cases hw : w ∈ S
        · rw [hS w hw]; exact one_mem _
        · exact (hO w hw).1
      · rwa [ha, mul_one] at h1
      · have := h2 w
        rwa [hS w hw, mul_one] at this
      · by_cases hw : w ∈ S
        · have := h2 w
          rw [hS w hw, mul_one] at this
          change (g⁻¹).val.2 w ∈ O(w)
          rw [this]; exact one_mem _
        · exact (hO w hw).2
    · rintro ⟨⟨ha, hS, hO⟩, ⟨_, _, hO'⟩⟩
      exact ⟨ha, hS, fun w _ ↦ ⟨hO w, hO' w⟩⟩
  rw [heq]
  have : T2Space (FiniteAdeleRing (𝓞 F) F) :=
    T2Space.of_injective_continuous
      (f := fun a : FiniteAdeleRing (𝓞 F) F ↦ (⇑a : ∀ v : Places, v.adicCompletion F))
      (fun _ _ h ↦ Subtype.ext h) (continuous_pi fun v ↦ RestrictedProduct.continuous_eval v)
  have : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space (∀ v : InfinitePlace F, v.Completion))
  have : T2Space (AdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
  exact Submonoid.units_isCompact hK

/-- Paper: (5.1.2.1), p. 243.
The group of integer units inserted at the additional finite places is compact in the T-ideles. -/
theorem relativeIntegralIdeleUnits_isCompact :
    IsCompact (relativeIntegralIdeleUnits F S T : Set (SAdeleRing F T)ˣ) := by
  classical
  let H (v : T) : Set (L(v.val))ˣ := if v.val ∈ S then {1} else U(v.val)
  have hc (v : T) : IsCompact (H v) := by
    by_cases hv : v.val ∈ S
    · simpa only [H, ite_eq_left hv] using (isCompact_singleton (x := (1 : (L(v.val))ˣ)))
    · have hO : IsCompact (O(v.val) : Set (L(v.val))) :=
        isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)
      simpa only [H, ite_eq_right hv] using Submonoid.units_isCompact hO
  have memH (v : T) (u : (L(v.val))ˣ) : u ∈ H v ↔
      (v.val ∈ S → u.val = 1) ∧
        (v.val ∉ S → u.val ∈ O(v.val) ∧ (u⁻¹).val ∈ O(v.val)) := by
    by_cases hv : v.val ∈ S
    · simp only [H, ite_eq_left hv, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨fun _ ↦ congrArg Units.val h, fun hn ↦ (hn hv).elim⟩, fun h ↦ Units.ext (h.1 hv)⟩
    · simp only [H, ite_eq_right hv]
      exact ⟨fun h ↦ ⟨fun hs ↦ (hv hs).elim, fun _ ↦ h⟩, fun h ↦ h.2 hv⟩
  let p := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : T) → L(v.val))
  let q := ContinuousMulEquiv.piUnits (M := fun v : T ↦ L(v.val))
  let e := p.toHomeomorph.trans ((Homeomorph.refl _).prodCongr q.toHomeomorph)
  have he : (relativeIntegralIdeleUnits F S T : Set (SAdeleRing F T)ˣ) =
      e ⁻¹' (({1} : Set (InfiniteAdeleRing F)ˣ) ×ˢ Set.univ.pi H) := by
    ext g
    refine (mem_relativeIntegralIdeleUnits_iff (F := F) (S := S) (T := T) g).trans ?_
    change _ ↔ (p g).1 ∈ ({1} : Set (InfiniteAdeleRing F)ˣ) ∧ q (p g).2 ∈ Set.univ.pi H
    rw [Set.mem_singleton_iff, Units.ext_iff, Set.mem_univ_pi]
    refine and_congr_right fun _ ↦ ?_
    simp_rw [memH]
    exact ⟨fun ⟨hs, hd⟩ v ↦ ⟨hs v, hd v⟩, fun h ↦ ⟨fun v ↦ (h v).1, fun v ↦ (h v).2⟩⟩
  exact (congrArg IsCompact he).mpr (e.isCompact_preimage.mpr
    (isCompact_singleton.prod (isCompact_univ_pi hc)))

section TransitionInvariants

open scoped Classical TensorProduct
open TensorProduct

local notation "B(" A ")" => SchwartzBruhat (Multiplicative (SAdeleRing F A))
local notation "D" => ↥(T \ S)
local notation "q(" A ")" => (LinearMap.ker (sLocalAdelicTheta F A)).mkQ
local notation "H" => relativeIntegralIdeleUnits F S T
local notation "Γ" => WithZero (Multiplicative ℤ)

/-- A fixed class has a fixed lift when the orbit of a representative is finite. -/
private theorem fixedLift_of_finite_orbit {G E Q : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Q] [Module ℂ Q] (r : G →* Module.End ℂ E) (q : E →ₗ[ℂ] Q) (f : E)
    (hf : (Set.range fun g ↦ r g f).Finite) (h : ∀ g, q (r g f) = q f) :
    ∃ a : E, q a = q f ∧ ∀ g, r g a = a := by
  classical
  let O := hf.toFinset
  have hO : O.Nonempty := ⟨r 1 f, hf.mem_toFinset.mpr ⟨1, rfl⟩⟩
  have hn : (O.card : ℂ) ≠ 0 := by exact_mod_cast hO.card_ne_zero
  refine ⟨(O.card : ℂ)⁻¹ • ∑ a ∈ O, a, ?_, fun g ↦ ?_⟩
  · rw [map_smul, map_sum, Finset.sum_congr rfl (g := fun _ ↦ q f) (fun a ha ↦ ?_),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]
    obtain ⟨g, rfl⟩ := hf.mem_toFinset.mp ha
    exact h g
  · -- Each group element permutes the orbit (cf. Ch05 §2, sum_orbit_invariant).
    have he (a b : G) (x : E) : r (a * b) x = r a (r b x) := DFunLike.congr_fun (r.map_mul a b) x
    have hc (a : G) (x : E) (hx : x ∈ O) : r a x ∈ O := by
      obtain ⟨b, rfl⟩ := hf.mem_toFinset.mp hx
      exact hf.mem_toFinset.mpr ⟨a*b, he _ _ _⟩
    have hi (a : G) (x : E) : r a⁻¹ (r a x) = x := by rw [← he, inv_mul_cancel, map_one]; rfl
    rw [map_smul, map_sum]
    congr 1
    exact Finset.sum_bij' (fun a _ ↦ r g a) (fun a _ ↦ r g⁻¹ a)
      (fun a ha ↦ hc _ _ ha) (fun a ha ↦ hc _ _ ha) (fun a _ ↦ hi g a)
      (fun a _ ↦ by simp [← he]) (fun _ _ ↦ rfl)

private theorem prod_old_new {ι : Type*} {S T : Finset ι} (hST : S ⊆ T) (c : T → ℂ) :
    ∏ w, c w = (∏ w : S, c ⟨w.val, hST w.property⟩) *
      ∏ w : ↥(T \ S), c ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩ := by
  let f (v : ι) := if h : v ∈ T then c ⟨v, h⟩ else 1
  have h := (Finset.prod_sdiff (f := f) hST).symm
  rw [mul_comm, ← Finset.prod_coe_sort S f, ← Finset.prod_coe_sort (T \ S) f,
    ← Finset.prod_coe_sort T f] at h
  have hf (w : T) : f w.val = c w := dite_eq_left w.property
  exact (Finset.prod_congr rfl fun w _ ↦ (hf w).symm).trans (h.trans
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ ↦ hf ⟨w.val, hST w.property⟩)
      (Finset.prod_congr rfl fun w _ ↦ hf ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩)))

/-- To test membership in a submodule of the enlarged space, it suffices to test
products of one old test and one local test at each new place. -/
private theorem relativeUnit_pure_induction (hST : S ⊆ T) (N : Submodule ℂ B(T))
    (hpure : ∀ (a : B(S)) (φ : ∀ w : D, ℬᵥ(w.val)) (b : B(T)),
      (∀ x : SAdeleRing F T, b (Multiplicative.ofAdd x) =
        a (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
          ∏ w : D, φ w (Multiplicative.ofAdd (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩))) →
      b ∈ N) (b : B(T)) : b ∈ N := by
  let A := ℬ(InfiniteAdeleRing F)
  let V := FinestLocallyConvex (⨂[ℂ] w : T, ℬᵥ(w.val))
  obtain ⟨e, he⟩ := sAdeleSchwartz_inductiveTensor_equiv F T
  obtain ⟨eS, heS⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  obtain ⟨t, rfl⟩ := e.surjective b
  refine TensorProduct.inductionOn (motive := fun t ↦ e t ∈ N) t ?_
    (fun _ _ h₁ h₂ ↦ (N.comap e.toLinearMap).add_mem h₁ h₂)
  intro a v
  let L : V →ₗ[ℂ] B(T) := e.toLinearMap.comp (TensorProduct.mk ℂ A V a)
  refine PiTensorProduct.induction_on (motive := fun v ↦ L v ∈ N) v ?_
    (fun _ _ h₁ h₂ ↦ (N.comap L).add_mem h₁ h₂)
  intro r φ
  apply (N.comap L).smul_mem r
  let i (w : S) : T := ⟨w.val, hST w.property⟩
  let j (w : D) : T := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
  let aS := eS (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, φ (i w)))
  refine hpure aS (fun w ↦ φ (j w)) (e (a ⊗ₜ[ℂ] (⨂ₜ[ℂ] w, φ w))) fun x ↦ ?_
  let xS : SAdeleRing F S := (x.1, fun w ↦ x.2 (i w))
  let c (w : T) := φ w (Multiplicative.ofAdd (x.2 w))
  have hS := heS a (fun w ↦ φ (i w)) xS
  calc
    _ = a (Multiplicative.ofAdd x.1) * ∏ w, c w := he a φ x
    _ = _ := ((congrArg (a (Multiplicative.ofAdd x.1) * ·) (prod_old_new hST c)).trans
      (mul_assoc _ _ _).symm).trans (congrArg (· * ∏ w : D, c (j w)) hS.symm)

/-- Relative units only translate the new finite factors, where each test has finite orbit. -/
private theorem relativeUnit_finite_orbit (hST : S ⊆ T) (f : B(T)) :
    (range fun g : H ↦ schwartzBruhatUnitTranslate g.val f).Finite := by
  let r := (unitTranslateEnd (R := SAdeleRing F T)).comp (relativeIntegralIdeleUnits F S T).subtype
  let N : Submodule ℂ B(T) :=
    { carrier := {f | (range fun g : H ↦ r g f).Finite}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ (ha.image2 (· + ·) hb).subset <| by
        rintro _ ⟨g, rfl⟩
        exact ⟨_, ⟨g, rfl⟩, _, ⟨g, rfl⟩, ((r g).map_add a b).symm⟩
      smul_mem' := fun c a ha ↦ (ha.image (c • ·)).subset <| by
        rintro _ ⟨g, rfl⟩
        exact ⟨_, ⟨g, rfl⟩, ((r g).map_smul c a).symm⟩ }
  refine relativeUnit_pure_induction hST N (fun a φ b hb ↦ ?_) f
  let O (w : D) := (finitePlaceSchwartz_average_dilation w.val (φ w)).choose
  have hO (w : D) := (finitePlaceSchwartz_average_dilation w.val (φ w)).choose_spec.1
  let j (w : D) : T := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
  let toFun (ψ : ∀ w : D, ↥(O w)) (x : SAdeleRing F T) :=
    a (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
      ∏ w : D, (ψ w).val (Multiplicative.ofAdd (x.2 (j w)))
  let ev (b : B(T)) (x : SAdeleRing F T) := b (Multiplicative.ofAdd x)
  apply Set.Finite.of_finite_image (f := ev) _ (fun _ _ _ _ h ↦ SchwartzBruhat.ext fun x ↦ congrFun h x.toAdd)
  refine (Set.finite_range toFun).subset ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  have h := (mem_relativeIntegralIdeleUnits_iff g.val).mp g.property
  have hi := (mem_relativeIntegralIdeleUnits_iff (g⁻¹ : H).val).mp (g⁻¹ : H).property
  let u (w : D) := Units.map ((Pi.evalRingHom (fun t : T ↦ L(t.val)) (j w)).comp
    (RingHom.snd _ _)).toMonoidHom g.val
  have hu (w : D) : u w ∈ U(w.val) := h.2.2 (j w) (Finset.mem_sdiff.mp w.property).2
  refine ⟨fun w ↦ ⟨_, (hO w _).mpr ⟨⟨u w, hu w⟩, rfl⟩⟩, funext fun x ↦ ?_⟩
  change _ = b (Multiplicative.ofAdd (g.val.inv * x))
  rw [hb]
  have hold : ((g.val.inv * x).1, fun w : S ↦ (g.val.inv * x).2 ⟨w.val, hST w.property⟩) =
      (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩) :=
    Prod.ext ((congrArg (· * x.1) hi.1).trans (one_mul _)) (funext fun w ↦
      (congrArg (· * _) (hi.2.1 ⟨w.val, hST w.property⟩ w.property)).trans (one_mul _))
  rw [hold]
  rfl

/-- Prescribing integral-unit cosets at the additional places amounts to choosing a T-unit. -/
private theorem relativeUnit_choose_diagonal (hST : S ⊆ T)
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F))) (k : D → ℤ) :
    ∃ a : (T : Set Places).unit F, ∀ w : D,
      Valued.v (algebraMap F (L(w.val)) a.val.val) = WithZero.exp (k w) := by
  obtain ⟨j, hj, -⟩ := picard_localization_exact F S T hST
  have ex (w : D) : ∃ u : (L(w.val))ˣ, Valued.v u.val = WithZero.exp (k w) := by
    obtain ⟨x, hx⟩ := w.val.valuedAdicCompletion_surjective F (WithZero.exp (k w))
    exact ⟨Units.mk0 x (fun hz ↦ WithZero.exp_ne_zero (hx.symm.trans (hz ▸ map_zero _))), hx⟩
  choose u hu using ex
  have h : (QuotientGroup.mk (fun w ↦ QuotientGroup.mk (u w)) :
      _ ⧸ (sUnitLocalClasses F T (T \ S)).range) = 1 := hj ((hPic.elim _ _).trans (map_one j).symm)
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp h
  refine ⟨a, fun w ↦ ?_⟩
  have hq := congrFun ha w
  change (QuotientGroup.mk _ : _ ⧸ _) = QuotientGroup.mk (u w) at hq
  have hv := HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
    (QuotientGroup.eq.mp hq)
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀] at hv
  exact ((inv_mul_eq_one₀ (by simp)).mp hv).trans (hu w)

/-- The two consecutive balls differ by the shell of their larger radius. -/
private theorem valuation_shell_step (z : Γ) (n : ℤ) :
    (if z ≤ WithZero.exp n then (1 : ℂ) else 0) -
      (if z ≤ WithZero.exp (n-1) then 1 else 0) = if z = WithZero.exp n then 1 else 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Ne.symm WithZero.exp_ne_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℤ, z = WithZero.exp m := ⟨z.log, (WithZero.exp_log hz).symm⟩
    simp only [WithZero.exp_le_exp, WithZero.exp_inj]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- Sample a local test once per valuation. After removing its constant value near zero,
only finitely many shells contribute and each shell is the difference of two balls. -/
private theorem sampled_local_test (w : Places) (s : Γ → L(w))
    (hs : ∀ z, Valued.v (s z) = z) (f : ℬᵥ(w)) :
    ∃ c : ℤ →₀ ℂ, ∀ z : Γ, f (Multiplicative.ofAdd (s z)) =
      ∑ n ∈ c.support, c n * (if z ≤ WithZero.exp n then 1 else 0) := by
  let φ (x : L(w)) := f (Multiplicative.ofAdd x)
  obtain ⟨hl, hc⟩ := (mem_finitePlaceSchwartz_iff F w φ).mp ⟨f, fun _ ↦ rfl⟩
  let ball (n : ℤ) (z : Γ) : ℂ := if z ≤ WithZero.exp n then 1 else 0
  let d (z : Γ) := φ (s z) - φ 0 * ball 0 z
  let C := (tsupport φ ∪ (O(w) : Set (L(w)))) \ ((O(w) : Set (L(w))) ∩ φ ⁻¹' {φ 0})
  have hC : IsCompact C := (hc.union (isCompact_iff_compactSpace.mpr
    (compactSpace_adicCompletionIntegers w))).diff
      ((Valued.isOpen_valuationSubring (L(w))).inter (hl.isOpen_fiber _))
  have h0 : (0 : L(w)) ∉ C := fun h ↦ h.2 ⟨zero_mem _, rfl⟩
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hfin : (range fun x : C ↦ Valued.v x.val).Finite := by
    apply IsLocallyConstant.range_finite
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
    exact continuous_subtype_val.continuousAt
      (Valued.locally_const ((Valuation.ne_zero_iff (Valued.v : Valuation (L(w)) Γ)).mpr fun hx ↦ h0 (hx ▸ x.property)))
  have hd (z : Γ) (hz : d z ≠ 0) : s z ∈ C := by
    have hb : s z ∈ O(w) ↔ z ≤ WithZero.exp (0 : ℤ) := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, hs, WithZero.exp_zero]
    by_cases h : s z ∈ O(w)
    · refine ⟨Or.inr h, fun ht ↦ hz ?_⟩
      change φ (s z) - φ 0 * (if z ≤ WithZero.exp 0 then 1 else 0) = 0
      rw [ite_eq_left (hb.mp h), mul_one, show φ (s z) = φ 0 from ht.2, sub_self]
    · refine ⟨Or.inl (subset_tsupport _ ?_), fun ht ↦ h ht.1⟩
      intro hzero
      exact hz (by simp only [d, ball, ite_eq_right (mt hb.mpr h), hzero, mul_zero, sub_zero])
  let M := Submodule.span ℂ (range ball)
  have hball (n : ℤ) : ball n ∈ M := Submodule.subset_span (mem_range_self n)
  have hdM : d ∈ M := by
    have hf : (support d).Finite := hfin.subset fun z hz ↦ ⟨⟨s z, hd z hz⟩, hs z⟩
    have hde : d = ∑ z ∈ hf.toFinset, d z • (fun y : Γ ↦ if y = z then (1 : ℂ) else 0) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      by_cases hy : y ∈ hf.toFinset
      · rw [ite_eq_left hy]
      · exact (notMem_support.mp (hf.mem_toFinset.not.mp hy)).trans (ite_eq_right hy).symm
    rw [hde]
    refine M.sum_mem fun z hz ↦ M.smul_mem _ ?_
    have hz' : z ≠ 0 := fun he ↦ h0 ((Valuation.zero_iff (Valued.v : Valuation (L(w)) Γ)).mp ((hs z).trans he) ▸
      hd z (hf.mem_toFinset.mp hz))
    have he : (fun y : Γ ↦ if y = z then (1 : ℂ) else 0) = ball z.log - ball (z.log - 1) := by
      funext y
      exact ((valuation_shell_step y z.log).trans (by rw [WithZero.exp_log hz'])).symm
    exact he ▸ M.sub_mem (hball _) (hball _)
  have hφ : (fun z ↦ φ (s z)) ∈ M := by
    have he : (fun z ↦ φ (s z)) = d + φ 0 • ball 0 := funext fun z ↦ (sub_add_cancel _ _).symm
    exact he ▸ M.add_mem hdM (M.smul_mem _ (hball _))
  obtain ⟨c, he⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hφ
  exact ⟨c, fun z ↦ (congrFun he z).symm.trans (by simp [Finsupp.sum, Finset.sum_apply, ball])⟩

/-- A rectangle of valuation balls times an old test is a principal translate of an
insertion, with the old coordinates of that translation absorbed into the old test. -/
private theorem relativeUnit_box (hST : S ⊆ T)
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F))) (k : D → ℤ) (f : B(S)) :
    ∃ b : B(T), q(T) b ∈ (sLocalThetaTransition (F := F) hST).range ∧
      ∀ x : SAdeleRing F T, b (Multiplicative.ofAdd x) =
        f (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
          ∏ w : D, (if Valued.v (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩) ≤
            WithZero.exp (k w) then 1 else 0) := by
  obtain ⟨a, ha⟩ := relativeUnit_choose_diagonal hST hPic k
  let δ (U : Finset Places) := Units.map (algebraMap F (SAdeleRing F U)).toMonoidHom a.val
  let f' := schwartzBruhatUnitTranslate (δ S)⁻¹ f
  let b := sAdeleSchwartzTransition F hST f'
  refine ⟨schwartzBruhatUnitTranslate (δ T) b, ⟨q(S) f', ?_⟩, fun x ↦ ?_⟩
  · have hd : (QuotientGroup.mk (δ T) : SIdeleQuotient F T) = 1 :=
      (sIdeleQuotient_mk_eq_one F T _).mpr ⟨Set.unitEquivUnitsInteger _ _ a, Units.ext rfl⟩
    have he := (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose_spec.2 (δ T) b
    rw [hd, map_one] at he
    have ht := LinearMap.congr_fun (sLocalThetaTransition_unique (F := F) hST).1 f'
    change q(T) b = q(T) (schwartzBruhatUnitTranslate (δ T) b) at he
    change (sLocalThetaTransition (F := F) hST) (q(S) f') = q(T) b at ht
    exact ht.trans he
  · let r : SAdeleRing F T →+* SAdeleRing F S := (RingHom.fst _ _).prod
      (RingHom.pi fun w : S ↦ (Pi.evalRingHom (fun v : T ↦ L(v.val))
        ⟨w.val, hST w.property⟩).comp (RingHom.snd _ _))
    let z := (δ T).inv * x
    have hold : (δ S).val * (z.1, fun w : S ↦ z.2 ⟨w.val, hST w.property⟩) =
        (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩) := by
      change (δ S).val * r z = r x
      rw [show r z = r (δ T).inv * r x from r.map_mul _ _,
        show r (δ T).inv = (δ S).inv from rfl, ← mul_assoc, Units.val_inv, one_mul]
    have hf : f' (Multiplicative.ofAdd (z.1, fun w : S ↦ z.2 ⟨w.val, hST w.property⟩)) =
        f (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) :=
      congrArg (fun y ↦ f (Multiplicative.ofAdd y)) hold
    have hc (w : D) : z.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩ ∈ O(w.val) ↔
        Valued.v (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩) ≤ WithZero.exp (k w) := by
      let v : T := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
      change Valued.v ((algebraMap F (L(w.val)) (↑a.val⁻¹ : F)) * x.2 v) ≤ 1 ↔ _
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_mul, map_inv₀, ha w, inv_mul_le_iff₀
        WithZero.exp_pos, mul_one]
    have hcond : (∀ w : T, w.val ∉ S → z.2 w ∈ O(w.val)) ↔
        ∀ w : D, Valued.v (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩) ≤ WithZero.exp (k w) :=
      ⟨fun h w ↦ (hc w).mp (h ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩ (Finset.mem_sdiff.mp w.property).2),
        fun h w hw ↦ (hc ⟨w.val, Finset.mem_sdiff.mpr ⟨w.property, hw⟩⟩).mpr
          (h ⟨w.val, Finset.mem_sdiff.mpr ⟨w.property, hw⟩⟩)⟩
    change b (Multiplicative.ofAdd z) = _
    rw [sAdeleSchwartzTransition_apply, hf, Fintype.prod_ite_zero, Finset.prod_const_one]
    exact (if_congr hcond rfl rfl).trans (by split_ifs <;> simp)

/-- Two elements of the same valuation are related by a local integral unit,
including the zero fiber. -/
private theorem integralUnit_of_valuation_eq (w : Places) (x y : L(w))
    (h : Valued.v y = Valued.v x) :
    ∃ u : (L(w))ˣ, u ∈ U(w) ∧ u.val * x = y := by
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := (Valuation.zero_iff _).mp (h.trans (map_zero _))
    exact ⟨1, one_mem _, by simp [hy]⟩
  · have hy : y ≠ 0 := fun hy ↦ hx ((Valuation.zero_iff _).mp (h.symm.trans (hy ▸ map_zero _)))
    let u := Units.mk0 y hy / Units.mk0 x hx
    refine ⟨u, HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr ?_,
      div_mul_cancel₀ _ hx⟩
    change Valued.v (y / x) = 1
    rw [map_div₀, h, div_self ((Valuation.ne_zero_iff _).mpr hx)]

/-- Choose an element of each relative-unit orbit having prescribed samples in its
new coordinates. Multiplication by the selected unit fixes the old coordinates. -/
private theorem relativeUnit_sample (hST : S ⊆ T) (s : ∀ w : Places, Γ → L(w))
    (hs : ∀ w z, Valued.v (s w z) = z) (x : SAdeleRing F T) :
    ∃ g : H, let y := g.val.val * x
      (y.1, fun w : S ↦ y.2 ⟨w.val, hST w.property⟩) =
        (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩) ∧
      ∀ w : D, let v : T := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
        y.2 v = s w.val (Valued.v (x.2 v)) := by
  choose u hu hux using fun w : T ↦ integralUnit_of_valuation_eq w.val (x.2 w) _
    (hs w.val (Valued.v (x.2 w)))
  let t (w : T) : (L(w.val))ˣ := if w.val ∈ S then 1 else u w
  let g : (SAdeleRing F T)ˣ :=
    (ContinuousMulEquiv.prodUnits _ _).symm ((1 : (InfiniteAdeleRing F)ˣ),
      (ContinuousMulEquiv.piUnits (M := fun w : T ↦ L(w.val))).symm t)
  have hold (w : T) (hw : w.val ∈ S) : g.val.2 w = 1 :=
    congrArg Units.val (ite_eq_left (t := 1) (e := u w) hw)
  have hnew (w : T) (hw : w.val ∉ S) : t w = u w := ite_eq_right hw
  have hg : g ∈ H := (mem_relativeIntegralIdeleUnits_iff g).mpr ⟨rfl, hold, fun w hw ↦ by
    have ht : t w ∈ U(w.val) := hnew w hw ▸ hu w
    exact ht⟩
  refine ⟨⟨g, hg⟩, Prod.ext (one_mul _) (funext fun w ↦ ?_), fun w ↦ ?_⟩
  · exact (congrArg (· * _) (hold ⟨w.val, hST w.property⟩ w.property)).trans (one_mul _)
  · let v : T := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
    change (t v).val * x.2 v = _
    rw [hnew v (Finset.mem_sdiff.mp w.property).2]
    exact hux v

/-- Expand a product of finite sums of ball indicators in the function space. -/
private theorem sampled_product_mem {I X : Type*} [Fintype I] (M : Submodule ℂ (X → ℂ))
    (a : X → ℂ) (b : I → X → ℂ) (B : I → ℤ → X → ℂ)
    (hb : ∀ i, ∃ c : ℤ →₀ ℂ, ∀ x, b i x = ∑ n ∈ c.support, c n * B i n x)
    (hB : ∀ n : I → ℤ, (fun x ↦ a x * ∏ i, B i (n i) x) ∈ M) :
    (fun x ↦ a x * ∏ i, b i x) ∈ M := by
  classical
  choose c hc using hb
  let P := Fintype.piFinset fun i ↦ (c i).support
  have h := M.sum_mem (t := P) fun n _ ↦ M.smul_mem (∏ i, c i (n i)) (hB n)
  refine (show (∑ n ∈ P, (∏ i, c i (n i)) • (fun x ↦ a x * ∏ i, B i (n i) x)) =
      (fun x ↦ a x * ∏ i, b i x) from ?_) ▸ h
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, Finset.prod_univ_sum, Finset.mul_sum,
    Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- The sampled values of any test belong to the function space generated by boxes.
Use the algebraic tensor decomposition first on the old and new places, then at each new place. -/
private theorem relativeUnit_sampled_mem (hST : S ⊆ T) (s : ∀ w : Places, Γ → L(w))
    (hs : ∀ w z, Valued.v (s w z) = z) (y : SAdeleRing F T → SAdeleRing F T)
    (hold : ∀ x, ((y x).1, fun w : S ↦ (y x).2 ⟨w.val, hST w.property⟩) =
      (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩))
    (hnew : ∀ x (w : D), let v : T := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
      (y x).2 v = s w.val (Valued.v (x.2 v)))
    (M : Submodule ℂ (SAdeleRing F T → ℂ))
    (hbox : ∀ (f : B(S)) (k : D → ℤ),
      (fun x : SAdeleRing F T ↦ f (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
        ∏ w : D, (if Valued.v (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩) ≤
          WithZero.exp (k w) then 1 else 0)) ∈ M)
    (f : B(T)) : (fun x ↦ f (Multiplicative.ofAdd (y x))) ∈ M := by
  let ev : B(T) →ₗ[ℂ] (SAdeleRing F T → ℂ) :=
    { toFun := fun f x ↦ f (Multiplicative.ofAdd (y x)), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  refine relativeUnit_pure_induction hST (M.comap ev) (fun a φ b hb ↦ ?_) f
  let j (w : D) : T := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
  let old (x : SAdeleRing F T) := a (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩))
  let v (w : D) (x : SAdeleRing F T) := Valued.v (x.2 (j w))
  let tail (w : D) (x : SAdeleRing F T) := φ w (Multiplicative.ofAdd (s w.val (v w x)))
  let ball (w : D) (n : ℤ) (x : SAdeleRing F T) : ℂ := if v w x ≤ WithZero.exp n then 1 else 0
  have heq : ev b = (fun x ↦ old x * ∏ w, tail w x) := by
    funext x
    change b (Multiplicative.ofAdd (y x)) = _
    rw [hb, hold x]
    exact congrArg (old x * ·) (Finset.prod_congr rfl fun w _ ↦
      congrArg (fun z ↦ φ w (Multiplicative.ofAdd z)) (hnew x w))
  change ev b ∈ M
  rw [heq]
  refine sampled_product_mem M old tail ball (fun w ↦ ?_) (hbox a)
  obtain ⟨c, hc⟩ := sampled_local_test w.val (s w.val) (hs w.val) (φ w)
  exact ⟨c, fun x ↦ hc (v w x)⟩

/-- A test fixed by the relative units descends in the theta quotient. -/
private theorem relativeUnit_descent (hST : S ⊆ T)
    (hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F))) (f : B(T))
    (hf : ∀ g : H, schwartzBruhatUnitTranslate g.val f = f) :
    q(T) f ∈ (sLocalThetaTransition (F := F) hST).range := by
  let s (w : Places) := Function.surjInv (w.valuedAdicCompletion_surjective F)
  have hs (w : Places) (z : Γ) : Valued.v (s w z) = z :=
    Function.rightInverse_surjInv _ _
  choose g hg using relativeUnit_sample hST s hs
  let y (x : SAdeleRing F T) := (g x).val.val * x
  let ev : B(T) →ₗ[ℂ] (SAdeleRing F T → ℂ) :=
    { toFun := fun b x ↦ b (Multiplicative.ofAdd x), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let M := (((sLocalThetaTransition (F := F) hST).range).comap q(T)).map ev
  have hmem := relativeUnit_sampled_mem hST s hs y (fun x ↦ (hg x).1)
    (fun x ↦ (hg x).2) M (fun a k ↦ ?_) f
  · have hfix : (fun x ↦ f (Multiplicative.ofAdd (y x))) = ev f := funext fun x ↦
      congrArg (fun b : B(T) ↦ b (Multiplicative.ofAdd x)) (hf (g x)⁻¹)
    obtain ⟨b, hb, hbf⟩ := hfix ▸ hmem
    have he : b = f := SchwartzBruhat.ext fun x ↦ congrFun hbf x.toAdd
    exact he ▸ hb
  · obtain ⟨b, hb, hval⟩ := relativeUnit_box hST hPic k a
    exact ⟨b, hb, funext hval⟩

/-- Relative-unit equivariance of the transition on arbitrary quotient classes. -/
private theorem relativeUnit_fixes_transition (hST : S ⊆ T) (y : Θₛ(S)) (g : H) :
    let ρ := (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose
    ρ (QuotientGroup.mk g.val) (sLocalThetaTransition hST y) = sLocalThetaTransition hST y := by
  obtain ⟨a, ha, hg⟩ := g.property
  obtain ⟨u, rfl⟩ := ha.1
  obtain ⟨f, rfl⟩ := (LinearMap.ker (sLocalAdelicTheta F S)).mkQ_surjective y
  let z := integralIdeleInsertion F S u
  have hS : Units.map (adeleProjection F S).toMonoidHom z = 1 := ha.2
  have he := sLocalThetaTransition_equivariant hST u f
  have htrans : schwartzBruhatUnitTranslate (1 : (SAdeleRing F S)ˣ) f = f :=
    DFunLike.congr_fun (map_one (unitTranslateEnd (R := SAdeleRing F S))) f
  dsimp only at he
  rw [hS, htrans, hg] at he
  have ht := LinearMap.congr_fun (sLocalThetaTransition_unique (F := F) hST).1 f
  have hρ := (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose_spec.2 g.val
    (sAdeleSchwartzTransition F hST f)
  change (sLocalThetaTransition (F := F) hST) (q(S) f) = q(T) (sAdeleSchwartzTransition F hST f) at ht
  rw [ht]
  exact hρ.trans (he.symm.trans ht)

end TransitionInvariants

/-- Paper: Theorem 5.1.2.1(1), p. 244.
When the S-integers have trivial Picard group, the range of the transition is the fixed
subspace for the relative integral units in the T-local theta quotient of (4.1.1.3). -/
theorem sLocalThetaTransition_range_eq_invariants (hST : S ⊂ T)
    (_hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F))) :
    let ρ := (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose
    Set.range (sLocalThetaTransition (F := F) hST.le) =
      {x : Θₛ(T) | ∀ g : relativeIntegralIdeleUnits F S T,
        ρ (QuotientGroup.mk g.val) x = x} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    exact relativeUnit_fixes_transition hST.le y g
  · intro hx
    obtain ⟨f, rfl⟩ := (LinearMap.ker (sLocalAdelicTheta F T)).mkQ_surjective x
    let q := (LinearMap.ker (sLocalAdelicTheta F T)).mkQ
    let r := (unitTranslateEnd (R := SAdeleRing F T)).comp (relativeIntegralIdeleUnits F S T).subtype
    have h (g : relativeIntegralIdeleUnits F S T) : q (r g f) = q f :=
      ((existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose_spec.2 g.val f).symm.trans (hx g)
    obtain ⟨a, ha, hfix⟩ := fixedLift_of_finite_orbit r q f
      (relativeUnit_finite_orbit hST.le f) h
    exact ha ▸ relativeUnit_descent hST.le _hPic a hfix

private theorem sLocalThetaToGlobal_range_eq_invariants_intertwine
    (g : IdeleGroup (𝓞 F) F) (hg : g ∈ (integralIdeleInsertion F T).range) (y : Θₛ(T)) :
    let ρ := (existsUnique_globalThetaAction (F := F)).exists.choose
    let ρT := (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose
    sLocalThetaToGlobal F T
        (ρT (QuotientGroup.mk (Units.map (adeleProjection F T).toMonoidHom g)) y) =
      ρ (QuotientGroup.mk g) (sLocalThetaToGlobal F T y) := by
  obtain ⟨u, rfl⟩ := hg
  refine Submodule.Quotient.induction_on (LinearMap.ker (sLocalAdelicTheta F T)) y ?_
  intro f
  let g := integralIdeleInsertion F T u
  have hT := (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose_spec.2
    (Units.map (adeleProjection F T).toMonoidHom g) f
  have hF := (existsUnique_globalThetaAction (F := F)).exists.choose_spec.2 g
    (sAdeleSchwartzToGlobal F T f)
  have h₁ := congrArg (sLocalThetaToGlobal F T) hT
  have h₂ := sLocalThetaToGlobal_equivariant (F := F) (S := T) u f
  have h₃ := congrArg ((existsUnique_globalThetaAction (F := F)).exists.choose (QuotientGroup.mk g))
    (sLocalThetaToGlobal_mk (F := F) (S := T) f)
  with_reducible exact h₁.trans (h₂.trans (h₃.trans hF).symm)

private theorem sLocalThetaToGlobal_range_eq_invariants_one {G V : Type*} [Group G]
    {N : Subgroup G} [N.Normal] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (ρ : G ⧸ N →* (V →L[ℂ] V)) {g : G} (hg : g = 1) (v : V) :
    ρ (QuotientGroup.mk g) v = v := by
  subst g
  rw [QuotientGroup.mk_one, map_one]
  rfl

private theorem sLocalThetaToGlobal_range_eq_invariants_comp_apply
    (hST : S ⊆ T) (y : Θₛ(S)) :
    sLocalThetaToGlobal F T (sLocalThetaTransition hST y) = sLocalThetaToGlobal F S y :=
  LinearMap.congr_fun (sLocalThetaToGlobal_comp (F := F) hST) y

private theorem sLocalThetaToGlobal_range_eq_invariants_stage (x : Θ𝔽) :
    ∃ (T : Finset Places), S ⊆ T ∧ ∃ z : Θₛ(T), sLocalThetaToGlobal F T z = x := by
  have he := sLocalThetaToGlobal_exhaustive (F := F) x
  rcases he with ⟨U, y, hy⟩
  classical
  have hUT : U ⊆ S ∪ U := Finset.subset_union_right
  have hz := sLocalThetaToGlobal_range_eq_invariants_comp_apply (F := F) hUT y
  with_reducible exact ⟨S ∪ U, Finset.subset_union_left, sLocalThetaTransition (F := F) hUT y,
    hz.trans hy⟩

/-- Paper: Theorem 5.1.2.1(2), p. 244.
When the S-integers have trivial Picard group, the range of the global insertion is the fixed
subspace for the complementary integral units in the global theta quotient of (4.1.1.3). -/
theorem sLocalThetaToGlobal_range_eq_invariants
    (_hPic : Subsingleton (CommRing.Pic ((S : Set Places).integer F))) :
    let ρ := (existsUnique_globalThetaAction (F := F)).exists.choose
    Set.range (sLocalThetaToGlobal F S) =
      {x : Θ𝔽 | ∀ g : outsideIntegralIdeleUnits F S, ρ (QuotientGroup.mk g.val) x = x} := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩ g
    -- On the S-stage the projection of every complementary unit is one.
    have h := sLocalThetaToGlobal_range_eq_invariants_intertwine (F := F) (T := S)
      g.val g.property.1 y
    have hp : Units.map (adeleProjection F S).toMonoidHom g.val = 1 := g.property.2
    have hid := sLocalThetaToGlobal_range_eq_invariants_one
      (existsUnique_sLocalThetaAction (F := F) (S := S)).exists.choose hp y
    have h₂ := congrArg (sLocalThetaToGlobal F S) hid
    with_reducible exact h.symm.trans h₂
  · intro hx
    -- Take a finite stage containing S and representing the fixed global class.
    have he := sLocalThetaToGlobal_range_eq_invariants_stage (F := F) (S := S) x
    rcases he with ⟨T, hST, z, hz⟩
    by_cases heq : T = S
    · have hy : x ∈ Set.range (sLocalThetaToGlobal F T) := ⟨z, hz⟩
      exact (congrArg (fun V ↦ x ∈ Set.range (sLocalThetaToGlobal F V)) heq).mp hy
    · have hlt : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hST, Ne.symm heq⟩
      -- Lift each relative unit to a complementary unit and use injectivity at T.
      have hfixed : ∀ k : relativeIntegralIdeleUnits F S T,
          (existsUnique_sLocalThetaAction (F := F) (S := T)).exists.choose
            (QuotientGroup.mk k.val) z = z := by
        rintro ⟨k, g, hg, rfl⟩
        apply (sLocalThetaToGlobal_isEmbedding (F := F) (S := T)).injective
        have hgT : g ∈ (integralIdeleInsertion F T).range :=
          (integralIdeleInsertion_exhaustive F).1 hST hg.1
        have hi := sLocalThetaToGlobal_range_eq_invariants_intertwine (F := F) (T := T) g hgT z
        have ha := congrArg
          ((existsUnique_globalThetaAction (F := F)).exists.choose (QuotientGroup.mk g)) hz
        have hgx := hx ⟨g, hg⟩
        with_reducible exact hi.trans (ha.trans (hgx.trans hz.symm))
      have hr := Set.ext_iff.mp (sLocalThetaTransition_range_eq_invariants (F := F) hlt _hPic) z
      have hmem := hr.mpr (Set.mem_ofPred.mpr hfixed)
      rcases hmem with ⟨w, hw⟩
      have h := sLocalThetaToGlobal_range_eq_invariants_comp_apply (F := F) hlt.le w
      have h' := congrArg (sLocalThetaToGlobal F T) hw
      with_reducible exact Set.mem_range.mpr ⟨w, h.symm.trans (h'.trans hz)⟩

end Ranges

section UnitRepresentation

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

local notation "translate" => fun (g : Rˣ) ↦
  ((LinearMap.funLeft ℂ ℂ (fun x : Multiplicative R ↦
    Multiplicative.ofAdd ((g⁻¹ : Rˣ).val * x.toAdd))).comp
    (schwartzBruhatSubmodule (Multiplicative R)).subtype).codRestrict
      (schwartzBruhatSubmodule (Multiplicative R)) (schwartzBruhat_unitTranslate_mem g)

/-- Paper: Remark 5.1.2.3, p. 244.
The identity unit acts by the identity on the additive Schwartz–Bruhat space. -/
theorem schwartzBruhatUnitRepresentation_map_one :
    translate (1 : Rˣ) = (1 : Module.End ℂ ℬ(R)) := by
  refine LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ ?_)
  simp
  rfl

/-- Paper: Remark 5.1.2.3, p. 244.
Pullback by the inverse of a product agrees with the composition of the two translations. -/
theorem schwartzBruhatUnitRepresentation_map_mul (g h : Rˣ) :
    translate (g * h) = (translate g : Module.End ℂ ℬ(R)) * translate h := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change f.val (Multiplicative.ofAdd (((g * h)⁻¹ : Rˣ).val * x.toAdd)) =
    f.val (Multiplicative.ofAdd ((h⁻¹ : Rˣ).val * ((g⁻¹ : Rˣ).val * x.toAdd)))
  rw [mul_inv_rev, Units.val_mul, mul_assoc]

/-- Paper: Remark 5.1.2.3, p. 244.
The inverse-multiplication pullback action on additive Schwartz–Bruhat functions,
bundled as a complex linear representation of the unit group. -/
def schwartzBruhatUnitRepresentation : Representation ℂ Rˣ ℬ(R) where
  toFun := translate
  map_one' := schwartzBruhatUnitRepresentation_map_one
  map_mul' := schwartzBruhatUnitRepresentation_map_mul

/-- Paper: Remark 5.1.2.3, p. 244.
The bundled representation acts by the existing left-translation operator. -/
theorem schwartzBruhatUnitRepresentation_apply (g : Rˣ) (f : ℬ(R)) :
    schwartzBruhatUnitRepresentation (R := R) g f = schwartzBruhatUnitTranslate g f := by
  rfl

end UnitRepresentation

local notation "ρ(" w ")" =>
  (schwartzBruhatUnitRepresentation (R := L(w))).comp
    (Subgroup.subtype (U(w)))

section Laurent

open scoped ENNReal in
/-- Point evaluation is continuous in the Schwartz–Bruhat topology since its
norm is bounded on each stage by the zeroth Schwartz seminorm. -/
private theorem schwartzBruhat_eval_continuous {G : Type*} [CommGroup G] [TopologicalSpace G]
    (x : G) : Continuous (fun f : SchwartzBruhat G ↦ f x) := by
  classical
  let L : SchwartzBruhat G →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (schwartzBruhatSubmodule G).subtype
  let p := (normSeminorm ℂ ℂ).comp L
  have hstage (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient) :
      Continuous (p ∘ schwartzBruhatStageInclusion a e) := by
    let _ := e.finiteGroup
    let q : Seminorm ℂ (SchwartzBruhatStage e) := elementarySchwartzSeminorm (0, 0, 0, 0)
    have hq : Continuous q := elementarySchwartz_withSeminorms.continuous_seminorm (0, 0, 0, 0)
    change Continuous (p.comp (schwartzBruhatStageInclusion a e))
    refine Seminorm.continuous_of_le hq ?_
    intro f
    change ‖schwartzBruhatStageRealization a e f x‖ ≤ q f
    rw [schwartzBruhatStageRealization_apply]
    split_ifs with hx
    · let y := Multiplicative.toAdd (e.equiv (QuotientGroup.mk ⟨x, hx⟩))
      change (‖f y‖₊ : ℝ≥0∞).toReal ≤ (elementarySchwartzBound f.val (0, 0, 0, 0)).toReal
      refine ENNReal.toReal_mono (f.property.2 (0, 0, 0, 0)).ne ?_
      rw [elementarySchwartzBound_zero]
      exact le_iSup (fun z ↦ (‖f z‖₊ : ℝ≥0∞)) y
    · simpa only [norm_zero] using apply_nonneg q f
  exact (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp L fun _ ↦
    (withGeneratingSeminorms_spec _ Subtype.val).continuous_seminorm ⟨p, hstage⟩

private theorem unitInvariants_isClosed {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (H : Subgroup Rˣ) :
    IsClosed (SetLike.coe (Representation.invariants
      ((schwartzBruhatUnitRepresentation (R := R)).comp H.subtype)) : Set ℬ(R)) := by
  have : (SetLike.coe (Representation.invariants
      ((schwartzBruhatUnitRepresentation (R := R)).comp H.subtype)) : Set ℬ(R)) =
      ⋂ g : H, ⋂ x : R, {f | f (Multiplicative.ofAdd (((g⁻¹ : H) : Rˣ).val * x)) =
        f (Multiplicative.ofAdd x)} := by
    ext f
    simp only [SetLike.mem_coe, Representation.mem_invariants, Set.mem_iInter, Set.mem_setOf_eq]
    refine forall_congr' fun g ↦ ?_
    constructor
    · intro h x
      exact congrArg (fun φ : ℬ(R) ↦ φ.val (Multiplicative.ofAdd x)) h
    · intro h
      exact Subtype.ext (funext fun x ↦ h x.toAdd)
  rw [this]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun x ↦
    isClosed_eq (schwartzBruhat_eval_continuous (Multiplicative.ofAdd _))
      (schwartzBruhat_eval_continuous (Multiplicative.ofAdd _))

open Classical in
/-- Paper: Lemma 5.1.2.2(1), p. 244.
The monomial of exponent n corresponds to the indicator of the integral ball
scaled by the n-th power of the uniformizer. -/
def finitePlaceBallIndicator (w : Places) (π : (L(w))ˣ) (n : ℤ)
    (x : L(w)) : ℂ :=
  (O(w) : Set L(w)).indicator (fun _ ↦ (1 : ℂ)) ((π ^ (-n)).val * x)

/-- Paper: Lemma 5.1.2.2(1), p. 244.
The translated ball contains the m-th uniformizer power exactly when m is at least its
defining exponent n. -/
theorem finitePlaceBallIndicator_at_power (w : Places) (π : (L(w))ˣ)
    (_hπ : Valuation.IsUniformizer
      (Valued.v : Valuation (L(w)) (WithZero (Multiplicative ℤ))) π.val)
    (m n : ℤ) :
    finitePlaceBallIndicator w π n (π ^ m).val = (if n ≤ m then 1 else 0) := by
  have hv : Valued.v (π.val) = (WithZero.exp (-1 : ℤ)) := _hπ.trans
    (congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (w.valuedAdicCompletion_surjective F)))
  have h1 : (π ^ (-n)).val * (π ^ m).val = ((π ^ (m - n)).val) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  have h2 : Valued.v ((π ^ (m - n)).val) = WithZero.exp (-(m - n)) := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hv, ← WithZero.exp_zsmul]; simp
  unfold finitePlaceBallIndicator
  rw [h1]
  by_cases h : n ≤ m
  · rw [if_pos h, Set.indicator_of_mem]
    show _ ∈ O(w)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, h2]
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  · rw [if_neg h, Set.indicator_of_notMem]
    show _ ∉ O(w)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, h2]
    rw [not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega


private theorem finitePlaceSchwartz_invariants_laurent_free_tele (g : ℤ → ℂ) (A B : ℤ) (hA : ∀ m < A, g m = 0)
    (hB : ∀ m, B ≤ m → g m = g B) (m : ℤ) :
    ∑ n ∈ Finset.Icc A B, (g n - g (n - 1)) * (if n ≤ m then 1 else 0) = g m := by
  have hlow : ∀ m < A,
      ∑ n ∈ Finset.Icc A B, (g n - g (n - 1)) * (if n ≤ m then 1 else 0) = g m := by
    intro m hm
    rw [hA m hm]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [ite_eq_right (by omega), mul_zero]
  have hstep : ∀ m : ℤ,
      ∑ n ∈ Finset.Icc A B, (g n - g (n - 1)) * (if n ≤ m + 1 then 1 else 0) =
        ∑ n ∈ Finset.Icc A B, (g n - g (n - 1)) * (if n ≤ m then 1 else 0) +
          (if m + 1 ∈ Finset.Icc A B then g (m + 1) - g (m + 1 - 1) else 0) := by
    intro m
    rw [← Finset.sum_ite_eq' (Finset.Icc A B) (m + 1) (fun n ↦ g n - g (n - 1)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> first | (exfalso; omega) | ring1
  rcases lt_or_ge m A with hm | hm
  · exact hlow m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = A - 1 + (k + 1) := ⟨(m - A).toNat, by omega⟩
  induction k with
  | zero =>
    rw [show A - 1 + ((0 : ℕ) + 1 : ℤ) = A - 1 + 1 by push_cast; ring, hstep,
      hlow (A - 1) (by omega), sub_add_cancel]
    rcases le_or_gt A B with hAB | hAB
    · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩), hA (A - 1) (by omega)]
      ring
    · rw [ite_eq_right (by rw [Finset.mem_Icc]; omega), add_zero,
        hB _ (by omega), hB A (by omega)]
  | succ k ih =>
    have e : A - 1 + (((k + 1 : ℕ) : ℤ) + 1) = (A - 1 + ((k : ℤ) + 1)) + 1 := by push_cast; ring
    rw [e, hstep, ih (by omega)]
    by_cases hmem : A - 1 + ((k : ℤ) + 1) + 1 ∈ Finset.Icc A B
    · rw [ite_eq_left hmem]; ring_nf
    · rw [ite_eq_right hmem, add_zero]
      rw [Finset.mem_Icc] at hmem
      rw [hB (A - 1 + ((k : ℤ) + 1)) (by omega), hB (A - 1 + ((k : ℤ) + 1) + 1) (by omega)]


open Classical in
private theorem finitePlaceSchwartz_invariants_laurent_free_ball_mem (w : Places) (π : (L(w))ˣ) (n : ℤ) :
    ∃ g : ℬᵥ(w), ∀ x, g (Multiplicative.ofAdd x) = finitePlaceBallIndicator w π n x := by
  have hc : IsCompact (O(w) : Set L(w)) :=
    isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers w)
  have hO : IsClopen (O(w) : Set L(w)) :=
    ⟨hc.isClosed, Valued.isOpen_valuationSubring _⟩
  refine (mem_finitePlaceSchwartz_iff F w _).mpr ⟨?_, ?_⟩
  · have h : IsLocallyConstant ((O(w) : Set L(w)).indicator (1 : L(w) → ℂ)) := by
      rw [← LocallyConstant.coe_charFn ℂ hO]
      exact (LocallyConstant.charFn ℂ hO).isLocallyConstant
    exact h.comp_continuous (continuous_const_mul (π ^ (-n)).val)
  · refine HasCompactSupport.intro (hc.image (continuous_const_mul (π ^ n).val)) fun x hx ↦ ?_
    unfold finitePlaceBallIndicator
    refine Set.indicator_of_notMem (fun h ↦ hx ⟨_, h, ?_⟩) _
    show (π ^ n).val * ((π ^ (-n)).val * x) = x
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_mul]

private theorem finitePlaceSchwartz_invariants_laurent_free_ball_invariant (w : Places) (π : (L(w))ˣ) (a : ℤ) (x t u : L(w))
    (htu : t*u = 1) (ht : t ∈ O(w)) (hu : u ∈ O(w)) :
    finitePlaceBallIndicator w π a (t*x) = finitePlaceBallIndicator w π a x := by
  classical
  let v := (π ^ (-a)).val * x
  have he : (π ^ (-a)).val * (t*x) = t*v := by dsimp [v]; ring
  have h : t*v ∈ O(w) ↔ v ∈ O(w) := by
    refine ⟨fun hv ↦ ?_, fun hv ↦ mul_mem ht hv⟩
    have h' : (t*v)*u ∈ O(w) := mul_mem hv hu
    rwa [mul_right_comm, htu, one_mul] at h'
  unfold finitePlaceBallIndicator
  rw [he]; by_cases hv : v ∈ O(w)
  · exact (Set.indicator_of_mem (h.mpr hv) _).trans (Set.indicator_of_mem hv (fun _ ↦ (1 : ℂ))).symm
  · exact (Set.indicator_of_notMem (mt h.mp hv) _).trans (Set.indicator_of_notMem hv _).symm

private theorem finitePlaceSchwartz_invariants_laurent_free_ball_inv (w : Places) (π : (L(w))ˣ) (n : ℤ) (b : ℬᵥ(w))
    (hb : ∀ x, b (Multiplicative.ofAdd x) = finitePlaceBallIndicator w π n x) :
    b ∈ Representation.invariants (ρ(w)) := by
  rw [Representation.mem_invariants]
  intro g
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, schwartzBruhatUnitRepresentation_apply]
  refine Subtype.ext (funext fun x ↦ ?_)
  change schwartzBruhatUnitTranslate g.val b (Multiplicative.ofAdd x.toAdd) = b (Multiplicative.ofAdd x.toAdd)
  rw [schwartzBruhatUnitTranslate_apply, hb, hb]
  have hg := g.property
  rw [Submonoid.mem_units_iff] at hg
  exact finitePlaceSchwartz_invariants_laurent_free_ball_invariant w π n _ _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) hg.2 hg.1

open Classical in
private theorem finitePlaceSchwartz_invariants_laurent_free_pow_zero (w : Places) (π : (L(w))ˣ)
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (L(w)) (WithZero (Multiplicative ℤ))) π.val) :
    Filter.Tendsto (fun n : ℕ ↦ π.val ^ n) Filter.atTop (𝓝 0) := by
  apply Valued.tendsto_zero_pow_of_le_exp_neg_one
  exact (hπ.trans (congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (w.valuedAdicCompletion_surjective F)))).le

private theorem finitePlaceSchwartz_invariants_laurent_free_lower {K : Type*} [NormedField K] (p : Kˣ)
    (hp : Filter.Tendsto (fun n : ℕ ↦ p.val ^ n) Filter.atTop (𝓝 0)) {s : Set K} (hs : IsCompact s) :
    ∃ l : ℤ, ∀ m : ℤ, (p ^ m).val ∈ s → l ≤ m := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs.isBounded
  have hn := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp
  have hpos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hpos).mpr hn)).eventually_gt_atTop r)
  refine ⟨-(N : ℤ),fun m hm ↦ ?_⟩
  by_contra! hh
  let n := (-m).toNat
  have he : m = -(n : ℤ) := by dsimp [n]; omega
  have hnN : n ≥ N := by omega
  have hle := Metric.mem_closedBall.mp (hr hm)
  rw [dist_zero_right, Units.val_zpow_eq_zpow_val,he,zpow_neg,zpow_natCast,norm_inv,norm_pow,← inv_pow] at hle
  exact (hN n hnN).not_ge hle

open Classical in
private theorem finitePlaceSchwartz_invariants_laurent_free_orbit (w : Places) (π : (L(w))ˣ)
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (L(w)) (WithZero (Multiplicative ℤ))) π.val)
    {y : L(w)} (hy : y ≠ 0) : ∃ (u : (L(w))ˣ) (m : ℤ), u.val ∈ O(w) ∧ (u⁻¹).val ∈ O(w) ∧
      y = u.val * (π ^ m).val := by
  let v : Valuation (L(w)) (WithZero (Multiplicative ℤ)) := Valued.v
  have hp : v π.val = WithZero.exp (-1 : ℤ) := hπ.trans
    (congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (w.valuedAdicCompletion_surjective F)))
  let m := -(v y).log
  have hpow : v (π ^ m).val = v y := by
    rw [Units.val_zpow_eq_zpow_val,map_zpow₀,hp,← WithZero.exp_zsmul]
    simpa [m] using WithZero.exp_log ((map_ne_zero v).mpr hy)
  let u := Units.mk0 y hy / π ^ m
  have hv : v u.val = 1 := by rw [show u.val = y / (π ^ m).val from Units.val_div_eq_div_val _ _,map_div₀,hpow,div_self ((map_ne_zero v).mpr hy)]
  refine ⟨u,m,(HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr hv.le,?_,?_⟩
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]; rw [Units.val_inv_eq_inv_val,map_inv₀,show Valued.v u.val = 1 from hv,inv_one]
  · exact (congrArg Units.val (div_mul_cancel (Units.mk0 y hy) (π ^ m))).symm

/-- Paper: Lemma 5.1.2.2(1)(1), p. 244.
The integer-unit invariants form a free Laurent module on the integer-ball indicator.
Deviation: A complex linear equivalence spells out the Laurent action by the generator
and the image of the free generator, without installing an extra module instance. -/
theorem finitePlaceSchwartz_invariants_laurent_free (w : Places)
    (π : (L(w))ˣ)
    (_hπ : Valuation.IsUniformizer
      (Valued.v : Valuation (L(w)) (WithZero (Multiplicative ℤ))) π.val) :
    ∃ e : LaurentPolynomial ℂ ≃ₗ[ℂ] (Representation.invariants (ρ(w))),
      (∀ x, (e 1).val (Multiplicative.ofAdd x) = finitePlaceBallIndicator w π 0 x) ∧
      ∀ P, (e (LaurentPolynomial.T 1 * P)).val =
        schwartzBruhatUnitTranslate π (e P).val := by
  classical
  choose b hb using finitePlaceSchwartz_invariants_laurent_free_ball_mem w π
  let S := Representation.invariants (ρ(w))
  let v : ℤ → S := fun n ↦ ⟨b n, finitePlaceSchwartz_invariants_laurent_free_ball_inv w π n (b n) (hb n)⟩
  have hev : ∀ (s : Finset ℤ) (c : ℤ → ℂ) (x : L(w)),
      ((∑ n ∈ s, c n • v n : S) : ℬᵥ(w)) (Multiplicative.ofAdd x) =
        ∑ n ∈ s, c n * finitePlaceBallIndicator w π n x := by
    intro s c x
    let ev : S →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ (f : ℬᵥ(w)) (Multiplicative.ofAdd x)
        map_add' := fun f g ↦ rfl
        map_smul' := fun c f ↦ rfl }
    change ev (∑ n ∈ s, c n • v n) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg (c n * ·) (hb n x)
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c hs i hi
    have hz : ∀ m : ℤ, ∑ n ∈ s, c n * (if n ≤ m then 1 else 0) = 0 := by
      intro m
      have h := congrArg (fun f : S ↦ (f : ℬᵥ(w)) (Multiplicative.ofAdd (π ^ m).val)) hs
      simp only at h
      rw [hev] at h
      simp only [finitePlaceBallIndicator_at_power w π _hπ] at h
      exact h
    calc c i = ∑ n ∈ s, c n * ((if n ≤ i then 1 else 0) - (if n ≤ i - 1 then 1 else 0)) := by
          rw [Finset.sum_eq_single i]
          · rw [ite_eq_left le_rfl, ite_eq_right (by omega)]; ring
          · intro n _ hne
            rw [show ((if n ≤ i then (1 : ℂ) else 0) - if n ≤ i - 1 then 1 else 0) = 0 by
              split_ifs <;> first | (exfalso; omega) | ring1]
            ring
          · intro h; exact absurd hi h
      _ = 0 := by simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro f -
    let φ : L(w) → ℂ := fun y ↦ (f : ℬᵥ(w)) (Multiplicative.ofAdd y)
    have hfinv : ∀ (u : (L(w))ˣ), u.val ∈ O(w) → (u⁻¹).val ∈ O(w) → ∀ y,
        φ (u.val * y) = φ y := by
      intro u hu hu' y
      have hU : u⁻¹ ∈ U(w) := by
        rw [Submonoid.mem_units_iff]
        exact ⟨hu', by rw [inv_inv]; exact hu⟩
      have h := (Representation.mem_invariants _ _).mp f.property ⟨u⁻¹, hU⟩
      have h2 := congrArg (fun g : ℬᵥ(w) ↦ g (Multiplicative.ofAdd y)) h
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
        schwartzBruhatUnitRepresentation_apply] at h2
      rw [schwartzBruhatUnitTranslate_apply, inv_inv] at h2
      exact h2
    obtain ⟨hlc, hcs⟩ := (mem_finitePlaceSchwartz_iff F w φ).mp ⟨f.val, fun _ ↦ rfl⟩
    obtain ⟨l, hl⟩ := finitePlaceSchwartz_invariants_laurent_free_lower π (finitePlaceSchwartz_invariants_laurent_free_pow_zero w π _hπ) hcs
    have hfib : IsOpen (φ ⁻¹' {φ 0}) := hlc.isOpen_fiber _
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((finitePlaceSchwartz_invariants_laurent_free_pow_zero w π _hπ).eventually (hfib.mem_nhds rfl))
    let g : ℤ → ℂ := fun m ↦ φ (π ^ m).val
    have hgN : ∀ m : ℤ, (N : ℤ) ≤ m → g m = φ 0 := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
      have := hN k (by omega)
      simp only [Set.mem_singleton_iff] at this
      simp only [g, zpow_natCast, Units.val_pow_eq_pow_val]
      exact this
    let A := min l (N : ℤ)
    have hA : ∀ m < A, g m = 0 := fun m hm ↦
      image_eq_zero_of_notMem_tsupport (f := φ) fun h ↦ absurd (hl m h) (by omega)
    have hB : ∀ m, (N : ℤ) ≤ m → g m = g N := fun m hm ↦
      (hgN m hm).trans (hgN N le_rfl).symm
    have hfeq : f = ∑ n ∈ Finset.Icc A (N : ℤ), (g n - g (n - 1)) • v n := by
      refine Subtype.ext (SchwartzBruhat.ext fun x ↦ ?_)
      rw [← ofAdd_toAdd x]
      generalize x.toAdd = y
      rw [hev]
      change φ y = _
      by_cases hy : y = 0
      · subst hy
        rw [Finset.sum_congr rfl (g := fun n ↦ (g n - g (n - 1)) * if n ≤ (N : ℤ) then 1 else 0)
          fun n hn ↦ ?_, finitePlaceSchwartz_invariants_laurent_free_tele g A N hA hB N, hgN N le_rfl]
        rw [Finset.mem_Icc] at hn
        rw [ite_eq_left hn.2]
        unfold finitePlaceBallIndicator
        rw [mul_zero, Set.indicator_of_mem (zero_mem _)]
      · obtain ⟨u, m, hu, hu', rfl⟩ := finitePlaceSchwartz_invariants_laurent_free_orbit w π _hπ hy
        rw [hfinv u hu hu']
        rw [Finset.sum_congr rfl (g := fun n ↦ (g n - g (n - 1)) * if n ≤ m then 1 else 0)
          fun n _ ↦ ?_, finitePlaceSchwartz_invariants_laurent_free_tele g A N hA hB m]
        rw [finitePlaceSchwartz_invariants_laurent_free_ball_invariant w π n _ _ (u⁻¹).val (by rw [← Units.val_mul, mul_inv_cancel,
          Units.val_one]) hu hu', finitePlaceBallIndicator_at_power w π _hπ m n]
    rw [hfeq]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hTb : ∀ n, AddMonoidAlgebra.basis ℤ ℂ n = LaurentPolynomial.T n := fun n ↦ rfl
  obtain ⟨e, he⟩ : ∃ e : LaurentPolynomial ℂ ≃ₗ[ℂ] S, ∀ n, e (LaurentPolynomial.T n) = v n := by
    refine ⟨(AddMonoidAlgebra.basis ℤ ℂ).equiv (Module.Basis.mk hli hsp) (Equiv.refl ℤ), fun n ↦ ?_⟩
    rw [← hTb, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
  refine ⟨e, fun x ↦ ?_, ?_⟩
  · rw [← LaurentPolynomial.T_zero, he]
    exact hb 0 x
  · have hL : S.subtype ∘ₗ e.toLinearMap ∘ₗ
        LinearMap.mulLeft ℂ (LaurentPolynomial.T 1 : LaurentPolynomial ℂ) =
        (schwartzBruhatUnitRepresentation (R := L(w)) π) ∘ₗ S.subtype ∘ₗ e.toLinearMap := by
      refine (AddMonoidAlgebra.basis ℤ ℂ).ext fun n ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearEquiv.coe_coe, hTb]
      rw [← LaurentPolynomial.T_add, he, he, schwartzBruhatUnitRepresentation_apply]
      refine SchwartzBruhat.ext fun x ↦ ?_
      rw [← ofAdd_toAdd x]
      generalize x.toAdd = y
      rw [schwartzBruhatUnitTranslate_apply]
      change b (1 + n) _ = b n _
      rw [hb, hb]
      unfold finitePlaceBallIndicator
      congr 1
      rw [← mul_assoc, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
      congr 3
      ring
    intro P
    have h := LinearMap.congr_fun hL P
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, schwartzBruhatUnitRepresentation_apply] at h
    exact h

/-- Paper: Lemma 5.1.2.2(1)(2), p. 244.
The integer-unit invariants are closed in the local Schwartz–Bruhat space. -/
theorem finitePlaceSchwartz_invariants_isClosed (w : Places) :
    IsClosed (SetLike.coe (Representation.invariants (V := ℬᵥ(w)) (ρ(w))) : Set ℬᵥ(w)) :=
  unitInvariants_isClosed _

/-- The free Laurent generator and the uniformizer translation give every ball
indicator: the monomial of exponent n goes to the ball of exponent n. -/
private theorem finitePlaceSchwartz_invariants_laurent_equiv_monomial (w : Places)
    (π : (L(w))ˣ) (e : LaurentPolynomial ℂ ≃ₗ[ℂ] (Representation.invariants (ρ(w))))
    (h1 : ∀ x, (e 1).val (Multiplicative.ofAdd x) = finitePlaceBallIndicator w π 0 x)
    (hT : ∀ P, (e (LaurentPolynomial.T 1 * P)).val =
        schwartzBruhatUnitTranslate π (e P).val) :
    ∀ n x, (e (LaurentPolynomial.T n)).val (Multiplicative.ofAdd x) =
        finitePlaceBallIndicator w π n x := by
  intro n
  induction n using Int.induction_on with
  | zero =>
    intro x
    rw [LaurentPolynomial.T_zero]
    exact h1 x
  | succ k ih =>
    intro x
    rw [show (k : ℤ) + 1 = 1 + k by ring, LaurentPolynomial.T_add, hT,
      schwartzBruhatUnitTranslate_apply, ih]
    unfold finitePlaceBallIndicator
    congr 1
    rw [← mul_assoc, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 3
    ring
  | pred k ih =>
    intro x
    have h := ih ((π : L(w)) * x)
    rw [show -(k : ℤ) = 1 + (-(k : ℤ) - 1) by ring, LaurentPolynomial.T_add, hT,
      schwartzBruhatUnitTranslate_apply] at h
    rw [show (π⁻¹ : (L(w))ˣ).val * ((π : L(w)) * x) = x by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]] at h
    rw [h]
    unfold finitePlaceBallIndicator
    congr 1
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add_one]
    congr 3
    ring

/-- Paper: Lemma 5.1.2.2(1)(2), p. 244.
With the finest locally convex topology on Laurent polynomials, the monomial-to-ball
correspondence is a linear homeomorphism onto the unit invariants. -/
theorem finitePlaceSchwartz_invariants_laurent_equiv (w : Places)
    (π : (L(w))ˣ)
    (_hπ : Valuation.IsUniformizer
      (Valued.v : Valuation (L(w)) (WithZero (Multiplicative ℤ))) π.val) :
    ∃ e : FinestLocallyConvex (LaurentPolynomial ℂ) ≃L[ℂ] (Representation.invariants (ρ(w))),
      ∀ n x, (e (LaurentPolynomial.T n)).val (Multiplicative.ofAdd x) =
        finitePlaceBallIndicator w π n x := by
  obtain ⟨e, h1, hT⟩ := finitePlaceSchwartz_invariants_laurent_free w π _hπ
  let S := Representation.invariants (ρ(w))
  have := finestLocallyConvex_t2 (LaurentPolynomial ℂ)
  have := finestLocallyConvex_t2 ℬᵥ(w)
  let S' : Submodule ℂ (FinestLocallyConvex ℬᵥ(w)) := S
  have hS : (instTopologicalSpaceSubtype : TopologicalSpace S) =
      (instTopologicalSpaceSubtype : TopologicalSpace S') :=
    congrArg (fun t : TopologicalSpace ℬᵥ(w) ↦ TopologicalSpace.induced
      (Subtype.val : S → ℬᵥ(w)) t) (finitePlaceSchwartz_finestTopology F w)
  have hS2 : (instTopologicalSpaceSubtype : TopologicalSpace S') =
      (inferInstance : TopologicalSpace (FinestLocallyConvex S')) :=
    finestLocallyConvex_submodule_topology S'
  have hfwd : @Continuous (FinestLocallyConvex (LaurentPolynomial ℂ)) S _
      instTopologicalSpaceSubtype e := by
    rw [hS]
    refine continuous_induced_rng.2 ?_
    exact continuous_of_finestLocallyConvex (LaurentPolynomial ℂ) (M := FinestLocallyConvex ℬᵥ(w))
      (S'.subtype.comp (e : LaurentPolynomial ℂ →ₗ[ℂ] S))
  have hinv : @Continuous S (FinestLocallyConvex (LaurentPolynomial ℂ))
      instTopologicalSpaceSubtype _ e.symm := by
    rw [hS, hS2]
    let g : FinestLocallyConvex S' →ₗ[ℂ] FinestLocallyConvex (LaurentPolynomial ℂ) :=
      e.symm.toLinearMap
    exact continuous_of_finestLocallyConvex S' g
  exact ⟨{ toLinearEquiv := e, continuous_toFun := hfwd, continuous_invFun := hinv },
    finitePlaceSchwartz_invariants_laurent_equiv_monomial w π e h1 hT⟩

end Laurent

section RelativeLaurent

section LaurentProof

/- The forward map adjoins a compact open ball at each new place. For the inverse,
restrict a test function to the slices at tuples of uniformizer powers. On any
one elementary stage these slices vanish below a lower bound and stabilize in
each coordinate above an upper bound. Thus on that stage it suffices to invert
the incidence matrix of a finite box of exponents. The resulting continuous
maps agree because the samples determine a Laurent tensor uniquely. -/

open Filter Topology
open scoped ENNReal TensorProduct

private theorem laurent_compactGen_prod {A B : Type*} [CommGroup A] [TopologicalSpace A]
    [CommGroup B] [TopologicalSpace B] (ha : IsCompactlyGeneratedGroup A)
    (hb : IsCompactlyGeneratedGroup B) : IsCompactlyGeneratedGroup (A × B) := by
  obtain ⟨U, hu, huc, hgen⟩ := ha
  obtain ⟨V, hv, hvc, hgen'⟩ := hb
  refine ⟨U ×ˢ V, prod_mem_nhds hu hv, huc.prod hvc, eq_top_iff.mpr ?_⟩
  let K := Subgroup.closure (U ×ˢ V)
  have h1 : ⊤ ≤ K.comap (MonoidHom.inl A B) := by
    rw [← hgen, Subgroup.closure_le]
    exact fun x hx ↦ Subgroup.subset_closure ⟨hx, mem_of_mem_nhds hv⟩
  have h2 : ⊤ ≤ K.comap (MonoidHom.inr A B) := by
    rw [← hgen', Subgroup.closure_le]
    exact fun x hx ↦ Subgroup.subset_closure ⟨mem_of_mem_nhds hu, hx⟩
  rintro ⟨x,y⟩ -
  have h := K.mul_mem (h1 (Subgroup.mem_top x)) (h2 (Subgroup.mem_top y))
  simpa only [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] using h

private theorem laurent_prod_ann {A B C : Type*} [CommGroup A] [TopologicalSpace A]
    [CommGroup B] [TopologicalSpace B] [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [T2Space A] [T2Space B] [T2Space C] [LocallyCompactSpace A] [LocallyCompactSpace B] [LocallyCompactSpace C]
    (d : C ≃ₜ* A × B) (K : Subgroup A) (U : Subgroup B) :
    Nonempty ((lcaAnnihilator K × lcaAnnihilator U) ≃ₜ*
      lcaAnnihilator ((K.prod U).comap d.toMulEquiv.toMonoidHom)) := by
  let j : C →ₜ* A × B := ContinuousMonoidHom.toContinuousMonoidHom d
  let j' : A × B →ₜ* C := ContinuousMonoidHom.toContinuousMonoidHom d.symm
  let p := (ContinuousMonoidHom.fst A B).comp j
  let q := (ContinuousMonoidHom.snd A B).comp j
  let u := j'.comp (ContinuousMonoidHom.inl A B)
  let v := j'.comp (ContinuousMonoidHom.inr A B)
  let H := (K.prod U).comap d.toMulEquiv.toMonoidHom
  let make (z : lcaAnnihilator K × lcaAnnihilator U) : PontryaginDual C :=
    (PontryaginDual.map p z.1.val) * (PontryaginDual.map q z.2.val)
  have hm (z) : make z ∈ lcaAnnihilator H := by
    refine (mem_lcaAnnihilator_iff H _).mpr fun x ↦ ?_
    change z.1.val (d x.val).1 * z.2.val (d x.val).2 = 1
    exact (congrArg₂ (· * ·) ((mem_lcaAnnihilator_iff _ _).1 z.1.property ⟨_, x.property.1⟩)
      ((mem_lcaAnnihilator_iff _ _).1 z.2.property ⟨_, x.property.2⟩)).trans (one_mul 1)
  have hu (χ : lcaAnnihilator H) : PontryaginDual.map u χ.val ∈ lcaAnnihilator K := by
    refine (mem_lcaAnnihilator_iff K _).mpr fun x ↦ (mem_lcaAnnihilator_iff H _).1 χ.property
      ⟨d.symm (x.val,1), ?_⟩
    change d (d.symm _) ∈ K.prod U
    rw [d.apply_symm_apply]; exact ⟨x.property, U.one_mem⟩
  have hv (χ : lcaAnnihilator H) : PontryaginDual.map v χ.val ∈ lcaAnnihilator U := by
    refine (mem_lcaAnnihilator_iff U _).mpr fun x ↦ (mem_lcaAnnihilator_iff H _).1 χ.property
      ⟨d.symm (1,x.val), ?_⟩
    change d (d.symm _) ∈ K.prod U
    rw [d.apply_symm_apply]; exact ⟨K.one_mem, x.property⟩
  refine ⟨{ toFun := fun z ↦ ⟨make z, hm z⟩
            invFun := fun χ ↦ (⟨_, hu χ⟩, ⟨_, hv χ⟩)
            map_mul' := ?_, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · intro z
    refine Prod.ext (Subtype.ext (PontryaginDual.ext fun a ↦ ?_))
      (Subtype.ext (PontryaginDual.ext fun b ↦ ?_))
    · change z.1.val (d (d.symm (a,1))).1 * z.2.val (d (d.symm (a,1))).2 = z.1.val a
      rw [d.apply_symm_apply, map_one, mul_one]
    · change z.1.val (d (d.symm (1,b))).1 * z.2.val (d (d.symm (1,b))).2 = z.2.val b
      rw [d.apply_symm_apply, map_one, one_mul]
  · intro χ
    refine Subtype.ext (PontryaginDual.ext fun x ↦ ?_)
    change χ.val (d.symm ((d x).1,1)) * χ.val (d.symm (1,(d x).2)) = χ.val x
    rw [← map_mul, ← map_mul]; simp
  · intro x y
    refine Subtype.ext (PontryaginDual.ext fun a ↦ ?_)
    change (x.1.val _ * y.1.val _) * (x.2.val _ * y.2.val _) = _
    change _ = (x.1.val _ * x.2.val _) * (y.1.val _ * y.2.val _)
    ac_rfl
  · exact (((PontryaginDual.map p).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((PontryaginDual.map q).continuous.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · exact (((PontryaginDual.map u).continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (((PontryaginDual.map v).continuous.comp continuous_subtype_val).subtype_mk _)
private theorem laurent_stage_mask {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (hr : r ↔ p ∧ q) (f : r → ℂ) (g : p → ℂ) (h : ∀ t, f t = g ((hr.mp t).1)) :
    (if t : r then f t else 0) = if q then (if t : p then g t else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

open Classical in
/-- Adjoining the same compact open subgroup to the support and period groups leaves the
elementary quotient unchanged. Its stage map extends by the subgroup indicator. -/
private theorem laurent_insert_stage {A B C : Type*} [CommGroup A] [TopologicalSpace A]
    [CommGroup B] [TopologicalSpace B] [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [T2Space A] [T2Space B] [T2Space C] [LocallyCompactSpace A] [LocallyCompactSpace B]
    [LocallyCompactSpace C]
    (d : C ≃ₜ* A × B) (U : Subgroup B) (ho : IsOpen (U : Set B)) (hc : IsCompact (U : Set B))
    (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient) :
    ∃ (b : BruhatStructuralPair C) (e' : ElementaryLCAPresentation b.quotient)
      (j : SchwartzBruhatStage e →L[ℂ] SchwartzBruhatStage e'), ∀ f x,
      schwartzBruhatStageRealization b e' (j f) x =
        if (d x).2 ∈ U then schwartzBruhatStageRealization a e f (d x).1 else 0 := by
  let J := a.val.1
  let K := OrderDual.ofDual a.val.2
  let J' := (J.prod U).comap d.toMulEquiv.toMonoidHom
  let K' := (K.prod U).comap d.toMulEquiv.toMonoidHom
  let dj : J' ≃ₜ* J × U :=
    { toFun := fun x ↦ (⟨(d x.val).1, x.property.1⟩, ⟨(d x.val).2, x.property.2⟩)
      invFun := fun z ↦ ⟨d.symm (z.1.val,z.2.val), by
        change d (d.symm _) ∈ J.prod U; rw [d.apply_symm_apply]; exact ⟨z.1.property,z.2.property⟩⟩
      map_mul' := fun x y ↦ Prod.ext (Subtype.ext (congrArg Prod.fst (map_mul d x.val y.val)))
        (Subtype.ext (congrArg Prod.snd (map_mul d x.val y.val)))
      left_inv := fun x ↦ Subtype.ext (d.symm_apply_apply x.val)
      right_inv := fun z ↦ Prod.ext (Subtype.ext (congrArg Prod.fst (d.apply_symm_apply _)))
        (Subtype.ext (congrArg Prod.snd (d.apply_symm_apply _)))
      continuous_toFun := ((d.continuous.comp continuous_subtype_val).fst.subtype_mk _).prodMk
        ((d.continuous.comp continuous_subtype_val).snd.subtype_mk _)
      continuous_invFun := (d.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk (fun z ↦ by
          change d (d.symm (z.1.val,z.2.val)) ∈ J.prod U
          rw [d.apply_symm_apply]; exact ⟨z.1.property,z.2.property⟩) }
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc
  let : CompactSpace (lcaAnnihilator U) := isCompact_iff_compactSpace.mp (isCompact_lcaAnnihilator U ho)
  have hc' : IsCompact (K' : Set C) := d.toHomeomorph.isCompact_preimage.mpr
    ((IsBruhatGoodSubgroup.isCompact a.property.2.2.1).prod hc)
  let b : BruhatStructuralPair C := ⟨(J',OrderDual.toDual K'), (a.property.1.prod ho).preimage d.continuous,
    isCompactlyGeneratedGroup_of_continuousMulEquiv dj.symm
      (laurent_compactGen_prod a.property.2.1 isCompactlyGeneratedGroup_of_compact),
    ⟨hc'.isClosed, isOpen_lcaAnnihilator K' hc', isCompactlyGeneratedGroup_of_continuousMulEquiv
      (laurent_prod_ann d K U).some (laurent_compactGen_prod a.property.2.2.1.2.2 isCompactlyGeneratedGroup_of_compact)⟩,
    fun _ hx ↦ ⟨a.property.2.2.2 hx.1,hx.2⟩⟩
  let p := (MonoidHom.fst J U).comp dj.toMulEquiv.toMonoidHom
  let i := dj.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inl J U)
  let N := K.comap J.subtype
  let N' := K'.comap J'.subtype
  have hp : N' ≤ N.comap p := fun x hx ↦ hx.1
  have hi : N ≤ N'.comap i := by
    intro x hx
    change d (d.symm (x.val,1)) ∈ K.prod U
    rw [d.apply_symm_apply]; exact ⟨hx,U.one_mem⟩
  let p' := QuotientGroup.map N' N p hp
  let i' := QuotientGroup.map N N' i hi
  let dq : b.quotient ≃ₜ* a.quotient := by
    refine { p' with
              invFun := i'
              left_inv := ?_, right_inv := ?_,
              continuous_toFun := (QuotientGroup.isQuotientMap_mk N').continuous_iff.mpr
                (QuotientGroup.continuous_mk.comp (continuous_fst.comp dj.continuous))
              continuous_invFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
                (QuotientGroup.continuous_mk.comp (dj.symm.continuous.comp (continuous_id.prodMk continuous_const))) }
    · intro z; induction z using QuotientGroup.induction_on with | H x => ?_
      change (QuotientGroup.mk (i (p x)) : J' ⧸ N') = QuotientGroup.mk x
      apply QuotientGroup.eq.mpr
      change d ((d.symm ((d x.val).1,1))⁻¹ * x.val) ∈ K.prod U
      rw [map_mul, map_inv, d.apply_symm_apply]
      change (d x.val).1⁻¹ * (d x.val).1 ∈ K ∧ (1:B)⁻¹ * (d x.val).2 ∈ U
      rw [inv_mul_cancel, inv_one, one_mul]; exact ⟨K.one_mem,x.property.2⟩
    · intro z; induction z using QuotientGroup.induction_on with | H x => ?_
      change (QuotientGroup.mk (p (i x)) : J ⧸ N) = QuotientGroup.mk x
      exact congrArg QuotientGroup.mk (Subtype.ext (congrArg Prod.fst (d.apply_symm_apply (x.val,1))))
  let e' : ElementaryLCAPresentation b.quotient := { e with equiv := dq.trans e.equiv }
  refine ⟨b,e',ContinuousLinearMap.id ℂ _, fun f x ↦ ?_⟩
  rw [schwartzBruhatStageRealization_apply, schwartzBruhatStageRealization_apply]
  exact laurent_stage_mask (show x ∈ b.val.1 ↔ (d x).1 ∈ a.val.1 ∧ (d x).2 ∈ U from Iff.rfl)
    _ _ (fun _ ↦ rfl)

private theorem laurent_cont_of_stages {A : Type*} [CommGroup A] [TopologicalSpace A]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [PolynormableSpace ℂ V]
    (L : SchwartzBruhat A →ₗ[ℂ] V) (h : ∀ a e,
      Continuous (L ∘ (schwartzBruhatStageInclusion a e : SchwartzBruhatStage e →ₗ[ℂ] SchwartzBruhat A))) :
    Continuous L := by
  apply (PolynormableSpace.withSeminorms ℂ V).continuous_of_continuous_comp L
  intro q
  let p := q.1.comp L
  have hp (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient) :
      Continuous (p ∘ schwartzBruhatStageInclusion a e) := q.2.comp (h a e)
  exact (withGeneratingSeminorms_spec _ Subtype.val).continuous_seminorm ⟨p,hp⟩

private theorem laurent_stage_cont {A : Type*} [CommGroup A] [TopologicalSpace A]
    (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient) :
    Continuous (fun f : SchwartzBruhatStage e ↦ (show SchwartzBruhat A from schwartzBruhatStageInclusion a e f)) := by
  apply (withGeneratingSeminorms_spec _ Subtype.val).continuous_of_continuous_comp
    (schwartzBruhatStageInclusion a e : SchwartzBruhatStage e →ₗ[ℂ] SchwartzBruhat A)
  rintro ⟨q,hq⟩
  exact hq a e

private theorem laurent_realize_clm {A C : Type*} [CommGroup A] [TopologicalSpace A]
    [CommGroup C] [TopologicalSpace C] (M : (A → ℂ) →ₗ[ℂ] (C → ℂ))
    (hs : ∀ (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient),
      ∃ (b : BruhatStructuralPair C) (e' : ElementaryLCAPresentation b.quotient)
        (j : SchwartzBruhatStage e →L[ℂ] SchwartzBruhatStage e'), ∀ f,
          M (schwartzBruhatStageRealization a e f) = schwartzBruhatStageRealization b e' (j f)) :
    ∃ L : SchwartzBruhat A →L[ℂ] SchwartzBruhat C, ∀ f, (L f).val = M f.val := by
  have h : schwartzBruhatSubmodule A ≤ (schwartzBruhatSubmodule C).comap M := by
    refine iSup_le fun a ↦ iSup_le fun e ↦ ?_
    rintro _ ⟨f,rfl⟩
    with_reducible refine (hs a e).elim fun b hb ↦ hb.elim fun e' he ↦ he.elim fun j hj ↦ ?_
    change M _ ∈ schwartzBruhatSubmodule C
    rw [hj]
    exact (schwartzBruhatStageInclusion b e' (j f)).property
  let L : SchwartzBruhat A →ₗ[ℂ] SchwartzBruhat C :=
    (M.comp (schwartzBruhatSubmodule A).subtype).codRestrict _ (fun f ↦ h f.property)
  refine ⟨⟨L, ?_⟩, fun f ↦ rfl⟩
  refine laurent_cont_of_stages L fun a e ↦ ?_
  with_reducible refine (hs a e).elim fun b hb ↦ hb.elim fun e' he ↦ he.elim fun j hj ↦ ?_
  have hh (s : SchwartzBruhatStage e) :
      (show SchwartzBruhat C from schwartzBruhatStageInclusion b e' (j s)) =
        L (schwartzBruhatStageInclusion a e s) := Subtype.ext (hj s).symm
  exact ((laurent_stage_cont b e').comp j.continuous).congr hh

open Classical in
private theorem laurent_insert_clm {A B C : Type*} [CommGroup A] [TopologicalSpace A]
    [CommGroup B] [TopologicalSpace B] [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [IsTopologicalGroup C]
    [T2Space A] [T2Space B] [T2Space C] [LocallyCompactSpace A] [LocallyCompactSpace B]
    [LocallyCompactSpace C]
    (d : C ≃ₜ* A × B) (U : Subgroup B) (ho : IsOpen (U : Set B)) (hc : IsCompact (U : Set B)) :
    ∃ L : SchwartzBruhat A →L[ℂ] SchwartzBruhat C, ∀ f x,
      L f x = if (d x).2 ∈ U then f (d x).1 else 0 := by
  let M : (A → ℂ) →ₗ[ℂ] (C → ℂ) := LinearMap.pi fun x ↦
    if (d x).2 ∈ U then LinearMap.proj (d x).1 else 0
  have hM (f : A → ℂ) (x : C) : M f x = if (d x).2 ∈ U then f (d x).1 else 0 := by
    dsimp only [M,LinearMap.pi_apply]; split <;> rfl
  have hs (a : BruhatStructuralPair A) (e : ElementaryLCAPresentation a.quotient) :
      ∃ (b : BruhatStructuralPair C) (e' : ElementaryLCAPresentation b.quotient)
        (j : SchwartzBruhatStage e →L[ℂ] SchwartzBruhatStage e'), ∀ f,
          M (schwartzBruhatStageRealization a e f) = schwartzBruhatStageRealization b e' (j f) := by
    with_reducible refine (laurent_insert_stage d U ho hc a e).elim fun b hb ↦ hb.elim fun e' he ↦ he.elim fun j h ↦ ?_
    exact ⟨b,e',j,fun f ↦ funext fun x ↦ (hM _ _).trans (h f x).symm⟩
  with_reducible refine (laurent_realize_clm M hs).elim fun L hL ↦ ?_
  exact ⟨L, fun f x ↦ (congrFun (hL f) x).trans (hM f.val x)⟩
open Classical in
private theorem laurent_split (hST : S ⊆ T) : ∃ d : Multiplicative (SAdeleRing F T) ≃ₜ*
    Multiplicative (SAdeleRing F S) × Multiplicative (FinitePlaceProduct F (T \ S)),
    ∀ x : SAdeleRing F T, d (Multiplicative.ofAdd x) =
      (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩),
        Multiplicative.ofAdd (fun w : ↥(T \ S) ↦ x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩)) := by
  let split (x : SAdeleRing F T) : SAdeleRing F S × FinitePlaceProduct F (T \ S) :=
    ((x.1, fun w ↦ x.2 ⟨w.val, hST w.property⟩),
      fun w ↦ x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩)
  let join (y : SAdeleRing F S × FinitePlaceProduct F (T \ S)) : SAdeleRing F T :=
    (y.1.1, fun w ↦ if h : w.val ∈ S then y.1.2 ⟨w.val, h⟩
      else y.2 ⟨w.val, Finset.mem_sdiff.mpr ⟨w.property, h⟩⟩)
  refine ⟨{ toFun := split, invFun := join, map_mul' := fun _ _ ↦ rfl,
            left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ ↦ rfl⟩
  · intro x
    change join (split x.toAdd) = x.toAdd
    refine Prod.ext (by rfl) ?_
    funext w
    change (if h : w.val ∈ S then _ else _) = _
    split <;> rfl
  · rintro ⟨x, y⟩
    refine Prod.ext (Prod.ext rfl (funext fun w ↦ ?_)) (funext fun w ↦ ?_)
    · exact dite_eq_left w.property
    · exact dite_eq_right (Finset.mem_sdiff.mp w.property).2
  · exact (continuous_fst.prodMk (continuous_pi fun w ↦ (continuous_apply _).comp continuous_snd)).prodMk
      (continuous_pi fun w ↦ (continuous_apply _).comp continuous_snd)
  · refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun w ↦ ?_)
    by_cases hw : w.val ∈ S
    · simp only [dite_eq_left hw]
      exact (continuous_apply (⟨w.val, hw⟩ : S)).comp (continuous_snd.comp continuous_fst)
    · simp only [dite_eq_right hw]
      exact (continuous_apply (⟨w.val, Finset.mem_sdiff.mpr ⟨w.property, hw⟩⟩ : ↥(T \ S))).comp continuous_snd


open Classical in
private theorem laurent_ballGroup (D : Finset Places) (π : ∀ w : D, (L(w.val))ˣ) (a : D → ℤ) :
    ∃ U : Subgroup (Multiplicative (FinitePlaceProduct F D)), IsOpen (U : Set (Multiplicative (FinitePlaceProduct F D))) ∧ IsCompact (U : Set (Multiplicative (FinitePlaceProduct F D))) ∧
      ∀ x : FinitePlaceProduct F D, (if Multiplicative.ofAdd x ∈ U then 1 else 0 : ℂ) =
        ∏ w : D, finitePlaceBallIndicator w.val (π w) (a w) (x w) := by
  let c (w : D) := (π w ^ (-a w)).val
  let H (w : D) := O(w.val).toAddSubgroup.comap (AddMonoidHom.mulLeft (c w))
  let h (w : D) := Homeomorph.mulLeft₀ (c w) (π w ^ (-a w)).ne_zero
  have ho (w : D) : IsOpen (H w : Set L(w.val)) := (Valued.isOpen_valuationSubring _).preimage (h w).continuous
  have hc (w : D) : IsCompact (H w : Set L(w.val)) := (h w).isCompact_preimage.mpr
    (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers w.val))
  let U := (AddSubgroup.pi Set.univ H).toSubgroup
  refine ⟨U, isOpen_set_pi finite_univ (fun w _ ↦ ho w), isCompact_univ_pi hc, fun x ↦ ?_⟩
  have hmem : Multiplicative.ofAdd x ∈ U ↔ ∀ w, c w * x w ∈ O(w.val) := by
    change (∀ w ∈ Set.univ, x w ∈ H w) ↔ _
    simp only [mem_univ, forall_const]; rfl
  by_cases h : Multiplicative.ofAdd x ∈ U
  · rw [ite_eq_left h]
    symm; apply Finset.prod_eq_one
    intro w _
    exact Set.indicator_of_mem (hmem.mp h w) _
  · rw [ite_eq_right h]
    obtain ⟨w,hw⟩ := not_forall.mp (mt hmem.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ w) (Set.indicator_of_notMem hw _ :
      finitePlaceBallIndicator w.val (π w) (a w) (x w) = 0)).symm

open Classical in
private theorem laurent_insert_ball (hST : S ⊆ T) (π : ∀ w : ↥(T \ S), (L(w.val))ˣ)
    (a : ↥(T \ S) → ℤ) :
    ∃ L : ℬ(SAdeleRing F S) →L[ℂ] ℬ(SAdeleRing F T), ∀ (f : ℬ(SAdeleRing F S)) (x : SAdeleRing F T),
      L f (Multiplicative.ofAdd x) =
        f (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
          ∏ w : ↥(T \ S), finitePlaceBallIndicator w.val (π w) (a w)
            (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩) := by
  let (w : Places) : ProperSpace (L(w)) := properSpace_adicCompletion w
  let : LocallyCompactSpace (InfiniteAdeleRing F) := InfiniteAdeleRing.locallyCompactSpace F
  let (U : Finset Places) : LocallyCompactSpace (Multiplicative (SAdeleRing F U)) :=
    inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × FinitePlaceProduct F U))
  let : LocallyCompactSpace (Multiplicative (FinitePlaceProduct F (T \ S))) :=
    inferInstanceAs (LocallyCompactSpace (FinitePlaceProduct F (T \ S)))
  let : T2Space (InfiniteAdeleRing F) := inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
  let (U : Finset Places) : T2Space (Multiplicative (SAdeleRing F U)) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing F × FinitePlaceProduct F U))
  let : T2Space (Multiplicative (FinitePlaceProduct F (T \ S))) :=
    inferInstanceAs (T2Space (FinitePlaceProduct F (T \ S)))
  with_reducible refine (laurent_split (F := F) hST).elim fun d hd ↦ ?_
  with_reducible refine (laurent_ballGroup (T \ S) π a).elim fun U h ↦ ?_
  with_reducible refine (laurent_insert_clm d U h.1 h.2.1).elim fun L hL ↦ ?_
  refine ⟨L, fun f x ↦ ?_⟩
  rw [hL, hd, ← h.2.2]
  split <;> simp

private theorem laurent_assemble {I X Y : Type*} [AddMonoid I]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [PolynormableSpace ℂ Y] [T2Space Y]
    (L : I → X →L[ℂ] Y) :
    ∃ A : InductiveTensor X (FinestLocallyConvex (AddMonoidAlgebra ℂ I)) →L[ℂ] Y,
      ∀ (x : X) (i : I), A (x ⊗ₜ[ℂ] AddMonoidAlgebra.single i 1) = L i x := by
  classical
  let P := FinestLocallyConvex (AddMonoidAlgebra ℂ I)
  let T := InductiveTensor X P
  let b : Module.Basis I ℂ P := AddMonoidAlgebra.basis I ℂ
  let M := b.constr ℂ fun i ↦ (L i).toLinearMap
  let A : T →ₗ[ℂ] Y := TensorProduct.lift M.flip
  have hA (x : X) (p : P) : A (x ⊗ₜ[ℂ] p) = M p x := rfl
  have h (i : I) : M (b i) = (L i).toLinearMap := b.constr_basis ℂ _ i
  have : T2Space P := finestLocallyConvex_t2 _
  refine ⟨⟨A, (continuous_inductiveTensor_iff (E := X) (F := P) A).mpr ⟨?_, ?_⟩⟩,
    fun x i ↦ (hA x (b i)).trans (LinearMap.congr_fun (h i) x)⟩
  · intro x
    exact continuous_of_finestLocallyConvex _ (M.flip x)
  · intro p
    rw [← b.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [hA,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h]
    let := PolynormableSpace.isTopologicalAddGroup ℂ Y
    let := (PolynormableSpace.withSeminorms ℂ Y).continuousSMul
    exact continuous_finsetSum _ fun i _ ↦ (L i).continuous.const_smul _

private theorem laurent_ball_invariant (w : Places) (π : (L(w))ˣ) (a : ℤ) (x t u : L(w))
    (htu : t*u = 1) (ht : t ∈ O(w)) (hu : u ∈ O(w)) :
    finitePlaceBallIndicator w π a (t*x) = finitePlaceBallIndicator w π a x := by
  classical
  let v := (π ^ (-a)).val * x
  have he : (π ^ (-a)).val * (t*x) = t*v := by dsimp [v]; ring
  have h : t*v ∈ O(w) ↔ v ∈ O(w) := by
    refine ⟨fun hv ↦ ?_, fun hv ↦ mul_mem ht hv⟩
    have h' : (t*v)*u ∈ O(w) := mul_mem hv hu
    rwa [mul_right_comm, htu, one_mul] at h'
  unfold finitePlaceBallIndicator
  rw [he]; by_cases hv : v ∈ O(w)
  · exact (Set.indicator_of_mem (h.mpr hv) _).trans (Set.indicator_of_mem hv (fun _ ↦ (1 : ℂ))).symm
  · exact (Set.indicator_of_notMem (mt h.mp hv) _).trans (Set.indicator_of_notMem hv _).symm

open Classical in
private theorem laurent_ball_fixed (hST : S ⊆ T) (π : ∀ w : ↥(T \ S), (L(w.val))ˣ)
    (a : ↥(T \ S) → ℤ) (f : ℬ(SAdeleRing F S)) (z : ℬ(SAdeleRing F T))
    (hz : ∀ (x : SAdeleRing F T), z (Multiplicative.ofAdd x) =
        f (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
          ∏ w : ↥(T \ S), finitePlaceBallIndicator w.val (π w) (a w)
            (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩)) :
    z ∈ Representation.invariants ((schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
          (relativeIntegralIdeleUnits F S T).subtype) := by
  intro g
  apply Subtype.ext
  funext x
  change z (Multiplicative.ofAdd ((g.val⁻¹).val * x.toAdd)) = z (Multiplicative.ofAdd x.toAdd)
  rw [hz, hz]
  have hg := (mem_relativeIntegralIdeleUnits_iff (S := S) (g.val⁻¹)).mp (Subgroup.inv_mem _ g.property)
  congr 1
  · apply congrArg f
    apply Multiplicative.ext
    refine Prod.ext ?_ (funext fun w ↦ ?_)
    · change (g.val⁻¹).val.1 * _ = _; rw [hg.1,one_mul]; rfl
    · change (g.val⁻¹).val.2 ⟨w.val, hST w.property⟩ * _ = _
      rw [hg.2.1 _ w.property,one_mul]; rfl
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    let v : T := ⟨w.val,(Finset.mem_sdiff.mp w.property).1⟩
    have h := hg.2.2 v (Finset.mem_sdiff.mp w.property).2
    exact laurent_ball_invariant w.val (π w) (a w) _ _ _
      (congrFun (congrArg Prod.snd (g.val⁻¹).val_inv) v) h.1 h.2

private theorem laurent_schwartz_t2 (G : Type*) [CommGroup G] [TopologicalSpace G] : T2Space (SchwartzBruhat G) :=
  T2Space.of_injective_continuous (f := fun f : SchwartzBruhat G ↦ f.val) Subtype.val_injective
    (continuous_pi fun x ↦ schwartzBruhat_eval_continuous x)

open Classical in
private theorem laurent_forward (hST : S ⊆ T)
    (π : ∀ w : ↥(T \ S), (L(w.val))ˣ) :
    ∃ e : InductiveTensor ℬ(SAdeleRing F S)
        (FinestLocallyConvex (AddMonoidAlgebra ℂ (↥(T \ S) → ℤ))) →L[ℂ]
        (Representation.invariants <| (schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
          (relativeIntegralIdeleUnits F S T).subtype),
      ∀ (f : ℬ(SAdeleRing F S)) (a : ↥(T \ S) → ℤ) (x : SAdeleRing F T),
        (e (f ⊗ₜ[ℂ] AddMonoidAlgebra.single a 1)).val (Multiplicative.ofAdd x) =
          f (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
            ∏ w : ↥(T \ S), finitePlaceBallIndicator w.val (π w) (a w)
              (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩) := by
  let H := Representation.invariants ((schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
      (relativeIntegralIdeleUnits F S T).subtype)
  have h (a : ↥(T \ S) → ℤ) := laurent_insert_ball (F := F) hST π a
  let L (a : ↥(T \ S) → ℤ) : ℬ(SAdeleRing F S) →L[ℂ] H := (h a).choose.codRestrict H
    (fun f ↦ laurent_ball_fixed hST π a f _ ((h a).choose_spec f))
  let (D : Finset Places) : T2Space ℬ(SAdeleRing F D) := laurent_schwartz_t2 _
  with_reducible refine (laurent_assemble L).elim fun e he ↦ ?_
  with_reducible refine ⟨e, ?_⟩
  intro f a x
  with_reducible refine (congrArg (fun z : H ↦ z.val (Multiplicative.ofAdd x)) (he f a)).trans ?_
  change (h a).choose f (Multiplicative.ofAdd x) = _
  exact (h a).choose_spec f x

/-- Charts for an open homomorphism on the connected components that meet its image.
Unlike the open quotient charts, the homomorphism need not be surjective. -/
private theorem laurent_chart {m n r m' n' r' : ℕ} {F F' : Type}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [AddCommGroup F'] [TopologicalSpace F'] [DiscreteTopology F'] [Finite F']
    (H : AddSubgroup (ElementaryLieGroup m n r F)) (hH : IsOpen (H : Set (ElementaryLieGroup m n r F)))
    (φ : H →+ ElementaryLieGroup m' n' r' F') (hc : Continuous φ) (ho : IsOpenMap φ) :
    ∃ L : (EuclideanSpace ℝ (Fin m') × EuclideanSpace ℝ (Fin n')) →L[ℝ]
        (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
      ∀ a b, elementaryCover 0 a b ∈ φ.range → ∃ y a' b', ∀ x, ∃ w : H, w.val = elementaryCover (L x + y) a' b' ∧
        φ w = elementaryCover x a b := by
  let q := elementaryCoverZeroHom (m := m) (n := n) (r := r) (F := F)
  have hq := elementaryCoverZeroHom_continuous_isOpenMap (m := m) (n := n) (r := r) (F := F)
  have hmem (x) : q x ∈ H := by
    have he := ((show IsClopen (H : Set (ElementaryLieGroup m n r F)) from ⟨H.isClosed_of_isOpen hH, hH⟩).preimage hq.1).eq_univ
      (show (q ⁻¹' (H : Set (ElementaryLieGroup m n r F))).Nonempty from ⟨0, by simp [q]⟩)
    exact eq_univ_iff_forall.mp he x
  let j := q.codRestrict H hmem
  have hj : Continuous j := hq.1.subtype_mk _
  have hjOpen : IsOpenMap j := by
    intro U hU
    rw [show j '' U = Subtype.val ⁻¹' (q '' U) from Set.ext fun w ↦
      ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, congrArg Subtype.val h⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨x, hx, Subtype.ext h⟩⟩]
    exact (hq.2 U hU).preimage continuous_subtype_val
  obtain ⟨L, hL⟩ := elementary_linear_section (φ.comp j) (hc.comp hj) (ho.comp hjOpen)
  refine ⟨L, fun a b hs ↦ ?_⟩
  obtain ⟨w, hw⟩ := hs
  obtain ⟨t, ht⟩ := elementaryCover_surjective w.val.2.2.1 w.val.2.2.2 w.val.1 w.val.2.1
  refine ⟨(w.val.1, t), w.val.2.2.1, w.val.2.2.2, fun x ↦ ⟨j (L x) + w, ?_, ?_⟩⟩
  · change q (L x) + w.val = _
    conv_lhs => rw [← show elementaryCover (w.val.1,t) w.val.2.2.1 w.val.2.2.2 = w.val from ht]
    refine Prod.ext rfl (Prod.ext (funext fun i ↦ (AddCircle.coe_add _ _ _).symm) (zero_add _))
  · rw [map_add, show φ (j (L x)) = _ from hL x, hw]
    simp [elementaryCover, Pi.zero_def]
/-- Descend a Schwartz function along an open homomorphism, extending by zero outside
the image. The components outside the image have all Schwartz bounds equal to zero. -/
private theorem laurent_open_quotient {m n r m' n' r' : ℕ} {F F' : Type}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [AddCommGroup F'] [TopologicalSpace F'] [DiscreteTopology F'] [Finite F']
    (H : AddSubgroup (ElementaryLieGroup m n r F)) (hH : IsOpen (H : Set (ElementaryLieGroup m n r F)))
    (φ : H →+ ElementaryLieGroup m' n' r' F') (hc : Continuous φ) (ho : IsOpenMap φ)
    (s : ElementarySchwartz m n r F)
    (g : ElementaryLieGroup m' n' r' F' → ℂ) (hg : ∀ w : H, s w.val = g (φ w))
    (hz : ∀ y ∉ φ.range, g y = 0) :
    g ∈ elementarySchwartzSubmodule m' n' r' F' := by
  classical
  obtain ⟨L, hL⟩ := laurent_chart H hH φ hc ho
  have hoff (a b) (h : elementaryCover 0 a b ∉ φ.range) :
      (fun x ↦ g (elementaryCover x a b)) = 0 := by
    funext x
    apply hz
    let H' : OpenSubgroup (Multiplicative (ElementaryLieGroup m' n' r' F')) :=
      ⟨φ.range.toSubgroup, show IsOpen (φ.range : Set (ElementaryLieGroup m' n' r' F')) by rw [AddMonoidHom.coe_range, ← image_univ]; exact ho _ isOpen_univ⟩
    exact fun hy ↦ h ((elementary_open_mask H' (elementaryCover x a b)).mp hy)
  have hfiber (a b) (h : elementaryCover 0 a b ∈ φ.range) : ∃ y a' b', ∀ x, g (elementaryCover x a b) = s (elementaryCover (L x + y) a' b') := by
    obtain ⟨y, a', b', h⟩ := hL a b h
    refine ⟨y, a', b', fun x ↦ ?_⟩
    obtain ⟨w, hw, hp⟩ := h x
    rw [← hp, ← hw, hg]
  refine ⟨fun a b ↦ ?_, fun i ↦ ?_⟩
  · by_cases h : elementaryCover 0 a b ∈ φ.range
    · obtain ⟨y, a', b', h'⟩ := hfiber a b h
      rw [funext h']
      exact (s.property.1 a' b').comp (L.contDiff.add contDiff_const)
    · rw [hoff a b h]; exact contDiff_const
  obtain ⟨p, hp⟩ := elementary_open_quotient_weight H hH φ hc i.1 i.2.2.2
  obtain ⟨T, c, hT⟩ := elementaryPartial_comp_lift (r := r) (r' := r') (F := F) (F' := F') L i.2.1 i.2.2.1
  let M (v : (Fin m → ℕ) × (Fin n → ℕ)) := ∑ d ∈ p.support, ‖p.coeff d‖ *
    elementarySchwartzSeminorm (fun k ↦ d (Sum.inl k), v.1, v.2, fun j ↦ d (Sum.inr j)) s
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑ v ∈ T, ‖c v‖ * M v))
  refine iSup_le fun x ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  by_cases h : elementaryCover 0 a b ∈ φ.range
  swap
  · simp [elementaryPartial, hoff a b h]
  obtain ⟨y, a', b', h⟩ := hL a b h
  have hfun (u) : g (elementaryCover u a b) = s (elementaryCover (L u + y) a' b') := by
    obtain ⟨w, hw, hp⟩ := h u
    rw [← hp, ← hw, hg]
  have hpart := hT s g y a b a' b' (s.property.1 a' b') hfun x
  obtain ⟨w, hw, hφ⟩ := h x
  have hwgt := hp w
  rw [hw,hφ] at hwgt
  let vcoord := Sum.elim (fun k : Fin m ↦ ((L x + y).1 k : ℂ)) (fun j : Fin r ↦ (a' j : ℂ))
  change MvPolynomial.eval vcoord p =
    (∏ k, (x.1 k : ℂ) ^ i.1 k) * ∏ j, (a j : ℂ) ^ i.2.2.2 j at hwgt
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change ‖_ * elementaryPartial g i.2.1 i.2.2.1 x a b‖ ≤ _
  rw [← hwgt, hpart, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [norm_mul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (elementarySchwartz_polynomial_weight_le_monomial_sum p s v.1 v.2 (L x + y) a' b') (norm_nonneg _)

/-- Test elementary Schwartz membership on a common source with open maps into the two
elementary groups, allowing extension by zero off the second image. -/
private theorem laurent_common {m n r m' n' r' : ℕ} {F F' : Type}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [AddCommGroup F'] [TopologicalSpace F'] [DiscreteTopology F'] [Finite F']
    {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (p : A →+ ElementaryLieGroup m n r F) (pc : Continuous p) (po : IsOpenMap p)
    (q : A →+ ElementaryLieGroup m' n' r' F') (qc : Continuous q) (qo : IsOpenMap q)
    (hk : p.ker ≤ q.ker)
    (s : ElementarySchwartz m n r F) (g : ElementaryLieGroup m' n' r' F' → ℂ)
    (hg : ∀ x, s (p x) = g (q x)) (hz : ∀ y ∉ q.range, g y = 0) : g ∈ elementarySchwartzSubmodule m' n' r' F' := by
  let H := p.range
  have hH : IsOpen (H : Set (ElementaryLieGroup m n r F)) := by
    rw [AddMonoidHom.coe_range, ← image_univ]
    exact po _ isOpen_univ
  let j := p.rangeRestrict
  have hj : IsOpenQuotientMap j := by
    refine ⟨p.rangeRestrict_surjective, pc.subtype_mk _, ?_⟩
    intro U hU
    have he : j '' U = Subtype.val ⁻¹' (p '' U) := Set.ext fun w ↦
      ⟨fun ⟨x,hx,h⟩ ↦ ⟨x,hx,congrArg Subtype.val h⟩, fun ⟨x,hx,h⟩ ↦ ⟨x,hx,Subtype.ext h⟩⟩
    exact he ▸ (po _ hU).preimage continuous_subtype_val
  have hker : j.ker ≤ q.ker := fun x hx ↦ hk (congrArg Subtype.val (show j x = 0 from hx))
  let φ := j.liftOfRightInverseAux (Function.surjInv hj.surjective) (Function.rightInverse_surjInv _) q hker
  have hφ (x) : φ (j x) = q x := j.liftOfRightInverseAux_comp_apply _ _ _ _ x
  have hφc : Continuous φ := hj.isQuotientMap.continuous_iff.mpr (qc.congr (fun x ↦ (hφ x).symm))
  have hφo : IsOpenMap φ := by
    intro U hU
    rw [← image_preimage_eq U hj.surjective, ← image_comp, show φ ∘ j = q from funext hφ]
    exact qo _ (hU.preimage hj.continuous)
  refine laurent_open_quotient H hH φ hφc hφo s g ?_ (fun y hy ↦ hz y ?_)
  · intro w
    obtain ⟨x,rfl⟩ := hj.surjective w
    rw [hφ]; exact hg x
  · rintro ⟨x,rfl⟩; exact hy ⟨j x,hφ x⟩


private theorem laurent_slice_good {A B : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] (K : Subgroup (A × B)) (hk : IsBruhatGoodSubgroup K)
:
    IsBruhatGoodSubgroup (K.comap (MonoidHom.inl A B)) := by
  let i := ContinuousMonoidHom.inl A B
  let N := K.comap i.toMonoidHom
  have hc : IsCompact (N : Set A) := by
    have h := (hk.isCompact.inter_right ((isClosed_singleton (X := B) (x := (1:B))).preimage (continuous_snd : Continuous (Prod.snd : A × B → B)))).image continuous_fst
    convert h using 1
    ext x
    exact ⟨fun hx ↦ ⟨(x,1),⟨hx,rfl⟩,rfl⟩, fun ⟨(v,w),⟨hv,(hw : w = 1)⟩,(h : v = x)⟩ ↦ by subst x; subst w; exact hv⟩
  have : IsClosed (N : Set A) := hc.isClosed
  have : IsClosed (K : Set (A × B)) := hk.1
  change IsBruhatGoodSubgroup N
  rw [good_iff_quotient _ hc]
  let j := inducedQuotientHom i K
  have hj : Injective j := (QuotientGroup.injective_lift_iff (K.comap i.toMonoidHom) ((QuotientGroup.mk' K).comp i.toMonoidHom) (fun x hx ↦ (QuotientGroup.eq_one_iff _).mpr hx)).mpr (by
    ext x; exact (QuotientGroup.eq_one_iff (N := K) (i x)).symm)
  obtain ⟨W,hW,hpow⟩ := exists_nhds_one_of_isLocallyEuclidean ((good_iff_quotient K hk.isCompact).mp hk)
  exact isLocallyEuclidean_of_noSmallCyclicSubgroups
    (show j ⁻¹' W ∈ 𝓝 1 from j.continuous.continuousAt.preimage_mem_nhds (by change W ∈ 𝓝 (j 1); rwa [map_one]))
    (fun x hx ↦ hj ((hpow (j x) (fun n ↦ map_pow j x n ▸ hx n)).trans (map_one j).symm))

private theorem laurent_stage_slice_open {A B : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] (a : BruhatStructuralPair (A × B))
    (U : OpenSubgroup B) (hu : ∀ u ∈ U, ((1:A),u) ∈ OrderDual.ofDual a.val.2) :
    let X := a.val.1.comap (MonoidHom.inl A B)
    IsOpenMap (fun x : X ↦ (QuotientGroup.mk (⟨(x.val,1),x.property⟩ : a.val.1) : a.quotient)) := by
  intro X V hV
  let W := (Subtype.val '' V) ×ˢ (U : Set B)
  have hoX : IsOpen (X : Set A) := a.property.1.preimage (continuous_id.prodMk continuous_const)
  have hW : IsOpen W := (hoX.isOpenMap_subtype_val _ hV).prod U.isOpen
  let q : a.val.1 → a.quotient := QuotientGroup.mk
  have he : (fun x : X ↦ q ⟨(x.val,1),x.property⟩) '' V = q '' (Subtype.val ⁻¹' W) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨(x.val,1),x.property⟩,⟨⟨x,hx,rfl⟩,U.one_mem⟩,rfl⟩
    · rintro ⟨⟨⟨x,y⟩,hxy⟩,⟨⟨v,hv,rfl⟩,hy⟩,rfl⟩
      refine ⟨v,hv,QuotientGroup.eq.mpr ?_⟩
      change ((v.val,1)⁻¹ * (v.val,y)) ∈ OrderDual.ofDual a.val.2
      simpa using hu y hy
  rw [he]; exact QuotientGroup.isOpenMap_coe _ (hW.preimage continuous_subtype_val)

private theorem laurent_slice_pair {A B : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] (a : BruhatStructuralPair (A × B))
    : ∃ b : BruhatStructuralPair A, b.val.1 = a.val.1.map (MonoidHom.fst A B) ∧
      OrderDual.ofDual b.val.2 = (OrderDual.ofDual a.val.2).comap (MonoidHom.inl A B) := by
  let J := a.val.1
  let J' := J.map (MonoidHom.fst A B)
  let p := (MonoidHom.fst A B).comp J.subtype
  have hP : p.range = J' := by ext y; exact ⟨fun ⟨x,hx⟩ ↦ ⟨x.val,x.property,hx⟩,fun ⟨x,hx,hxy⟩ ↦ ⟨⟨x,hx⟩,hxy⟩⟩
  have hop : IsOpenMap p := isOpenMap_fst.comp a.property.1.isOpenMap_subtype_val
  have ho : IsOpen (J' : Set A) := isOpenMap_fst _ a.property.1
  have hp' : IsOpenMap p.rangeRestrict := by
    intro V hV
    have he : p.rangeRestrict '' V = Subtype.val ⁻¹' (p '' V) := by
      ext y; exact ⟨fun ⟨x,hx,h⟩ ↦ ⟨x,hx,congrArg Subtype.val h⟩,fun ⟨x,hx,h⟩ ↦ ⟨x,hx,Subtype.ext h⟩⟩
    rw [he]; exact (hop V hV).preimage continuous_subtype_val
  have hc : IsCompactlyGeneratedGroup J' := hP ▸ isCompactlyGeneratedGroup_of_surjective p.rangeRestrict
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _) hp' p.rangeRestrict_surjective a.property.2.1
  exact ⟨⟨(J',_), ho,hc,laurent_slice_good _ a.property.2.2.1,fun x hx ↦ ⟨(x,1),a.property.2.2.2 hx,rfl⟩⟩,rfl,rfl⟩

/-- A slice through a point of the support group descends to the old elementary
quotient after translation. The period subgroup in the new variables makes the map open. -/
private theorem laurent_shifted_stage_slice {A B : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] (a : BruhatStructuralPair (A × B))
    (e : ElementaryLCAPresentation a.quotient) (b : BruhatStructuralPair A)
    (c : ElementaryLCAPresentation b.quotient)
    (hb : b.val.1 = a.val.1.map (MonoidHom.fst A B))
    (hk : OrderDual.ofDual b.val.2 = (OrderDual.ofDual a.val.2).comap (MonoidHom.inl A B))
    (U : OpenSubgroup B) (hu : ∀ u ∈ U, ((1:A),u) ∈ OrderDual.ofDual a.val.2)
    (s : SchwartzBruhatStage e) (z : a.val.1) :
    ∃ v : SchwartzBruhatStage c, ∀ x : b.val.1,
      v (c.equiv (QuotientGroup.mk x)).toAdd = schwartzBruhatStageRealization a e s (z.val * (x.val,1)) := by
  classical
  let X := a.val.1.comap (MonoidHom.inl A B)
  let i : X →* a.val.1 := ((MonoidHom.inl A B).comp X.subtype).codRestrict a.val.1 (fun x ↦ x.property)
  have hX : X ≤ b.val.1 := by rw [hb]; exact fun x hx ↦ ⟨(x,1),hx,rfl⟩
  let j := Subgroup.inclusion hX
  let p := MonoidHom.toAdditive ((e.equiv.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' _)).comp i)
  let q := MonoidHom.toAdditive ((c.equiv.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' _)).comp j)
  have pc : Continuous p := e.equiv.continuous.comp (QuotientGroup.continuous_mk.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  have po : IsOpenMap p := e.equiv.toHomeomorph.isOpenMap.comp (laurent_stage_slice_open a U hu)
  have qc : Continuous q := c.equiv.continuous.comp (QuotientGroup.continuous_mk.comp
    (continuous_subtype_val.subtype_mk _))
  have qo : IsOpenMap q := c.equiv.toHomeomorph.isOpenMap.comp ((QuotientGroup.isOpenMap_coe (N := (OrderDual.ofDual b.val.2).comap b.val.1.subtype)).comp
    ((show IsOpen (X : Set A) from a.property.1.preimage (continuous_id.prodMk continuous_const)).isOpenMap_inclusion hX))
  let f (x : A) := schwartzBruhatStageRealization a e s (z.val * (x,1))
  have hInv (k : A) (h : k ∈ OrderDual.ofDual b.val.2) (x : A) : f (k*x) = f x := by
    rw [hk] at h
    have h' := stage_realization_mul_kernel a e s h (z.val * (x,1))
    have he : z.val * (k*x,1) = (k,1) * (z.val * (x,1)) := by ext <;> simp [mul_left_comm]
    exact (congrArg (schwartzBruhatStageRealization a e s) he).trans h'
  let lift : b.quotient → ℂ := Quotient.lift (fun x : b.val.1 ↦ f x.val) (by
    intro x y h
    have h' := QuotientGroup.eq.mp (show (QuotientGroup.mk x : b.quotient) = QuotientGroup.mk y from Quotient.sound h)
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_right_comm, inv_mul_cancel, one_mul]
      using (hInv (x⁻¹*y).val h' x.val).symm)
  let g := fun w ↦ lift (c.equiv.symm (Multiplicative.ofAdd w))
  have hg (x : b.val.1) : g (c.equiv (QuotientGroup.mk x)).toAdd = f x.val := by
    change lift (c.equiv.symm (c.equiv _)) = _; rw [c.equiv.symm_apply_apply]; rfl
  with_reducible refine (elementarySchwartz_translate_jointly (m := e.realDim) (n := e.torusDim) (r := e.latticeRank) (F := e.finiteFactor)).elim fun M hM ↦ ?_
  let s' := M ((e.equiv (QuotientGroup.mk z)).toAdd,s)
  refine ⟨⟨g,laurent_common p pc po q qc qo ?_ s' g ?_ ?_⟩, hg⟩
  · intro x hx
    change c.equiv (QuotientGroup.mk (j (Additive.toMul x))) = 1
    refine (congrArg c.equiv ((b.quotient_mk_eq_one _).mpr ?_)).trans (map_one _)
    rw [hk]
    apply (a.quotient_mk_eq_one (i (Additive.toMul x))).mp
    exact e.equiv.injective ((show e.equiv (QuotientGroup.mk _) = 1 from hx).trans (map_one _).symm)
  · intro x
    refine (hM _ _ _).trans (Eq.trans ?_ (hg (j x.toMul)).symm)
    change s ((e.equiv (QuotientGroup.mk z)).toAdd + (e.equiv (QuotientGroup.mk (i x.toMul))).toAdd) = f _
    change _ = schwartzBruhatStageRealization a e s (z * i x.toMul).val
    rw [schwartzBruhatStageRealization_apply, dite_eq_left (z * i x.toMul).property]
    change _ = s (e.equiv (QuotientGroup.mk (z * i x.toMul))).toAdd
    exact congrArg (fun u ↦ s (Multiplicative.toAdd u)) ((congrArg e.equiv (QuotientGroup.mk_mul _ z (i x.toMul))).trans (map_mul e.equiv _ _)).symm
  · intro y hy
    obtain ⟨t,ht⟩ := c.equiv.surjective (Multiplicative.ofAdd y)
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective t
    have hval := congrArg Multiplicative.toAdd ht
    change (c.equiv (QuotientGroup.mk x)).toAdd = y at hval
    subst y
    rw [hg]
    unfold f; rw [schwartzBruhatStageRealization_apply]; apply dite_eq_right
    intro h
    have hx : (x.val,1) ∈ a.val.1 := (a.val.1.mul_mem_cancel_left z.property).mp h
    exact hy ⟨Additive.ofMul (⟨x.val,hx⟩ : X),rfl⟩

private theorem laurent_stage_slice_mem {A B : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] (a : BruhatStructuralPair (A × B))
    (e : ElementaryLCAPresentation a.quotient) (b : BruhatStructuralPair A)
    (c : ElementaryLCAPresentation b.quotient) (hb : b.val.1 = a.val.1.map (MonoidHom.fst A B))
    (hk : OrderDual.ofDual b.val.2 = (OrderDual.ofDual a.val.2).comap (MonoidHom.inl A B))
    (U : OpenSubgroup B) (hu : ∀ u ∈ U, ((1:A),u) ∈ OrderDual.ofDual a.val.2)
    (s : SchwartzBruhatStage e) (y : B) : ∃ v : SchwartzBruhatStage c, ∀ x : A,
      schwartzBruhatStageRealization b c v x = schwartzBruhatStageRealization a e s (x,y) := by
  classical
  by_cases h : ∃ x : A, (x,y) ∈ a.val.1
  · obtain ⟨t,ht⟩ := h
    let z : a.val.1 := ⟨(t,y),ht⟩
    let t' : b.val.1 := ⟨t,hb ▸ (show t ∈ a.val.1.map (MonoidHom.fst A B) from ⟨(t,y),ht,rfl⟩)⟩
    with_reducible refine (laurent_shifted_stage_slice a e b c hb hk U hu s z).elim fun v hv ↦ ?_
    with_reducible refine (elementarySchwartz_translate_jointly (m := c.realDim) (n := c.torusDim) (r := c.latticeRank) (F := c.finiteFactor)).elim fun M hM ↦ ?_
    refine ⟨M ((c.equiv (QuotientGroup.mk t'⁻¹)).toAdd,v),fun x ↦ ?_⟩
    rw [schwartzBruhatStageRealization_apply b]
    by_cases hx : x ∈ b.val.1
    · rw [dite_eq_left hx,hM]
      let u : b.val.1 := ⟨x,hx⟩
      change v ((c.equiv (QuotientGroup.mk t'⁻¹) * c.equiv (QuotientGroup.mk u)).toAdd) = _
      refine Eq.trans (congrArg (fun u ↦ v (Multiplicative.toAdd u)) ((congrArg c.equiv (QuotientGroup.mk_mul _ t'⁻¹ u)).trans (map_mul c.equiv _ _)).symm) ((hv _).trans ?_)
      apply congrArg (schwartzBruhatStageRealization a e s)
      exact Prod.ext (mul_inv_cancel_left t x) (mul_one y)
    · have hxy : (x,y) ∉ a.val.1 := fun hxy ↦ hx (hb ▸ ⟨(x,y),hxy,rfl⟩)
      rw [dite_eq_right hx,schwartzBruhatStageRealization_apply,dite_eq_right hxy]
  · refine ⟨0,fun x ↦ ?_⟩
    rw [map_zero,Pi.zero_apply,schwartzBruhatStageRealization_apply,dite_eq_right (fun hxy ↦ h ⟨x,hxy⟩)]

/-- Slicing at a fixed new coordinate is a continuous linear map from the elementary
stage to the old Schwartz–Bruhat space. -/
private theorem laurent_stage_slice_clm {A B : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] (a : BruhatStructuralPair (A × B))
    (e : ElementaryLCAPresentation a.quotient) (U : OpenSubgroup B)
    (hu : ∀ u ∈ U, ((1:A),u) ∈ OrderDual.ofDual a.val.2) (y : B) :
    ∃ L : SchwartzBruhatStage e →L[ℂ] SchwartzBruhat A, ∀ f x,
      L f x = schwartzBruhatStageRealization a e f (x,y) := by
  classical
  with_reducible refine (laurent_slice_pair a).elim fun b hbhk ↦ ?_
  obtain ⟨hb,hk⟩ := hbhk
  let c := b.elementary.some
  let h (f : SchwartzBruhatStage e) := laurent_stage_slice_mem a e b c hb hk U hu f y
  let j (f : SchwartzBruhatStage e) := (h f).choose
  have hj (f) (x) := (h f).choose_spec x
  have hinj : Injective (schwartzBruhatStageRealization b c) := fun s t he ↦
    schwartzBruhatStageInclusion_injective b c (Subtype.ext he)
  let J : SchwartzBruhatStage e →ₗ[ℂ] SchwartzBruhatStage c :=
    { toFun := j
      map_add' := fun f g ↦ hinj (funext fun x ↦ ((hj (f+g) x).trans (congrFun ((schwartzBruhatStageRealization a e).map_add f g) (x,y))).trans
        ((congrArg₂ (· + ·) (hj f x) (hj g x)).symm.trans (congrFun ((schwartzBruhatStageRealization b c).map_add _ _) x).symm))
      map_smul' := fun z f ↦ hinj (funext fun x ↦ ((hj (z • f) x).trans (congrFun ((schwartzBruhatStageRealization a e).map_smul z f) (x,y))).trans
        ((congrArg (z • ·) (hj f x)).symm.trans (congrFun ((schwartzBruhatStageRealization b c).map_smul z _) x).symm)) }
  let : BarrelledSpace ℂ (SchwartzBruhatStage e) := isFrechetTVS_barrelled elementarySchwartz_isFrechet
  have hcont : Continuous J := by
    apply continuous_toElementarySchwartz_of_eval J
    intro x
    obtain ⟨u,hu'⟩ := QuotientGroup.mk_surjective (c.equiv.symm (Multiplicative.ofAdd x))
    let L := (LinearMap.proj (u.val,y)).comp (schwartzBruhatStageRealization a e)
    refine ⟨⟨L,continuous_schwartzBruhatStage_eval a e (u.val,y)⟩,fun f ↦ ?_⟩
    have hh := hj f u.val
    have hh' := (schwartzBruhatStageRealization_apply b c (j f) u.val).trans (dite_eq_left u.property)
    replace hh := hh'.symm.trans hh
    exact hh.symm.trans (congrArg (j f) (congrArg Multiplicative.toAdd ((congrArg c.equiv hu').trans (c.equiv.apply_symm_apply _))))
  exact ⟨(⟨schwartzBruhatStageInclusion b c, continuous_schwartzBruhatStageInclusion b c⟩ :
    SchwartzBruhatStage c →L[ℂ] SchwartzBruhat A).comp ⟨J,hcont⟩,fun f x ↦ hj f x⟩

open Classical in
private theorem laurent_step_injective {I V : Type*} [PartialOrder I] [AddCommGroup V]
    (b : I →₀ V) (h : ∀ m : I, (∑ i ∈ b.support, if i ≤ m then b i else 0) = 0) : b = 0 := by
  classical
  by_contra hn
  obtain ⟨i,hi⟩ := Finset.exists_minimal (Finsupp.support_nonempty_iff.mpr hn)
  have hh := h i
  rw [Finset.sum_eq_single i (fun j hj hji ↦ ite_eq_right fun h ↦ hji (hi.eq_of_le hj h))
    (fun h ↦ False.elim (h hi.1)), ite_eq_left le_rfl] at hh
  exact (Finsupp.mem_support_iff.mp hi.1) hh

open Classical in
private theorem laurent_interp {I : Type*} [PartialOrder I] [Fintype I] :
    ∃ c : I → I → ℂ, ∀ j m : I, (∑ i, if i ≤ m then c j i else 0) = if m = j then 1 else 0 := by
  let L : (I → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun m ↦ ∑ i : I,
    if i ≤ m then LinearMap.proj i else 0
  have hL (u : I → ℂ) (m : I) : L u m = ∑ i : I, if i ≤ m then u i else 0 := by
    change (∑ i : I, if i ≤ m then LinearMap.proj i else (0 : (I → ℂ) →ₗ[ℂ] ℂ)) u = _
    rw [LinearMap.sum_apply]; apply Finset.sum_congr rfl; intro i _; split <;> rfl
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    let b := Finsupp.equivFunOnFinite.symm u
    have : b = 0 := laurent_step_injective b (fun m ↦ by
      have h := congrFun hu m
      rw [hL] at h
      refine Eq.trans (Finset.sum_subset (f := fun i ↦ if i ≤ m then b i else 0) (Finset.subset_univ b.support) ?_) ?_
      · intro i _ hn
        simp [Finsupp.notMem_support_iff.mp hn]
      · exact h)
    exact congrArg Finsupp.toFun this
  have hs := LinearMap.surjective_of_injective hi
  choose c hc using fun j : I ↦ hs (fun m ↦ if m = j then (1 : ℂ) else 0)
  exact ⟨c,fun j m ↦ (hL _ _).symm.trans (congrFun (hc j) m)⟩
open Classical TensorProduct in
private theorem laurent_tensor_step_injective {I V W : Type*} [PartialOrder I] [AddMonoid I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (j : V →ₗ[ℂ] W) (hj : Injective j)
    (Q : (V ⊗[ℂ] AddMonoidAlgebra ℂ I) →ₗ[ℂ] (I → W))
    (hQ : ∀ v i m, Q (v ⊗ₜ[ℂ] AddMonoidAlgebra.single i 1) m = if i ≤ m then j v else 0) : Injective Q := by
  apply (injective_iff_map_eq_zero Q).mpr
  intro t ht
  let c := TensorProduct.equivFinsuppOfBasisRight (M := V) (AddMonoidAlgebra.basis I ℂ)
  obtain ⟨b,rfl⟩ := c.symm.surjective t
  suffices b = 0 by rw [this,map_zero]
  apply laurent_step_injective
  intro m
  apply hj
  rw [map_zero,map_sum]
  have hh := congrFun ht m
  change Q ((TensorProduct.equivFinsuppOfBasisRight _).symm b) m = 0 at hh
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,Finsupp.sum,map_sum,Finset.sum_apply] at hh
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hh
  change j (if i ≤ m then b i else 0) = Q (b i ⊗ₜ[ℂ] AddMonoidAlgebra.single i 1) m
  rw [hQ]; split <;> simp

open Classical TensorProduct in
private theorem laurent_tensor_ext {I V W : Type*} [AddMonoid I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {L L' : (V ⊗[ℂ] AddMonoidAlgebra ℂ I) →ₗ[ℂ] W}
    (h : ∀ v i, L (v ⊗ₜ[ℂ] AddMonoidAlgebra.single i 1) = L' (v ⊗ₜ[ℂ] AddMonoidAlgebra.single i 1)) : L = L' := by
  let c := TensorProduct.equivFinsuppOfBasisRight (M := V) (AddMonoidAlgebra.basis I ℂ)
  refine LinearMap.ext fun t ↦ ?_
  obtain ⟨b,rfl⟩ := c.symm.surjective t
  change L ((TensorProduct.equivFinsuppOfBasisRight _).symm b) = _
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,Finsupp.sum,map_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h _ i

open Classical in
/-- On the finite exponent box, express each point indicator in the basis of upper-set
indicators. The same coefficients interpolate the samples outside the box by stabilization. -/
private theorem laurent_grid_lift {I E T V W : Type*} [SemilatticeInf I] [LocallyFiniteOrder I]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] [IsTopologicalAddGroup T] [ContinuousConstSMul ℂ T]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [AddCommGroup W] [Module ℂ W]
    (j : V →ₗ[ℂ] W) (B : I → V →L[ℂ] T) (Q : T →ₗ[ℂ] (I → W))
    (hQ : ∀ i v m, Q (B i v) m = if i ≤ m then j v else 0)
    (s : I → E →L[ℂ] V) (l u : I) (hlu : l ≤ u)
    (h0 : ∀ m, ¬ l ≤ m → ∀ f, s m f = 0)
    (hu : ∀ m, l ≤ m → ∀ f, s (m ⊓ u) f = s m f) :
    ∃ H : E →L[ℂ] T, ∀ f m, Q (H f) m = j (s m f) := by
  let K := Set.Icc l u
  let : Fintype K := inferInstanceAs (Fintype (Set.Icc l u))
  obtain ⟨c,hc⟩ := laurent_interp (I := K)
  let H : E →L[ℂ] T := ∑ k : K, ∑ i : K, c k i • (B i.val).comp (s k.val)
  refine ⟨H, fun f m ↦ ?_⟩
  have h (k : K) : (∑ i : K, c k i • Q (B i.val (s k.val f)) m) =
      (∑ i : K, if i.val ≤ m then c k i else 0) • j (s k.val f) := by
    rw [Finset.sum_smul]; apply Finset.sum_congr rfl
    intro i _; rw [hQ]; split <;> simp
  simp only [H,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,h]
  by_cases hm : l ≤ m
  · let t : K := ⟨m ⊓ u,le_inf hm hlu,inf_le_right⟩
    have he (k : K) : (∑ i : K, if i.val ≤ m then c k i else 0) = if t = k then 1 else 0 := by
      refine Eq.trans (Finset.sum_congr rfl (g := fun i : K ↦ if i ≤ t then c k i else 0) fun i _ ↦ if_congr ?_ rfl rfl) ?_
      · exact (le_inf_iff.trans (and_iff_left i.property.2)).symm
      · by_cases htk : t = k <;> simpa only [htk,ite_true,ite_false] using hc k t
    simp only [he,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact congrArg j (hu m hm f)
  · have he (i : K) : ¬ i.val ≤ m := fun hi ↦ hm (i.property.1.trans hi)
    simp [he,h0 m hm]

/-- If samples can be lifted continuously on each stage, injectivity of the sampling map
on the target makes the lifts compatible and gives a continuous lift on the whole space. -/
private theorem laurent_glue {G V W : Type*} [CommGroup G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [PolynormableSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    (Q : V →ₗ[ℂ] W) (hi : Injective Q) (P : (G → ℂ) →ₗ[ℂ] W)
    (h : ∀ (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient),
       ∃ H : SchwartzBruhatStage e →L[ℂ] V, ∀ s, Q (H s) = P (schwartzBruhatStageRealization a e s)) :
    ∃ H : SchwartzBruhat G →L[ℂ] V, ∀ f, Q (H f) = P f.val := by
  let c := LinearEquiv.ofInjective Q hi
  have hr : schwartzBruhatSubmodule G ≤ Q.range.comap P := by
    refine iSup_le fun a ↦ iSup_le fun e ↦ ?_
    rintro _ ⟨s,rfl⟩
    exact ⟨(h a e).choose s,(h a e).choose_spec s⟩
  let M : SchwartzBruhat G →ₗ[ℂ] V := c.symm.toLinearMap.comp
    ((P.comp (schwartzBruhatSubmodule G).subtype).codRestrict _ fun f ↦ hr f.property)
  have hM (f : SchwartzBruhat G) : Q (M f) = P f.val := congrArg Subtype.val (c.apply_symm_apply _)
  refine ⟨⟨M, laurent_cont_of_stages M (fun a e ↦ ?_)⟩,hM⟩
  exact (h a e).choose.continuous.congr fun s ↦ hi (((h a e).choose_spec s).trans (hM (schwartzBruhatStageInclusion a e s)).symm)

open Classical in
private theorem laurent_recover_equiv {G V X W : Type*} [CommGroup G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [PolynormableSpace ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (L : V →L[ℂ] X) (i : X →L[ℂ] SchwartzBruhat G) (P : (G → ℂ) →ₗ[ℂ] W)
    (Q : V →ₗ[ℂ] W) (hi : Injective Q) (hQ : ∀ t, Q t = P (i (L t)).val)
    (hsep : ∀ x : X, P (i x).val = 0 → x = 0)
    (h : ∀ (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient),
       ∃ H : SchwartzBruhatStage e →L[ℂ] V, ∀ s, Q (H s) = P (schwartzBruhatStageRealization a e s)) :
    ∃ E : V ≃L[ℂ] X, ∀ t, E t = L t := by
  with_reducible refine (laurent_glue Q hi P h).elim fun H hH ↦ ?_
  let J := H.comp i
  have left (v : V) : J (L v) = v := hi ((hH _).trans (hQ v).symm)
  have right (x : X) : L (J x) = x := by
    apply sub_eq_zero.mp; apply hsep
    have he := (hQ (J x)).symm.trans (hH (i x))
    rw [map_sub]; change P ((i (L (J x))).val - (i x).val) = 0
    rwa [map_sub,sub_eq_zero]
  exact ⟨⟨LinearEquiv.ofLinearMap L.toLinearMap J.toLinearMap (LinearMap.ext right) (LinearMap.ext left),L.continuous,J.continuous⟩,fun _ ↦ rfl⟩

private theorem laurent_pow_zero (w : Places) (π : (L(w))ˣ)
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (L(w)) (WithZero (Multiplicative ℤ))) π.val) :
    Tendsto (fun n : ℕ ↦ π.val ^ n) atTop (𝓝 0) := by
  apply Valued.tendsto_zero_pow_of_le_exp_neg_one
  exact (hπ.trans (congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (w.valuedAdicCompletion_surjective F)))).le

private theorem laurent_lower {K : Type*} [NormedField K] (p : Kˣ)
    (hp : Tendsto (fun n : ℕ ↦ p.val ^ n) atTop (𝓝 0)) {s : Set K} (hs : IsCompact s) :
    ∃ l : ℤ, ∀ m : ℤ, (p ^ m).val ∈ s → l ≤ m := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs.isBounded
  have hn := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hp
  have hpos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hpos).mpr hn)).eventually_gt_atTop r)
  refine ⟨-(N : ℤ),fun m hm ↦ ?_⟩
  by_contra! hh
  let n := (-m).toNat
  have he : m = -(n : ℤ) := by dsimp [n]; omega
  have hnN : n ≥ N := by omega
  have hle := Metric.mem_closedBall.mp (hr hm)
  rw [dist_zero_right, Units.val_zpow_eq_zpow_val,he,zpow_neg,zpow_natCast,norm_inv,norm_pow,← inv_pow] at hle
  exact (hN n hnN).not_ge hle

open Classical in
private theorem laurent_clip {D : Finset Places} (π : ∀ w : D, (L(w.val))ˣ)
    (hπ : ∀ w : D, Valuation.IsUniformizer (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val)
    (U : OpenSubgroup (Multiplicative (FinitePlaceProduct F D))) :
    ∃ r : D → ℤ, ∀ u : D → ℤ, r ≤ u → ∀ m : D → ℤ,
      Multiplicative.ofAdd (fun w ↦ (π w ^ ((m ⊓ u) w)).val - (π w ^ m w).val) ∈ U := by
  let H := U.toSubgroup.toAddSubgroup'
  have h (w : D) : Tendsto (fun n : ℕ ↦ Pi.single (M := fun v : D ↦ L(v.val)) w ((π w).val ^ n)) atTop (𝓝 (0 : FinitePlaceProduct F D)) := by
    have hc : Continuous (Pi.single (M := fun v : D ↦ L(v.val)) w) := continuous_single (A := fun w : D ↦ L(w.val)) w
    have hh := (hc.tendsto 0).comp (laurent_pow_zero _ (π w) (hπ w))
    rw [Pi.single_zero] at hh
    exact hh
  choose N hN using fun w : D ↦ eventually_atTop.mp ((h w) (show (H : Set _) ∈ 𝓝 (0 : FinitePlaceProduct F D) from U.mem_nhds_one))
  refine ⟨fun w ↦ N w, fun u hu m ↦ ?_⟩
  let x : FinitePlaceProduct F D := fun w ↦ (π w ^ ((m ⊓ u) w)).val - (π w ^ m w).val
  change x ∈ H
  rw [← Finset.univ_sum_single x]
  apply H.sum_mem; intro w _
  change Pi.single w ((π w ^ (min (m w) (u w))).val - (π w ^ m w).val) ∈ H
  by_cases hw : m w ≤ u w
  · simp [min_eq_left hw]
  · rw [min_eq_right (le_of_not_ge hw),Pi.single_sub]
    have hm (k : ℤ) (hk : (N w : ℤ) ≤ k) : Pi.single w ((π w ^ k).val) ∈ H := by
      lift k to ℕ using (by omega) with k
      simpa using hN w k (by exact_mod_cast hk)
    exact H.sub_mem (hm _ (hu w)) (hm _ ((hu w).trans (le_of_not_ge hw)))

/-- Bound the projection of the support subgroup by compact generation. An open period
subgroup in the new variables then gives a uniform upper cutoff for all power samples. -/
private theorem laurent_stage_bounds {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] (D : Finset Places)
    (π : ∀ w : D, (L(w.val))ˣ) (hπ : ∀ w : D, Valuation.IsUniformizer
      (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val)
    (a : BruhatStructuralPair (A × Multiplicative (FinitePlaceProduct F D)))
    (e : ElementaryLCAPresentation a.quotient) :
    ∃ (U : OpenSubgroup (Multiplicative (FinitePlaceProduct F D))) (l u : D → ℤ),
      l ≤ u ∧ (∀ y ∈ U, ((1:A),y) ∈ OrderDual.ofDual a.val.2) ∧
      ∀ (s : SchwartzBruhatStage e) (m : D → ℤ) (x : A),
        (¬ l ≤ m → schwartzBruhatStageRealization a e s (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val)) = 0) ∧
        schwartzBruhatStageRealization a e s (x,Multiplicative.ofAdd (fun w ↦ (π w ^ ((m ⊓ u) w)).val)) =
          schwartzBruhatStageRealization a e s (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val)) := by
  classical
  let B := Multiplicative (FinitePlaceProduct F D)
  let : T2Space B := inferInstanceAs (T2Space (FinitePlaceProduct F D))
  let (w : D) : ProperSpace (L(w.val)) := properSpace_adicCompletion w.val
  let : LocallyCompactSpace B := inferInstanceAs (LocallyCompactSpace (FinitePlaceProduct F D))
  with_reducible refine (stage_kernel_contains_small_powers a e).elim fun W hh ↦ ?_
  have hW := hh.1
  have hk := hh.2
  have hpre : (fun y : B ↦ ((1:A),y)) ⁻¹' W ∈ 𝓝 1 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hW
  with_reducible refine (finitePlaceProduct_smallSubgroups F D hpre).elim fun V hv ↦ ?_
  obtain ⟨hV,hVW⟩ := hv
  let U : OpenSubgroup B := ⟨V,hV⟩
  have hu (y : B) (hy : y ∈ U) : ((1:A),y) ∈ OrderDual.ofDual a.val.2 :=
    hk _ fun k ↦ by simpa using hVW (V.pow_mem hy k)
  with_reducible refine (laurent_clip π hπ U).elim fun r hr ↦ ?_
  have hcg := a.property.2.1
  unfold IsCompactlyGeneratedGroup at hcg
  with_reducible refine hcg.elim fun C hCgen ↦ ?_
  have hCc := hCgen.2.1
  have hC := hCgen.2.2
  let p : a.val.1 →* B := (MonoidHom.snd A B).comp a.val.1.subtype
  with_reducible refine (finitePlaceProduct_mem_compactSubgroup F D (hCc.image (continuous_snd.comp continuous_subtype_val) : IsCompact (p '' C))).elim fun H hhH ↦ ?_
  have hH := hhH.1
  have hCH := hhH.2
  have hb : ⊤ ≤ H.comap p := hC ▸ ((H.comap p).closure_le.mpr (fun z hz ↦ hCH (mem_image_of_mem p hz)))
  have hc (w : D) : IsCompact ((fun y : B ↦ y.toAdd w) '' (H : Set B)) := hH.image ((continuous_apply w).comp continuous_toAdd)
  choose l hl using fun w : D ↦ laurent_lower (π w) (laurent_pow_zero w.val (π w) (hπ w)) (hc w)
  let u := l ⊔ r
  refine ⟨U,l,u,le_sup_left,hu,fun s m x ↦ ⟨fun hm ↦ ?_,?_⟩⟩
  · rw [schwartzBruhatStageRealization_apply]; apply dite_eq_right
    intro hx; apply hm
    have hp := hb (Subgroup.mem_top (x := (⟨_,hx⟩ : a.val.1)))
    exact fun w ↦ hl w _ ⟨_,hp,rfl⟩
  · have hk' := hu _ (hr u le_sup_right m)
    have he := stage_realization_mul_kernel a e s hk' (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val))
    refine Eq.trans (congrArg (schwartzBruhatStageRealization a e s) (Prod.ext (one_mul x).symm ?_)) he
    exact funext fun w ↦ (sub_add_cancel _ _).symm

private theorem laurent_orbit (w : Places) (π : (L(w))ˣ)
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (L(w)) (WithZero (Multiplicative ℤ))) π.val)
    {y : L(w)} (hy : y ≠ 0) : ∃ (u : (L(w))ˣ) (m : ℤ), u.val ∈ O(w) ∧ (u⁻¹).val ∈ O(w) ∧
      y = u.val * (π ^ m).val := by
  let v : Valuation (L(w)) (WithZero (Multiplicative ℤ)) := Valued.v
  have hp : v π.val = WithZero.exp (-1 : ℤ) := hπ.trans
    (congrArg Units.val (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (w.valuedAdicCompletion_surjective F)))
  let m := -(v y).log
  have hpow : v (π ^ m).val = v y := by
    rw [Units.val_zpow_eq_zpow_val,map_zpow₀,hp,← WithZero.exp_zsmul]
    simpa [m] using WithZero.exp_log ((map_ne_zero v).mpr hy)
  let u := Units.mk0 y hy / π ^ m
  have hv : v u.val = 1 := by rw [show u.val = y / (π ^ m).val from Units.val_div_eq_div_val _ _,map_div₀,hpow,div_self ((map_ne_zero v).mpr hy)]
  refine ⟨u,m,(HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr hv.le,?_,?_⟩
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers]; rw [Units.val_inv_eq_inv_val,map_inv₀,show Valued.v u.val = 1 from hv,inv_one]
  · exact (congrArg Units.val (div_mul_cancel (Units.mk0 y hy) (π ^ m))).symm

open Classical in
private theorem laurent_units_extend {S T : Finset Places} (u : ∀ w : ↥(T \ S), (L(w.val))ˣ)
    (hu : ∀ w, (u w).val ∈ O(w.val) ∧ ((u w)⁻¹).val ∈ O(w.val)) :
    ∃ g : relativeIntegralIdeleUnits F S T, g.val.val.1 = 1 ∧
      (∀ w : T, w.val ∈ S → g.val.val.2 w = 1) ∧
      ∀ w : ↥(T \ S), g.val.val.2 ⟨w.val,(Finset.mem_sdiff.mp w.property).1⟩ = (u w).val := by
  let t (w : T) : (L(w.val))ˣ := if h : w.val ∈ S then 1 else u ⟨w.val,Finset.mem_sdiff.mpr ⟨w.property,h⟩⟩
  let g : (SAdeleRing F T)ˣ := ⟨(1,fun w ↦ (t w).val),(1,fun w ↦ ((t w)⁻¹).val),
    Prod.ext (one_mul _) (funext fun w ↦ (t w).val_inv),Prod.ext (one_mul _) (funext fun w ↦ (t w).inv_val)⟩
  have hone (w : T) (hw : w.val ∈ S) : g.val.2 w = 1 := congrArg Units.val (dite_eq_left (α := (L(w.val))ˣ) hw : t w = 1)
  have hnew (w : T) (hw : w.val ∉ S) : t w = u ⟨w.val,Finset.mem_sdiff.mpr ⟨w.property,hw⟩⟩ := dite_eq_right hw
  have hmem := (mem_relativeIntegralIdeleUnits_iff (S := S) g).mpr ⟨rfl,hone,fun w hw ↦ by
    change (t w).val ∈ _ ∧ ((t w)⁻¹).val ∈ _
    rw [hnew w hw]; exact hu ⟨w.val,Finset.mem_sdiff.mpr ⟨w.property,hw⟩⟩⟩
  exact ⟨⟨g,hmem⟩,rfl,hone,fun w ↦ congrArg Units.val (hnew _ (Finset.mem_sdiff.mp w.property).2)⟩

open Classical in
/-- Integral units move every tuple of nonzero new coordinates to a tuple of uniformizer
powers. Continuity recovers the slices where one or more coordinates vanish. -/
private theorem laurent_sample_separates {S T : Finset Places} (hST : S ⊆ T)
    (d : Multiplicative (SAdeleRing F T) ≃ₜ* Multiplicative (SAdeleRing F S) × Multiplicative (FinitePlaceProduct F (T \ S)))
    (hd : ∀ x : SAdeleRing F T, d (Multiplicative.ofAdd x) =
      (Multiplicative.ofAdd (x.1,fun w : S ↦ x.2 ⟨w.val,hST w.property⟩),
       Multiplicative.ofAdd (fun w : ↥(T \ S) ↦ x.2 ⟨w.val,(Finset.mem_sdiff.mp w.property).1⟩)))
    (π : ∀ w : ↥(T \ S), (L(w.val))ˣ) (hπ : ∀ w : ↥(T \ S), Valuation.IsUniformizer
      (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val)
    (f : SchwartzBruhat (Multiplicative (SAdeleRing F T)))
    (hf : f ∈ Representation.invariants ((schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
      (relativeIntegralIdeleUnits F S T).subtype))
    (hs : ∀ x : Multiplicative (SAdeleRing F S), ∀ m : ↥(T \ S) → ℤ,
      f (d.symm (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val))) = 0) : f = 0 := by
  let D := T \ S
  have hnon (x : Multiplicative (SAdeleRing F S)) (y : FinitePlaceProduct F D) (hy : ∀ w, y w ≠ 0) :
      f (d.symm (x,Multiplicative.ofAdd y)) = 0 := by
    choose u m hu1 hu2 he using fun w : D ↦ laurent_orbit w.val (π w) (hπ w) (hy w)
    with_reducible refine (laurent_units_extend u (fun w ↦ ⟨hu1 w,hu2 w⟩)).elim fun g hh ↦ ?_
    let z := d.symm (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val))
    have hz := (hd z.toAdd).symm.trans (d.apply_symm_apply _)
    let v : Multiplicative (SAdeleRing F T) := Multiplicative.ofAdd (g.val.val * z.toAdd)
    have hv : d v = (x,Multiplicative.ofAdd y) := by
      refine (hd v.toAdd).trans (Prod.ext ?_ ?_)
      · have hz1 := congrArg Prod.fst hz
        refine Eq.trans ?_ hz1
        apply Multiplicative.ext; apply Prod.ext
        · exact (congrArg (· * z.toAdd.1) hh.1).trans (one_mul _)
        · exact funext fun w ↦ (congrArg (· * _) (hh.2.1 ⟨w.val,hST w.property⟩ w.property)).trans (one_mul _)
      · refine funext fun w ↦ ?_
        refine Eq.trans (congrArg₂ (· * ·) (hh.2.2 w) (congrFun (congrArg (fun p ↦ p.2.toAdd) hz) w)) (he w).symm
    have hg := congrArg (fun k : SchwartzBruhat (Multiplicative (SAdeleRing F T)) ↦ k z) (hf g⁻¹)
    change f (Multiplicative.ofAdd ((g.val⁻¹)⁻¹.val * z.toAdd)) = f z at hg
    rw [inv_inv] at hg
    exact (congrArg f ((congrArg d.symm hv).symm.trans (d.symm_apply_apply _))).trans (hg.trans (hs x m))
  apply Subtype.ext; funext z
  let x := (d z).1
  let y := (d z).2.toAdd
  let yn (n : ℕ) : FinitePlaceProduct F D := fun w ↦ if y w = 0 then (π w).val ^ n else y w
  have hlim : Tendsto yn atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr; intro w
    by_cases hw : y w = 0
    · simpa only [yn,hw,ite_true] using laurent_pow_zero w.val (π w) (hπ w)
    · simpa only [yn,hw,ite_false] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ y w) atTop (𝓝 (y w)))
  have hn (n : ℕ) : ∀ w, yn n w ≠ 0 := fun w ↦ by dsimp only [yn]; split <;> simp_all only [ne_eq,pow_ne_zero,Units.ne_zero,not_false_eq_true]
  have hc : Continuous (fun v : FinitePlaceProduct F D ↦ f (d.symm (x,Multiplicative.ofAdd v))) :=
    (schwartzBruhat_continuous f).comp (d.symm.continuous.comp (continuous_const.prodMk continuous_ofAdd))
  have hzero := tendsto_nhds_unique ((hc.tendsto y).comp hlim) (tendsto_const_nhds.congr (fun n ↦ (hnon x (yn n) (hn n)).symm))
  exact (congrArg f (d.symm_apply_apply z)).symm.trans hzero

open Classical in
private theorem laurent_stage_interp {A Z : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousConstSMul ℂ Z] (D : Finset Places)
    (π : ∀ w : D, (L(w.val))ˣ) (hπ : ∀ w : D, Valuation.IsUniformizer
      (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val)
    (B : (D → ℤ) → SchwartzBruhat A →L[ℂ] Z) (Q : Z →ₗ[ℂ] ((D → ℤ) → A → ℂ))
    (hQ : ∀ i v m, Q (B i v) m = if i ≤ m then v.val else 0)
    (a : BruhatStructuralPair (A × Multiplicative (FinitePlaceProduct F D))) (e : ElementaryLCAPresentation a.quotient) :
    ∃ H : SchwartzBruhatStage e →L[ℂ] Z, ∀ s m x,
      Q (H s) m x = schwartzBruhatStageRealization a e s (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val)) := by
  let (w : D) : ProperSpace (L(w.val)) := properSpace_adicCompletion w.val
  let : T2Space (Multiplicative (FinitePlaceProduct F D)) := inferInstanceAs (T2Space (FinitePlaceProduct F D))
  let : LocallyCompactSpace (Multiplicative (FinitePlaceProduct F D)) := inferInstanceAs (LocallyCompactSpace (FinitePlaceProduct F D))
  with_reducible refine (laurent_stage_bounds D π hπ a e).elim fun U hU ↦ hU.elim fun l hl ↦ hl.elim fun u hu ↦ ?_
  have h (m : D → ℤ) := laurent_stage_slice_clm a e U hu.2.1 (Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val))
  let s m := (h m).choose
  have hs m := (h m).choose_spec
  let j := (schwartzBruhatSubmodule A).subtype
  have hz (m) (hm : ¬ l ≤ m) (f) : s m f = 0 := Subtype.ext (funext fun x ↦ ((hs m f x).trans ((hu.2.2 f m x).1 hm)))
  have hc (m) (_ : l ≤ m) (f) : s (m ⊓ u) f = s m f := Subtype.ext (funext fun x ↦
    ((hs _ f x).trans (hu.2.2 f m x).2).trans (hs _ f x).symm)
  have hgrid := laurent_grid_lift (V := SchwartzBruhat A) j B Q (fun i v m ↦ (hQ i v m).trans (by
    by_cases hh : i ≤ m <;> simp only [hh, ite_true, ite_false]; rfl)) s l u hu.1 hz hc
  with_reducible refine hgrid.elim fun H hH ↦ ?_
  exact ⟨H,fun f m x ↦ (congrFun (hH f m) x).trans (hs m f x)⟩

open Classical in
private theorem laurent_ball_step (D : Finset Places) (π : ∀ w : D, (L(w.val))ˣ)
    (hπ : ∀ w : D, Valuation.IsUniformizer (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val)
    (a m : D → ℤ) : (∏ w, finitePlaceBallIndicator w.val (π w) (a w) (π w ^ m w).val) = if a ≤ m then 1 else 0 := by
  by_cases h : a ≤ m
  · rw [ite_eq_left h]; exact Finset.prod_eq_one fun i _ ↦ (finitePlaceBallIndicator_at_power i.val _ (hπ i) _ _).trans (ite_eq_left (h i))
  · rw [ite_eq_right h]; obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((finitePlaceBallIndicator_at_power i.val _ (hπ i) _ _).trans (ite_eq_right hi))

private theorem laurent_tmul_clm {X I : Type*} [AddMonoid I] [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X] (i : I) :
    ∃ B : X →L[ℂ] InductiveTensor X (FinestLocallyConvex (AddMonoidAlgebra ℂ I)),
      ∀ x, B x = x ⊗ₜ[ℂ] AddMonoidAlgebra.single i 1 := by
  let P := FinestLocallyConvex (AddMonoidAlgebra ℂ I)
  let : T2Space P := finestLocallyConvex_t2 _
  let Z := InductiveTensor X P
  let v : P := AddMonoidAlgebra.single i 1
  exact ⟨⟨(TensorProduct.mk ℂ X P).flip v, ((continuous_inductiveTensor_iff (E := X) (F := P) (LinearMap.id : Z →ₗ[ℂ] Z)).mp continuous_id).2 v⟩,fun _ ↦ rfl⟩

private theorem laurent_pull_submodule {G C : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] (d : C ≃ₜ* G)
    (V : Submodule ℂ (SchwartzBruhat C)) :
    ∃ i : V →L[ℂ] SchwartzBruhat G, ∀ f x, i f x = f.val (d.symm x) := by
  let E := schwartzBruhatPullbackEquiv d.symm
  exact ⟨E.toContinuousLinearMap.comp V.subtypeL,fun _ _ ↦ rfl⟩

open Classical in
private theorem laurent_sample_equiv {A V : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (D : Finset Places) (π : ∀ w : D, (L(w.val))ˣ) (hπ : ∀ w : D, Valuation.IsUniformizer
      (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val)
    (L : InductiveTensor (SchwartzBruhat A) (FinestLocallyConvex (AddMonoidAlgebra ℂ (D → ℤ))) →L[ℂ] V)
    (i : V →L[ℂ] SchwartzBruhat (A × Multiplicative (FinitePlaceProduct F D)))
    (hstep : ∀ (f : SchwartzBruhat A) (a m : D → ℤ) (x : A), i (L (f ⊗ₜ[ℂ] AddMonoidAlgebra.single a 1))
        (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val)) = if a ≤ m then f x else 0)
    (hsepar : ∀ v : V, (∀ (x : A) (m : D → ℤ), i v (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val)) = 0) → v = 0) :
    ∃ E : InductiveTensor (SchwartzBruhat A) (FinestLocallyConvex (AddMonoidAlgebra ℂ (D → ℤ))) ≃L[ℂ] V, ∀ t, E t = L t := by
  let X := SchwartzBruhat A
  let I := ↥D → ℤ
  let G := A × Multiplicative (FinitePlaceProduct F D)
  let Z := InductiveTensor X (FinestLocallyConvex (AddMonoidAlgebra ℂ I))
  let : T2Space X := laurent_schwartz_t2 A
  let : T2Space (FinestLocallyConvex (AddMonoidAlgebra ℂ I)) := finestLocallyConvex_t2 _
  let : IsTopologicalAddGroup Z := PolynormableSpace.isTopologicalAddGroup ℂ Z
  let : ContinuousSMul ℂ Z := (PolynormableSpace.withSeminorms ℂ Z).continuousSMul
  let y (m : I) : Multiplicative (FinitePlaceProduct F D) := Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val)
  let P : (G → ℂ) →ₗ[ℂ] (I → A → ℂ) := LinearMap.pi fun m ↦ LinearMap.funLeft ℂ ℂ (fun x ↦ (x,y m))
  let Q : Z →ₗ[ℂ] (I → A → ℂ) := P.comp (((schwartzBruhatSubmodule G).subtype.comp i.toLinearMap).comp L.toLinearMap)
  have hQ (f : X) (a m : I) : Q (f ⊗ₜ[ℂ] AddMonoidAlgebra.single a 1) m = if a ≤ m then f.val else 0 := by
    funext x
    exact (hstep f a m x).trans (by by_cases h : a ≤ m <;> simp only [h, ite_true, ite_false]; rfl)
  have hi : Injective Q := laurent_tensor_step_injective (V := X) (schwartzBruhatSubmodule A).subtype
    Subtype.val_injective Q (fun f a m ↦ (hQ f a m).trans (by
      by_cases h : a ≤ m <;> simp only [h, ite_true, ite_false]; rfl))
  have hsep (v : V) (hv : P (i v).val = 0) : v = 0 := hsepar v fun x m ↦ congrFun (congrFun hv m) x
  let b (a : I) := laurent_tmul_clm (X := X) a
  let B (a : I) := (b a).choose
  have hB (a : I) (f : X) := (b a).choose_spec f
  have hs (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient) :
      ∃ H : SchwartzBruhatStage e →L[ℂ] Z, ∀ s, Q (H s) = P (schwartzBruhatStageRealization a e s) := by
    have hh := laurent_stage_interp D π hπ B Q (fun t f m ↦ (congrArg (fun z ↦ Q z m) (hB t f)).trans (hQ f t m)) a e
    with_reducible refine hh.elim fun H hH ↦ ?_
    exact ⟨H,fun s ↦ funext fun m ↦ funext fun x ↦ hH s m x⟩
  have hEquiv := laurent_recover_equiv L i P Q hi (fun _ ↦ rfl) hsep hs
  exact hEquiv
open Classical in
private theorem laurent_sample_formula (hST : S ⊆ T)
    (d : Multiplicative (SAdeleRing F T) ≃ₜ* Multiplicative (SAdeleRing F S) × Multiplicative (FinitePlaceProduct F (T \ S)))
    (hd : ∀ x : SAdeleRing F T, d (Multiplicative.ofAdd x) =
      (Multiplicative.ofAdd (x.1,fun w : S ↦ x.2 ⟨w.val,hST w.property⟩),
       Multiplicative.ofAdd (fun w : ↥(T \ S) ↦ x.2 ⟨w.val,(Finset.mem_sdiff.mp w.property).1⟩)))
    (π : ∀ w : ↥(T \ S), (L(w.val))ˣ) (hπ : ∀ w : ↥(T \ S), Valuation.IsUniformizer
      (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val)
    (f : Multiplicative (SAdeleRing F S) → ℂ) (g : Multiplicative (SAdeleRing F T) → ℂ) (a : ↥(T \ S) → ℤ)
    (hg : ∀ x : SAdeleRing F T, g (Multiplicative.ofAdd x) = f (Multiplicative.ofAdd (x.1,fun w : S ↦ x.2 ⟨w.val,hST w.property⟩)) *
      ∏ w : ↥(T \ S), finitePlaceBallIndicator w.val (π w) (a w) (x.2 ⟨w.val,(Finset.mem_sdiff.mp w.property).1⟩))
    (m : ↥(T \ S) → ℤ) (x : Multiplicative (SAdeleRing F S)) :
    g (d.symm (x,Multiplicative.ofAdd (fun w ↦ (π w ^ m w).val))) = if a ≤ m then f x else 0 := by
  let y := Multiplicative.ofAdd (fun w : ↥(T \ S) ↦ (π w ^ m w).val)
  let z := d.symm (x,y)
  have hz := (hd z.toAdd).symm.trans (d.apply_symm_apply _)
  have hz1 := congrArg Prod.fst hz
  have hz2 := congrArg (fun p ↦ p.2.toAdd) hz
  refine Eq.trans (hg z.toAdd) ?_
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun (w : ↥(T \ S)) _ ↦
    congrArg (finitePlaceBallIndicator w.val (π w) (a w)) (congrFun hz2 w))
  refine (congrArg₂ (· * ·) (congrArg f hz1) (he.trans (laurent_ball_step _ π hπ a m))).trans ?_
  by_cases h : a ≤ m <;> simp [h]

open Classical in
private theorem laurent_final (hST : S ⊆ T)
    (π : ∀ w : ↥(T \ S), (L(w.val))ˣ)
    (hπ : ∀ w : ↥(T \ S), Valuation.IsUniformizer
      (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val) :
    ∀ (L : InductiveTensor ℬ(SAdeleRing F S) (FinestLocallyConvex (AddMonoidAlgebra ℂ (↥(T \ S) → ℤ))) →L[ℂ]
      (Representation.invariants ((schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
        (relativeIntegralIdeleUnits F S T).subtype))),
    (∀ (f : ℬ(SAdeleRing F S)) (a : ↥(T \ S) → ℤ) (x : SAdeleRing F T),
      (L (f ⊗ₜ[ℂ] AddMonoidAlgebra.single a 1)).val (Multiplicative.ofAdd x) =
        f (Multiplicative.ofAdd (x.1,fun w : S ↦ x.2 ⟨w.val,hST w.property⟩)) *
          ∏ w : ↥(T \ S), finitePlaceBallIndicator w.val (π w) (a w) (x.2 ⟨w.val,(Finset.mem_sdiff.mp w.property).1⟩)) →
    ∃ E : InductiveTensor ℬ(SAdeleRing F S) (FinestLocallyConvex (AddMonoidAlgebra ℂ (↥(T \ S) → ℤ))) ≃L[ℂ]
      (Representation.invariants ((schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
        (relativeIntegralIdeleUnits F S T).subtype)), ∀ t, E t = L t := by
  intro L hL
  let (w : Places) : ProperSpace (L(w)) := properSpace_adicCompletion w
  let : LocallyCompactSpace (InfiniteAdeleRing F) := InfiniteAdeleRing.locallyCompactSpace F
  let : LocallyCompactSpace (Multiplicative (SAdeleRing F S)) := inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × FinitePlaceProduct F S))
  let : T2Space (InfiniteAdeleRing F) := inferInstanceAs (T2Space ((v : InfinitePlace F) → v.Completion))
  let : T2Space (Multiplicative (SAdeleRing F S)) := inferInstanceAs (T2Space (InfiniteAdeleRing F × FinitePlaceProduct F S))
  with_reducible refine (laurent_split (F := F) hST).elim fun d hd ↦ ?_
  let V := Representation.invariants ((schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
      (relativeIntegralIdeleUnits F S T).subtype)
  have hh := laurent_pull_submodule d V
  with_reducible refine hh.elim fun i hEval ↦ ?_
  with_reducible refine laurent_sample_equiv (V := V) (A := Multiplicative (SAdeleRing F S)) (T \ S) π hπ L i ?_ ?_
  · intro f a m x
    with_reducible refine (hEval _ _).trans ?_
    have he := laurent_sample_formula hST d hd π hπ f.val _ a (hL f a) m x
    with_reducible refine he.trans ?_
    by_cases ham : a ≤ m <;> simp only [ham,ite_true,ite_false]
  · intro v hv
    have hf := laurent_sample_separates hST d hd π hπ v.val v.property
    have hzero : (0 : V).val = 0 := rfl
    with_reducible refine Subtype.ext ((hf ?_).trans hzero.symm)
    intro x m
    with_reducible exact (hEval v (x,Multiplicative.ofAdd (fun w : ↥(T \ S) ↦ (π w ^ m w).val))).symm.trans (hv x m)

private theorem laurent_unique {I X V Y : Type*} [AddMonoid I] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace X] [TopologicalSpace V]
    (L : InductiveTensor X (FinestLocallyConvex (AddMonoidAlgebra ℂ I)) →L[ℂ] V)
    (j : V → Y → ℂ) (hj : Injective j) (p : X → I → Y → ℂ)
    (hL : ∀ f a x, j (L (f ⊗ₜ[ℂ] AddMonoidAlgebra.single a 1)) x = p f a x)
    (E : InductiveTensor X (FinestLocallyConvex (AddMonoidAlgebra ℂ I)) ≃L[ℂ] V) (hE : ∀ t, E t = L t) :
    ∃! e : InductiveTensor X (FinestLocallyConvex (AddMonoidAlgebra ℂ I)) ≃L[ℂ] V,
      ∀ f a x, j (e (f ⊗ₜ[ℂ] AddMonoidAlgebra.single a 1)) x = p f a x := by
  refine ⟨E,fun f a x ↦ (congrArg (fun v ↦ j v x) (hE _)).trans (hL f a x),fun D hD ↦ ?_⟩
  apply ContinuousLinearEquiv.ext
  have hh : D.toLinearEquiv.toLinearMap = E.toLinearEquiv.toLinearMap := by
    apply laurent_tensor_ext (V := X) (I := I)
    intro f a
    exact (hj (funext fun x ↦ (hD f a x).trans (hL f a x).symm)).trans (hE _).symm
  exact funext (LinearMap.congr_fun hh)

end LaurentProof

open Classical in
/-- Paper: Lemma 5.1.2.2(2), (5.1.2.5)–(5.1.2.6), p. 244.
The larger-stage relative unit invariants have a unique linear topological identification
with the S-local test space inductively tensored with the multivariate Laurent polynomials.
Each pure tensor with a monomial multiplies the old test function by the indicated local balls. -/
theorem sLocalSchwartz_invariants_laurent_equiv (hST : S ⊆ T)
    (π : ∀ w : ↥(T \ S), (L(w.val))ˣ)
    (_hπ : ∀ w : ↥(T \ S), Valuation.IsUniformizer
      (Valued.v : Valuation (L(w.val)) (WithZero (Multiplicative ℤ))) (π w).val) :
    ∃! e : InductiveTensor ℬ(SAdeleRing F S)
        (FinestLocallyConvex (AddMonoidAlgebra ℂ (↥(T \ S) → ℤ))) ≃L[ℂ]
        (Representation.invariants <| (schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
          (relativeIntegralIdeleUnits F S T).subtype),
      ∀ (f : ℬ(SAdeleRing F S)) (a : ↥(T \ S) → ℤ) (x : SAdeleRing F T),
        (e (f ⊗ₜ[ℂ] AddMonoidAlgebra.single a 1)).val (Multiplicative.ofAdd x) =
          f (Multiplicative.ofAdd (x.1, fun w : S ↦ x.2 ⟨w.val, hST w.property⟩)) *
            ∏ w : ↥(T \ S), finitePlaceBallIndicator w.val (π w) (a w)
              (x.2 ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩) := by
  with_reducible refine (laurent_forward (F := F) hST π).elim fun L hL ↦ ?_
  have he := laurent_final hST π _hπ L hL
  with_reducible refine he.elim fun E hE ↦ ?_
  let V := Representation.invariants ((schwartzBruhatUnitRepresentation (R := SAdeleRing F T)).comp
      (relativeIntegralIdeleUnits F S T).subtype)
  let j := fun (v : V) (x : SAdeleRing F T) ↦ v.val (Multiplicative.ofAdd x)
  have hj : Injective j := fun v w h ↦ Subtype.ext (Subtype.ext (funext fun x ↦ congrFun h x.toAdd))
  with_reducible exact laurent_unique (I := ↥(T \ S) → ℤ) (X := ℬ(SAdeleRing F S)) (V := V) L j hj _ hL E hE



end RelativeLaurent

section Averaging

-- These Borel structures agree with the local instances in Appendix A.3.
local instance instLocalUnitMeasurableSpaceCh06Sec1 (w : Places) :
    MeasurableSpace (L(w))ˣ := borel _

local notation "μ(" w ")" => finiteLocalMultiplicativeTamagawaMeasure F w

private theorem unitsMass_ne_top (w : Places) :
    μ(w) (U(w) : Set (L(w))ˣ) ≠ ⊤ := by
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits F w, ne_eq, ENNReal.inv_eq_top,
    ENNReal.ofReal_eq_zero, not_le]
  exact Real.sqrt_pos.2
    (pow_pos (Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm w))) _)

private theorem units_isCompact (w : Places) : IsCompact (U(w) : Set (L(w))ˣ) :=
  Submonoid.units_isCompact
    (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers w))

private theorem units_isOpen (w : Places) : IsOpen (U(w) : Set (L(w))ˣ) :=
  Submonoid.isOpen_units (Valued.isOpen_valuationSubring _)

private instance unitsRestrict_isFinite (w : Places) :
    IsFiniteMeasure ((μ(w)).restrict (U(w) : Set (L(w))ˣ)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (unitsMass_ne_top w).lt_top⟩

private local instance instProperSpaceCh06Sec1 (w : Places) : ProperSpace (L(w)) :=
  properSpace_adicCompletion w
private local instance instSecondCountableUnitsCh06Sec1 (w : Places) :
    SecondCountableTopology (L(w))ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
local instance instBorelUnitsCh06Sec1 (w : Places) : BorelSpace (L(w))ˣ := ⟨rfl⟩

/-- Paper: Lemma 5.1.2.4(1), p. 248.
The span of integer-unit translation differences is closed.
Consequently the algebraic and continuous coinvariant quotients use the same relations.
Deviation: The closure equality states both conclusions on the relation submodule. -/
theorem finitePlaceSchwartz_unitRelations_closure_eq (w : Places) :
    (Representation.Coinvariants.ker (ρ(w))).topologicalClosure =
      Representation.Coinvariants.ker (ρ(w)) := by
  apply IsClosed.submodule_topologicalClosure_eq
  exact (congrArg (fun t ↦ @IsClosed ℬᵥ(w) t (Representation.Coinvariants.ker (ρ(w)) : Set ℬᵥ(w)))
    (finitePlaceSchwartz_finestTopology (F := F) w)).mpr
    (finestLocallyConvex_submodule_isClosed (E := schwartzBruhatSubmodule (Multiplicative (L(w))))
      (Representation.Coinvariants.ker (ρ(w))))

/-- Paper: (5.1.2.14), p. 248.
Averaging a local test function evaluates it along the multiplicative orbit and integrates
over the integer units against the local multiplicative Tamagawa measure. -/
def finitePlaceUnitAverage (w : Places) (f : ℬᵥ(w)) (x : L(w)) : ℂ :=
  ∫ u : (L(w))ˣ, f (Multiplicative.ofAdd (x * u.val)) ∂((μ(w)).restrict (U(w)))

/-- Paper: (5.1.2.14), p. 248.
The orbit integral at zero is the value at zero times the Tamagawa mass of the integer units. -/
theorem finitePlaceUnitAverage_zero (w : Places) (f : ℬᵥ(w)) :
    finitePlaceUnitAverage w f 0 =
      ((μ(w) (U(w) : Set (L(w))ˣ)).toReal : ℂ) *
        f (Multiplicative.ofAdd 0) := by
  unfold finitePlaceUnitAverage
  simp only [zero_mul, integral_const]
  rw [Complex.real_smul, Measure.real, Measure.restrict_apply_univ]

/-- Paper: (5.1.2.14), p. 248.
Each integrand of the local averaging formula is integrable on the integer units. -/
theorem finitePlaceUnitAverage_integrable (w : Places) (f : ℬᵥ(w)) (x : L(w)) :
    IntegrableOn (fun u : (L(w))ˣ ↦ f (Multiplicative.ofAdd (x * u.val)))
      (U(w) : Set (L(w))ˣ) (μ(w)) := by
  have hc : Continuous (fun u : (L(w))ˣ ↦ f (Multiplicative.ofAdd (x * u.val))) :=
    (schwartzBruhat_continuous f).comp
      (continuous_ofAdd.comp (continuous_const.mul Units.continuous_val))
  obtain ⟨C, hC⟩ := (units_isCompact w).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C
    ((ae_restrict_iff' (units_isOpen w).measurableSet).2 (Filter.Eventually.of_forall hC))


private theorem finitePlaceUnitAverage_coinvariants_equiv_restrict {G : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (H : Subgroup G) (hH : MeasurableSet (H : Set G)) (a : G) (ha : a ∈ H) (φ : G → ℂ) :
    ∫ u in (H : Set G), φ (a * u) ∂μ = ∫ u in (H : Set G), φ u ∂μ := by
  classical
  rw [← integral_indicator hH, ← integral_indicator hH,
    ← integral_mul_left_eq_self (μ := μ) ((H : Set G).indicator φ) a]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ H <;> simp [Set.indicator, hu, H.mul_mem_cancel_left ha]

private theorem finitePlaceUnitAverage_coinvariants_equiv_translate (w : Places)
    (g : U(w)) (f : ℬᵥ(w)) (x : L(w)) :
    finitePlaceUnitAverage w ((ρ(w)) g f) x = finitePlaceUnitAverage w f x := by
  classical
  let : (μ(w)).IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure w
  let φ (u : (L(w))ˣ) := f (Multiplicative.ofAdd (x * u.val))
  let a : (L(w))ˣ := ↑(g⁻¹ : U(w))
  have ha : a ∈ U(w) := (g⁻¹ : U(w)).property
  have hφ (u : (L(w))ˣ) : ((ρ(w)) g f) (Multiplicative.ofAdd (x * u.val)) = φ (a * u) := by
    change f (Multiplicative.ofAdd (a.val * (x * u.val))) = f (Multiplicative.ofAdd (x * (a.val * u.val)))
    rw [mul_left_comm]
  unfold finitePlaceUnitAverage
  simp_rw [hφ]
  exact finitePlaceUnitAverage_coinvariants_equiv_restrict (μ(w)) (U(w))
    (units_isOpen w).measurableSet a ha φ

private theorem finitePlaceUnitAverage_coinvariants_equiv_lift (w : Places) (x : L(w)) :
    ∃ l : (ℬᵥ(w) ⧸ Representation.Coinvariants.ker (ρ(w))) →ₗ[ℂ] ℂ,
      ∀ f, l ((Representation.Coinvariants.ker (ρ(w))).mkQ f) = finitePlaceUnitAverage w f x := by
  let a : ℬᵥ(w) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ finitePlaceUnitAverage w f x
      map_add' := fun f g ↦ integral_add (finitePlaceUnitAverage_integrable w f x)
        (finitePlaceUnitAverage_integrable w g x)
      map_smul' := fun c f ↦ integral_smul c _ }
  refine ⟨Representation.Coinvariants.lift (ρ(w)) a (fun g ↦ LinearMap.ext fun f ↦ ?_), fun _ ↦ rfl⟩
  exact finitePlaceUnitAverage_coinvariants_equiv_translate w g f x

private theorem finitePlaceUnitAverage_coinvariants_equiv_fixed (w : Places)
    (f : Representation.invariants (ρ(w))) (x : L(w)) :
    finitePlaceUnitAverage w f.val x =
      ((μ(w) (U(w) : Set (L(w))ˣ)).toReal : ℂ) * f.val (Multiplicative.ofAdd x) := by
  let φ (u : (L(w))ˣ) := f.val (Multiplicative.ofAdd (x * u.val))
  have hφ (u : (L(w))ˣ) (hu : u ∈ U(w)) : φ u = f.val (Multiplicative.ofAdd x) := by
    let v : U(w) := ⟨u, hu⟩
    have h : (ρ(w)) v⁻¹ f.val = f.val := f.property v⁻¹
    have he := congrArg (fun t : ℬᵥ(w) ↦ t (Multiplicative.ofAdd x)) h
    change f.val (Multiplicative.ofAdd ((u⁻¹⁻¹).val * x)) = f.val (Multiplicative.ofAdd x) at he
    simpa only [φ, inv_inv, mul_comm x] using he
  change ∫ u in (U(w) : Set (L(w))ˣ), φ u ∂μ(w) = _
  have h₁ := setIntegral_congr_fun (μ := μ(w)) (s := (U(w) : Set (L(w))ˣ))
    (f := φ) (g := fun _ ↦ f.val (Multiplicative.ofAdd x)) (units_isOpen w).measurableSet hφ
  have h₂ := setIntegral_const (μ := μ(w)) (s := (U(w) : Set (L(w))ˣ)) (f.val (Multiplicative.ofAdd x))
  exact h₁.trans (h₂.trans Complex.real_smul)

/-- The normalized sum over a finite orbit is a fixed representative of its coinvariant class. -/
private theorem finitePlaceUnitAverage_coinvariants_equiv_representative {G E : Type*} [Group G]
    [AddCommGroup E] [Module ℂ E] (r : Representation ℂ G E) (f : E) (s : Finset E)
    (hs : ∀ y, y ∈ s ↔ ∃ u : G, r u f = y) :
    ∃ y : r.invariants, Representation.Coinvariants.mk r y.val = Representation.Coinvariants.mk r f := by
  classical
  let q := Representation.Coinvariants.mk r
  have mul_apply (a b : G) (y : E) : r (a * b) y = r a (r b y) := DFunLike.congr_fun (r.map_mul a b) y
  have perm (a : G) (y : E) (hy : y ∈ s) : r a y ∈ s := by
    obtain ⟨b, rfl⟩ := (hs y).mp hy
    exact (hs _).mpr ⟨a * b, mul_apply _ _ _⟩
  have undo (a : G) (y : E) : r a⁻¹ (r a y) = y := by rw [← mul_apply, inv_mul_cancel, map_one]; rfl
  have hsum (a : G) : r a (∑ y ∈ s, y) = ∑ y ∈ s, y := by
    rw [map_sum]
    exact Finset.sum_bij' (fun y _ ↦ r a y) (fun y _ ↦ r a⁻¹ y) (perm a) (perm a⁻¹)
      (fun y _ ↦ undo a y) (fun y _ ↦ by simp) (fun _ _ ↦ rfl)
  refine ⟨⟨(s.card : ℂ)⁻¹ • ∑ y ∈ s, y, fun a ↦ by rw [map_smul, hsum]⟩, ?_⟩
  have hc : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    ⟨r 1 f, (hs _).mpr ⟨1, rfl⟩⟩)
  have hq (y : E) (hy : y ∈ s) : q y = q f := by
    obtain ⟨u, rfl⟩ := (hs y).mp hy
    exact Representation.Coinvariants.mk_self_apply r u f
  change q ((s.card : ℂ)⁻¹ • ∑ y ∈ s, y) = q f
  rw [map_smul, map_sum, Finset.sum_congr rfl hq, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem finitePlaceUnitAverage_coinvariants_equiv_continuous (w : Places)
    (T : ℬᵥ(w) →ₗ[ℂ] ℬᵥ(w)) : Continuous T := by
  let E := ℬᵥ(w)
  have h := finestLocallyConvex_withSeminorms E
  let : IsTopologicalAddGroup (FinestLocallyConvex E) := h.isTopologicalAddGroup
  let T' : FinestLocallyConvex E →ₗ[ℂ] FinestLocallyConvex E := T
  have hT := h.continuous_of_continuous_comp T' fun p ↦ h.continuous_seminorm (p.comp T')
  exact (congrArg (fun t ↦ @Continuous E E t t T) (finitePlaceSchwartz_finestTopology F w)).mpr hT

private theorem finitePlaceUnitAverage_coinvariants_equiv_mass (w : Places) :
    ((μ(w) (U(w) : Set (L(w))ˣ)).toReal : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply ENNReal.toReal_ne_zero.mpr
  refine ⟨?_, unitsMass_ne_top w⟩
  rw [finiteLocalMultiplicativeTamagawaMeasure_integerUnits F w]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

private theorem finitePlaceUnitAverage_coinvariants_equiv_surj (w : Places) (f : ℬᵥ(w)) :
    ∃ y : Representation.invariants (ρ(w)), Representation.Coinvariants.mk (ρ(w)) y.val =
      Representation.Coinvariants.mk (ρ(w)) f := by
  have H := finitePlaceSchwartz_average_dilation (F := F) w f
  refine finitePlaceUnitAverage_coinvariants_equiv_representative (G := U(w)) (E := ℬᵥ(w))
    (ρ(w)) f H.choose ?_
  intro y
  change y ∈ H.choose ↔ ∃ u : U(w), schwartzBruhatUnitRepresentation (R := L(w)) u.val f = y
  simpa only [schwartzBruhatUnitRepresentation_apply] using H.choose_spec.1 y

private theorem finitePlaceUnitAverage_coinvariants_equiv_of_bijective {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (K I : Submodule ℂ E)
    (hc : ∀ T : E →ₗ[ℂ] E, Continuous T) (hq : Bijective (K.mkQ.comp I.subtype))
    (m : ℂ) (hm : m ≠ 0) : ∃ N : (E ⧸ K) ≃L[ℂ] I, ∀ y : I, N (K.mkQ y.val) = m • y := by
  let e := LinearEquiv.ofBijective (K.mkQ.comp I.subtype) hq
  let N := e.symm.trans (LinearEquiv.smulOfNeZero ℂ I m hm)
  have hN : Continuous N := by
    apply K.isQuotientMap_mkQ.continuous_iff.mpr
    exact (hc (I.subtype.comp (N.toLinearMap.comp K.mkQ))).subtype_mk fun f ↦ (N (K.mkQ f)).property
  have hN' : Continuous N.symm :=
    K.continuous_mkQ.comp ((hc (m⁻¹ • LinearMap.id)).comp continuous_subtype_val)
  refine ⟨⟨N, hN, hN'⟩, fun y ↦ ?_⟩
  change m • e.symm (e y) = m • y
  rw [e.symm_apply_apply]

/-- Pointwise averages that descend to the quotient and act by a nonzero mass on fixed vectors
identify the quotient with the fixed space, provided every class has a fixed representative. -/
private theorem finitePlaceUnitAverage_coinvariants_equiv_assemble {G E X : Type*} [Group G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] (r : Representation ℂ G E)
    (hc : ∀ T : E →ₗ[ℂ] E, Continuous T) (m : ℂ) (hm : m ≠ 0)
    (v A : E → X → ℂ) (hext : ∀ f g, (∀ x, v f x = v g x) → f = g)
    (hsmul : ∀ f x, v (m • f) x = m * v f x)
    (hlift : ∀ x, ∃ l : (E ⧸ Representation.Coinvariants.ker r) →ₗ[ℂ] ℂ,
      ∀ f, l ((Representation.Coinvariants.ker r).mkQ f) = A f x)
    (hfixed : ∀ y : r.invariants, ∀ x, A y.val x = m * v y.val x)
    (hrep : ∀ f, ∃ y : r.invariants,
      Representation.Coinvariants.mk r y.val = Representation.Coinvariants.mk r f) :
    ∃ N : (E ⧸ Representation.Coinvariants.ker r) ≃L[ℂ] r.invariants,
      ∀ f x, v (N (Submodule.Quotient.mk f)).val x = A f x := by
  let I := r.invariants
  let K := Representation.Coinvariants.ker r
  have hcongr (f g : E) (h : K.mkQ f = K.mkQ g) (x : X) : A f x = A g x := by
    obtain ⟨l, hl⟩ := hlift x
    exact (hl f).symm.trans ((congrArg l h).trans (hl g))
  have hq : Bijective (K.mkQ.comp I.subtype) := by
    constructor
    · intro f g h
      refine Subtype.ext (hext _ _ fun x ↦ mul_left_cancel₀ hm ?_)
      exact (hfixed f x).symm.trans ((hcongr f.val g.val h x).trans (hfixed g x))
    · intro z
      obtain ⟨f, rfl⟩ := K.mkQ_surjective z
      exact hrep f
  obtain ⟨N, hN⟩ := finitePlaceUnitAverage_coinvariants_equiv_of_bijective K I hc hq m hm
  refine ⟨N, fun f x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hrep f
  change K.mkQ y.val = K.mkQ f at hy
  change v (N (K.mkQ f)).val x = A f x
  rw [← hy, hN]
  exact (hsmul y.val x).trans ((hfixed y x).symm.trans (hcongr y.val f hy x))

/-- Paper: Lemma 5.1.2.4(2), (5.1.2.15), p. 248.
Multiplicative unit averaging induces a linear homeomorphism from the algebraic
coinvariants with their quotient topology to the integer-unit invariants. -/
theorem finitePlaceUnitAverage_coinvariants_equiv (w : Places) :
    ∃ N : (ℬᵥ(w) ⧸ Representation.Coinvariants.ker (ρ(w))) ≃L[ℂ] (Representation.invariants (ρ(w))),
      ∀ (f : ℬᵥ(w)) x, (N (Submodule.Quotient.mk f)).val (Multiplicative.ofAdd x) =
        finitePlaceUnitAverage w f x := by
  let v (f : ℬᵥ(w)) (x : L(w)) := f (Multiplicative.ofAdd x)
  let m : ℂ := ((μ(w) (U(w) : Set (L(w))ˣ)).toReal : ℂ)
  have extv (f g : ℬᵥ(w)) (h : ∀ x, v f x = v g x) : f = g := Subtype.ext (funext fun x ↦ h x.toAdd)
  have smulv (f : ℬᵥ(w)) (x : L(w)) : v (m • f) x = m * v f x := rfl
  have H := finitePlaceUnitAverage_coinvariants_equiv_assemble (E := ℬᵥ(w)) (G := U(w)) (X := L(w))
    (ρ(w)) (finitePlaceUnitAverage_coinvariants_equiv_continuous w)
    m (finitePlaceUnitAverage_coinvariants_equiv_mass w)
    v (finitePlaceUnitAverage w) extv smulv
  with_reducible
    exact H (finitePlaceUnitAverage_coinvariants_equiv_lift (F := F) w)
      (finitePlaceUnitAverage_coinvariants_equiv_fixed (F := F) w)
      (finitePlaceUnitAverage_coinvariants_equiv_surj (F := F) w)

/-- Paper: Lemma 5.1.2.4(2), p. 249.
The inverse norm sends an invariant test to the class of that test divided by the local
Tamagawa mass of the integer units. -/
theorem finitePlaceUnitAverage_coinvariants_equiv_symm (w : Places)
    (g : Representation.invariants (ρ(w))) :
    let N := (finitePlaceUnitAverage_coinvariants_equiv w).choose
    let h : ℂ := (μ(w) (U(w) : Set (L(w))ˣ)).toReal
    N.symm g = Submodule.Quotient.mk (h⁻¹ • g.val) := by
  let N := (finitePlaceUnitAverage_coinvariants_equiv w).choose
  let m : ℂ := (μ(w) (U(w) : Set (L(w))ˣ)).toReal
  let K := Representation.Coinvariants.ker (ρ(w))
  have hN : N (K.mkQ g.val) = m • g := by
    apply Subtype.ext
    apply SchwartzBruhat.ext
    intro y
    exact ((finitePlaceUnitAverage_coinvariants_equiv w).choose_spec g.val y.toAdd).trans
      (finitePlaceUnitAverage_coinvariants_equiv_fixed w g y.toAdd)
  change N.symm g = K.mkQ (m⁻¹ • g.val)
  apply N.injective
  rw [N.apply_symm_apply, map_smul, map_smul, hN, smul_smul,
    inv_mul_cancel₀ (finitePlaceUnitAverage_coinvariants_equiv_mass w), one_smul]

/-- Paper: Lemma 5.1.2.4(2), p. 248.
A test function averages to zero exactly when it belongs to the span of unit
translation differences. -/
theorem finitePlaceUnitAverage_eq_zero_iff (w : Places) (f : ℬᵥ(w)) :
    (∀ x, finitePlaceUnitAverage w f x = 0) ↔
      f ∈ Representation.Coinvariants.ker (ρ(w)) := by
  obtain ⟨N, hN⟩ := finitePlaceUnitAverage_coinvariants_equiv (F := F) w
  constructor
  · intro h
    have hz : N (Submodule.Quotient.mk f) = 0 := by
      refine Subtype.ext (SchwartzBruhat.ext fun y ↦ ?_)
      exact (hN f (Multiplicative.toAdd y)).trans (h _)
    have h0 : (Submodule.Quotient.mk f :
        ℬᵥ(w) ⧸ Representation.Coinvariants.ker (ρ(w))) = 0 :=
      N.injective (hz.trans (map_zero N).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  · intro hf x
    have hz : (Submodule.Quotient.mk f :
        ℬᵥ(w) ⧸ Representation.Coinvariants.ker (ρ(w))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hf
    rw [← hN f x, hz, map_zero]
    rfl

/-- Paper: Lemma 5.1.2.4(2), p. 248.
Local unit averaging also defines a continuous linear map in the intrinsic
Schwartz–Bruhat topology. -/
theorem finitePlaceUnitAverage_continuous_schwartzBruhat (w : Places) :
    ∃ A : ℬᵥ(w) →L[ℂ] ℬᵥ(w),
      ∀ f x, A f (Multiplicative.ofAdd x) = finitePlaceUnitAverage w f x := by
  let K := Representation.Coinvariants.ker (ρ(w))
  let I := Representation.invariants (ρ(w))
  let N := (finitePlaceUnitAverage_coinvariants_equiv w).choose
  let A : ℬᵥ(w) →L[ℂ] ℬᵥ(w) :=
    { toLinearMap := I.subtype.comp (N.toLinearEquiv.toLinearMap.comp K.mkQ)
      cont := continuous_subtype_val.comp (N.continuous.comp K.continuous_mkQ) }
  exact ⟨A, (finitePlaceUnitAverage_coinvariants_equiv w).choose_spec⟩

private theorem finitePlaceUnitAverage_continuous_uniform_of_finest {E X : Type*}
    [AddCommGroup E] [Module ℂ E] [t : TopologicalSpace E] [TopologicalSpace X]
    (ht : t = (inferInstance : TopologicalSpace (FinestLocallyConvex E)))
    (L : E →ₗ[ℂ] (X → ℂ))
    (hc : ∀ f, Continuous (L f)) (hs : ∀ f, HasCompactSupport (L f)) :
    ∃ A : E →ₗ[ℂ] C_c(X, ℂ), (∀ f x, A f x = L f x) ∧
      Continuous (fun f ↦ (A f).toBoundedContinuousFunction) := by
  let A : E →ₗ[ℂ] C_c(X, ℂ) :=
    { toFun := fun f ↦ ⟨⟨L f, hc f⟩, hs f⟩
      map_add' := fun f g ↦ CompactlySupportedContinuousMap.ext fun x ↦
        congrFun (L.map_add f g) x
      map_smul' := fun c f ↦ CompactlySupportedContinuousMap.ext fun x ↦
        congrFun (L.map_smul c f) x }
  let B : FinestLocallyConvex E →ₗ[ℂ] (BoundedContinuousFunction X ℂ) :=
    { toFun := fun f ↦ (A f).toBoundedContinuousFunction
      map_add' := fun f g ↦ BoundedContinuousFunction.ext fun x ↦
        congrFun (L.map_add f g) x
      map_smul' := fun c f ↦ BoundedContinuousFunction.ext fun x ↦
        congrFun (L.map_smul c f) x }
  exact ⟨A, fun _ _ ↦ rfl,
    (congrArg (fun t' ↦ @Continuous E (BoundedContinuousFunction X ℂ) t' _ B) ht).mpr
      (continuous_of_finestLocallyConvex E B)⟩

/-- Paper: Lemma 5.1.2.4(2), (5.1.2.13)–(5.1.2.14), p. 248.
Local unit averaging defines a linear map to compactly supported continuous functions
which is continuous for their uniform norm. -/
theorem finitePlaceUnitAverage_continuous_uniform (w : Places) :
    ∃ A : ℬᵥ(w) →ₗ[ℂ] C_c(L(w), ℂ),
      (∀ f x, A f x = finitePlaceUnitAverage w f x) ∧
        Continuous (fun f ↦ (A f).toBoundedContinuousFunction) := by
  let N := (finitePlaceUnitAverage_continuous_schwartzBruhat w).choose
  let L : ℬᵥ(w) →ₗ[ℂ] (L(w) → ℂ) :=
    { toFun := fun f x ↦ N f (Multiplicative.ofAdd x)
      map_add' := fun f g ↦ funext fun x ↦
        congrArg (fun h : ℬᵥ(w) ↦ h (Multiplicative.ofAdd x)) (N.map_add f g)
      map_smul' := fun c f ↦ funext fun x ↦
        congrArg (fun h : ℬᵥ(w) ↦ h (Multiplicative.ofAdd x)) (N.map_smul c f) }
  have hc (f : ℬᵥ(w)) : Continuous (L f) :=
    (schwartzBruhat_continuous (N f)).comp continuous_ofAdd
  have hs (f : ℬᵥ(w)) : HasCompactSupport (L f) :=
    ((mem_finitePlaceSchwartz_iff F w (L f)).mp ⟨N f, fun _ ↦ rfl⟩).2
  have h := finitePlaceUnitAverage_continuous_uniform_of_finest
    (finitePlaceSchwartz_finestTopology F w) L hc hs
  refine ⟨h.choose, fun f x ↦ (h.choose_spec.1 f x).trans ?_, h.choose_spec.2⟩
  exact (finitePlaceUnitAverage_continuous_schwartzBruhat w).choose_spec f x

local notation "K(" D ")" => FinitePlaceProduct F D
local notation "KUnits(" D ")" =>
  (Subgroup.pi Set.univ (fun w : D ↦ U(w.val))).comap
    (MulEquiv.piUnits (M := fun w : D ↦ L(w.val))).toMonoidHom
local notation "ρΠ(" D ")" =>
  (schwartzBruhatUnitRepresentation (R := K(D))).comp (KUnits(D)).subtype

/-- Paper: Lemma 5.1.2.4(3), p. 248.
The product of the local averages integrates the test function along its orbit
against the product of the restricted local multiplicative Tamagawa measures. -/
def finiteProductUnitAverage (D : Finset Places) (f : ℬ(K(D))) (x : K(D)) : ℂ :=
  ∫ u : ∀ v : D, (L(v.val))ˣ,
    f (Multiplicative.ofAdd (fun v ↦ x v * (u v).val))
    ∂(Measure.pi fun v : D ↦ (μ(v.val)).restrict (U(v.val)))

/-- Paper: Lemma 5.1.2.4(3), p. 248.
At the zero tuple, product averaging multiplies the value there by the product
of the local integer-unit masses. -/
theorem finiteProductUnitAverage_zero (D : Finset Places) (f : ℬ(K(D))) :
    finiteProductUnitAverage D f 0 =
      (∏ w : D, ((μ(w.val) (U(w.val) : Set (L(w.val))ˣ)).toReal : ℂ)) *
        f (Multiplicative.ofAdd 0) := by
  unfold finiteProductUnitAverage
  simp only [Pi.zero_apply, zero_mul, integral_const]
  rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod, Complex.real_smul, Complex.ofReal_prod]
  simp only [Measure.restrict_apply_univ]
  rfl

private local instance (w : HeightOneSpectrum (𝓞 F)) : ProperSpace (L(w)) := properSpace_adicCompletion w
private local instance (w : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (L(w))ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

/-- Paper: Lemma 5.1.2.4(3), p. 248.
The product orbit integral is integrable against the finite product of the restricted measures. -/
theorem finiteProductUnitAverage_integrable (D : Finset Places) (f : ℬ(K(D))) (x : K(D)) :
    Integrable
      (fun u : ∀ v : D, (L(v.val))ˣ ↦
        f (Multiplicative.ofAdd (fun v ↦ x v * (u v).val)))
      (Measure.pi fun v : D ↦ (μ(v.val)).restrict (U(v.val))) := by
  have hc : Continuous (fun u : ∀ v : D, (L(v.val))ˣ ↦
        f (Multiplicative.ofAdd (fun v ↦ x v * (u v).val))) :=
    (schwartzBruhat_continuous f).comp
      (continuous_ofAdd.comp (continuous_pi fun v ↦
        continuous_const.mul (Units.continuous_val.comp (continuous_apply v))))
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun v : D ↦ units_isCompact v.val).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound hc.aestronglyMeasurable C ?_
  have hae : ∀ᵐ u ∂(Measure.pi fun v : D ↦ (μ(v.val)).restrict (U(v.val))),
      ∀ v : D, u v ∈ (U(v.val) : Set (L(v.val))ˣ) := by
    rw [ae_all_iff]
    intro v
    exact (Measure.tendsto_eval_ae_ae (μ := fun v : D ↦ (μ(v.val)).restrict (U(v.val))) (i := v)).eventually
      (ae_restrict_mem (units_isOpen v.val).measurableSet)
  filter_upwards [hae] with u hu
  exact hC u (Set.mem_univ_pi.2 hu)


/-- Paper: Lemma 5.1.2.4(3), p. 248.
The integer-unit invariants are closed in the Schwartz–Bruhat space on the finite product, including the empty product. -/
theorem finiteProductSchwartz_unitInvariants_isClosed (D : Finset Places) :
    IsClosed ((Representation.invariants (ρΠ(D))) : Set ℬ(K(D))) :=
  unitInvariants_isClosed _

private theorem finiteProductUnitAverage_coinvariants_equiv_representative
    (D : Finset Places) (f : ℬ(K(D))) :
    ∃ y : Representation.invariants (ρΠ(D)),
      Representation.Coinvariants.mk (ρΠ(D)) y.val =
        Representation.Coinvariants.mk (ρΠ(D)) f := by
  classical
  let C : Set (K(D)) := univ.pi fun v : D ↦ (O(v.val) : Set (L(v.val)))
  have hC : IsCompact C := isCompact_univ_pi fun v : D ↦
    isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v.val)
  let : TotallyDisconnectedSpace (Multiplicative (K(D))) :=
    inferInstanceAs (TotallyDisconnectedSpace (∀ v : D, L(v.val)))
  have hf := schwartzBruhat_locallyConstant_compactSupport
    (finitePlaceProduct_compact_subset_subgroup F D) f
  have hfinite := finite_unit_dilates C hC f hf.1 hf.2
  have horbit : (range fun g : KUnits(D) ↦ (ρΠ(D)) g f).Finite := by
    refine hfinite.subset ?_
    rintro _ ⟨g, rfl⟩
    have hu (v : D) : MulEquiv.piUnits (M := fun v : D ↦ L(v.val)) g.val v ∈ U(v.val) :=
      g.property v (mem_univ v)
    exact ⟨⟨g.val, fun v _ ↦ (hu v).1, fun v _ ↦ (hu v).2⟩, rfl⟩
  exact finitePlaceUnitAverage_coinvariants_equiv_representative
    (G := KUnits(D)) (E := ℬ(K(D))) (ρΠ(D)) f horbit.toFinset fun y ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_range]

private theorem finiteProductUnitAverage_coinvariants_equiv_integral (D : Finset Places) :
    let ν := Measure.pi fun v : D ↦ (μ(v.val)).restrict (U(v.val))
    let m : ℂ := (ν.real univ : ℝ)
    m ≠ 0 ∧
      (∀ x : K(D), ∃ l : (ℬ(K(D)) ⧸ Representation.Coinvariants.ker (ρΠ(D))) →ₗ[ℂ] ℂ,
        ∀ f, l ((Representation.Coinvariants.ker (ρΠ(D))).mkQ f) =
          finiteProductUnitAverage D f x) ∧
      (∀ (y : Representation.invariants (ρΠ(D))) (x : K(D)),
        finiteProductUnitAverage D y.val x = m * y.val (Multiplicative.ofAdd x)) := by
  classical
  let ν := Measure.pi fun v : D ↦ (μ(v.val)).restrict (U(v.val))
  let m : ℂ := (ν.real univ : ℝ)
  let H := Subgroup.pi Set.univ fun v : D ↦ U(v.val)
  let (v : D) : (μ(v.val)).IsHaarMeasure :=
    finiteLocalMultiplicativeTamagawaMeasure_isHaarMeasure v.val
  let ambientMeasure := Measure.pi fun v : D ↦ μ(v.val)
  let e := MulEquiv.piUnits (M := fun v : D ↦ L(v.val))
  have hH : MeasurableSet (H : Set (∀ v : D, (L(v.val))ˣ)) :=
    MeasurableSet.univ_pi fun v ↦ (units_isOpen v.val).measurableSet
  have hν : ambientMeasure.restrict (H : Set (∀ v : D, (L(v.val))ˣ)) = ν :=
    Measure.restrict_pi_pi (fun v : D ↦ μ(v.val)) (fun v ↦ (U(v.val) : Set (L(v.val))ˣ))
  have hm : m ≠ 0 := by
    change ((ν univ).toReal : ℂ) ≠ 0
    rw [Measure.pi_univ, ENNReal.toReal_prod, Complex.ofReal_prod]
    simp only [Measure.restrict_apply_univ]
    exact Finset.prod_ne_zero_iff.mpr (fun v _ ↦ finitePlaceUnitAverage_coinvariants_equiv_mass v.val)
  refine ⟨hm, ?_, ?_⟩
  · intro x
    let A : ℬ(K(D)) →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ finiteProductUnitAverage D f x
        map_add' := fun f g ↦ integral_add (finiteProductUnitAverage_integrable D f x)
          (finiteProductUnitAverage_integrable D g x)
        map_smul' := fun c f ↦ integral_smul c _ }
    refine ⟨Representation.Coinvariants.lift (ρΠ(D)) A
      (fun g ↦ LinearMap.ext fun f ↦ ?_), fun _ ↦ rfl⟩
    let a := e (g⁻¹ : KUnits(D)).val
    have ha : a ∈ H := (g⁻¹ : KUnits(D)).property
    let φ (u : ∀ v : D, (L(v.val))ˣ) := f (Multiplicative.ofAdd (x * (e.symm u).val))
    have hφ (u : ∀ v : D, (L(v.val))ˣ) :
        ((ρΠ(D)) g f) (Multiplicative.ofAdd (x * (e.symm u).val)) = φ (a * u) := by
      change f (Multiplicative.ofAdd ((g.val⁻¹ : (K(D))ˣ).val * (x * (e.symm u).val))) =
        f (Multiplicative.ofAdd (x * (e.symm (a * u)).val))
      refine congrArg (fun z : K(D) ↦ f (Multiplicative.ofAdd z)) ?_
      rw [e.symm.map_mul, show e.symm a = g.val⁻¹ from e.symm_apply_apply _]
      exact mul_left_comm _ _ _
    change (∫ u, ((ρΠ(D)) g f) (Multiplicative.ofAdd (x * (e.symm u).val)) ∂ν) = ∫ u, φ u ∂ν
    simp_rw [hφ]
    rw [← hν]
    exact finitePlaceUnitAverage_coinvariants_equiv_restrict ambientMeasure H hH a ha φ
  · intro y x
    let φ (u : ∀ v : D, (L(v.val))ˣ) := y.val (Multiplicative.ofAdd (x * (e.symm u).val))
    have hφ (u : ∀ v : D, (L(v.val))ˣ) (hu : u ∈ H) :
        φ u = y.val (Multiplicative.ofAdd x) := by
      let g : KUnits(D) := ⟨e.symm u, by change e (e.symm u) ∈ H; rwa [e.apply_symm_apply]⟩
      have he := congrArg (fun f : ℬ(K(D)) ↦ f (Multiplicative.ofAdd x)) (y.property g⁻¹)
      change y.val (Multiplicative.ofAdd (((g⁻¹ : KUnits(D)).val⁻¹ : (K(D))ˣ).val * x)) =
        y.val (Multiplicative.ofAdd x) at he
      rw [Subgroup.coe_inv, inv_inv, mul_comm] at he
      exact he
    change ∫ u, φ u ∂ν = m * y.val (Multiplicative.ofAdd x)
    calc
      ∫ u, φ u ∂ν = ∫ u, y.val (Multiplicative.ofAdd x) ∂ν := by
        rw [← hν]
        exact setIntegral_congr_fun hH hφ
      _ = _ := (integral_const _).trans Complex.real_smul

/-- Paper: Lemma 5.1.2.4(3), (5.1.2.16), p. 248.
The product of the local unit averages induces a linear homeomorphism from
coinvariants with their quotient topology to invariants on the finite product, including the empty product. -/
theorem finiteProductUnitAverage_coinvariants_equiv (D : Finset Places) :
    ∃ N : (ℬ(K(D)) ⧸ Representation.Coinvariants.ker (ρΠ(D))) ≃L[ℂ] (Representation.invariants (ρΠ(D))),
      ∀ (f : ℬ(K(D))) x, (N (Submodule.Quotient.mk f)).val (Multiplicative.ofAdd x) =
        finiteProductUnitAverage D f x := by
  let E := ℬ(K(D))
  let v (f : E) (x : K(D)) := f (Multiplicative.ofAdd x)
  let ν := Measure.pi fun v : D ↦ (μ(v.val)).restrict (U(v.val))
  let m : ℂ := (ν.real univ : ℝ)
  have hc (T : E →ₗ[ℂ] E) : Continuous T := by
    have h := finestLocallyConvex_withSeminorms E
    let : IsTopologicalAddGroup (FinestLocallyConvex E) := h.isTopologicalAddGroup
    let T' : FinestLocallyConvex E →ₗ[ℂ] FinestLocallyConvex E := T
    have hT := h.continuous_of_continuous_comp T' fun p ↦ h.continuous_seminorm (p.comp T')
    exact (congrArg (fun t ↦ @Continuous E E t t T)
      (finiteProduct_tailSchwartz_finestTopology F D ∅).1).mpr hT
  have hv (f g : E) (h : ∀ x, v f x = v g x) : f = g :=
    Subtype.ext (funext fun x ↦ h x.toAdd)
  have hsmul (f : E) (x : K(D)) : v (m • f) x = m * v f x := rfl
  have h := finiteProductUnitAverage_coinvariants_equiv_integral (F := F) D
  have result := finitePlaceUnitAverage_coinvariants_equiv_assemble (E := E)
    (G := KUnits(D)) (X := K(D)) (ρΠ(D)) hc m h.1 v (finiteProductUnitAverage D) hv hsmul
  with_reducible
    exact result h.2.1 h.2.2 (finiteProductUnitAverage_coinvariants_equiv_representative D)

/-- Paper: Lemma 5.1.2.4(3), p. 249.
The inverse product norm sends an invariant test to its class after division by the product
of the local Tamagawa masses of the integer units. -/
theorem finiteProductUnitAverage_coinvariants_equiv_symm (D : Finset Places)
    (g : Representation.invariants (ρΠ(D))) :
    let N := (finiteProductUnitAverage_coinvariants_equiv D).choose
    let h : ℂ := ∏ w : D, ((μ(w.val) (U(w.val) : Set (L(w.val))ˣ)).toReal : ℂ)
    N.symm g = Submodule.Quotient.mk (h⁻¹ • g.val) := by
  let N := (finiteProductUnitAverage_coinvariants_equiv D).choose
  let h : ℂ := ∏ w : D, ((μ(w.val) (U(w.val) : Set (L(w.val))ˣ)).toReal : ℂ)
  let K := Representation.Coinvariants.ker (ρΠ(D))
  let ν := Measure.pi fun w : D ↦ (μ(w.val)).restrict (U(w.val))
  have hMass : (ν.real univ : ℂ) = h := by
    rw [Measure.real, Measure.pi_univ, ENNReal.toReal_prod, Complex.ofReal_prod]
    simp only [Measure.restrict_apply_univ, h]
  have hIntegral := finiteProductUnitAverage_coinvariants_equiv_integral (F := F) D
  have hh : h ≠ 0 := hMass ▸ hIntegral.1
  have hN : N (K.mkQ g.val) = h • g := by
    apply Subtype.ext
    apply SchwartzBruhat.ext
    intro y
    calc
      _ = finiteProductUnitAverage D g.val y.toAdd :=
        (finiteProductUnitAverage_coinvariants_equiv D).choose_spec g.val y.toAdd
      _ = _ := by
        rw [← hMass]
        exact hIntegral.2.2 g y.toAdd
  change N.symm g = K.mkQ (h⁻¹ • g.val)
  apply N.injective
  rw [N.apply_symm_apply, map_smul, map_smul, hN, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- Paper: Lemma 5.1.2.4(3), p. 249.
For the empty exterior product the average is the identity on tests of the one-point space. -/
theorem finiteProductUnitAverage_empty (f : ℬ(K(∅))) (x : K(∅)) :
    finiteProductUnitAverage ∅ f x = f (Multiplicative.ofAdd x) := by
  have hx : x = 0 := Subsingleton.elim _ _
  rw [hx, finiteProductUnitAverage_zero, Finset.prod_of_isEmpty, one_mul]

end Averaging

end RiemannMasullo
