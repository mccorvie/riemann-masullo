module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedLogTransport
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_PrimalWeightedFourierMajorant
import RiemannMasullo.AppA_AlgebraicNT.Sec2b
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import RiemannMasullo.Ch12_TraceGeometric.Sec4_ShiftedEtaInvertedTheta
import RiemannMasullo.Ch12_TraceGeometric.Sec4_LevelPolarComplement
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Mellin coefficients of the primal S-unit periodization -/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing FourierTransform Topology SchwartzMap

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

section ProductDecayPeriodization

open Topology
open scoped Classical

variable (F : Type*) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Oₛ(" F ", " S ")" => Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F
local notation "Uₛ" => (Oₛ(F, S))ˣ
local notation "unitAtS" => sUnitEmbedding F S
local notation "sRank" => (Fintype.card (InfinitePlace F) + S.card - 1)
local notation "normℝ" => fun (g : Iₛ) ↦ ((sIdeleNorm F S g).val : ℝ)

/-- Diagonal S-units with logarithms in a sufficiently small ball are finite in number. -/
private theorem periodization_sUnitLog_finite_near_zero :
    {u : Oₛ(F, S)ˣ | ‖sIdeleLog F S (unitAtS u)‖ ≤ Real.log 2 / 2}.Finite := by
  let value (u : Oₛ(F, S)ˣ) : F := u.val.val
  have hinj : Injective value := fun _ _ h ↦ Units.ext (Subtype.ext h)
  let r : ℝ := Real.log 2 / 2
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Embeddings.finite_of_norm_le F ℂ (Real.exp r)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  have hne : value u ≠ 0 := (u.isUnit.map (Oₛ(F, S)).val).ne_zero
  have hcoord (v : InfinitePlace F ⊕ S) : sIdeleLog F S (unitAtS u) v ≤ r :=
    (le_abs_self _).trans ((norm_le_pi_norm (sIdeleLog F S (unitAtS u)) v).trans hu)
  refine ⟨?_, (InfinitePlace.le_iff_le (value u) (Real.exp r)).mp ?_⟩
  · -- At the selected finite places a norm less than two is at most one.
    have hval (v : HeightOneSpectrum (𝓞 F)) : v.valuation F (value u) ≤ 1 := by
      by_cases hv : v ∈ S
      · let x : v.adicCompletion F := algebraMap F _ (value u)
        have hxne : x ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hne
        have hxlog : Real.log ‖x‖ ≤ r := hcoord (Sum.inr ⟨v, hv⟩)
        have hxlt : ‖x‖ < 2 := (Real.log_lt_log_iff (norm_pos_iff.mpr hxne) (by norm_num)).mp
          (hxlog.trans_lt (by dsimp [r]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]))
        have hx : ‖x‖ ≤ 1 := le_of_not_gt fun h ↦
          (not_le_of_gt hxlt) (FinitePlace.two_le_norm_of_one_lt_norm (K := F) (v := v) x h)
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact Valued.toNormedField.norm_le_one_iff.mp hx
      · exact u.val.property v hv
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (value u) hval
    exact ha ▸ a.isIntegral_coe
  · intro v
    have hlog : (v.mult : ℝ) * Real.log (v (value u)) ≤ r := by
      have hv := hcoord (Sum.inl v)
      change (v.mult : ℝ) * Real.log ‖algebraMap F v.Completion (value u)‖ ≤ r at hv
      rw [InfinitePlace.coe_apply]
      simpa only [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe,
        WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply, WithAbs.ofAbs_toAbs] using hv
    have hr : 0 ≤ r := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
    have hm : (1 : ℝ) ≤ v.mult := by exact_mod_cast v.mult_pos
    apply (Real.log_le_iff_le_exp (v.pos_iff.mpr hne)).mp
    rw [mul_comm, ← le_div_iff₀ (lt_of_lt_of_le (by norm_num) hm)] at hlog
    exact hlog.trans (div_le_self hr hm)

/-- The S-idele logarithm sends multiplication to addition. -/
private theorem periodization_sIdeleLog_mul (x y : (SAdeleRing F S)ˣ) :
    sIdeleLog F S (x * y) = sIdeleLog F S x + sIdeleLog F S y := by
  funext v
  rcases v with v | v
  · have hne (a : (SAdeleRing F S)ˣ) : a.val.1 v ≠ 0 :=
      ((a.isUnit.map (RingHom.fst _ _)).map (Pi.evalRingHom _ v)).ne_zero
    change (v.mult : ℝ) * Real.log ‖x.val.1 v * y.val.1 v‖ =
      v.mult * Real.log ‖x.val.1 v‖ + v.mult * Real.log ‖y.val.1 v‖
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne x)) (norm_ne_zero_iff.mpr (hne y)),
      mul_add]
  · have hne (a : (SAdeleRing F S)ˣ) : a.val.2 v ≠ 0 :=
      ((a.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero
    change Real.log ‖x.val.2 v * y.val.2 v‖ =
      Real.log ‖x.val.2 v‖ + Real.log ‖y.val.2 v‖
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne x)) (norm_ne_zero_iff.mpr (hne y))]

/-- For every translate of the diagonal S-units, the set with all normalized logarithms
bounded above by a common nonnegative cutoff is finite. Its cardinality grows polynomially
in the cutoff and the absolute log of the S-idelic norm, with degree equal to the number
of archimedean and selected finite places minus one. -/
private theorem periodization_sUnit_log_box_count :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : Iₛ) (r : ℝ), 0 ≤ r →
      let P : Set Uₛ := {u | ∀ v, sIdeleLog F S (unitAtS u * g) v ≤ r}
      P.Finite ∧ (P.ncard : ℝ) ≤ D * (1 + |Real.log (normℝ g)| + r) ^ sRank := by
  classical
  let V := InfinitePlace F ⊕ S
  let w : V := Sum.inl (Classical.choice (inferInstance : Nonempty (InfinitePlace F)))
  -- The sum of the logarithms determines the omitted coordinate.
  let W := {v : V // v ≠ w}
  let d := Fintype.card W
  have hd : d = sRank := by
    dsimp [d, W]
    rw [Fintype.card_subtype_compl (· = w), Fintype.card_sum, Fintype.card_coe]
    simp
  let n := Fintype.card V
  let δ := (Real.log 2 / 2) / ((n : ℝ) + 1)
  have hδ : 0 < δ := div_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)) (by positivity)
  let E : Set Uₛ := {u | ‖sIdeleLog F S (unitAtS u)‖ ≤ Real.log 2 / 2}
  have hE : E.Finite := periodization_sUnitLog_finite_near_zero F S
  let K := 2 + ((n : ℝ) + 1) / δ
  have hK : 0 < K := by positivity
  refine ⟨(↑E.ncard + 1) * K ^ sRank, by positivity, ?_⟩
  intro g r hr
  let t := Real.log (normℝ g)
  let P : Set Uₛ := {u | ∀ v, sIdeleLog F S (unitAtS u * g) v ≤ r}
  let x (u : P) := sIdeleLog F S (unitAtS u.val * g)
  have hsum (u : P) : ∑ v, x u v = t := by
    have hu : sIdeleNorm F S (unitAtS u.val) = 1 :=
      MonoidHom.mem_ker.mp ((sIdeleNorm_spec F S).2 ⟨u.val, rfl⟩)
    rw [sIdeleLog_sum F S, map_mul, hu, one_mul]
  have hlower (u : P) (v : V) : -|t| - (n : ℝ) * r ≤ x u v := by
    have hrest : ∑ i ∈ Finset.univ.erase v, x u i ≤ (n : ℝ) * r := by
      calc
        _ ≤ ∑ _i ∈ Finset.univ.erase v, r := Finset.sum_le_sum fun i _ ↦ u.property i
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hr
    have h := (Finset.sum_erase_add Finset.univ (x u) (Finset.mem_univ v)).trans (hsum u)
    linarith [neg_abs_le t]
  let a := (-|t| - (n : ℝ) * r) / δ
  let b := r / δ
  let J := Finset.Icc ⌊a⌋ ⌊b⌋
  let cell (u : P) (v : W) : J :=
    ⟨⌊x u v / δ⌋, Finset.mem_Icc.mpr
      ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (hlower u v) hδ.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right (u.property v) hδ.le)⟩⟩
  have hsame {u z : P} (h : cell u = cell z) (v : W) :
      |x u v - x z v| ≤ δ := by
    have heq := congrArg Subtype.val (congrFun h v)
    change ⌊x u v / δ⌋ = ⌊x z v / δ⌋ at heq
    have hu := Int.floor_le (x u v / δ)
    have hu' := Int.lt_floor_add_one (x u v / δ)
    have hz := Int.floor_le (x z v / δ)
    have hz' := Int.lt_floor_add_one (x z v / δ)
    rw [heq] at hu hu'
    rw [abs_le]
    constructor
    · have hdiv : (x z v - x u v) / δ ≤ 1 := by rw [sub_div]; linarith
      have hh := (div_le_iff₀ hδ).mp hdiv
      linarith
    · have hdiv : (x u v - x z v) / δ ≤ 1 := by rw [sub_div]; linarith
      have hh := (div_le_iff₀ hδ).mp hdiv
      linarith
  have hclose {u z : P} (h : cell u = cell z) : u.val / z.val ∈ E := by
    have heq : sIdeleLog F S (unitAtS (u.val / z.val)) = x u - x z := by
      apply eq_sub_of_add_eq
      rw [← periodization_sIdeleLog_mul F S]
      let ι : Uₛ →* Iₛ := unitAtS
      change sIdeleLog F S (ι (u.val / z.val) * (ι z.val * g)) =
        sIdeleLog F S (ι u.val * g)
      rw [← mul_assoc, ← ι.map_mul, div_mul_cancel]
    change ‖sIdeleLog F S (unitAtS (u.val / z.val))‖ ≤ _
    rw [heq, pi_norm_le_iff_of_nonneg (by positivity)]
    have hnδ : (n : ℝ) * δ ≤ Real.log 2 / 2 := by
      have he : ((n : ℝ) + 1) * δ = Real.log 2 / 2 := by
        dsimp [δ]
        field_simp
      linarith
    intro v
    change |x u v - x z v| ≤ _
    by_cases hv : v = w
    · subst v
      have hrest (y : P) := (Finset.sum_erase_add Finset.univ (x y)
        (Finset.mem_univ w)).trans (hsum y)
      have hw : x u w - x z w = -(∑ i ∈ Finset.univ.erase w, (x u i - x z i)) := by
        rw [Finset.sum_sub_distrib]
        linarith [hrest u, hrest z]
      rw [hw, abs_neg]
      calc
        _ ≤ ∑ i ∈ Finset.univ.erase w, |x u i - x z i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.erase w, δ := Finset.sum_le_sum fun i hi ↦
          hsame h ⟨i, (Finset.mem_erase.mp hi).1⟩
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hδ.le).trans hnδ
    · have hn : (1 : ℝ) ≤ n := by
        exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty V from ⟨w⟩))
      exact (hsame h ⟨v, hv⟩).trans ((le_mul_of_one_le_left hδ.le hn).trans hnδ)
  -- Relative to a representative of its cell, each unit belongs to the fixed finite set E.
  choose anchor hanchor using fun c : Set.range cell ↦ c.property
  let key (u : P) : Set.range cell := ⟨cell u, ⟨u, rfl⟩⟩
  let encode (u : P) : (W → J) × E :=
    (cell u, ⟨u.val / (anchor (key u)).val, hclose (hanchor (key u)).symm⟩)
  have hinj : Function.Injective encode := by
    intro u z h
    have hc : cell u = cell z := congrArg Prod.fst h
    have hk : key u = key z := Subtype.ext hc
    have he := congrArg (fun p : (W → J) × E ↦ p.2.val) h
    change u.val / (anchor (key u)).val = z.val / (anchor (key z)).val at he
    rw [hk] at he
    exact Subtype.ext (div_left_injective he)
  let _ := hE.fintype
  let _ : Finite P := Finite.of_injective encode hinj
  refine ⟨Set.toFinite P, ?_⟩
  have hcard : P.ncard ≤ J.card ^ d * E.ncard := by
    have hle := Nat.card_le_card_of_injective encode hinj
    change Nat.card P ≤ J.card ^ d * Nat.card E
    rw [Nat.card_prod] at hle
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, d] using hle
  have hJ : (J.card : ℝ) ≤ K * (1 + |t| + r) := by
    have hab : a ≤ b := div_le_div_of_nonneg_right (by nlinarith [abs_nonneg t, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr] :
      -|t| - (n : ℝ) * r ≤ r) hδ.le
    have hfloor := Int.floor_le_floor hab
    have hnonneg : 0 ≤ ⌊b⌋ + 1 - ⌊a⌋ := by omega
    have hcount : (J.card : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌊a⌋ : ℝ) := by
      rw [Int.card_Icc]
      exact_mod_cast (Int.toNat_of_nonneg hnonneg)
    rw [hcount]
    calc
      _ ≤ b - a + 2 := by linarith [Int.floor_le b, Int.lt_floor_add_one a]
      _ ≤ K * (1 + |t| + r) := by
        dsimp [a, b, K]
        rw [← sub_div]
        have hnum : r - (-|t| - (n : ℝ) * r) ≤ ((n : ℝ) + 1) * (1 + |t| + r) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg t), abs_nonneg t]
        have hdiv := div_le_div_of_nonneg_right hnum hδ.le
        rw [mul_comm ((n : ℝ) + 1), mul_div_assoc, mul_comm (1 + |t| + r)] at hdiv
        rw [add_mul]
        linarith [abs_nonneg t]
  calc
    (P.ncard : ℝ) ≤ (J.card : ℝ) ^ d * E.ncard := by exact_mod_cast hcard
    _ ≤ (K * (1 + |t| + r)) ^ d * E.ncard :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJ _) (by positivity)
    _ ≤ (↑E.ncard + 1) * K ^ sRank * (1 + |t| + r) ^ sRank := by
      rw [hd, mul_pow]
      calc
        _ ≤ (K ^ sRank * (1 + |t| + r) ^ sRank) * (↑E.ncard + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ = _ := by ring

private theorem summable_exp_neg_of_poly_boxes {U : Type*}
    (q : U → ℝ) (hq : ∀ u, 0 ≤ q u) (D : ℝ) (hD : 0 ≤ D) (d : ℕ)
    (hbox : ∀ n : ℕ, {u | q u ≤ (n : ℝ) + 1}.Finite ∧
      ({u | q u ≤ (n : ℝ) + 1}.ncard : ℝ) ≤ D * ((n : ℝ) + 2) ^ d) :
    Summable (fun u ↦ Real.exp (-q u)) := by
  classical
  let k (u : U) : ℕ := ⌊q u⌋₊
  let w (n : ℕ) : ℝ := D * ((n : ℝ) + 2) ^ d * Real.exp (-(n : ℝ))
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hwS : Summable w := by
    let a (n : ℕ) : ℝ := (n : ℝ) ^ d * Real.exp (-(n : ℝ))
    have ha : Summable a := by
      simpa [a] using Real.summable_pow_mul_exp_neg_nat_mul d (r := 1) one_pos
    have hs := ((summable_nat_add_iff (f := a) 2).mpr ha).mul_left (D * Real.exp 2)
    have he (n : ℕ) : D * Real.exp 2 * a (n + 2) = w n := by
      dsimp [a, w]
      rw [Nat.cast_add, Nat.cast_ofNat]
      rw [show -(↑n + 2 : ℝ) = -(n : ℝ) - 2 by ring, Real.exp_sub]
      field_simp [Real.exp_ne_zero]
    simpa only [he] using hs
  apply summable_of_sum_le (c := ∑' n, w n) (fun u ↦ (Real.exp_pos _).le)
  intro t
  rw [← Finset.sum_fiberwise_of_maps_to (g := k) (s := t) (t := t.image k)
    (fun u hu ↦ Finset.mem_image_of_mem k hu) (fun u ↦ Real.exp (-q u))]
  refine (Finset.sum_le_sum (fun n _ ↦ ?_)).trans (hwS.sum_le_tsum (t.image k) (fun n _ ↦ hw n))
  have hsub : t.filter (fun u ↦ k u = n) ⊆ (hbox n).1.toFinset := by
    intro u hu
    have hn : k u = n := (Finset.mem_filter.mp hu).2
    apply (hbox n).1.mem_toFinset.mpr
    exact (Nat.lt_floor_add_one (q u)).le.trans (by rw [← hn])
  calc
    _ ≤ ∑ u ∈ t with k u = n, Real.exp (-(n : ℝ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have hn : k u = n := (Finset.mem_filter.mp hu).2
      exact Real.exp_le_exp.mpr (neg_le_neg (by rw [← hn]; exact Nat.floor_le (hq u)))
    _ = ((t.filter (fun u ↦ k u = n)).card : ℝ) * Real.exp (-(n : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ({u | q u ≤ (n : ℝ) + 1}.ncard : ℝ) * Real.exp (-(n : ℝ)) := by
      rw [Set.ncard_eq_toFinset_card _ (hbox n).1]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
        (Real.exp_pos _).le
    _ ≤ w n := mul_le_mul_of_nonneg_right (hbox n).2 (Real.exp_pos _).le

private theorem inv_one_add_exp_le_exp_neg_max (t : ℝ) :
    (1 + Real.exp t)⁻¹ ≤ Real.exp (-max 0 t) := by
  rw [Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht]
    exact le_add_of_nonneg_left zero_le_one
  · rw [max_eq_left (le_of_not_ge ht), Real.exp_zero]
    linarith [Real.exp_pos t]

private theorem prod_inverse_exp_majorizes {V : Type*} [Fintype V] (a b : V → ℝ) :
    (∏ v, (1 + Real.exp (a v + b v))⁻¹) ≤
      Real.exp (∑ v, |b v|) * Real.exp (-(∑ v, max 0 (a v))) := by
  classical
  rw [← Real.exp_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro v _
  refine (inv_one_add_exp_le_exp_neg_max (a v + b v)).trans (Real.exp_le_exp.mpr ?_)
  have h : max 0 (a v) ≤ max 0 (a v + b v) + |b v| := by
    apply max_le (by positivity)
    linarith [le_max_right 0 (a v + b v), neg_abs_le (b v)]
  linarith

local notation "Vₛ" => InfinitePlace F ⊕ S

/-- Product of inverse local decay factors, using normalized local modules. -/
private def primalProductDecay (x : SAdeleRing F S) : ℝ :=
  (∏ w : InfinitePlace F, (1 + ‖x.1 w‖ ^ w.mult)⁻¹) *
  ∏ v : S, (1 + ‖x.2 v‖)⁻¹

private theorem continuous_sIdeleLog_for_productDecay : Continuous (sIdeleLog F S) := by
  apply continuous_pi
  intro v
  rcases v with w | v
  · change Continuous (fun g : Iₛ ↦ (w.mult : ℝ) * Real.log ‖g.val.1 w‖)
    have hc : Continuous (fun g : Iₛ ↦ g.val.1 w) :=
      (continuous_apply w).comp (continuous_fst.comp Units.continuous_val)
    refine continuous_const.mul (hc.norm.log ?_)
    exact fun g ↦ norm_ne_zero_iff.mpr
      (((g.isUnit.map (RingHom.fst _ _)).map (Pi.evalRingHom _ w)).ne_zero)
  · change Continuous (fun g : Iₛ ↦ Real.log ‖g.val.2 v‖)
    have hc : Continuous (fun g : Iₛ ↦ g.val.2 v) :=
      (continuous_apply v).comp (continuous_snd.comp Units.continuous_val)
    refine hc.norm.log ?_
    exact fun g ↦ norm_ne_zero_iff.mpr
      (((g.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero)

private theorem primalProductDecay_eq_product_exp (g : Iₛ) :
    primalProductDecay F S g.val =
      ∏ v : Vₛ, (1 + Real.exp (sIdeleLog F S g v))⁻¹ := by
  rw [primalProductDecay, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    have hnz : g.val.1 w ≠ 0 :=
      ((g.isUnit.map (RingHom.fst _ _)).map (Pi.evalRingHom _ w)).ne_zero
    change (1 + ‖g.val.1 w‖ ^ w.mult)⁻¹ =
      (1 + Real.exp ((w.mult : ℝ) * Real.log ‖g.val.1 w‖))⁻¹
    rw [Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr hnz)]
  · apply Finset.prod_congr rfl
    intro v _
    have hnz : g.val.2 v ≠ 0 :=
      ((g.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero
    change (1 + ‖g.val.2 v‖)⁻¹ = (1 + Real.exp (Real.log ‖g.val.2 v‖))⁻¹
    rw [Real.exp_log (norm_pos_iff.mpr hnz)]

/-- Compact idele sets have a common summable majorant for the unit translates of product decay. -/
private theorem primalProductDecay_exists_summable_bound (K : Set Iₛ) (hK : IsCompact K) :
    ∃ B : Uₛ → ℝ, Summable B ∧ ∀ u g, g ∈ K →
      primalProductDecay F S (unitAtS u * g).val ≤ B u := by
  classical
  let q (u : Uₛ) : ℝ := ∑ v : Vₛ, max 0 (sIdeleLog F S (unitAtS u) v)
  have hq (u : Uₛ) : 0 ≤ q u := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  obtain ⟨D, hD, hboxes⟩ := periodization_sUnit_log_box_count F S
  have hbox (n : ℕ) : {u | q u ≤ (n : ℝ) + 1}.Finite ∧
      ({u | q u ≤ (n : ℝ) + 1}.ncard : ℝ) ≤ D * ((n : ℝ) + 2) ^ sRank := by
    let P : Set Uₛ := {u | ∀ v, sIdeleLog F S (unitAtS u * 1) v ≤ (n : ℝ) + 1}
    have hP : P.Finite ∧ (P.ncard : ℝ) ≤ D * ((n : ℝ) + 2) ^ sRank := by
      have h := hboxes (1 : Iₛ) ((n : ℝ) + 1) (by positivity)
      refine ⟨h.1, ?_⟩
      simpa only [map_one, Units.val_one, NNReal.coe_one, Real.log_one, abs_zero, add_zero,
        show (1 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 2 by ring] using h.2
    have hsub : {u | q u ≤ (n : ℝ) + 1} ⊆ P := by
      intro u hu v
      rw [mul_one]
      exact ((le_max_right 0 _).trans
        (Finset.single_le_sum (fun i _ ↦ le_max_left 0 _) (Finset.mem_univ v))).trans hu
    have hc : ({u | q u ≤ (n : ℝ) + 1}.ncard : ℝ) ≤ (P.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hP.1
    exact ⟨hP.1.subset hsub, hc.trans hP.2⟩
  have hs : Summable (fun u ↦ Real.exp (-q u)) :=
    summable_exp_neg_of_poly_boxes q hq D hD.le sRank hbox
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((continuous_sIdeleLog_for_productDecay F S).continuousOn : ContinuousOn (sIdeleLog F S) K)
  let M := (Fintype.card Vₛ : ℝ) * max 0 C
  refine ⟨fun u ↦ Real.exp M * Real.exp (-q u), hs.mul_left _, ?_⟩
  intro u g hg
  have hb : ∑ v : Vₛ, |sIdeleLog F S g v| ≤ M := by
    calc
      _ ≤ ∑ _v : Vₛ, max 0 C := by
        apply Finset.sum_le_sum
        intro v _
        exact ((norm_le_pi_norm _ v).trans (hC g hg)).trans (le_max_right _ _)
      _ = M := by simp [M, nsmul_eq_mul]
  rw [primalProductDecay_eq_product_exp, periodization_sIdeleLog_mul F S]
  exact (prod_inverse_exp_majorizes _ _).trans <|
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le

/-- Every additive test bounded by product decay has compact-uniform absolutely convergent
S-unit periodization. No continuity of the test is needed for this summability assertion. -/
private theorem primalProductDecay_summableUniformlyOn_norm
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : SAdeleRing F S → E) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C * primalProductDecay F S x)
    (K : Set Iₛ) (hK : IsCompact K) :
    SummableUniformlyOn (fun (u : Uₛ) (g : Iₛ) ↦ ‖f (unitAtS u * g).val‖) K := by
  obtain ⟨B, hB, hbound⟩ := primalProductDecay_exists_summable_bound F S K hK
  exact summableUniformlyOn_of_ge (hB.mul_left C) fun u g hg ↦ by
    rw [norm_norm]
    exact (hf _).trans (mul_le_mul_of_nonneg_left (hbound u g hg) hC)

/-- The S-unit series of a test with product decay converges uniformly on compact idele sets. -/
private theorem primalProductDecay_hasSumUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : SAdeleRing F S → E) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C * primalProductDecay F S x)
    (K : Set Iₛ) (hK : IsCompact K) :
    HasSumUniformlyOn
      (fun (u : Uₛ) (g : Iₛ) ↦ f (unitAtS u * g).val)
      (fun g : Iₛ ↦ ∑' u : Uₛ, f (unitAtS u * g).val) K := by
  obtain ⟨B, hB, hbound⟩ := primalProductDecay_exists_summable_bound F S K hK
  exact hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
    (tendstoUniformlyOn_tsum (hB.mul_left C)
      (fun u g hg ↦ (hf _).trans (mul_le_mul_of_nonneg_left (hbound u g hg) hC)))

/-- The locally uniform S-unit periodization of a continuous test with product decay is continuous. -/
private theorem continuous_primalUnitTsum_of_productDecay {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {f : SAdeleRing F S → E} (hcont : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C * primalProductDecay F S x) :
    Continuous (fun g : Iₛ ↦ ∑' u : Uₛ, f (unitAtS u * g).val) := by
  let : LocallyCompactSpace Iₛ := (sIdeleGroup_description F S).2.2.1
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  have hconv := hasSumUniformlyOn_iff_tendstoUniformlyOn.mp
    (primalProductDecay_hasSumUniformlyOn F S f hC hf K hK)
  have hsum (t : Finset Uₛ) : Continuous (fun g : Iₛ ↦ ∑ u ∈ t, f (unitAtS u * g).val) :=
    continuous_finsetSum _ (fun u _ ↦ hcont.comp
      (Units.continuous_val.comp (continuous_const.mul continuous_id)))
  exact (hconv.continuousOn (Filter.Eventually.of_forall fun t ↦ (hsum t).continuousOn).frequently
    x (mem_of_mem_nhds hx)).continuousAt hx

end ProductDecayPeriodization

section PrimalPeriodizationWeil

variable {F : Type*} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))

local instance instPrimalPeriodizationAdeleMeasurable : MeasurableSpace (SAdeleRing F S) :=
  instMeasurableSpaceSAdeleRing F S

local notation "I" => (SAdeleRing F S)ˣ
local notation "J" => SIdeleQuotient F S
local notation "H" => sProjectedDiagonal F S
local notation "μ" => sMultiplicativeTamagawaMeasure F S
local notation "ν" => sLocalQuotientTamagawaMeasure F S

/-- The diagonal S-unit series unfolds for an arbitrary integrable S-idele
function, with absolute convergence almost everywhere on the quotient. -/
private theorem sLocal_integral_eq_tsum_projectedDiagonal_of_integrable
    (f : I → ℂ) (hf : Integrable f μ) :
    (∀ᵐ q ∂ν, Summable (fun h : H ↦ ‖f (q.out * (h : I))‖)) ∧
      Integrable (fun q : J ↦ ∑' h : H, f (q.out * (h : I))) ν ∧
      (∫ x, f x ∂μ) = ∫ q : J, ∑' h : H, f (q.out * (h : I)) ∂ν := by
  let : T2Space I := (sIdeleGroup_description F S).2.1
  let : LocallyCompactSpace I := (sIdeleGroup_description F S).2.2.1
  let : BorelSpace I := sIdeleGroup_borelSpace
  let := sMultiplicativeTamagawaMeasure_isHaarMeasure (F := F) (S := S)
  let := sMultiplicativeTamagawaMeasure_regular (F := F) (S := S)
  let : DiscreteTopology H := discreteTopology_sProjectedDiagonal
  let : (Measure.count : Measure H).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
  let d : U →* I := (Units.map ((adeleProjection F S).comp
    (integralAdelesOutside F S).subtype).toMonoidHom).comp
      (Units.map (integralAdeleDiagonal F S).toMonoidHom)
  have hd : Function.Injective d := fun _ _ h ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val h))
  have hr : d.range = H := by change _ = Subgroup.map _ _; rw [MonoidHom.map_range]
  let e : U ≃ H := (MonoidHom.ofInjective hd).toEquiv.trans (MulEquiv.subgroupCongr hr).toEquiv
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable U := Units.val_injective.countable
  let : Countable H := e.surjective.countable
  have hW := weilQuotientIntegral_L1 H isClosed_sProjectedDiagonal μ Measure.count ν
    sLocalQuotientTamagawaMeasure_isWeil hf
  have hEq : lcaCosetIntegral H Measure.count f =ᵐ[ν]
      (fun q : J ↦ ∑' h : H, f (q.out * (h : I))) := by
    filter_upwards [hW.1] with q hq
    change (∫ h : H, f (q.out * (h : I)) ∂Measure.count) = _
    simpa only [count_real_singleton, one_smul] using integral_countable hq
  exact ⟨hW.1.mono fun _ hq ↦ integrable_count_iff.mp hq, hW.2.1.congr hEq,
    hW.2.2.trans (integral_congr_ae hEq)⟩

end PrimalPeriodizationWeil

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "μ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S

local instance instPrimalPeriodizationNormOneMeasurable : MeasurableSpace J₁ := borel _
local notation "expUnit" => fun x : ℝ ↦ Units.mk0 (Real.toNNReal (Real.exp x)) (by positivity)
local notation "mass" => ((Measure.real η univ : ℝ) : ℂ)
local notation "mellin[" χ "," P "," ξ "]" =>
  (∫ q : Jₛ, star (χ q : ℂ) * P q *
    (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
      ((1 / 2 : ℂ) - (2 * Real.pi * ξ : ℝ) * Complex.I) ∂μ)

local notation "cπ" => (2 * Real.pi : ℝ)
local notation "crit[" r "]" => ((1 / 2 : ℂ) + ((r : ℝ) : ℂ) * Complex.I)
set_option quotPrecheck false in
local notation "chart[" χ "," z "]" =>
  quasiCharacterNormTwist (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) z
local notation "Rho[" χ "," z "]" => sLocalRhoFactor (chart[χ,z])
local notation "Zeta[" b "," χ "," z "]" => sLocalIdelicZetaIntegral b (chart[χ,z])

local notation "symbol[" s "]" => fun u : SAdeleRing F S ↦
  (((∏ w : InfinitePlace F, ‖u.1 w‖ ^ w.mult) * ∏ v : S, ‖u.2 v‖ : ℝ) : ℂ) ^ s
local notation "Hₛ" => sProjectedDiagonal F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "primal[" b "," s "]" =>
  fun g : Iₛ ↦ sLocalTraceFourierCutoff (symbol[s]) b (Units.val g)
local notation "period[" f "," q "]" => ∑' γ : Hₛ, f (Quotient.out q * γ.val)
local notation "Bₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))

/-- The diagonal S-unit periodization evaluated at a quotient class can use any
representative of that class. -/
theorem sLocal_periodization_mk_eq_tsum (f : Iₛ → ℂ) (g : Iₛ) :
    period[f,(QuotientGroup.mk g : Jₛ)] = ∑' γ : Hₛ, f (g * γ.val) := by
  let q : Jₛ := QuotientGroup.mk g
  have hq : (QuotientGroup.mk q.out : Jₛ) = QuotientGroup.mk g := QuotientGroup.out_eq' q
  let δ : Hₛ := ⟨q.out⁻¹ * g, QuotientGroup.eq.mp hq⟩
  have hg : q.out * δ.val = g := by simp [δ]
  change (∑' γ : Hₛ, f (q.out * γ.val)) = _
  refine ((Equiv.mulLeft δ).tsum_eq (fun γ : Hₛ ↦ f (q.out * γ.val))).symm.trans ?_
  refine tsum_congr fun γ ↦ ?_
  change f (q.out * ((δ * γ : Hₛ).val)) = f (g * γ.val)
  rw [Subgroup.coe_mul, ← mul_assoc, hg]

/-- Continuity of the S-unit series on ideles descends to its quotient series. -/
theorem continuous_sLocal_periodization_of_continuous_unitTsum (f : Iₛ → ℂ)
    (hc : Continuous (fun g : Iₛ ↦
      ∑' u : (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ,
        f (sUnitEmbedding F S u * g))) :
    Continuous (fun q : Jₛ ↦ period[f,q]) := by
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
  let d : U →* Iₛ := sUnitEmbedding F S
  have hd : Function.Injective d := fun _ _ h ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val h))
  have hr : d.range = Hₛ := by change _ = Subgroup.map _ _; rw [MonoidHom.map_range]
  let e : U ≃ Hₛ := (MonoidHom.ofInjective hd).toEquiv.trans (MulEquiv.subgroupCongr hr).toEquiv
  have he (u : U) : (e u : Iₛ) = d u := rfl
  apply (QuotientGroup.isQuotientMap_mk Hₛ).continuous_iff.mpr
  refine hc.congr fun g ↦ ?_
  change (∑' u : U, f (d u * g)) = period[f,(QuotientGroup.mk g : Jₛ)]
  rw [sLocal_periodization_mk_eq_tsum]
  refine Eq.trans ?_ (e.tsum_eq (fun γ : Hₛ ↦ f (g * γ.val)))
  exact tsum_congr fun u ↦ by rw [he, mul_comm]

private theorem sLocal_integral_weight_eq_periodization (f : Iₛ → ℂ) (W : Jₛ → ℂ)
    (h : Integrable (fun g ↦ f g * W (QuotientGroup.mk g)) μI) :
    Integrable (fun q : Jₛ ↦ period[f,q] * W q) μ ∧
      (∫ g, f g * W (QuotientGroup.mk g) ∂μI) =
        ∫ q : Jₛ, period[f,q] * W q ∂μ := by
  obtain ⟨_, hInt, hEq⟩ :=
    sLocal_integral_eq_tsum_projectedDiagonal_of_integrable S _ h
  have hClass (q : Jₛ) (γ : Hₛ) : (QuotientGroup.mk (q.out * γ.val) : Jₛ) = q :=
    (QuotientGroup.mk_mul_of_mem q.out γ.property).trans (QuotientGroup.out_eq' q)
  have he (q : Jₛ) : (∑' γ : Hₛ, f (q.out * γ.val) * W (QuotientGroup.mk (q.out * γ.val))) =
      period[f,q] * W q := by
    simp_rw [hClass]
    rw [tsum_mul_right]
  exact ⟨hInt.congr (ae_of_all _ he), hEq.trans (integral_congr_ae (ae_of_all _ he))⟩

/-- The selected quotient Mellin coefficient of the concrete primal S-unit
periodization is given by the two Tate factors. -/
theorem sLocal_primalPeriodization_mellin_eq_twoTate
    (b : Bₛ) (χ : PontryaginDual Jₛ) (w s : ℂ) (hw : w.re = 1 / 2) (hs : s.re = 0) :
    let P (q : Jₛ) := period[primal[b,s],q]
    Integrable (fun q : Jₛ ↦ P q * chart[χ,w] q) μ ∧
      (∫ q : Jₛ, P q * chart[χ,w] q ∂μ) =
        Rho[χ,w] * Rho[χ⁻¹,1+s-w] * Zeta[b,χ,w-s] := by
  intro P
  obtain ⟨h, hEq, _⟩ := sLocalTraceFourierCutoff_primalZeta_eq_twoTate b χ w s hw hs
  obtain ⟨hInt, he⟩ := sLocal_integral_weight_eq_periodization (primal[b,s]) (chart[χ,w]) h
  exact ⟨hInt, he.symm.trans hEq⟩

private theorem exists_sLocalPrimalFourierCutoff_productDecay (b : Bₛ) (s : ℂ) (hs : s.re = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SAdeleRing F S,
      ‖sLocalTraceFourierCutoff (symbol[s]) b x‖ ≤ C * primalProductDecay F S x := by
  obtain ⟨C, hC, hBound⟩ :=
    (sLocalTraceFourierCutoff_primalZeta_eq_twoTate b 1 (1 / 2) s (by norm_num) hs).2.2
  refine ⟨C, hC, fun x ↦ (hBound x).trans_eq ?_⟩
  rw [div_eq_mul_inv, mul_inv]
  simp only [primalProductDecay, Finset.prod_inv_distrib]

/-- The uncut primal S-unit series has a continuous quotient representative. -/
theorem continuous_sLocal_primalPeriodization (b : Bₛ) (s : ℂ) (hs : s.re = 0) :
    Continuous (fun q : Jₛ ↦ period[primal[b,s],q]) := by
  refine continuous_sLocal_periodization_of_continuous_unitTsum (primal[b,s]) ?_
  have hFourier := continuous_sLocalTraceFourierCutoff_productNorm_cpow b s hs
  obtain ⟨C, hC, hDecay⟩ := exists_sLocalPrimalFourierCutoff_productDecay b s hs
  exact continuous_primalUnitTsum_of_productDecay F S hFourier hC hDecay

private theorem sLocal_primalPeriodization_criticalTateData (b : Bₛ) (t : ℝ) :
    let P (q : Jₛ) := period[primal[b,(t : ℂ) * Complex.I],q]
    Integrable (fun q : Jₛ ↦
      (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ ∧
      ∀ χ : PontryaginDual Jₛ, ∀ ξ : ℝ,
        mellin[χ,P,ξ] = Rho[χ⁻¹,crit[-(cπ * ξ)]] *
          Rho[χ,1 + (t : ℂ) * Complex.I - crit[-(cπ * ξ)]] *
          Zeta[b,χ⁻¹,crit[-(cπ * ξ)] - (t : ℂ) * Complex.I] := by
  intro P
  let s := (t : ℂ) * Complex.I
  have hs : s.re = 0 := by simp [s, Complex.mul_re]
  have hInt : Integrable (fun q : Jₛ ↦
      (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) * P q) μ := by
    have hI := (sLocal_primalPeriodization_mellin_eq_twoTate b 1 (1 / 2) s (by norm_num) hs).1
    refine hI.congr (ae_of_all _ fun q ↦ ?_)
    have hp : 0 < ((sIdeleQuotientNorm F S q).val : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
    change P q * ((1 : ℂ) *
      (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = _
    have hpow : (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
        ← Complex.ofReal_log hp.le, Complex.ofReal_exp]
      congr 1
      change ((logSIdeleQuotientNorm F S q : ℝ) : ℂ) * _ = _
      push_cast
      ring
    rw [one_mul, hpow, mul_comm]
  refine ⟨hInt, ?_⟩
  intro χ ξ
  let w := crit[-(cπ * ξ)]
  have hw : w.re = 1 / 2 := by norm_num [w, Complex.add_re, Complex.mul_re]
  have hEq := (sLocal_primalPeriodization_mellin_eq_twoTate b χ⁻¹ w s hw hs).2
  have het := hEq.trans (congrArg (fun κ : PontryaginDual Jₛ ↦
    Rho[χ⁻¹,w] * Rho[κ,1+s-w] * Zeta[b,χ⁻¹,w-s]) (inv_inv χ))
  refine Eq.trans ?_ het
  change mellin[χ,P,ξ] = ∫ q : Jₛ, P q * chart[χ⁻¹,w] q ∂μ
  apply integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have hχstar : star (χ q : ℂ) = ((χ⁻¹) q : ℂ) :=
    (Circle.coe_inv_eq_conj (χ q)).symm
  have hW : w = (1 / 2 : ℂ) - (cπ * ξ : ℝ) * Complex.I := by
    dsimp [w]
    push_cast
    ring
  change star (χ q : ℂ) * P q *
    (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^
      ((1 / 2 : ℂ) - (cπ * ξ : ℝ) * Complex.I) =
    P q * (((χ⁻¹) q : ℂ) * (((sIdeleQuotientNorm F S q).val : ℝ) : ℂ) ^ w)
  rw [hχstar, hW]
  ring

/-- The selected norm-one mean of the uncut primal S-unit periodization has
the intrinsic phase scalar for the given half-density inverted source test. -/
theorem sLocalAngularProjection_primalPeriodization_eq_twoTatePhase
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (b : Bₛ) (Φ : Jₛ → ℂ) (h : 𝓢(ℝ, ℂ))
    (hTheta : ∀ q : Jₛ, (Real.exp ((1 / 2 : ℝ) * logSIdeleQuotientNorm F S q) : ℂ) *
      sLocalAdelicThetaOnClasses F S b q = Φ q⁻¹)
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) (t : ℝ) :
    let P (q : Jₛ) := period[primal[b,(t : ℂ) * Complex.I],q]
    mass⁻¹ * (∫ k : J₁, star (χ k.val : ℂ) * P k.val ∂η) =
      ∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
        (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]]) := by
  intro P
  let s := (t : ℂ) * Complex.I
  have hs : s.re = 0 := by simp [s, Complex.mul_re]
  have hP : Continuous P := continuous_sLocal_primalPeriodization b s hs
  obtain ⟨hInt, hMellin⟩ := sLocal_primalPeriodization_criticalTateData b t
  exact sLocalAngularProjection_eq_twoTatePhase τ hτ χ hχ P hP hInt b h t (hMellin χ)
    (sLocalIdelicZetaIntegral_eq_invertedAngularProfile τ hτ χ hχ b Φ h hTheta hRadial t)

section ShiftedEtaSource

attribute [local instance] instSIdeleLocallyCompactSec1 instSAdeleMeasurableSpaceSec1

local instance instPrimalPeriodizationShiftedEtaT2 : T2Space Iₛ := (sIdeleGroup_description F S).2.1

/-- The actual translated orbital source realizes the selected intrinsic phase
of the primal S-unit series at every imaginary displacement. -/
theorem exists_sLocalTraceShiftedEta_primalPeriodization_eq_twoTatePhase
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (f : BruhatCompactSupport Iₛ) (Φ : Jₛ → ℂ)
    (hLift : ∀ g : Iₛ, HasSum (fun γ : Hₛ ↦ f.val (γ.val * g)) (Φ (QuotientGroup.mk g)))
    (h : 𝓢(ℝ, ℂ))
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) :
    ∃ b : Bₛ,
      (∀ u : SAdeleRing F S, b (Multiplicative.ofAdd u) = sLocalTraceEta f 1 (u - 1)) ∧
      ∀ t : ℝ,
        let P (q : Jₛ) := period[primal[b,(t : ℂ) * Complex.I],q]
        mass⁻¹ * (∫ k : J₁, star (χ k.val : ℂ) * P k.val ∂η) =
          ∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
            (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]]) := by
  obtain ⟨b, hb, hTheta⟩ := exists_sLocalTraceShiftedEta_invertedTheta f Φ hLift
  exact ⟨b, hb, sLocalAngularProjection_primalPeriodization_eq_twoTatePhase
    τ hτ χ hχ b Φ h hTheta hRadial⟩

/-- For a homogeneous source, the full raw orbital series at imaginary Mellin
exponent sums to the intrinsic phase scalar. The source is independent of the
imaginary displacement. -/
theorem exists_sLocalTraceShiftedEta_rawFourierOrbit_hasSum_twoTatePhase
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (χ : PontryaginDual Jₛ) (hχ : ∀ r : ℝ≥0ˣ, χ (QuotientGroup.mk (τ r)) = 1)
    (f : BruhatCompactSupport Iₛ) (Φ : Jₛ → ℂ)
    (hLift : ∀ g : Iₛ, HasSum (fun γ : Hₛ ↦ f.val (γ.val * g)) (Φ (QuotientGroup.mk g)))
    (hType : ∀ (k : J₁) (q : Jₛ), Φ (k.val * q) = star (χ k.val : ℂ) * Φ q)
    (h : 𝓢(ℝ, ℂ))
    (hRadial : ∀ x : ℝ,
      (∫ k : J₁, (χ k.val : ℂ) * Φ (k.val * QuotientGroup.mk (τ (expUnit x))) ∂η) =
        mass * h x) :
    ∃ b : Bₛ,
      (∀ u : SAdeleRing F S, b (Multiplicative.ofAdd u) = sLocalTraceEta f 1 (u - 1)) ∧
      ∀ t : ℝ,
        HasSum (fun γ : Hₛ ↦ ∫ w,
          (symbol[(t : ℂ) * Complex.I]) w *
            tamagawaFourier (sAdditiveTamagawaMeasure F S) (sAdeleStandardCharacter F S)
              (sLocalTraceEta f γ) w ∂sAdditiveTamagawaMeasure F S)
          (∫ x : ℝ, (𝓕 h : 𝓢(ℝ, ℂ)) x *
            (Rho[χ,crit[-(cπ * x)]] * Rho[χ⁻¹,crit[cπ * x + t]])) := by
  obtain ⟨b, hb, hTheta⟩ := exists_sLocalTraceShiftedEta_invertedTheta f Φ hLift
  refine ⟨b, hb, fun t ↦ ?_⟩
  let s := (t : ℂ) * Complex.I
  let P (q : Jₛ) := period[primal[b,s],q]
  let ω : PontryaginDual J₁ := χ.comp ⟨Subgroup.subtype J₁, continuous_subtype_val⟩
  let Q := sLocalTraceFourierCutoff (symbol[s]) b
  have hs : s.re = 0 := by simp [s, Complex.mul_re]
  have hP : Continuous P := continuous_sLocal_primalPeriodization b s hs
  obtain ⟨hInt, hMellin⟩ := sLocal_primalPeriodization_criticalTateData b t
  have hPure := sLocalNormalizedAngularIntegral_eq_value_of_twoTate τ hτ ω P hP hInt b Φ t
    hTheta hType (fun κ _ ξ ↦ hMellin κ ξ)
  have hPhase := sLocalAngularProjection_primalPeriodization_eq_twoTatePhase
    τ hτ χ hχ b Φ h hTheta hRadial t
  have hGoal := hPure.symm.trans hPhase
  rw [← hGoal]
  have hInvariant (γ : Hₛ) (w : SAdeleRing F S) :
      (symbol[s]) (γ.val.val * w) = (symbol[s]) w := by
    have hγ : (QuotientGroup.mk γ.val : Jₛ) = 1 := (QuotientGroup.eq_one_iff _).mpr γ.property
    have hN : sIdeleNorm F S γ.val = 1 := by
      rw [← sIdeleQuotientNorm_mk, hγ, map_one]
    change ((Isolated.levelPolarProduct (γ.val.val * w) : ℂ) ^ s) = (Isolated.levelPolarProduct w : ℂ) ^ s
    rw [Isolated.levelPolarProduct_mul, Isolated.levelPolarProduct_unit, hN,
      Units.val_one, NNReal.coe_one, one_mul]
  apply (sLocalTrace_rawFourierOrbit_hasSum_iff f b hb (symbol[s]) hInvariant (P 1)).mpr
  have hP1 : P 1 = ∑' γ : Hₛ, Q γ.val.val := by
    simpa only [QuotientGroup.mk_one, one_mul] using
      sLocal_periodization_mk_eq_tsum (primal[b,s]) (1 : Iₛ)
  rw [hP1]
  obtain ⟨C, hC, hDecay⟩ := exists_sLocalPrimalFourierCutoff_productDecay b s hs
  let U := (Set.integer (S : Set (HeightOneSpectrum (𝓞 F))) F)ˣ
  let d : U →* Iₛ := sUnitEmbedding F S
  have hd : Function.Injective d := fun _ _ he ↦ Units.ext ((sAdele_additive_quotient F S).1
    (congrArg Units.val he))
  have hr : d.range = Hₛ := by change _ = Subgroup.map _ _; rw [MonoidHom.map_range]
  let e : U ≃ Hₛ := (MonoidHom.ofInjective hd).toEquiv.trans (MulEquiv.subgroupCongr hr).toEquiv
  have he (u : U) : (e u : Iₛ) = d u := rfl
  have hU : Summable (fun u : U ↦ ‖Q (d u).val‖) := by
    simpa only [mul_one] using (primalProductDecay_summableUniformlyOn_norm F S Q hC hDecay
      ({1} : Set Iₛ) isCompact_singleton).summable (Set.mem_singleton (1 : Iₛ))
  have hH : Summable (fun γ : Hₛ ↦ ‖Q γ.val.val‖) := by
    refine (e.summable_iff (f := fun γ : Hₛ ↦ ‖Q γ.val.val‖)).mp ?_
    refine hU.congr fun u ↦ ?_
    change ‖Q (d u).val‖ = ‖Q (e u).val.val‖
    rw [he]
  exact hH.of_norm.hasSum

end ShiftedEtaSource

end RiemannMasullo
