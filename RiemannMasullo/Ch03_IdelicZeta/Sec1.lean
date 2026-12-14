module

public import RiemannMasullo.AppA_AlgebraicNT.Sec1
public import RiemannMasullo.AppA_AlgebraicNT.Sec2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.PontryaginDual

import RiemannMasullo.ForMathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

import RiemannMasullo.ForMathlib.Analysis.Complex.CoveringMap
import RiemannMasullo.ForMathlib.Analysis.Fourier.CompactGroup
import RiemannMasullo.ForMathlib.Analysis.Normed.Field.ProperSpace
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Complex
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.CharacterExtension
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.CompactOpen
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.Units
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual
import RiemannMasullo.ForMathlib.Topology.Algebra.PontryaginDual.Cyclic

/-!
# Riemann surfaces of continuous quasi-characters

Section 3.1 of Masullo. We use the compact-open topology on continuous monoid homomorphisms.
On a group, such a map into ℂ takes values in ℂˣ. This convention makes the global space
definitionally Mathlib's space of Hecke characters. The complex coordinates below use the
normalized module, including its exponent two at a complex place.
-/

@[expose] public section

noncomputable section

namespace RiemannMasullo

open Function NumberField IsDedekindDomain Topology
open scoped NNReal Manifold ContDiff

/-- Paper: §3.1.1, p. 84. The space of quasi-characters has the compact-open topology.
Deviation: We use complex-valued continuous homomorphisms on a group, whose values are units. -/
scoped notation:max "QuasiCharacter " G:arg =>
  (fun (H : Type _) [Group H] [TopologicalSpace H] => ContinuousMonoidHom H ℂ) G

section Generalities

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
variable (m : G →* ℝ≥0ˣ)

local notation "modℝ" => fun g => ((m g : ℝ≥0) : ℝ)

/-- Paper: Equation (3.1.1.1), p. 85. Restricting a quasi-character to the kernel of the
module gives the projection indexing the components. We view its values as complex numbers. -/
def normOneRestriction : C(QuasiCharacter G, QuasiCharacter m.ker) :=
  let i : m.ker →ₜ* G := ⟨m.ker.subtype, continuous_subtype_val⟩
  ⟨fun c => c.comp i, i.continuous_comp_left⟩

/-- The positive real units have the order topology and compact closed intervals. -/
private theorem nonnegRealUnits_orderTopology_and_compactIccSpace :
    OrderTopology ℝ≥0ˣ ∧ CompactIccSpace ℝ≥0ˣ := by
  let e := Nonneg.unitsHomeomorphPos ℝ
  let f : ℝ≥0ˣ ↪o ℝ := OrderEmbedding.ofStrictMono (Subtype.val ∘ e) (fun _ _ h => h)
  have hi : IsInducing f := (IsInducing.subtypeVal (t := Set.Ioi (0 : ℝ))).comp e.isInducing
  have hr : Set.range f = Set.Ioi 0 := by
    change Set.range ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ∘ e) = _
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  have ho : Set.OrdConnected (Set.range f) := hr.symm ▸ Set.ordConnected_Ioi
  refine ⟨⟨hi.eq_induced.trans (f.strictMono.induced_topology_eq_preorder ho)⟩, ⟨?_⟩⟩
  intro a b
  apply hi.isCompact_iff.mpr
  rw [f.image_Icc ho]
  exact isCompact_Icc

/-- Paper: Equation (3.1.1.1), p. 85. Every quasi-character of a closed nontrivial subgroup
of the positive reals can be joined to the trivial character by a continuous family. -/
private theorem exists_quasiCharacter_deformation (H : Subgroup ℝ≥0ˣ)
    (hH : IsClosed (H : Set ℝ≥0ˣ)) [Nontrivial H] (χ : QuasiCharacter H) :
    ∃ f : ℝ → QuasiCharacter H, Continuous f ∧ f 0 = 1 ∧ f 1 = χ := by
  have := nonnegRealUnits_orderTopology_and_compactIccSpace.1
  rcases H.dense_or_isCyclic with hd | hc
  · have htop : H = ⊤ :=
      Subgroup.coe_eq_univ.mp (hH.closure_eq ▸ hd.closure_eq)
    subst H
    -- Real powers interpolate between the trivial homomorphism and the identity.
    let power (t : ℝ) (u : ↥(⊤ : Subgroup ℝ≥0ˣ)) : ↥(⊤ : Subgroup ℝ≥0ˣ) :=
      ⟨Units.mk0 ((u.val : ℝ≥0) ^ t)
        (ne_of_gt (NNReal.rpow_pos (pos_iff_ne_zero.mpr u.val.ne_zero))), trivial⟩
    have hpower : Continuous (uncurry power) := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      apply Units.isEmbedding_val₀.continuous_iff.mpr
      apply NNReal.isEmbedding_coe.continuous_iff.mpr
      exact (NNReal.continuous_coe.comp
        (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd))).rpow
          continuous_fst (fun p => Or.inl (NNReal.coe_ne_zero.mpr p.2.val.ne_zero))
    let f (t : ℝ) : QuasiCharacter ↥(⊤ : Subgroup ℝ≥0ˣ) :=
      χ.comp
        { toFun := power t
          map_one' := by
            apply Subtype.ext
            apply Units.ext
            simp [power]
          map_mul' := by
            intro x y
            apply Subtype.ext
            apply Units.ext
            simp [power, NNReal.mul_rpow]
          continuous_toFun := hpower.comp (continuous_const.prodMk continuous_id) }
    refine ⟨f, ContinuousMonoidHom.continuous_of_continuous_uncurry f
      (χ.continuous.comp hpower), ?_, ?_⟩
    · ext1 x
      change χ (power 0 x) = 1
      have h : power 0 x = 1 := by
        apply Subtype.ext
        apply Units.ext
        simp [power]
      rw [h, map_one]
    · ext1 x
      change χ (power 1 x) = χ x
      congr 1
      apply Subtype.ext
      apply Units.ext
      simp [power]
  · let : DiscreteTopology H := Subgroup.isCyclic_iff_discreteTopology.mp hc
    obtain ⟨orderIso⟩ := LinearOrderedCommGroup.isCyclic_iff_nonempty_equiv_int.mp hc
    let e := orderIso.toMulEquiv
    -- Exponentiating a multiple of the logarithm interpolates the value on a generator.
    let z := Complex.log (χ (e.symm (Multiplicative.ofAdd 1)))
    let f (t : ℝ) : QuasiCharacter H := {
      toFun x := Complex.exp (((e x).toAdd : ℂ) * ((t : ℂ) * z))
      map_one' := by simp [show (1 : Multiplicative ℤ).toAdd = 0 from rfl]
      map_mul' x y := by
        rw [map_mul]
        change Complex.exp (↑((e x).toAdd + (e y).toAdd) * _) = _
        rw [Int.cast_add, add_mul, Complex.exp_add]
      continuous_toFun := continuous_of_discreteTopology }
    refine ⟨f, ContinuousMonoidHom.continuous_of_continuous_uncurry f ?_, ?_, ?_⟩
    · apply continuous_prod_of_discrete_right.mpr
      intro x
      change Continuous fun t : ℝ => Complex.exp (((e x).toAdd : ℂ) * ((t : ℂ) * z))
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.mul continuous_const))
    · ext1 x
      change Complex.exp (((e x).toAdd : ℂ) * ((0 : ℝ) * z)) = 1
      simp
    · ext1 x
      change Complex.exp (((e x).toAdd : ℂ) * (Complex.ofReal 1 * z)) = χ x
      have hx : e.symm (Multiplicative.ofAdd 1) ^ (e x).toAdd = x := by
        apply e.injective
        rw [map_zpow, e.apply_symm_apply]
        change Multiplicative.ofAdd ((e x).toAdd • (1 : ℤ)) = e x
        simp
      rw [Complex.ofReal_one, one_mul, Complex.exp_int_mul, Complex.exp_log, ← map_zpow, hx]
      exact ((Group.isUnit _).map χ).ne_zero

/-- Paper: Equation (3.1.1.1), p. 85. Two quasi-characters are in the same connected
component exactly when their restrictions to the norm-one subgroup agree. -/
theorem mem_connectedComponent_iff_normOneRestriction [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1)
    (c d : QuasiCharacter G) :
    d ∈ connectedComponent c ↔ normOneRestriction m d = normOneRestriction m c := by
  let inv := c.comp (ContinuousMonoidHom.inv G)
  have hc (x : G) : c x ≠ 0 := ((Group.isUnit x).map c).ne_zero
  have hdiv (e : QuasiCharacter G) (x : G) : (e * inv) x = e x / c x := by
    change e x * c x⁻¹ = e x / c x
    rw [map_inv, div_eq_mul_inv]
  have htranslate (q : QuasiCharacter G) : Continuous (fun e : QuasiCharacter G => e * q) := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    exact (continuous_eval.comp (continuous_fst.prodMk continuous_snd)).mul
      (q.continuous.comp continuous_snd)
  have hrestrict (e : QuasiCharacter G) :
      normOneRestriction m (e * inv) = 1 ↔ normOneRestriction m e = normOneRestriction m c := by
    rw [DFunLike.ext_iff, DFunLike.ext_iff]
    refine forall_congr' fun x => ?_
    change (e * inv) x = 1 ↔ e x = c x
    rw [hdiv, div_eq_one_iff_eq (hc x)]
  constructor
  · intro hd
    let : CompactSpace m.ker :=
      isCompact_iff_compactSpace.mp (hm.isCompact_preimage (isCompact_singleton (x := 1)))
    have hopen : IsOpen {e | normOneRestriction m e = normOneRestriction m c} := by
      have ho := isOpen_singleton_one_complex.preimage
        ((normOneRestriction m).continuous.comp (htranslate inv))
      convert ho using 1
      ext e
      exact (hrestrict e).symm
    exact IsClopen.connectedComponent_subset
      ⟨isClosed_eq (normOneRestriction m).continuous continuous_const, hopen⟩ rfl hd
  · intro hd
    -- The ratio is trivial on the kernel and descends to the closed norm image.
    let q := d * inv
    have hq (x : m.ker) : q x = 1 := DFunLike.congr_fun ((hrestrict d).mpr hd) x
    let r : G →ₜ* m.range :=
      ⟨m.rangeRestrict, hm.continuous.subtype_mk fun x => ⟨x, rfl⟩⟩
    have hr : IsQuotientMap r :=
      (hm.isClosedMap.codRestrict (s := (m.range : Set ℝ≥0ˣ)) fun x => ⟨x, rfl⟩).isQuotientMap
        r.continuous m.rangeRestrict_surjective
    have hqKer : m.ker ≤ q.toMonoidHom.ker := fun x hx => hq ⟨x, hx⟩
    let qLift := (QuotientGroup.lift m.ker q.toMonoidHom hqKer).comp
      (QuotientGroup.quotientKerEquivRange m).symm.toMonoidHom
    have hqLift (x : G) : qLift (r x) = q x := by
      change
        QuotientGroup.lift m.ker q.toMonoidHom hqKer ((QuotientGroup.quotientKerEquivRange m).symm
          ((QuotientGroup.quotientKerEquivRange m) (QuotientGroup.mk x))) = q.toMonoidHom x
      rw [MulEquiv.symm_apply_apply, QuotientGroup.lift_mk]
    have hqCont : Continuous qLift := hr.continuous_iff.mpr (by
      rw [show (qLift : m.range → ℂ) ∘ r = q from funext hqLift]
      exact q.continuous)
    have : Nontrivial m.range := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨⟨r x, 1, fun he => hx (congrArg Subtype.val he)⟩⟩
    obtain ⟨f, hf, hf0, hf1⟩ :=
      exists_quasiCharacter_deformation m.range hm.isClosed_range ⟨qLift, hqCont⟩
    let p (t : ℝ) : QuasiCharacter G := (f t).comp r * c
    have hp : Continuous p := (htranslate c).comp (r.continuous_comp_left.comp hf)
    have hp0 : p 0 = c := by
      ext1 x
      simp [p, hf0, ContinuousMonoidHom.mul_apply]
    have hp1 : p 1 = d := by
      ext1 x
      change f 1 (r x) * c x = d x
      rw [hf1]
      change qLift (r x) * c x = d x
      rw [hqLift, hdiv, div_mul_cancel₀ _ (hc x)]
    exact (isPreconnected_range hp).subset_connectedComponent
      ⟨0, hp0⟩ ⟨1, hp1⟩

/-- A complex character on a compact group has values in the unit circle. -/
private theorem quasiCharacter_lifts_to_circle {K : Type*} [CommGroup K] [TopologicalSpace K]
    [CompactSpace K] (q : QuasiCharacter K) :
    ∃ χ : PontryaginDual K,
      (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ = q := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := K))
    q.continuous.norm.continuousOn
  have hmax (y : K) : ‖q y‖ ≤ ‖q x‖ := isMaxOn_univ_iff.mp hx y
  have hpos : 0 < ‖q x‖ := zero_lt_one.trans_le (by simpa using hmax 1)
  have hsq := hmax (x * x)
  rw [map_mul, norm_mul] at hsq
  have hle (y : K) : ‖q y‖ ≤ 1 :=
    (hmax y).trans ((mul_le_iff_le_one_right hpos).mp hsq)
  have hnorm (y : K) : ‖q y‖ = 1 := by
    have h := hle y⁻¹
    rw [map_inv, norm_inv] at h
    exact (hle y).antisymm ((inv_le_one₀ (norm_pos_iff.mpr
      ((Group.isUnit y).map q).ne_zero)).mp h)
  let χ : PontryaginDual K :=
    { toFun := fun y => ⟨q y, mem_sphere_zero_iff_norm.mpr (hnorm y)⟩
      map_one' := Circle.ext (map_one q)
      map_mul' := fun y z => Circle.ext (map_mul q y z)
      continuous_toFun := q.continuous.subtype_mk _ }
  exact ⟨χ, ContinuousMonoidHom.ext fun _ => rfl⟩

/-- Paper: Equation (3.1.1.1), p. 85. Each unitary character of the norm-one
subgroup has a unitary extension to the whole group. -/
theorem exists_unitary_normOne_extension [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (χ : PontryaginDual m.ker) :
    ∃ η : PontryaginDual G, ∀ u : m.ker, η u.val = χ u := by
  let : CompactSpace m.ker :=
    isCompact_iff_compactSpace.mp (hm.isCompact_preimage (isCompact_singleton (x := 1)))
  obtain ⟨g, hg⟩ : ∃ g, 1 < m g := by
    obtain ⟨g, hg⟩ := hne
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨g⁻¹, by simpa only [map_inv, one_lt_inv'] using h⟩
    · exact ⟨g, h⟩
  have := nonnegRealUnits_orderTopology_and_compactIccSpace.1
  have := nonnegRealUnits_orderTopology_and_compactIccSpace.2
  let Z := Subgroup.zpowers g
  -- The module embeds this cyclic subgroup into a discrete subgroup of the positive reals.
  have hmZ : Set.InjOn m (Z : Set G) := by
    intro x hx y hy h
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact congrArg (g ^ ·) ((zpow_right_strictMono hg).injective (by simpa only [map_zpow] using h))
  let : DiscreteTopology (Z.map m) := by
    change DiscreteTopology ((Subgroup.zpowers g).map m)
    rw [MonoidHom.map_zpowers]
    exact Subgroup.isCyclic_iff_discreteTopology.mp inferInstance
  let : DiscreteTopology Z := .of_continuous_injective
    (f := m.subgroupMap Z) ((hm.continuous.comp continuous_subtype_val).subtype_mk _)
    (fun x y h => Subtype.ext (hmZ x.property y.property (congrArg Subtype.val h)))
  let : IsClosed (Z : Set G) := Subgroup.isClosed_of_discreteTopology
  let p : G →ₜ* G ⧸ Z := ⟨QuotientGroup.mk' Z, QuotientGroup.continuous_mk⟩
  -- Each quotient class has a representative with module between one and `m g`.
  have huniv : p '' (m ⁻¹' Set.Icc 1 (m g)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, hn, -⟩ := existsUnique_zpow_near_of_one_lt' hg (m y)
    refine ⟨y / g ^ n, ?_, ?_⟩
    · change m (y / g ^ n) ∈ Set.Icc 1 (m g)
      simpa only [map_div, map_zpow, Set.mem_Icc] using ⟨hn.1, hn.2.le⟩
    · have hpow : p (g ^ n) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.zpow_mem_zpowers g n)
      rw [map_div, hpow, div_one]
      rfl
  let : CompactSpace (G ⧸ Z) := isCompact_univ_iff.mp
    (huniv ▸ (hm.isCompact_preimage isCompact_Icc).image p.continuous)
  let i : m.ker →ₜ* G := ⟨m.ker.subtype, continuous_subtype_val⟩
  have hi : Injective (p.comp i) := by
    apply (MonoidHom.ker_eq_bot_iff (p.comp i).toMonoidHom).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxZ : (x : G) ∈ Z := (QuotientGroup.eq_one_iff _).mp hx
    exact Subgroup.mem_bot.mpr (Subtype.ext (hmZ hxZ Z.one_mem (x.property.trans (map_one m).symm)))
  obtain ⟨ψ, hψ⟩ := exists_pontryaginDual_extension_of_compact (p.comp i) hi χ
  exact ⟨ψ.comp p, hψ⟩

/-- Paper: Equation (3.1.1.1), p. 85. The restrictions to the norm-one subgroup are
exactly its unitary characters. In particular every such character lifts. -/
theorem range_normOneRestriction [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) :
    Set.range (normOneRestriction m) = Set.range (fun χ : PontryaginDual m.ker =>
      (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ) := by
  let : CompactSpace m.ker :=
    isCompact_iff_compactSpace.mp (hm.isCompact_preimage (isCompact_singleton (x := 1)))
  apply Set.Subset.antisymm
  · rintro _ ⟨c, rfl⟩
    exact quasiCharacter_lifts_to_circle (normOneRestriction m c)
  · rintro _ ⟨χ, rfl⟩
    obtain ⟨η, hη⟩ := exists_unitary_normOne_extension m hm hne χ
    let coeCircle : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
    exact ⟨coeCircle.comp η,
      ContinuousMonoidHom.ext fun x => congrArg (fun z : Circle => (z : ℂ)) (hη x)⟩

/-- Paper: §3.1.1, p. 85. The quasi-character space of a second-countable modulated
group has at most countably many connected components. -/
theorem countable_quasiCharacter_connectedComponents [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (hm : IsProperMap m)
    (hne : ∃ g, m g ≠ 1) : Countable (ConnectedComponents (QuasiCharacter G)) := by
  let : CompactSpace m.ker :=
    isCompact_iff_compactSpace.mp (hm.isCompact_preimage (isCompact_singleton (x := 1)))
  let : SecondCountableTopology m.ker :=
    TopologicalSpace.Subtype.secondCountableTopology (m.ker : Set G)
  let : Countable (PontryaginDual m.ker) := by
    classical
    -- The characters are orthonormal for Haar measure of mass one.
    let : MeasurableSpace m.ker := borel m.ker
    let : BorelSpace m.ker := ⟨rfl⟩
    let K := (⊤ : TopologicalSpace.PositiveCompacts m.ker)
    let μ := MeasureTheory.Measure.haarMeasure K
    have hμ : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self (K₀ := K)
    let : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ⟩
    let v (χ : PontryaginDual m.ker) : C(m.ker, ℂ) :=
      ⟨fun x => χ x, continuous_subtype_val.comp χ.continuous⟩
    let V (χ : PontryaginDual m.ker) : MeasureTheory.Lp ℂ 2 μ :=
      ContinuousMap.toLp 2 μ ℂ (v χ)
    have hV : Orthonormal ℂ V := by
      rw [orthonormal_iff_ite]
      intro χ ψ
      change inner ℂ (ContinuousMap.toLp 2 μ ℂ (v χ)) (ContinuousMap.toLp 2 μ ℂ (v ψ)) = _
      rw [MeasureTheory.ContinuousMap.inner_toLp]
      change (∫ x, (ψ x : ℂ) * star (χ x : ℂ) ∂μ) = _
      simp_rw [mul_comm (ψ _ : ℂ)]
      simpa [MeasureTheory.measureReal_def, hμ] using integral_character_pair μ χ ψ
    -- Disjoint balls around the characters in separable L² count the dual.
    let : Fact (1 ≤ (2 : ENNReal)) := ⟨by simp⟩
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    let : SecondCountableTopology (MeasureTheory.Lp ℂ 2 μ) :=
      MeasureTheory.Lp.SecondCountableTopology
    have hdisjoint : Pairwise (fun χ ψ =>
        Disjoint (Metric.ball (V χ) (1 / 2)) (Metric.ball (V ψ) (1 / 2))) := by
      intro χ ψ hχψ
      apply Metric.ball_disjoint_ball
      have hdist : dist (V χ) (V ψ) ^ 2 = 2 := by
        rw [dist_eq_norm, @norm_sub_sq ℂ, hV.2 hχψ, hV.1 χ, hV.1 ψ]
        norm_num
      nlinarith [dist_nonneg (x := V χ) (y := V ψ)]
    exact hdisjoint.countable_of_isOpen_disjoint
      (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  let : Countable (Set.range (normOneRestriction m)) := by
    change (Set.range (normOneRestriction m)).Countable
    rw [range_normOneRestriction m hm hne]
    exact Set.countable_range _
  obtain ⟨representative, hrep⟩ :=
    (ConnectedComponents.surjective_coe (α := QuasiCharacter G)).hasRightInverse
  let restrict := Set.rangeFactorization (normOneRestriction m : QuasiCharacter G → _)
  have hinj : Injective (restrict ∘ representative) := by
    intro a b hab
    have h := ConnectedComponents.coe_eq_coe'.mpr
      ((mem_connectedComponent_iff_normOneRestriction m hm hne
        (representative b) (representative a)).mpr (congrArg Subtype.val hab))
    exact (hrep a).symm.trans (h.trans (hrep b))
  exact hinj.countable

/-- Paper: Equation (3.1.1.1), p. 85. Every quasi-character of the norm-one subgroup
extends to the ambient group. -/
theorem normOneRestriction_surjective [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) : Surjective (normOneRestriction m) := by
  let : CompactSpace m.ker :=
    isCompact_iff_compactSpace.mp (hm.isCompact_preimage (isCompact_singleton (x := 1)))
  intro q
  change q ∈ Set.range (normOneRestriction m)
  rw [range_normOneRestriction m hm hne]
  exact quasiCharacter_lifts_to_circle q

/-- Paper: §3.1.1, p. 85. Near each quasi-character the complex exponent is a coordinate
centered at zero. Its inverse sends z to the character twisted by the z-th power of the module. -/
def HasNormTwistCharts : Prop :=
  ∀ c : QuasiCharacter G, ∃ e : OpenPartialHomeomorph (QuasiCharacter G) ℂ,
    c ∈ e.source ∧ e c = 0 ∧
      ∀ z ∈ e.target, ∀ g, e.symm z g = c g * (modℝ g : ℂ) ^ z

/-- A quasi-character trivial at an element of module greater than one is trivial
if its values stay in the open unit ball about one on the corresponding norm interval. -/
private theorem quasiCharacter_eq_one_of_normInterval {g : G}
    (hK : IsCompact (m ⁻¹' Set.Icc 1 (m g)))
    (hg : 1 < m g) (q : QuasiCharacter G) (hqg : q g = 1)
    (hq : Set.MapsTo q (m ⁻¹' Set.Icc 1 (m g)) (Metric.ball 1 1)) : q = 1 := by
  let K := m ⁻¹' Set.Icc 1 (m g)
  -- Multiplying by powers of g moves any element into K without changing its value.
  have himage : Set.range (q : G → ℂ) = q '' K := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun y => ?_) (Set.image_subset_range _ _)
    obtain ⟨n, hn, -⟩ := existsUnique_zpow_near_of_one_lt' hg (m y)
    refine ⟨y / g ^ n, ?_, by rw [map_div, map_zpow, hqg, one_zpow, div_one]⟩
    simpa only [K, Set.mem_preimage, map_div, map_zpow, Set.mem_Icc] using ⟨hn.1, hn.2.le⟩
  have heq := monoidHom_eq_one_of_compact_range_subset_ball q.toMonoidHom
    (himage ▸ hK.image q.continuous) (himage ▸ hq.image_subset)
  exact ContinuousMonoidHom.ext fun x => DFunLike.congr_fun heq x

/-- Paper: §3.1.1, p. 85. Every modulated group admits local norm-twist coordinates,
including when the complex exponent is defined globally only modulo a period. -/
theorem hasNormTwistCharts_of_proper [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) : HasNormTwistCharts m := by
  intro c
  obtain ⟨g, hg⟩ : ∃ g, 1 < m g := by
    obtain ⟨g, hg⟩ := hne
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨g⁻¹, by simpa only [map_inv, one_lt_inv'] using h⟩
    · exact ⟨g, h⟩
  have hpos (x : G) : 0 < modℝ x :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (m x).ne_zero)
  let L (x : G) : ℂ := Real.log (modℝ x)
  have hLg : L g ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.log_ne_zero_of_pos_of_ne_one (hpos g) fun h =>
      hg.ne (Units.val_inj.mp (NNReal.coe_inj.mp h)).symm)
  have hL : Continuous L := Complex.continuous_ofReal.comp
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp hm.continuous)).log
      fun x => (hpos x).ne')
  let twist (z : ℂ) : QuasiCharacter G :=
    c * { toFun := fun x => Complex.exp (L x * z)
          map_one' := by simp [L]
          map_mul' := by
            intro x y
            simp only [L, map_mul, Units.val_mul, NNReal.coe_mul,
              Real.log_mul (hpos x).ne' (hpos y).ne', Complex.ofReal_add, add_mul, Complex.exp_add]
          continuous_toFun := (hL.mul continuous_const).cexp }
  have htwist (z : ℂ) (x : G) : twist z x = c x * Complex.exp (L x * z) := rfl
  have htwist_cont : Continuous twist := by
    apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    exact (c.continuous.comp continuous_snd).mul
      (((hL.comp continuous_snd).mul continuous_fst).cexp)
  have hneval (d : QuasiCharacter G) (x : G) : d x ≠ 0 := ((Group.isUnit x).map d).ne_zero
  -- Evaluation at g recovers the exponent using the principal logarithm.
  let ratio (d : QuasiCharacter G) : ℂ := d g / c g
  let expChart := Complex.expOpenPartialHomeomorph
  let coord (d : QuasiCharacter G) : ℂ := expChart.symm (ratio d) / L g
  let U := ratio ⁻¹' expChart.target
  let T := (L g * ·) ⁻¹' expChart.source
  have hratio : Continuous ratio := (continuous_eval_const g).div_const (c g)
  have hU : IsOpen U := expChart.open_target.preimage hratio
  have hcoord : ContinuousOn coord U :=
    (expChart.continuousOn_invFun.comp hratio.continuousOn (fun _ h => h)).div_const _
  have hscale (d : QuasiCharacter G) : L g * coord d = expChart.symm (ratio d) := by
    change L g * (expChart.symm (ratio d) / L g) = _
    rw [mul_comm, div_mul_cancel₀ _ hLg]
  let residual (d : QuasiCharacter G) :=
    d * (twist (coord d)).comp (ContinuousMonoidHom.inv G)
  have hresidual (d : QuasiCharacter G) (x : G) : residual d x = d x / twist (coord d) x := by
    change d x * twist (coord d) x⁻¹ = _
    rw [map_inv, div_eq_mul_inv]
  have hresidual_cont : ContinuousOn (fun d => (residual d).toContinuousMap) U := by
    have hforget : Continuous (ContinuousMonoidHom.toContinuousMap : QuasiCharacter G → C(G, ℂ)) :=
      (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous
    have hinv := (ContinuousMonoidHom.inv G).continuous_comp_left (C := ℂ)
    exact hforget.continuousOn.mul
      ((hforget.comp hinv).comp_continuousOn' (htwist_cont.comp_continuousOn' hcoord))
  -- On the chart source the residual stays close to one on a compact norm interval.
  let K := m ⁻¹' Set.Icc 1 (m g)
  let V : Set C(G, ℂ) := {f | Set.MapsTo f K (Metric.ball 1 1)}
  let S := U ∩ (fun d => (residual d).toContinuousMap) ⁻¹' V
  have := nonnegRealUnits_orderTopology_and_compactIccSpace.2
  have hK : IsCompact K := hm.isCompact_preimage isCompact_Icc
  have hS : IsOpen S := hresidual_cont.isOpen_inter_preimage hU
    (ContinuousMap.isOpen_setOfPred_mapsTo hK Metric.isOpen_ball)
  have hratio_twist (z : ℂ) : ratio (twist z) = expChart (L g * z) := by
    change twist z g / c g = Complex.exp (L g * z)
    rw [htwist, mul_div_cancel_left₀ _ (hneval c g)]
  have hright (z : ℂ) (hz : z ∈ T) : coord (twist z) = z := by
    change expChart.symm (ratio (twist z)) / L g = z
    rw [hratio_twist, expChart.left_inv hz, mul_div_cancel_left₀ _ hLg]
  have hleft (d : QuasiCharacter G) (hd : d ∈ S) : twist (coord d) = d := by
    have hrg : residual d g = 1 := by
      have hval : twist (coord d) g = d g := by
        rw [htwist, hscale]
        change c g * expChart (expChart.symm (ratio d)) = d g
        rw [expChart.right_inv hd.1, mul_comm]
        exact div_mul_cancel₀ _ (hneval c g)
      rw [hresidual, hval, div_self (hneval d g)]
    have h := quasiCharacter_eq_one_of_normInterval m hK hg (residual d) hrg hd.2
    ext1 x
    have hx : residual d x = 1 := DFunLike.congr_fun h x
    exact ((div_eq_one_iff_eq (hneval _ x)).mp (hresidual d x ▸ hx)).symm
  let e : OpenPartialHomeomorph (QuasiCharacter G) ℂ := {
    toFun := coord
    invFun := twist
    source := S
    target := T
    map_source' d hd := by
      change L g * coord d ∈ expChart.source
      rw [hscale]
      exact expChart.map_target hd.1
    map_target' z hz := by
      refine ⟨?_, ?_⟩
      · change ratio (twist z) ∈ expChart.target
        rw [hratio_twist]
        exact expChart.map_source hz
      · intro x _
        change residual (twist z) x ∈ Metric.ball 1 1
        rw [hresidual, hright z hz, div_self (hneval _ x)]
        exact Metric.mem_ball_self zero_lt_one
    left_inv' := hleft
    right_inv' := hright
    open_source := hS
    open_target := expChart.open_source.preimage (continuous_const.mul continuous_id)
    continuousOn_toFun := hcoord.mono Set.inter_subset_left
    continuousOn_invFun := htwist_cont.continuousOn }
  have hzero : (0 : ℂ) ∈ T := by
    change L g * 0 ∈ expChart.source
    simp [expChart, Complex.expOpenPartialHomeomorph, Real.pi_pos]
  have htwist_zero : twist 0 = c := by
    ext1 x
    simp [htwist]
  refine ⟨e, htwist_zero ▸ e.map_target hzero, ?_, fun z _ x => ?_⟩
  · change coord c = 0
    rw [← htwist_zero, hright 0 hzero]
  · change twist z x = _
    rw [htwist, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos x).ne'),
      ← Complex.ofReal_log (hpos x).le]

/-- Paper: §3.1.1, p. 85. Choose one norm-twist chart around each point. These charts form
an atlas on the existing compact-open space. -/
@[instance_reducible] def quasiCharacterChartedSpace (h : HasNormTwistCharts m) :
    ChartedSpace ℂ (QuasiCharacter G) where
  atlas := Set.range fun c => (h c).choose
  chartAt c := (h c).choose
  mem_chart_source c := (h c).choose_spec.1
  chart_mem_atlas c := ⟨c, rfl⟩

/-- Paper: §3.1.1, p. 85. The atlas of complex norm-twist coordinates is analytic. -/
theorem quasiCharacter_isManifold (h : HasNormTwistCharts m) :
    letI := quasiCharacterChartedSpace m h
    IsManifold 𝓘(ℂ) ω (QuasiCharacter G) := by
  let := quasiCharacterChartedSpace m h
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ Set.range (fun c => (h c).choose) at he
  change e' ∈ Set.range (fun c => (h c).choose) at he'
  obtain ⟨c, rfl⟩ := he
  obtain ⟨d, rfl⟩ := he'
  let e := (h c).choose
  let e' := (h d).choose
  have hc := (h c).choose_spec.2.2
  have hd := (h d).choose_spec.2.2
  change ContDiffOn ℂ ω (e.symm.trans e') ((e.symm.trans e').source ∩ Set.range id)
  rw [Set.range_id, Set.inter_univ]
  intro z hz
  have hz' : z ∈ e.target ∧ e.symm z ∈ e'.source := by
    simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage] using hz
  let w := e' (e.symm z)
  have hw : w ∈ e'.target := e'.map_source hz'.2
  have hbase (g : G) : c g * (modℝ g : ℂ) ^ z = d g * (modℝ g : ℂ) ^ w := by
    rw [← hc z hz'.1 g, ← hd w hw g]
    exact congrArg (fun q : QuasiCharacter G => q g) (e'.left_inv hz'.2).symm
  -- Adding the same increment to both coordinates twists both characters by the same power.
  let translate (y : ℂ) := w + (y - z)
  have hsmooth : ContDiff ℂ ω translate := contDiff_const.add (contDiff_id.sub contDiff_const)
  have hnear : translate ⁻¹' e'.target ∈ 𝓝 z :=
    (e'.open_target.preimage hsmooth.continuous).mem_nhds (by simpa [translate] using hw)
  refine hsmooth.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hnear]
    with y hy htranslate
  have hy' : y ∈ e.target := by
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact hy.1
  have heq : e.symm y = e'.symm (translate y) := by
    ext1 g
    have hmod : (modℝ g : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (m g).ne_zero)
    rw [hc y hy' g, hd (translate y) htranslate g]
    change c g * (modℝ g : ℂ) ^ y = d g * (modℝ g : ℂ) ^ (w + (y - z))
    rw [Complex.cpow_add _ _ hmod, ← mul_assoc, ← hbase g, mul_assoc,
      ← Complex.cpow_add _ _ hmod, show z + (y - z) = y by abel]
  change e' (e.symm y) = translate y
  rw [heq, e'.right_inv htranslate]

/-- Paper: §3.1.1, p. 85. For a surjective module, twisting a fixed unitary character by
the complex powers of the module parametrizes its whole component by the complex plane. -/
theorem quasiCharacter_planeComponent [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1)
    (hsurj : Surjective m) (χ : PontryaginDual G) :
    letI := quasiCharacterChartedSpace m (hasNormTwistCharts_of_proper m hm hne)
    let c₀ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
    ∃ e : ℂ ≃ₜ ↥(connectedComponent c₀),
      (∀ s g, (e s).val g = (χ g : ℂ) * (modℝ g : ℂ) ^ s) ∧
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ (e s).val) := by
  let h := hasNormTwistCharts_of_proper m hm hne
  let := quasiCharacterChartedSpace m h
  let := quasiCharacter_isManifold m h
  let c₀ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
  have hc₀ (g : G) : c₀ g ≠ 0 := ((Group.isUnit g).map c₀).ne_zero
  have hpos (u : ℝ≥0ˣ) : 0 < ((u : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt u)
  let power (s : ℂ) : ℝ≥0ˣ →ₜ* ℂ :=
    { toFun := fun u ↦ (((u : ℝ≥0) : ℝ) : ℂ) ^ s
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simpa only [Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul] using
          Complex.mul_cpow_ofReal_nonneg (hpos u).le (hpos v).le s
      continuous_toFun := (Complex.continuous_ofReal.comp
        (NNReal.continuous_coe.comp Units.continuous_val)).cpow continuous_const
          (fun u ↦ Or.inl (hpos u)) }
  let twist (s : ℂ) : QuasiCharacter G := c₀ * (power s).comp ⟨m, hm.continuous⟩
  have htwist (s : ℂ) (g : G) : twist s g = c₀ g * (modℝ g : ℂ) ^ s := rfl
  have hinj : Injective twist := by
    intro s t heq
    apply (existsUnique_complexPower (power s)).unique (fun _ ↦ rfl)
    intro u
    obtain ⟨g, rfl⟩ := hsurj u
    exact mul_left_cancel₀ (hc₀ g) (DFunLike.congr_fun heq g)
  have hcomponent : Set.range twist = connectedComponent c₀ := by
    ext d
    rw [mem_connectedComponent_iff_normOneRestriction m hm hne c₀ d]
    constructor
    · rintro ⟨s, rfl⟩
      ext1 x
      change twist s x = c₀ x
      rw [htwist]
      change c₀ x * ((((m x : ℝ≥0) : ℝ) : ℂ) ^ s) = c₀ x
      rw [x.property]
      simp
    · intro hd
      -- Divide by the base character and descend through the quotient by the module kernel.
      let q := d * c₀.comp (ContinuousMonoidHom.inv G)
      have hq (x : G) : q x = d x / c₀ x := by
        change d x * c₀ x⁻¹ = d x / c₀ x
        rw [map_inv, div_eq_mul_inv]
      have hker : m.ker ≤ q.toMonoidHom.ker := by
        intro x hx
        change q x = 1
        have hx' : d x = c₀ x := DFunLike.congr_fun hd (⟨x, hx⟩ : m.ker)
        rw [hq, hx', div_self (hc₀ x)]
      let mQuot := QuotientGroup.quotientKerEquivOfSurjective m hsurj
      let qLift := (QuotientGroup.lift m.ker q.toMonoidHom hker).comp mQuot.symm.toMonoidHom
      have hLift (x : G) : qLift (m x) = q x := by
        change QuotientGroup.lift m.ker q.toMonoidHom hker
          (mQuot.symm (mQuot (QuotientGroup.mk x))) = q.toMonoidHom x
        rw [MulEquiv.symm_apply_apply, QuotientGroup.lift_mk]
      have hqCont : Continuous qLift :=
        (hm.isClosedMap.isQuotientMap hm.continuous hsurj).continuous_iff.mpr (by
          rw [show (qLift : ℝ≥0ˣ → ℂ) ∘ m = q from funext hLift]
          exact q.continuous)
      obtain ⟨s, hs, -⟩ := existsUnique_complexPower ⟨qLift, hqCont⟩
      refine ⟨s, ContinuousMonoidHom.ext fun g ↦ ?_⟩
      have hg := (hLift g).symm.trans (hs (m g))
      rw [hq] at hg
      rw [htwist, ← hg, mul_comm, div_mul_cancel₀ _ (hc₀ g)]
  have hlocal : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω twist := by
    intro s
    -- The chart centered at `twist s` records the increment of the exponent.
    let a := (h (twist s)).choose
    let b := (Homeomorph.addLeft (-s)).toOpenPartialHomeomorph
    let p := b.trans a.symm
    have ha : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω a a.source := contMDiffOn_chart (x := twist s)
    have ha' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω a.symm a.target := contMDiffOn_chart_symm (x := twist s)
    have hb : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω b := (contDiff_const.add contDiff_id).contMDiff
    have hb' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω b.symm := (contDiff_const.add contDiff_id).contMDiff
    have heq : Set.EqOn twist p p.source := by
      intro z hz
      have hza : -s + z ∈ a.target := hz.2
      ext1 g
      change twist z g = a.symm (-s + z) g
      rw [(h (twist s)).choose_spec.2.2 _ hza g, htwist s, htwist z, mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hpos (m g)).ne'),
        show s + (-s + z) = z by abel]
    have hp : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω p p.source :=
      ha'.comp hb.contMDiffOn Set.inter_subset_right
    let φ : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ (QuasiCharacter G) ω :=
      { toFun := twist
        invFun := p.symm
        source := p.source
        target := p.target
        map_source' := fun _ hz ↦ heq hz ▸ p.map_source hz
        map_target' := fun _ hz ↦ p.map_target hz
        left_inv' := fun _ hz ↦ heq hz ▸ p.left_inv hz
        right_inv' := fun _ hz ↦ (heq (p.map_target hz)).trans (p.right_inv hz)
        open_source := p.open_source
        open_target := p.open_target
        contMDiffOn_toFun := hp.congr heq
        contMDiffOn_invFun := hb'.contMDiffOn.comp (ha.mono Set.inter_subset_left)
          Set.inter_subset_right }
    refine φ.isLocalDiffeomorphAt _ _ _ ⟨Set.mem_univ _, ?_⟩
    change -s + s ∈ a.target
    rw [neg_add_cancel, ← (h (twist s)).choose_spec.2.1]
    exact a.map_source (h (twist s)).choose_spec.1
  have hemb : IsEmbedding twist :=
    (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hlocal.contMDiff.continuous, hinj, hlocal.isOpenMap⟩).isEmbedding
  let e := hemb.toHomeomorph.trans (Homeomorph.setCongr hcomponent)
  exact ⟨e, htwist, hlocal⟩

/-- The lifted norm-twist parametrization is a translation in the chart centered
at the image of each exponent. -/
private theorem quasiCharacter_cylinderComponent_isLocalDiffeomorph
    (h : HasNormTwistCharts m) (c : QuasiCharacter G) (f : ℂ → QuasiCharacter G)
    (hf : ∀ s x, f s x = c x * (modℝ x : ℂ) ^ s) :
    letI := quasiCharacterChartedSpace m h
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω f := by
  let := quasiCharacterChartedSpace m h
  let := quasiCharacter_isManifold m h
  intro s
  let a := chartAt ℂ (f s)
  let U := (fun y : ℂ ↦ y - s) ⁻¹' a.target
  have heq (y : ℂ) (hy : y ∈ U) : f y = a.symm (y - s) := by
    ext1 x
    have hx : (modℝ x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (m x).ne_zero)
    change f y x = (h (f s)).choose.symm (y - s) x
    rw [(h (f s)).choose_spec.2.2 (y - s) hy, hf y x, hf s x, mul_assoc,
      ← Complex.cpow_add _ _ hx, ← add_sub_assoc, add_sub_cancel_left]
  have hsub : ContDiff ℂ ω (fun y : ℂ ↦ y - s) := contDiff_id.sub contDiff_const
  have hadd : ContDiff ℂ ω (fun y : ℂ ↦ y + s) := contDiff_id.add contDiff_const
  have ha : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω a a.source := contMDiffOn_chart
  have ha' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω a.symm a.target := contMDiffOn_chart_symm
  have hshift (d : QuasiCharacter G) (hd : d ∈ a.source) : a d + s ∈ U := by
    change a d + s - s ∈ a.target
    rw [add_sub_cancel_right]
    exact a.map_source hd
  let φ : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ℂ (QuasiCharacter G) ω := {
    toFun := f
    invFun := fun d ↦ a d + s
    source := U
    target := a.source
    map_source' y hy := heq y hy ▸ a.map_target hy
    map_target' := hshift
    left_inv' y hy := by
      rw [heq y hy, a.right_inv hy, sub_add_cancel]
    right_inv' d hd := by
      rw [heq _ (hshift d hd), add_sub_cancel_right, a.left_inv hd]
    open_source := a.open_target.preimage hsub.continuous
    open_target := a.open_source
    contMDiffOn_toFun := (ha'.comp hsub.contMDiff.contMDiffOn (fun _ hy ↦ hy)).congr heq
    contMDiffOn_invFun := hadd.contMDiff.comp_contMDiffOn ha }
  apply φ.isLocalDiffeomorphAt
  change s - s ∈ a.target
  rw [sub_self, ← (h (f s)).choose_spec.2.1]
  exact a.map_source (mem_chart_source ℂ (f s))

/-- Paper: §3.1.1, p. 85. If the module has cyclic image, the exponent
parametrizes the whole component modulo the period of its positive generator.
In the lifted plane variable the parametrization is a local analytic isomorphism. -/
theorem quasiCharacter_cylinderComponent [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (γ : ℝ≥0ˣ) (hγ : 1 < γ)
    (hrange : m.range = Subgroup.zpowers γ) (χ : PontryaginDual G) :
    letI := quasiCharacterChartedSpace m (hasNormTwistCharts_of_proper m hm hne)
    let c₀ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
    let periods := AddSubgroup.zmultiples
      (2 * (Real.pi : ℂ) * Complex.I / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ))
    ∃ e : (ℂ ⧸ periods) ≃ₜ ↥(connectedComponent c₀),
      (∀ (s : ℂ) g, (e (QuotientAddGroup.mk s)).val g = (χ g : ℂ) * (modℝ g : ℂ) ^ s) ∧
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ (e (QuotientAddGroup.mk s)).val) := by
  let h := hasNormTwistCharts_of_proper m hm hne
  let c₀ : QuasiCharacter G := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ
  let q : ℝ := ((γ : ℝ≥0) : ℝ)
  have hq : 1 < q := NNReal.coe_lt_coe.mpr (Units.val_lt_val.mpr hγ)
  obtain ⟨g, hg⟩ : γ ∈ m.range := hrange.symm ▸ Subgroup.mem_zpowers γ

  -- The discrete image of the module gives a continuous integer exponent.
  let powers := zpowersHom ℝ≥0ˣ γ
  let powerEquiv : Multiplicative ℤ ≃* powers.range := MulEquiv.ofBijective powers.rangeRestrict
    ⟨fun i j hij ↦ congrArg Multiplicative.ofAdd
      ((zpow_right_strictMono hγ).injective (congrArg Subtype.val hij)),
      powers.rangeRestrict_surjective⟩
  let r : G →* powers.range := m.codRestrict _ fun x ↦ by
    change m x ∈ Subgroup.zpowers γ
    rw [← hrange]
    exact ⟨x, rfl⟩
  let n : G →* Multiplicative ℤ := powerEquiv.symm.toMonoidHom.comp r
  have hn (x : G) : γ ^ (n x).toAdd = m x :=
    congrArg Subtype.val (powerEquiv.apply_symm_apply (r x))
  have hng : (n g).toAdd = 1 :=
    (zpow_right_strictMono hγ).injective (by rw [hn, hg, zpow_one])
  have hnk (x : m.ker) : (n x).toAdd = 0 :=
    (zpow_right_strictMono hγ).injective (by rw [hn, x.property, zpow_zero])
  let : OrderTopology ℝ≥0ˣ := nonnegRealUnits_orderTopology_and_compactIccSpace.1
  let : DiscreteTopology powers.range := inferInstanceAs (DiscreteTopology (Subgroup.zpowers γ))
  have hrCont : Continuous r := hm.continuous.subtype_mk _
  have hnCont : Continuous n :=
    (continuous_of_discreteTopology (f := powerEquiv.symm)).comp hrCont
  have hpowZ : Continuous (fun p : ℂˣ × Multiplicative ℤ ↦ p.1 ^ p.2.toAdd) :=
    continuous_prod_of_discrete_right.mpr fun j ↦ continuous_zpow j.toAdd
  have hpow : Continuous (fun p : ℂˣ × G ↦ p.1 ^ (n p.2).toAdd) :=
    hpowZ.comp (continuous_fst.prodMk (hnCont.comp continuous_snd))

  -- Divide by the unitary base character and evaluate at the chosen lift of γ.
  let C := ↥(connectedComponent c₀)
  have hneval (d : QuasiCharacter G) (x : G) : d x ≠ 0 := ((Group.isUnit x).map d).ne_zero
  let value (d : C) : ℂˣ :=
    Units.mk0 (d.val g / c₀ g) (div_ne_zero (hneval d.val g) (hneval c₀ g))
  let extend (z : ℂˣ) : QuasiCharacter G := c₀ * {
    toFun := fun x ↦ (z ^ (n x).toAdd : ℂˣ)
    map_one' := by
      rw [map_one]
      change (↑(z ^ (0 : ℤ)) : ℂ) = 1
      simp
    map_mul' x y := by
      rw [map_mul n]
      change (↑(z ^ ((n x).toAdd + (n y).toAdd)) : ℂ) = _
      rw [zpow_add, Units.val_mul]
    continuous_toFun := Units.continuous_val.comp
      (hpow.comp (continuous_const.prodMk continuous_id)) }
  have hextend (z : ℂˣ) (x : G) : extend z x = c₀ x * (↑(z ^ (n x).toAdd) : ℂ) := rfl
  let lift (z : ℂˣ) : C := ⟨extend z, (mem_connectedComponent_iff_normOneRestriction m hm hne
    c₀ (extend z)).mpr (ContinuousMonoidHom.ext fun x ↦ by
      change extend z x = c₀ x
      rw [hextend, hnk x]
      simp)⟩
  have hvalue_inj : Injective value := by
    intro d d' he
    have hv : d.val g = d'.val g := by
      have hv := congrArg Units.val he
      change d.val g / c₀ g = d'.val g / c₀ g at hv
      rw [div_eq_mul_inv, div_eq_mul_inv] at hv
      exact mul_right_cancel₀ (inv_ne_zero (hneval c₀ g)) hv
    have hd := (mem_connectedComponent_iff_normOneRestriction m hm hne c₀ d.val).mp d.property
    have hd' := (mem_connectedComponent_iff_normOneRestriction m hm hne c₀ d'.val).mp d'.property
    apply Subtype.ext
    ext1 x
    let k : m.ker := ⟨x / g ^ (n x).toAdd, by
      change m (x / g ^ (n x).toAdd) = 1
      rw [map_div, map_zpow, hg, hn, div_self']⟩
    have hk : d.val k = d'.val k := DFunLike.congr_fun (hd.trans hd'.symm) k
    have hx : (k : G) * g ^ (n x).toAdd = x := div_mul_cancel _ _
    rw [← hx, map_mul, map_mul, map_zpow, map_zpow, hk, hv]
  have hvalue (z : ℂˣ) : value (lift z) = z := by
    apply Units.ext
    change extend z g / c₀ g = (z : ℂ)
    rw [hextend, hng, zpow_one, mul_div_cancel_left₀ _ (hneval c₀ g)]
  let eval : C ≃ₜ ℂˣ := {
    toFun := value
    invFun := lift
    left_inv := fun d ↦ hvalue_inj (hvalue (value d))
    right_inv := hvalue
    continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
      (((continuous_eval_const g).comp continuous_subtype_val).div_const (c₀ g))
    continuous_invFun := Continuous.subtype_mk
      (ContinuousMonoidHom.continuous_of_continuous_uncurry extend
        ((c₀.continuous.comp continuous_snd).mul (Units.continuous_val.comp hpow))) _ }

  obtain ⟨cylinder, hcylinder⟩ := exists_complexPowerCylinder q hq 1
  let e := (cylinder.trans (Homeomorph.inv ℂˣ)).trans eval.symm
  have he (s : ℂ) (x : G) :
      (e (QuotientAddGroup.mk s)).val x = c₀ x * (modℝ x : ℂ) ^ s := by
    change extend (cylinder (QuotientAddGroup.mk s))⁻¹ x = _
    have hz : (↑((cylinder (QuotientAddGroup.mk s))⁻¹ : ℂˣ) : ℂ) = (q : ℂ) ^ s := by
      rw [Units.val_inv_eq_inv_val, hcylinder, Units.val_one, one_mul, Complex.cpow_neg, inv_inv]
    have hx : 0 < modℝ x := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (m x).ne_zero)
    have hqpos : 0 < q := zero_lt_one.trans hq
    have hmod : modℝ x = q ^ (n x).toAdd := by
      change ((m x : ℝ≥0) : ℝ) = _
      rw [← hn x, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
    rw [hextend, Units.val_zpow_eq_zpow_val, hz]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le, hmod, Real.log_zpow, Complex.ofReal_mul,
      Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqpos.ne'),
      ← Complex.ofReal_log hqpos.le]
  exact ⟨e, he, quasiCharacter_cylinderComponent_isLocalDiffeomorph m h c₀ _ he⟩

/-- Pullback along a modulus-preserving homomorphism is a local analytic isomorphism
in the norm-twist atlases. In coordinates at a character and its pullback it is the identity. -/
theorem quasiCharacter_comp_isLocalDiffeomorph {H : Type*} [CommGroup H] [TopologicalSpace H]
    (n : H →* ℝ≥0ˣ) (i : H →ₜ* G) (hi : ∀ x, m (i x) = n x)
    (hG : HasNormTwistCharts m) (hH : HasNormTwistCharts n) :
    letI := quasiCharacterChartedSpace m hG
    letI := quasiCharacterChartedSpace n hH
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun c : QuasiCharacter G ↦ c.comp i) := by
  let := quasiCharacterChartedSpace m hG
  let := quasiCharacterChartedSpace n hH
  let := quasiCharacter_isManifold m hG
  let := quasiCharacter_isManifold n hH
  apply isLocalDiffeomorph_of_chartAt 𝓘(ℂ) ω
  · intro c
    let d := c.comp i
    let a := (hG c).choose
    let b := (hH d).choose
    change a c ∈ b.target
    rw [show a c = b d from (hG c).choose_spec.2.1.trans (hH d).choose_spec.2.1.symm]
    exact b.map_source (hH d).choose_spec.1
  · intro c y hy hz
    let d := c.comp i
    let a := (hG c).choose
    let b := (hH d).choose
    ext1 x
    change y (i x) = b.symm (a y) x
    rw [(hH d).choose_spec.2.2 (a y) hz x]
    change y (i x) = c (i x) * (((n x : ℝ≥0) : ℝ) : ℂ) ^ (a y)
    rw [← hi x]
    exact (congrArg (fun q : QuasiCharacter G ↦ q (i x)) (a.left_inv hy)).symm.trans
      ((hG c).choose_spec.2.2 _ (a.map_source hy) (i x))

/-- A map from an open character locus is locally an analytic isomorphism if
it sends every norm twist within that locus to the twist with the same exponent. -/
private theorem isLocalDiffeomorph_of_open_normTwists {H : Type*} [CommGroup H] [TopologicalSpace H]
    (n : H →* ℝ≥0ˣ) (hG : HasNormTwistCharts m) (hH : HasNormTwistCharts n)
    (U : TopologicalSpace.Opens (QuasiCharacter G)) (f : U → QuasiCharacter H)
    (hTwist : ∀ (c y : U) (z : ℂ), (∀ t, y.val t = c.val t * (modℝ t : ℂ) ^ z) →
      ∀ x, f y x = f c x * (((n x : ℝ≥0) : ℝ) : ℂ) ^ z) :
    letI := quasiCharacterChartedSpace m hG
    letI := quasiCharacterChartedSpace n hH
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω f := by
  let := quasiCharacterChartedSpace m hG
  let := quasiCharacterChartedSpace n hH
  let := quasiCharacter_isManifold m hG
  let := quasiCharacter_isManifold n hH
  apply isLocalDiffeomorph_of_chartAt 𝓘(ℂ) ω
  · intro c
    change (hG c.val).choose c.val ∈ (hH (f c)).choose.target
    rw [(hG c.val).choose_spec.2.1.trans (hH (f c)).choose_spec.2.1.symm]
    exact (hH (f c)).choose.map_source (hH (f c)).choose_spec.1
  · intro c y hy hz
    let a := (hG c.val).choose
    let b := (hH (f c)).choose
    have hy' : y.val ∈ a.source := hy.2
    change a y.val ∈ b.target at hz
    change f y = b.symm (a y.val)
    ext1 x
    refine (hTwist c y (a y.val) ?_ x).trans ((hH (f c)).choose_spec.2.2 _ hz x).symm
    intro t
    exact (congrArg (fun q : QuasiCharacter G ↦ q t) (a.left_inv hy')).symm.trans
      ((hG c.val).choose_spec.2.2 _ (a.map_source hy') t)

/-- Paper: Definition 3.1.1.1, p. 86. The abscissa is the ratio of the logarithms of the
character modulus and the group module at a point where the latter differs from one.
Inverting that point negates both logarithms. -/
def quasiCharacterAbscissa (_hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (c : QuasiCharacter G) : ℝ :=
  Real.log ‖c hne.choose‖ / Real.log (modℝ hne.choose)

/-- Paper: Equation (3.1.1.2), p. 85. Twisting any unitary character by the s-th power
of the module gives a quasi-character of abscissa Re(s). -/
theorem quasiCharacterAbscissa_of_unitary_twist (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1)
    (c : QuasiCharacter G) (χ : PontryaginDual G) (s : ℂ)
    (hc : ∀ g, c g = (χ g : ℂ) * (modℝ g : ℂ) ^ s) :
    quasiCharacterAbscissa m hm hne c = s.re := by
  let g := hne.choose
  have hmod : 0 < modℝ g := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (m g).ne_zero)
  have hmod_one : modℝ g ≠ 1 := fun h =>
    hne.choose_spec (Units.val_inj.mp (NNReal.coe_inj.mp h))
  have hlog := Real.log_ne_zero_of_pos_of_ne_one hmod hmod_one
  change Real.log ‖c g‖ / Real.log (modℝ g) = s.re
  rw [hc g, norm_mul, Circle.norm_coe, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hmod,
    Real.log_rpow hmod, mul_div_cancel_right₀ _ hlog]

/-- Paper: Equation (3.1.1.2), p. 85. At every element of a modulated group, the modulus
of a quasi-character equals the module raised to its abscissa. -/
theorem norm_quasiCharacter_eq_rpow_abscissa [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1)
    (c : QuasiCharacter G) (g : G) :
    ‖c g‖ = (modℝ g) ^ quasiCharacterAbscissa m hm hne c := by
  let s := quasiCharacterAbscissa m hm hne c
  have hmod (x : G) : 0 < modℝ x :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (m x).ne_zero)
  have hnorm (x : G) : 0 < ‖c x‖ := norm_pos_iff.mpr ((Group.isUnit x).map c).ne_zero
  let q : G →ₜ* ℝ :=
    { toFun := fun x => ‖c x‖ / (modℝ x) ^ s
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, norm_mul, Units.val_mul, NNReal.coe_mul,
          Real.mul_rpow (hmod x).le (hmod y).le, mul_div_mul_comm]
      continuous_toFun := c.continuous.norm.div
        ((NNReal.continuous_coe.comp (Units.continuous_val.comp hm.continuous)).rpow
          continuous_const (fun x => Or.inl (hmod x).ne'))
        (fun x => (Real.rpow_pos_of_pos (hmod x) s).ne') }
  have hqpos (x : G) : 0 < q x := div_pos (hnorm x) (Real.rpow_pos_of_pos (hmod x) s)
  have hqbase : q hne.choose = 1 := by
    have hlog := Real.log_ne_zero_of_pos_of_ne_one (hmod hne.choose) fun h =>
      hne.choose_spec (Units.val_inj.mp (NNReal.coe_inj.mp h))
    change ‖c hne.choose‖ / (modℝ hne.choose) ^ s = 1
    have hs := Real.rpow_pos_of_pos (hmod hne.choose) s
    apply (div_eq_one_iff_eq hs.ne').mpr
    apply Real.log_injOn_pos (hnorm hne.choose) hs
    rw [Real.log_rpow (hmod hne.choose)]
    exact (div_mul_cancel₀ _ hlog).symm
  obtain ⟨a, ha, hqa⟩ : ∃ a, 1 < m a ∧ q a = 1 := by
    rcases lt_or_gt_of_ne hne.choose_spec with h | h
    · exact ⟨hne.choose⁻¹, by simpa only [map_inv, one_lt_inv'] using h,
        by rw [map_inv, hqbase, inv_one]⟩
    · exact ⟨hne.choose, h, hqbase⟩
  have := nonnegRealUnits_orderTopology_and_compactIccSpace.2
  let K := m ⁻¹' Set.Icc 1 (m a)
  have hK : IsCompact K := hm.isCompact_preimage isCompact_Icc
  have hKone : (1 : G) ∈ K := by simp [K, ha.le]
  obtain ⟨x, -, hx⟩ := hK.exists_isMaxOn ⟨1, hKone⟩ q.continuous.continuousOn
  -- Multiplying by powers of a moves every point into K and preserves its q-value.
  have hmax (y : G) : q y ≤ q x := by
    obtain ⟨n, hn, -⟩ := existsUnique_zpow_near_of_one_lt' ha (m y)
    have hy : y / a ^ n ∈ K := by
      simpa only [K, Set.mem_preimage, Set.mem_Icc, map_div, map_zpow] using ⟨hn.1, hn.2.le⟩
    have h := hx hy
    change q (y / a ^ n) ≤ q x at h
    simpa only [map_div, map_zpow, hqa, one_zpow, div_one] using h
  have hsq := hmax (x * x)
  rw [map_mul] at hsq
  have hle (y : G) : q y ≤ 1 := (hmax y).trans ((mul_le_iff_le_one_right (hqpos x)).mp hsq)
  have hinv := hle g⁻¹
  rw [map_inv] at hinv
  have hqg : q g = 1 := (hle g).antisymm ((inv_le_one₀ (hqpos g)).mp hinv)
  exact (div_eq_one_iff_eq (Real.rpow_pos_of_pos (hmod g) s).ne').mp hqg

/-- Paper: Equation (3.1.1.2), p. 85. The abscissa is continuous in the compact-open topology. -/
theorem continuous_quasiCharacterAbscissa (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) :
    Continuous (quasiCharacterAbscissa m hm hne) := by
  have hev : Continuous (fun c : QuasiCharacter G => c hne.choose) := continuous_eval_const _
  have hneval (c : QuasiCharacter G) : c hne.choose ≠ 0 :=
    ((Group.isUnit hne.choose).map c).ne_zero
  exact (hev.norm.log fun c => norm_ne_zero_iff.mpr (hneval c)).div_const _

/-- Paper: Equation (3.1.1.2), p. 85. Every real number occurs as an abscissa. -/
theorem surjective_quasiCharacterAbscissa (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) :
    Surjective (quasiCharacterAbscissa m hm hne) := by
  intro r
  let n := (Units.coeHom ℝ≥0).comp m
  let f := Complex.ofRealHom.toMonoidHom.comp
    (NNReal.toRealHom.toMonoidHom.comp ((NNReal.rpowMonoidHom r).comp n))
  have hc : Continuous f := Complex.continuous_ofReal.comp
    ((NNReal.continuous_coe.comp (Units.continuous_val.comp hm.continuous)).rpow continuous_const
      (fun g ↦ Or.inl (NNReal.coe_ne_zero.mpr (m g).ne_zero)))
  let c : QuasiCharacter G := ⟨f, hc⟩
  refine ⟨c, quasiCharacterAbscissa_of_unitary_twist m hm hne c 1 (r : ℂ) ?_⟩
  intro g
  rw [PontryaginDual.one_apply, Circle.coe_one, one_mul]
  exact Complex.ofReal_cpow (NNReal.coe_nonneg _) r

/-- Paper: Definition 3.1.1.2(1), p. 86. The relative vertical strip over an interval is
the inverse image under the abscissa, with the topology inherited on its subtype.
Deviation: The same inverse image is defined for every real set. -/
def relativeVerticalStrip (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (I : Set ℝ) :
    Set (QuasiCharacter G) :=
  quasiCharacterAbscissa m hm hne ⁻¹' I

/-- Paper: Definition 3.1.1.2(2), p. 86. The relative right half-plane has abscissa
strictly larger than its boundary. -/
def relativeRightHalfPlane (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (a : ℝ) :
    TopologicalSpace.Opens (QuasiCharacter G) :=
  ⟨relativeVerticalStrip m hm hne (Set.Ioi a),
    isOpen_Ioi.preimage (continuous_quasiCharacterAbscissa m hm hne)⟩

/-- Paper: Definition 3.1.1.2(3), p. 86. The strip in the component indexed by ω also
requires the restriction of the quasi-character to the norm-one subgroup to equal ω. -/
def componentVerticalStrip (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1)
    (χ : PontryaginDual m.ker) (I : Set ℝ) : Set (QuasiCharacter G) :=
  relativeVerticalStrip m hm hne I ∩ {c | ∀ g : m.ker, normOneRestriction m c g = (χ g : ℂ)}

/-- Paper: Definition 3.1.1.2(2), p. 86. The trivial character lies in the relative
right half-plane precisely when its boundary is strictly negative. -/
theorem one_mem_relativeRightHalfPlane (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (a : ℝ) :
    1 ∈ relativeRightHalfPlane m hm hne a ↔ a < 0 := by
  change a < quasiCharacterAbscissa m hm hne 1 ↔ a < 0
  simp [quasiCharacterAbscissa]

/-- Paper: Definition 3.1.1.2, p. 86. The trivial character belongs to the strip in
the trivial component exactly when the interval contains zero. -/
theorem one_mem_componentVerticalStrip (hm : IsProperMap m) (hne : ∃ g, m g ≠ 1) (I : Set ℝ) :
    1 ∈ componentVerticalStrip m hm hne 1 I ↔ 0 ∈ I := by
  simp [componentVerticalStrip, relativeVerticalStrip, quasiCharacterAbscissa, normOneRestriction]

/-- Paper: Equation (3.1.1.4), p. 86. The dual quasi-character is the module times
the inverse character, evaluated by composing the original character with inversion. -/
def dualQuasiCharacter [IsTopologicalGroup G] (hm : Continuous m) (c : QuasiCharacter G) :
    QuasiCharacter G :=
  let n : QuasiCharacter G :=
    ⟨Complex.ofRealHom.toMonoidHom.comp (NNReal.toRealHom.toMonoidHom.comp
      ((Units.coeHom ℝ≥0).comp m)),
      Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (Units.continuous_val.comp hm))⟩
  n * c.comp (ContinuousMonoidHom.inv G)

/-- Paper: Equation (3.1.1.4), p. 86. Duality reflects the abscissa in the line σ = 1/2. -/
theorem quasiCharacterAbscissa_dual [IsTopologicalGroup G] (hm : IsProperMap m)
    (hne : ∃ g, m g ≠ 1) (c : QuasiCharacter G) :
    quasiCharacterAbscissa m hm hne (dualQuasiCharacter m hm.continuous c) =
      1 - quasiCharacterAbscissa m hm hne c := by
  let g := hne.choose
  have hmod : 0 < modℝ g := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (m g).ne_zero)
  have hmod_one : modℝ g ≠ 1 := fun h =>
    hne.choose_spec (Units.val_inj.mp (NNReal.coe_inj.mp h))
  have hlog := Real.log_ne_zero_of_pos_of_ne_one hmod hmod_one
  have hnorm : ‖c g‖ ≠ 0 := norm_ne_zero_iff.mpr ((Group.isUnit g).map c).ne_zero
  change Real.log ‖(modℝ g : ℂ) * c (g⁻¹)‖ / Real.log (modℝ g) =
    1 - Real.log ‖c g‖ / Real.log (modℝ g)
  rw [map_inv, ← div_eq_mul_inv, norm_div, Complex.norm_of_nonneg hmod.le,
    Real.log_div hmod.ne' hnorm, sub_div, div_self hlog]

/-- Applying the module-times-inverse duality twice recovers the original quasi-character. -/
theorem dualQuasiCharacter_involutive [IsTopologicalGroup G] (hm : Continuous m) :
    Function.Involutive (dualQuasiCharacter m hm) := by
  intro c
  ext1 g
  change (modℝ g : ℂ) * dualQuasiCharacter m hm c g⁻¹ = c g
  rw [map_inv]
  change (modℝ g : ℂ) * ((modℝ g : ℂ) * c g⁻¹)⁻¹ = c g
  rw [map_inv]
  have hn := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (m g).ne_zero)
  field_simp [hn, ((Group.isUnit g).map c).ne_zero]

open Filter in
/-- Paper: Equation (3.1.1.4), p. 86. The duality map is an analytic automorphism and
serves as its own inverse. -/
theorem dualQuasiCharacter_analyticEquiv [IsTopologicalGroup G] (hm : Continuous m)
    (h : HasNormTwistCharts m) :
    letI := quasiCharacterChartedSpace m h
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (QuasiCharacter G) (QuasiCharacter G) ω,
      (∀ c, e c = dualQuasiCharacter m hm c) ∧ ∀ c, e.symm c = dualQuasiCharacter m hm c := by
  let := quasiCharacterChartedSpace m h
  let D := dualQuasiCharacter m hm
  have hD (c : QuasiCharacter G) (g : G) : D c g = (modℝ g : ℂ) / c g := by
    change (modℝ g : ℂ) * c g⁻¹ = _
    rw [map_inv, div_eq_mul_inv]
  have hinv : Function.Involutive D := dualQuasiCharacter_involutive m hm
  have hsmooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω D := by
    intro c
    let a := (h c).choose
    let b := (h (D c)).choose
    obtain ⟨ha, ha0, htwist⟩ := (h c).choose_spec
    obtain ⟨hb, hb0, hdual⟩ := (h (D c)).choose_spec
    have ht : -(a c) ∈ b.target := by
      change -((h c).choose c) ∈ b.target
      rw [ha0, neg_zero, ← hb0]
      exact b.map_source hb
    have hnear : ∀ᶠ z in 𝓝 (a c), z ∈ a.target ∧ -z ∈ b.target := by
      filter_upwards [a.open_target.mem_nhds (a.map_source ha),
        continuous_neg.continuousAt.preimage_mem_nhds (b.open_target.mem_nhds ht)] with z hz hz'
      exact ⟨hz, hz'⟩
    -- Duality sends a twist by z to a twist by -z in the chart at the dual character.
    have hchart : D ∘ a.symm =ᶠ[𝓝 (a c)] b.symm ∘ Neg.neg := by
      filter_upwards [hnear] with z hz
      ext1 g
      change D (a.symm z) g = b.symm (-z) g
      rw [hD, htwist z hz.1 g, hdual (-z) hz.2 g, hD, Complex.cpow_neg]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    apply contMDiffAt_iff.mpr
    constructor
    · apply (a.symm.continuousAt_iff_continuousAt_comp_right ha).mpr
      exact ((b.continuousAt_symm ht).comp continuous_neg.continuousAt).congr_of_eventuallyEq hchart
    · change ContDiffWithinAt ℂ ω (b ∘ D ∘ a.symm) (Set.range id) (a c)
      apply ContDiffAt.contDiffWithinAt
      apply (contDiff_neg.contDiffAt : ContDiffAt ℂ ω Neg.neg (a c)).congr_of_eventuallyEq
      filter_upwards [hchart, hnear] with z he hz
      exact (congrArg b he).trans (b.right_inv hz.2)
  exact ⟨{
    toFun := D
    invFun := D
    left_inv := hinv
    right_inv := hinv
    contMDiff_toFun := hsmooth
    contMDiff_invFun := hsmooth }, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Paper: Following Equation (3.1.1.4), p. 86. Duality exchanges the components
indexed by a norm-one character and its complex conjugate. -/
theorem dualQuasiCharacter_image_component [IsTopologicalGroup G] (hm : IsProperMap m)
    (hne : ∃ g, m g ≠ 1) (χ : PontryaginDual m.ker) :
    dualQuasiCharacter m hm.continuous '' componentVerticalStrip m hm hne χ Set.univ =
      componentVerticalStrip m hm hne χ⁻¹ Set.univ := by
  let D := dualQuasiCharacter m hm.continuous
  have hmap (ψ : PontryaginDual m.ker) {c : QuasiCharacter G}
      (hc : c ∈ componentVerticalStrip m hm hne ψ Set.univ) :
      D c ∈ componentVerticalStrip m hm hne ψ⁻¹ Set.univ := by
    refine ⟨Set.mem_univ _, fun g ↦ ?_⟩
    have hg : m (g : G) = 1 := g.property
    change (↑((m (g : G) : ℝ≥0) : ℝ) : ℂ) * c ((g : G)⁻¹) = ((ψ⁻¹ g : Circle) : ℂ)
    have hcg : c (g : G) = (ψ g : ℂ) := hc.2 g
    rw [hg, map_inv, hcg]
    change (1 : ℂ) * (ψ g : ℂ)⁻¹ = (((ψ g)⁻¹ : Circle) : ℂ)
    simp
  ext c
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact hmap χ hd
  · intro hc
    exact ⟨D c, by simpa using hmap χ⁻¹ hc, dualQuasiCharacter_involutive m hm.continuous c⟩

end Generalities

section SplitCharacters

local notation "valℝ" => fun (t : ℝ≥0ˣ) ↦ ((t : ℝ≥0) : ℝ)

/-- The exponent of a positive-real character varies continuously in the compact-open topology. -/
private theorem continuous_complexPowerExponent :
    Continuous fun c : ℝ≥0ˣ →ₜ* ℂ ↦ (existsUnique_complexPower c).choose := by
  let m := MonoidHom.id ℝ≥0ˣ
  have hm : IsProperMap m := isProperMap_id
  have hne : ∃ t, m t ≠ 1 := ⟨Units.mk0 2 (by norm_num), fun he ↦ by
    have h := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) he
    norm_num [m] at h⟩
  apply continuous_iff_continuousAt.mpr
  intro c
  obtain ⟨e, hc, -, he⟩ := hasNormTwistCharts_of_proper m hm hne c
  apply (continuousAt_const.add (e.continuousAt hc) :
    ContinuousAt (fun d ↦ (existsUnique_complexPower c).choose + e d) c).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hc] with d hd
  symm
  change _ + e d = _
  apply (existsUnique_complexPower d).choose_spec.2
  intro t
  have hv := he (e d) (e.map_source hd) t
  rw [e.left_inv hd] at hv
  rw [hv, (existsUnique_complexPower c).choose_spec.1 t,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr t.ne_zero))]
  rfl

/-- A continuous splitting determines both coordinates of a character, by restriction to
the positive real section and to the compact norm-one subgroup. -/
theorem quasiCharacterParametrization_of_split {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (m : G →* ℝ≥0ˣ) (hm : Continuous m)
    [CompactSpace m.ker] (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m) :
    ∃ e : QuasiCharacter G ≃ₜ (ℂ × PontryaginDual m.ker), ∀ c,
      (∀ t, c (σ t) = (valℝ t : ℂ) ^ (e c).1) ∧
        ∀ u : m.ker, ((e c).2 u : ℂ) = c u.val := by
  have hrker (g : G) : g / σ (m g) ∈ m.ker := by
    simp [MonoidHom.mem_ker, hσ (m g)]
  let r : G →ₜ* m.ker :=
    { toFun := fun g ↦ ⟨g / σ (m g), hrker g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h ↦ Subtype.ext (by simp [mul_div_mul_comm])
      continuous_toFun := (continuous_id.div' (σ.continuous.comp hm)).subtype_mk hrker }
  have hrσ (t : ℝ≥0ˣ) : r (σ t) = 1 := by
    apply Subtype.ext
    change σ t / σ (m (σ t)) = 1
    simp [hσ t]
  have hru (u : m.ker) : r u = u := by
    apply Subtype.ext
    change _ / σ (m u) = _
    rw [u.prop, map_one, div_one]
  let exponent (c : QuasiCharacter G) := (existsUnique_complexPower (c.comp σ)).choose
  have hrad (c : QuasiCharacter G) (t : ℝ≥0ˣ) : c (σ t) = (valℝ t : ℂ) ^ exponent c :=
    (existsUnique_complexPower (c.comp σ)).choose_spec.1 t
  have hnorm (c : QuasiCharacter G) (u : m.ker) : ‖c (u : G)‖ = 1 := by
    obtain ⟨B, hB⟩ := (isCompact_range (c.continuous.norm.comp
      (continuous_subtype_val (p := fun g ↦ g ∈ m.ker)))).bddAbove
    have hle (v : m.ker) : ‖c (v : G)‖ ≤ 1 := by
      by_contra! h
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B h
      have hb := hB (Set.mem_range_self (v ^ k))
      change ‖c ((v : G) ^ k)‖ ≤ B at hb
      rw [map_pow, norm_pow] at hb
      exact hk.not_ge hb
    refine (hle u).antisymm ?_
    have h := hle u⁻¹
    rw [Subgroup.coe_inv, map_inv, norm_inv] at h
    exact (inv_le_one₀ (norm_pos_iff.mpr ((Group.isUnit _).map c).ne_zero)).mp h
  have hcircle (c : QuasiCharacter G) (u : m.ker) : c u ∈ Submonoid.unitSphere ℂ :=
    mem_sphere_zero_iff_norm.mpr (hnorm c u)
  let unitary (c : QuasiCharacter G) : PontryaginDual m.ker :=
    { toFun := fun u ↦ ⟨c u, hcircle c u⟩
      map_one' := Circle.ext (map_one c)
      map_mul' := fun u v ↦ Circle.ext (map_mul c _ _)
      continuous_toFun := (c.continuous.comp continuous_subtype_val).subtype_mk (hcircle c) }
  have hpos (g : G) : 0 < valℝ (m g) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (m g).ne_zero)
  have hbase : Continuous (fun g ↦ (valℝ (m g) : ℂ)) :=
    Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (Units.continuous_val.comp hm))
  -- Reconstruct each character from its values on the two factors.
  let assemble (p : ℂ × PontryaginDual m.ker) : QuasiCharacter G :=
    { toFun := fun g ↦ (p.2 (r g) : ℂ) * (valℝ (m g) : ℂ) ^ p.1
      map_one' := by simp
      map_mul' := fun g h ↦ by
        simp only [map_mul, Circle.coe_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (hpos g).le (hpos h).le]
        ring
      continuous_toFun := (continuous_subtype_val.comp (p.2.continuous.comp r.continuous)).mul
        (hbase.cpow continuous_const fun g ↦ Or.inl (hpos g)) }
  have hσval (p : ℂ × PontryaginDual m.ker) (t : ℝ≥0ˣ) :
      assemble p (σ t) = (valℝ t : ℂ) ^ p.1 := by
    change (p.2 (r (σ t)) : ℂ) * (valℝ (m (σ t)) : ℂ) ^ p.1 = _
    rw [hrσ, hσ, map_one, Circle.coe_one, one_mul]
  have huval (p : ℂ × PontryaginDual m.ker) (u : m.ker) :
      assemble p u = (p.2 u : ℂ) := by
    change (p.2 (r u) : ℂ) * (valℝ (m u) : ℂ) ^ p.1 = _
    rw [hru, u.prop]
    simp
  refine ⟨{
    toFun := fun c ↦ (exponent c, unitary c)
    invFun := assemble
    left_inv := fun c ↦ by
      ext1 g
      change c (g / σ (m g)) * (valℝ (m g) : ℂ) ^ exponent c = c g
      rw [← hrad, ← map_mul, div_mul_cancel]
    right_inv := fun p ↦ Prod.ext
      ((existsUnique_complexPower ((assemble p).comp σ)).choose_spec.2 _ (hσval p)).symm (by
        ext1 u
        exact Circle.ext (huval p u))
    continuous_toFun := (continuous_complexPowerExponent.comp σ.continuous_comp_left).prodMk ?_
    continuous_invFun := ContinuousMonoidHom.continuous_of_continuous_uncurry assemble ?_ },
    fun c ↦ ⟨hrad c, fun _ ↦ rfl⟩⟩
  · apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    exact (continuous_eval.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk
        (fun p ↦ hcircle p.1 p.2)
  · have : ContinuousEval (PontryaginDual m.ker) m.ker Circle :=
      inferInstanceAs (ContinuousEval (m.ker →ₜ* Circle) m.ker Circle)
    exact (continuous_subtype_val.comp (continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk (r.continuous.comp continuous_snd)))).mul
      ((hbase.comp continuous_snd).cpow (continuous_fst.comp continuous_fst) fun p ↦
        Or.inl (hpos p.2))

end SplitCharacters

section Ideles

variable (F : Type*) [Field F] [NumberField F]

local notation "Primes(" F ")" => HeightOneSpectrum (𝓞 F)

variable (S : Finset (Primes(F)))

/-- The image of the diagonal S-units in the S-ideles, by which `SIdeleQuotient` is taken.
Naming it keeps every elaborated term over the quotient and its instances small: spelled out,
the subgroup is copied into each instance argument, and goals grow to hundreds of millions of
nodes when unfolded, which `kabstract` (`rw`, `obtain`, `cases`, `generalize`) walks in full. -/
abbrev sProjectedDiagonal : Subgroup (SAdeleRing F S)ˣ :=
  Subgroup.map (Units.map (RingHom.toMonoidHom (RingHom.comp (adeleProjection F S)
    (Subring.subtype (integralAdelesOutside F S)))))
    (MonoidHom.range (Units.map (RingHom.toMonoidHom (integralAdeleDiagonal F S))))

/-- The diagonal embedding of the S-units into the S-ideles, whose range is
`sProjectedDiagonal`. Named for the same reason: Chapters 2, 4 and 8 wrote it out through
`unitAtS` notations, so every instance argument over it carried a copy. -/
abbrev sUnitEmbedding : ((S : Set (Primes(F))).integer F)ˣ →* (SAdeleRing F S)ˣ :=
  MonoidHom.comp (Units.map (RingHom.toMonoidHom (RingHom.comp (adeleProjection F S)
    (Subring.subtype (integralAdelesOutside F S)))))
    (Units.map (RingHom.toMonoidHom (integralAdeleDiagonal F S)))

local notation "projectedDiagonal" => sProjectedDiagonal F S

/-- Paper: Equation (3.1.2.1), p. 86. The group J_{F,S} is the quotient of the S-ideles
by the projected diagonal S-units. As in §A.1, S specifies the finite places only. -/
abbrev SIdeleQuotient := (SAdeleRing F S)ˣ ⧸ projectedDiagonal

instance : LocallyCompactSpace (SIdeleQuotient F S) := by
  let : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  exact inferInstanceAs (LocallyCompactSpace ((SAdeleRing F S)ˣ ⧸ projectedDiagonal))

instance : SecondCountableTopology (SIdeleQuotient F S) := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology (SAdeleRing F S) := inferInstanceAs (SecondCountableTopology
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SecondCountableTopology (SAdeleRing F S)ˣ :=
    (sIdeleGroup_description F S).1.secondCountableTopology
  exact inferInstanceAs (SecondCountableTopology ((SAdeleRing F S)ˣ ⧸ projectedDiagonal))

instance : T2Space (SIdeleQuotient F S) := by
  let p := (adeleProjection F S).comp (integralAdelesOutside F S).subtype
  let d := p.comp (integralAdeleDiagonal F S)
  obtain ⟨hd, hc, _⟩ := sAdele_additive_quotient F S
  have : IsClosed (projectedDiagonal : Set (SAdeleRing F S)ˣ) := by
    rw [sProjectedDiagonal, MonoidHom.map_range]
    exact isClosed_range_unitsMap d.toMonoidHom hd hc
  exact inferInstanceAs (T2Space ((SAdeleRing F S)ˣ ⧸ projectedDiagonal))

/-- Paper: Equation (3.1.2.1), p. 86. An S-idele represents the identity of J_{F,S}
precisely when it is the projection of a diagonal S-unit. -/
theorem sIdeleQuotient_mk_eq_one (g : (SAdeleRing F S)ˣ) :
    (QuotientGroup.mk g : SIdeleQuotient F S) = 1 ↔
      ∃ u : ((S : Set (Primes(F))).integer F)ˣ, g = Units.map
        ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom
        (Units.map (integralAdeleDiagonal F S).toMonoidHom u) := by
  rw [QuotientGroup.eq_one_iff, sProjectedDiagonal, MonoidHom.map_range, MonoidHom.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Paper: Equation (3.1.2.1), p. 86. The product of normalized absolute values in S
descends to J_{F,S} by the S-unit product formula. -/
def sIdeleQuotientNorm : SIdeleQuotient F S →* ℝ≥0ˣ :=
  QuotientGroup.lift _ (sIdeleNorm F S)
    (Subgroup.map_le_iff_le_comap.mpr (sIdeleNorm_spec F S).2)

/-- Paper: Equation (3.1.2.1), p. 86. The norm on J_{F,S} takes the S-idelic norm of
any representative. -/
theorem sIdeleQuotientNorm_mk (g : (SAdeleRing F S)ˣ) :
    sIdeleQuotientNorm F S (QuotientGroup.mk g) = sIdeleNorm F S g := by
  rfl

/-- Paper: §3.1.2, p. 86. Project the canonical idele norm section to the S-idelic
quotient. At every infinite place its representative has the positive degree-th root
of the argument, and at every finite place it has component one. -/
def sIdeleQuotientNormSection : ℝ≥0ˣ →ₜ* SIdeleQuotient F S :=
  let p := Units.map (adeleProjection F S).toMonoidHom
  let hp : Continuous p := (continuous_fst.prodMk (continuous_pi fun v : S ↦
    (RestrictedProduct.continuous_eval v.val).comp continuous_snd)).units_map _
  let q := QuotientGroup.mk' projectedDiagonal
  ⟨q.comp (p.comp (canonicalIdeleNormSection F)), QuotientGroup.continuous_mk.comp
    (hp.comp (canonicalIdeleNormSection_continuous F))⟩

/-- Paper: §3.1.2, p. 86. The concrete section takes the class of the projected canonical idele. -/
theorem sIdeleQuotientNormSection_apply (t : ℝ≥0ˣ) :
    sIdeleQuotientNormSection F S t = QuotientGroup.mk
      (Units.map (adeleProjection F S).toMonoidHom (canonicalIdeleNormSection F t)) :=
  rfl

/-- Paper: §3.1.2, p. 86. The projection of the canonical norm section splits the S-idelic norm. -/
theorem sIdeleQuotientNormSection_rightInverse :
    RightInverse (sIdeleQuotientNormSection F S) (sIdeleQuotientNorm F S) := by
  intro t
  let s := canonicalIdeleNormSection F
  let A := integralAdelesOutside F S
  have hmem (u : ℝ≥0ˣ) : (s u).val ∈ A := by
    simp only [A, integralAdelesOutside, Subring.mem_iInf]
    intro v _
    change (s u).val.2 v ∈ v.adicCompletionIntegers F
    rw [canonicalIdeleNormSection_finite]
    exact (v.adicCompletionIntegers F).one_mem
  have ht : s t ∈ A.toSubmonoid.units :=
    ⟨hmem t, by
      change ((s t)⁻¹).val ∈ A
      rw [← map_inv]
      exact hmem t⁻¹⟩
  let g := A.toSubmonoid.unitsEquivUnitsType ⟨s t, ht⟩
  exact ((sIdeleNorm_spec F S).1 g).symm.trans (canonicalIdeleNormSection_rightInverse F t)

/-- Paper: §3.1.2, p. 86. The S-idelic norm admits a continuous homomorphic section. -/
theorem sIdeleQuotientNorm_exists_section :
    ∃ σ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S, RightInverse σ (sIdeleQuotientNorm F S) :=
  ⟨sIdeleQuotientNormSection F S, sIdeleQuotientNormSection_rightInverse F S⟩

/-- Paper: §3.1.2, p. 86. The global idele class norm is a proper module. -/
theorem isProperMap_ideleClassNorm : IsProperMap (ideleClassNorm F) := by
  let n := ideleClassNorm F
  let : CompactSpace n.ker := (ideleClassGroup_finiteness F).2.1
  obtain ⟨_, _, _, _, _, _, _, _, hn, _, ⟨s, hs, hsn⟩, _⟩ := ideleGroup_quotient.{_, 0} F
  let f (p : n.ker × ℝ≥0ˣ) := p.1.val * s p.2
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).mul (hs.comp continuous_snd)
  have hcomp : n ∘ f = Prod.snd := by
    funext p
    change n (p.1.val * s p.2) = p.2
    rw [map_mul, MonoidHom.mem_ker.mp p.1.property, hsn, one_mul]
  apply isProperMap_of_comp_of_surj hf hn (hcomp ▸ isProperMap_snd_of_compactSpace)
  intro g
  refine ⟨(⟨g / s (n g), ?_⟩, n g), div_mul_cancel _ _⟩
  exact MonoidHom.mem_ker.mpr (by rw [map_div, hsn, div_self'])

/-- Paper: §3.1.2, p. 86. The projection on S-idele classes that forgets the unit
coordinates outside S. -/
def sIdeleClassGroupProjection : SIdeleClassGroup F S →* SIdeleQuotient F S :=
  let p := Units.map ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom
  let d := (Units.map (integralAdeleDiagonal F S).toMonoidHom).range
  QuotientGroup.map d (d.map p) p (Subgroup.le_comap_map _ _)

/-- Paper: §3.1.2, p. 86. On a representative the projection keeps exactly the S-coordinates. -/
theorem sIdeleClassGroupProjection_mk (g : (integralAdelesOutside F S)ˣ) :
    sIdeleClassGroupProjection F S (QuotientGroup.mk g) = QuotientGroup.mk
      (Units.map ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom g) :=
  rfl

/-- Paper: §3.1.2, p. 86. Forgetting the outside unit coordinates is an open quotient map. -/
theorem sIdeleClassGroup_projection : IsOpenQuotientMap (sIdeleClassGroupProjection F S) := by
  let A := integralAdelesOutside F S
  let p := Units.map ((adeleProjection F S).comp A.subtype).toMonoidHom
  let d := (Units.map (integralAdeleDiagonal F S).toMonoidHom).range
  have hp : IsOpenQuotientMap p := by
    let B := (v : {v : Primes(F) // v ∉ S}) → v.val.adicCompletionIntegers F
    obtain ⟨e, he, he', hcoords⟩ := integralAdelesOutside_factors F S
    let E : A ≃ₜ* (SAdeleRing F S × B) :=
      { e.toMulEquiv with continuous_toFun := he, continuous_invFun := he' }
    let U := (Units.mapContinuousMulEquiv E).trans (ContinuousMulEquiv.prodUnits _ _)
    have heq : (p : Aˣ → (SAdeleRing F S)ˣ) = Prod.fst ∘ U := by
      funext g
      exact Units.ext (hcoords g.val).1.symm
    rw [heq]
    exact isOpenQuotientMap_fst.comp U.toHomeomorph.isOpenQuotientMap
  let q := QuotientGroup.mk' d
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  exact hq.of_comp_iff.mp ((QuotientGroup.isOpenQuotientMap_mk (N := d.map p)).comp hp)

/-- Paper: §3.1.2, p. 86. Projecting an S-idele class preserves its norm. -/
theorem sIdeleQuotientNorm_projection (c : SIdeleClassGroup F S) :
    sIdeleQuotientNorm F S (sIdeleClassGroupProjection F S c) = sIdeleClassNorm F S c := by
  induction c using QuotientGroup.induction_on with
  | H g => rfl

/-- Paper: §3.1.2, p. 86. The norm on J_{F,S} is proper. In particular its fiber over
one is compact. -/
theorem isProperMap_sIdeleQuotientNorm : IsProperMap (sIdeleQuotientNorm F S) := by
  have hπ := sIdeleClassGroup_projection F S
  have hcomp : IsProperMap (sIdeleQuotientNorm F S ∘ sIdeleClassGroupProjection F S) := by
    simpa only [Function.comp_def, sIdeleQuotientNorm_projection] using
      isProperMap_sIdeleClassNorm_of_global F S (isProperMap_ideleClassNorm F)
  exact isProperMap_of_comp_of_surj hπ.continuous
    (hπ.continuous_comp_iff.mp hcomp.continuous) hcomp hπ.surjective

/-- Paper: §3.1.2, p. 86. The module on the global idele class group is the idelic norm,
bundled as a continuous homomorphism so that spaces built using it share one name for the norm. -/
abbrev continuousIdeleClassNorm :
    NumberField.IdeleClassGroup (NumberField.RingOfIntegers F) F →ₜ* ℝ≥0ˣ :=
  ⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩

/-- The norm of the S-idele quotient as a continuous homomorphism; see `continuousIdeleClassNorm`. -/
abbrev continuousSIdeleQuotientNorm : SIdeleQuotient F S →ₜ* ℝ≥0ˣ :=
  ⟨sIdeleQuotientNorm F S, (isProperMap_sIdeleQuotientNorm F S).continuous⟩

/-- Paper: §3.1.2, p. 86. The global idelic module supplies complex exponent charts on
the space of Hecke characters. -/
theorem ideleClass_hasNormTwistCharts :
    HasNormTwistCharts (G := IdeleClassGroup (𝓞 F) F) (ideleClassNorm F) := by
  obtain ⟨_, _, _, _, _, hT, hLC, _, _, hsurj, _⟩ := ideleGroup_quotient.{_, 0} F
  obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
  obtain ⟨g, rfl⟩ := hsurj t
  exact hasNormTwistCharts_of_proper _ (isProperMap_ideleClassNorm F) ⟨g, ht⟩

/-- Paper: Equation (3.1.2.4), p. 88. Inserting the multiplicative group of a finite completion and
passing to idele classes is continuous. -/
theorem continuous_ideleClass_ofAdicCompletion (v : Primes(F)) :
    Continuous (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v) := by
  classical
  apply QuotientGroup.continuous_mk.comp
  apply Continuous.units_map
  apply continuous_const.prodMk
  apply continuous_restrictedProduct_of_uniform
  · intro w
    exact (continuous_apply w).comp (continuous_mulSingle (A := fun u : Primes(F) ↦
      u.adicCompletion F) v)
  · filter_upwards [Filter.eventually_cofinite_ne v] with w hw x
    change Pi.mulSingle v x w ∈ w.adicCompletionIntegers F
    rw [Pi.mulSingle_eq_of_ne hw]
    exact (w.adicCompletionIntegers F).one_mem

/-- Paper: Equation (3.1.2.4), p. 88. Inserting an infinite local multiplicative group
into the idele class group is continuous. -/
theorem continuous_ideleClass_ofCompletion (w : InfinitePlace F) :
    Continuous (IdeleClassGroup.ofCompletion (𝓞 F) F w) := by
  classical
  apply QuotientGroup.continuous_mk.comp
  apply Continuous.units_map
  exact (continuous_mulSingle (A := InfinitePlace.Completion) w).prodMk continuous_const

/-- Paper: §3.1.2, p. 86. The idele class norm on one finite completion is its normalized
local norm. -/
theorem ideleClassNorm_ofAdicCompletion (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ) :
    ideleClassNorm F (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) =
      Units.map nnNormHom.toMonoidHom x := by
  classical
  let g := IdeleGroup.ofAdicCompletion (𝓞 F) F v x
  apply Units.ext
  apply NNReal.coe_injective
  change ((ideleNorm F g : ℝ≥0) : ℝ) = ‖x.val‖
  rw [((ideleNorm_spec F).1 g).2]
  change (∏ w : InfinitePlace F, ‖(1 : w.Completion)‖ ^ w.mult) *
    ∏ᶠ w, ‖RestrictedProduct.mulSingle (fun w : Primes(F) ↦ w.adicCompletionIntegers F) v x.val w‖ = _
  simp only [norm_one, one_pow, Finset.prod_const_one, one_mul]
  rw [finprod_eq_single _ v]
  · rw [RestrictedProduct.mulSingle_eq_same]
  · intro w hw
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, norm_one]

/-- Paper: §3.1.2, p. 86. Inserting a unit at an infinite place gives its normalized
local norm in the idele class group. -/
theorem ideleClassNorm_ofCompletion (w : InfinitePlace F) (x : w.Completionˣ) :
    ideleClassNorm F (IdeleClassGroup.ofCompletion (𝓞 F) F w x) =
      (Units.map nnNormHom.toMonoidHom x) ^ w.mult := by
  classical
  let g := IdeleGroup.ofCompletion (𝓞 F) F w x
  apply Units.ext
  apply NNReal.coe_injective
  change ((ideleNorm F g : ℝ≥0) : ℝ) = ‖x.val‖ ^ w.mult
  rw [((ideleNorm_spec F).1 g).2]
  change (∏ v : InfinitePlace F, ‖Pi.mulSingle (M := fun t : InfinitePlace F ↦ t.Completion)
    w x.val v‖ ^ v.mult) * ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖(1 : v.adicCompletion F)‖ = _
  simp only [norm_one, finprod_one, mul_one]
  rw [Finset.prod_eq_single w]
  · rw [Pi.mulSingle_eq_same]
  · intro v _ hv
    rw [Pi.mulSingle_eq_of_ne hv, norm_one, one_pow]
  · simp

/-- Paper: §3.1.2, p. 86. Insertion at a finite place is a closed embedding into the
idele class group. -/
theorem isClosedEmbedding_ideleClass_ofAdicCompletion (v : Primes(F)) :
    IsClosedEmbedding (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v) := by
  classical
  let j := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
  have hj : Continuous j := continuous_ideleClass_ofAdicCompletion F v
  have hinj : Injective j := by
    apply (injective_iff_map_eq_one j).mpr
    intro x hx
    let g := IdeleGroup.ofAdicCompletion (𝓞 F) F v x
    have hg : (g : IdeleClassGroup (𝓞 F) F) = 1 := hx
    obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff g).mp hg
    -- An infinite coordinate of the inserted idele is 1, forcing the principal unit to be 1.
    let w : InfinitePlace F := Classical.choice inferInstance
    have hw := congrArg (fun t : IdeleGroup (𝓞 F) F ↦ t.val.1 w) ha
    change algebraMap F w.Completion (a : F) = 1 at hw
    have haOne : a = 1 := by
      apply Units.ext
      exact (algebraMap F w.Completion).injective (hw.trans (map_one _).symm)
    rw [haOne, map_one] at ha
    have hv := congrArg (fun t : IdeleGroup (𝓞 F) F ↦ t.val.2 v) ha.symm
    change FiniteAdeleRing.ofAdicCompletion F v (x : v.adicCompletion F) v = 1 at hv
    have hval : FiniteAdeleRing.ofAdicCompletion F v x.val v = x.val :=
      (FiniteAdeleRing.ofAdicCompletion_apply_coe F v x.val v).trans
        (Pi.mulSingle_eq_same _ _)
    exact Units.ext (hval.symm.trans hv)
  let : ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
  obtain ⟨_, _, _, _, _, hT, _, _, hcont, _⟩ := ideleGroup_quotient.{_, 0} F
  have : T2Space (IdeleClassGroup (𝓞 F) F) := hT
  have hcomp : IsProperMap (ideleClassNorm F ∘ j) := by
    have heq : ideleClassNorm F ∘ j =
        (Units.map nnNormHom.toMonoidHom : (v.adicCompletion F)ˣ →* ℝ≥0ˣ) :=
      funext (ideleClassNorm_ofAdicCompletion F v)
    rw [heq]
    simpa only [pow_one] using
      (isProperMap_units_nnNorm_pow (K := v.adicCompletion F) 1 one_ne_zero)
  exact .of_continuous_injective_isClosedMap hj hinj
    (isProperMap_of_comp_of_t2 hj hcont hcomp).isClosedMap

/-- Paper: §3.1.2, p. 86. Insertion at an infinite place is a closed embedding into the
idele class group. -/
theorem isClosedEmbedding_ideleClass_ofCompletion (w : InfinitePlace F) :
    IsClosedEmbedding (IdeleClassGroup.ofCompletion (𝓞 F) F w) := by
  classical
  let j := IdeleClassGroup.ofCompletion (𝓞 F) F w
  have hj : Continuous j := continuous_ideleClass_ofCompletion F w
  have hinj : Injective j := by
    apply (injective_iff_map_eq_one j).mpr
    intro x hx
    change QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 F) F w x) = 1 at hx
    obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp hx
    -- The principal representative has coordinate one at any finite place.
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 F)
    let v : Primes(F) := ⟨m, hm.isPrime, NeZero.ne m⟩
    have hv := congrArg (fun g : IdeleGroup (𝓞 F) F ↦ g.val.2 v) ha
    change algebraMap F (v.adicCompletion F) (a : F) = 1 at hv
    have ha₁ : a = 1 := by
      apply Units.ext
      exact (algebraMap F (v.adicCompletion F)).injective (hv.trans (map_one _).symm)
    rw [ha₁, map_one] at ha
    have hw := congrArg (fun g : IdeleGroup (𝓞 F) F ↦ g.val.1 w) ha
    change 1 = Pi.mulSingle (M := InfinitePlace.Completion) w x.val w at hw
    rw [Pi.mulSingle_eq_same] at hw
    exact Units.ext hw.symm
  obtain ⟨_, _, _, _, _, hT, _, _, hn, _⟩ := ideleGroup_quotient.{_, 0} F
  let : T2Space (IdeleClassGroup (𝓞 F) F) := hT
  have he := InfinitePlace.Completion.isometry_extensionEmbedding w
  let : ProperSpace w.Completion :=
    LipschitzWith.properSpace he.isClosedEmbedding.isProperMap he.lipschitzWith
  have hnorm : ideleClassNorm F ∘ j =
      ((Units.map nnNormHom.toMonoidHom) ^ w.mult : w.Completionˣ →* ℝ≥0ˣ) :=
    funext (ideleClassNorm_ofCompletion F w)
  have hcomp : IsProperMap (ideleClassNorm F ∘ j) := by
    rw [hnorm]
    exact isProperMap_units_nnNorm_pow w.mult w.mult_ne_zero
  have hp := isProperMap_of_comp_of_t2 hj hn hcomp
  exact .of_continuous_injective_isClosedMap hj hinj hp.isClosedMap

/-- Paper: Equation (3.1.2.4), p. 88. Restriction at a finite place is precomposition
with insertion in that coordinate followed by passage to idele classes. -/
def finitePlaceRestriction (v : Primes(F)) (c : HeckeCharacter (𝓞 F) F) :
    QuasiCharacter (v.adicCompletion F)ˣ :=
  c.comp ⟨IdeleClassGroup.ofAdicCompletion (𝓞 F) F v, continuous_ideleClass_ofAdicCompletion F v⟩

/-- Paper: Equation (3.1.2.4), p. 88. Restriction at an infinite place is precomposition
with insertion in that coordinate followed by passage to idele classes. -/
def infinitePlaceRestriction (w : InfinitePlace F) (c : HeckeCharacter (𝓞 F) F) :
    QuasiCharacter w.Completionˣ :=
  c.comp ⟨IdeleClassGroup.ofCompletion (𝓞 F) F w, continuous_ideleClass_ofCompletion F w⟩

open Classical in
/-- Paper: §3.1.2, p. 87. A quasi-character of J_{F,S} is the product of its local
restrictions at the infinite places and the finite places in S. Each restriction
evaluates the character on the S-idele with the given coordinate and ones elsewhere. -/
theorem sIdeleQuotientCharacter_eq_prod_restrictions (c : QuasiCharacter (SIdeleQuotient F S)) :
    let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
      ((v : S) → v.val.adicCompletion F)
    let eArch := ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)
    let eS := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
    ∃ (a : (w : InfinitePlace F) → QuasiCharacter w.Completionˣ)
        (b : (v : S) → QuasiCharacter (v.val.adicCompletion F)ˣ),
      (∀ w u, a w u = c (QuotientGroup.mk (e.symm (eArch.symm (Pi.mulSingle w u), 1)))) ∧
      (∀ v u, b v u = c (QuotientGroup.mk (e.symm (1, eS.symm (Pi.mulSingle v u))))) ∧
      ∀ g : (SAdeleRing F S)ˣ, c (QuotientGroup.mk g) =
        (∏ w, a w (eArch (e g).1 w)) * ∏ v, b v (eS (e g).2 v) := by
  classical
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
  let eArch := ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)
  let eS := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
  let q : (SAdeleRing F S)ˣ →ₜ* SIdeleQuotient F S :=
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let f := (c.comp q).comp ⟨e.symm.toMonoidHom, e.symm.continuous⟩
  let a := f.toMonoidHom.comp ((MonoidHom.inl _ _).comp eArch.symm.toMonoidHom)
  let b := f.toMonoidHom.comp ((MonoidHom.inr _ _).comp eS.symm.toMonoidHom)
  have ha : Continuous a := f.continuous.comp (eArch.symm.continuous.prodMk continuous_const)
  have hb : Continuous b := f.continuous.comp (continuous_const.prodMk eS.symm.continuous)
  let A (w : InfinitePlace F) := w.Completionˣ
  let B (v : S) := (v.val.adicCompletion F)ˣ
  refine ⟨fun w ↦ ⟨a.comp (MonoidHom.mulSingle A w), ha.comp (continuous_mulSingle (A := A) w)⟩,
    fun v ↦ ⟨b.comp (MonoidHom.mulSingle B v), hb.comp (continuous_mulSingle (A := B) v)⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun g ↦ ?_⟩
  change c (q g) =
    (∏ w, a (Pi.mulSingle w (eArch (e g).1 w))) * ∏ v, b (Pi.mulSingle v (eS (e g).2 v))
  rw [← map_prod, ← map_prod, Finset.univ_prod_mulSingle, Finset.univ_prod_mulSingle]
  change c (q g) = f (eArch.symm (eArch (e g).1), 1) * f (1, eS.symm (eS (e g).2))
  rw [eArch.symm_apply_apply, eS.symm_apply_apply, ← map_mul]
  change c (q g) = c (q (e.symm (((e g).1, 1) * (1, (e g).2))))
  simp

/-- Paper: §3.1.2, p. 87. A tuple of local quasi-characters descends to a unique
quasi-character of J_{F,S} exactly when its product is trivial on every diagonal S-unit. -/
theorem existsUnique_sIdeleQuotientCharacter_iff
    (a : (w : InfinitePlace F) → QuasiCharacter w.Completionˣ)
    (b : (v : S) → QuasiCharacter (v.val.adicCompletion F)ˣ) :
    let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
    let eArch := ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)
    let eS := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
    let localProduct := fun g : (SAdeleRing F S)ˣ ↦
      (∏ w, a w (eArch (e g).1 w)) * ∏ v, b v (eS (e g).2 v)
    (∃! c : QuasiCharacter (SIdeleQuotient F S), ∀ g, c (QuotientGroup.mk g) = localProduct g) ↔
      ∀ u, localProduct (sUnitEmbedding F S u) = 1 := by
  intro e eArch eS localProduct
  constructor
  · rintro ⟨c, hc, _⟩ u
    have hq : (QuotientGroup.mk (sUnitEmbedding F S u) : SIdeleQuotient F S) = 1 :=
      (sIdeleQuotient_mk_eq_one F S _).2 ⟨u, rfl⟩
    exact (hc _).symm.trans ((congrArg c hq).trans (map_one c))
  · intro hu
    let χ : QuasiCharacter (SAdeleRing F S)ˣ :=
      { toFun := localProduct
        map_one' := by
          simp only [localProduct, map_one, Prod.fst_one, Prod.snd_one, Pi.one_apply,
            Finset.prod_const_one, mul_one]
        map_mul' := by
          intro g h
          simp only [localProduct, map_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
            Finset.prod_mul_distrib]
          exact mul_mul_mul_comm _ _ _ _
        continuous_toFun :=
          (continuous_finsetProd Finset.univ fun w _ ↦
            (a w).continuous.comp ((continuous_apply w).comp
              (eArch.continuous.comp (continuous_fst.comp e.continuous)))).mul
          (continuous_finsetProd Finset.univ fun v _ ↦
            (b v).continuous.comp ((continuous_apply v).comp
              (eS.continuous.comp (continuous_snd.comp e.continuous)))) }
    have hker : projectedDiagonal ≤ χ.toMonoidHom.ker := by
      rw [sProjectedDiagonal, MonoidHom.map_range]
      rintro _ ⟨u, rfl⟩
      exact hu u
    let c : QuasiCharacter (SIdeleQuotient F S) :=
      ⟨QuotientGroup.lift _ χ.toMonoidHom hker,
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr χ.continuous⟩
    refine ⟨c, fun _ ↦ rfl, fun d hd ↦ ContinuousMonoidHom.ext fun x ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact hd g

local notation "finiteNorm" => Units.map nnNormHom.toMonoidHom
local notation "infiniteNorm(" w ")" => (Units.map nnNormHom.toMonoidHom) ^ InfinitePlace.mult w

/-- Paper: Equation (3.1.2.2), p. 87. The finite-place surface is a cylinder for each
character of the local integer units. The section qⁿ ↦ π⁻ⁿ determines the exponent by c(π) = q⁻ˢ.
The companion analytic theorem uses the standard lifted cylinder coordinate. -/
theorem finitePlace_quasiCharacterParametrization (v : Primes(F)) (π : (v.adicCompletion F)ˣ)
    (hπ : ‖π.val‖ = (v.asIdeal.absNorm : ℝ)⁻¹) :
    let q : ℝ := v.asIdeal.absNorm
    let periods := AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I / (Real.log q : ℂ))
    ∃ e : QuasiCharacter (v.adicCompletion F)ˣ ≃ₜ
        ((ℂ ⧸ periods) × PontryaginDual (v.adicCompletionIntegers F)ˣ),
      ∀ c, (∀ s : ℂ, (e c).1 = QuotientAddGroup.mk s ↔ c π = (q : ℂ) ^ (-s)) ∧
        ∀ u, ((e c).2 u : ℂ) = c (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) := by
  let O := v.adicCompletionIntegers F
  have : CompactSpace O := compactSpace_adicCompletionIntegers v
  have : CompactSpace Oˣ := compactSpace_units_of_compactSpace O
  obtain ⟨split, hπ', hO⟩ := finitePlace_unitDecomposition v π hπ
  let f : (v.adicCompletion F)ˣ →ₜ* (Multiplicative ℤ × Oˣ) := ⟨split, split.continuous⟩
  let g : (Multiplicative ℤ × Oˣ) →ₜ* (v.adicCompletion F)ˣ := ⟨split.symm, split.symm.continuous⟩
  let transport : QuasiCharacter (v.adicCompletion F)ˣ ≃ₜ QuasiCharacter (Multiplicative ℤ × Oˣ) :=
    { toFun := fun c ↦ c.comp g
      invFun := fun c ↦ c.comp f
      left_inv := fun c ↦ ContinuousMonoidHom.ext fun x ↦ congrArg c (split.symm_apply_apply x)
      right_inv := fun c ↦ ContinuousMonoidHom.ext fun x ↦ congrArg c (split.apply_symm_apply x)
      continuous_toFun := g.continuous_comp_left
      continuous_invFun := f.continuous_comp_left }
  obtain ⟨chars, hchars⟩ := exists_cyclicProductCharacterHomeomorph (U := Oˣ)
  have hq : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨cylinder, hcyl⟩ := exists_complexPowerCylinder _ hq 1
  let e := (transport.trans chars).trans (cylinder.symm.prodCongr (Homeomorph.refl _))
  refine ⟨e, fun c ↦ ⟨fun s ↦ ?_, fun u ↦ ?_⟩⟩
  · have hval := (hchars (transport c)).1
    change _ = c (split.symm (Multiplicative.ofAdd 1, 1)) at hval
    rw [← hπ', split.symm_apply_apply] at hval
    change cylinder.symm (chars (transport c)).1 = _ ↔ _
    rw [cylinder.symm_apply_eq, ← Units.val_inj, hval, hcyl, Units.val_one, one_mul]
  · have hval := (hchars (transport c)).2 u
    change _ = c (split.symm (1, u)) at hval
    rw [← hO u, split.symm_apply_apply] at hval
    exact hval

/-- Paper: Equation (3.1.2.2), p. 87. At a finite place the locally defined complex
exponent is a chart for the normalized absolute value. -/
theorem finitePlace_hasNormTwistCharts (v : Primes(F)) :
    HasNormTwistCharts (finiteNorm : (v.adicCompletion F)ˣ →* ℝ≥0ˣ) := by
  let : ProperSpace (v.adicCompletion F) := properSpace_adicCompletion v
  let n : (v.adicCompletion F)ˣ →* ℝ≥0ˣ := Units.map nnNormHom.toMonoidHom
  have hp : IsProperMap (fun x ↦ (n x) ^ (1 : ℕ)) := isProperMap_units_nnNorm_pow 1 one_ne_zero
  simp only [pow_one] at hp
  apply hasNormTwistCharts_of_proper n hp
  let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  let u := Units.mk0 (π : v.adicCompletion F) hπ.ne_zero
  refine ⟨u, fun he ↦ hπ.val_lt_one.ne ?_⟩
  apply Valued.toNormedField.norm_eq_one_iff.mp
  exact congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) he

/-- The complex power of a continuous positive-real module is a quasi-character. -/
private def quasiCharacter_normPower {G : Type*} [CommGroup G] [TopologicalSpace G]
    (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) : QuasiCharacter G :=
  have hpos (g : G) : 0 < ((m g : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt _)
  { toFun := fun g ↦ (((m g : ℝ≥0) : ℝ) : ℂ) ^ s
    map_one' := by simp
    map_mul' := fun x y ↦ by
      rw [map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (hpos x).le (hpos y).le]
    continuous_toFun := (Complex.continuous_ofReal.comp
      (NNReal.continuous_coe.comp (Units.continuous_val.comp m.continuous))).cpow
      continuous_const (fun g ↦ Or.inl (hpos g)) }

/-- A unit of the local integer ring has valuation one in the completion. -/
private theorem finitePlace_integerUnit_valuation (v : Primes(F))
    (u : (v.adicCompletionIntegers F)ˣ) :
    Valued.v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u).val = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
    ⟨u.val.prop, u.inv.prop⟩

/-- Paper: Equation (3.1.2.2), p. 87. On each cylinder the inverse coordinate
map is a local analytic isomorphism in the standard lifted variable. -/
theorem finitePlace_quasiCharacterParametrization_analytic (v : Primes(F)) (π : (v.adicCompletion F)ˣ)
    (hπ : ‖π.val‖ = (v.asIdeal.absNorm : ℝ)⁻¹) (κ : PontryaginDual (v.adicCompletionIntegers F)ˣ) :
    letI := quasiCharacterChartedSpace _ (finitePlace_hasNormTwistCharts F v)
    let e := (finitePlace_quasiCharacterParametrization F v π hπ).choose
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ e.symm (QuotientAddGroup.mk s, κ)) := by
  let m : (v.adicCompletion F)ˣ →ₜ* ℝ≥0ˣ :=
    ⟨finiteNorm, continuous_nnNorm.units_map nnNormHom.toMonoidHom⟩
  let p := finitePlace_quasiCharacterParametrization F v π hπ
  let e := p.choose
  let c₀ := e.symm (QuotientAddGroup.mk 0, κ)
  have h₀ : e c₀ = (QuotientAddGroup.mk 0, κ) := e.apply_symm_apply _
  have hπ₀ : c₀ π = 1 := by
    have h := (p.choose_spec c₀).1 0
    simpa only [neg_zero, Complex.cpow_zero] using h.mp (congrArg Prod.fst h₀)
  have hκ (u : (v.adicCompletionIntegers F)ˣ) :
      (κ u : ℂ) = c₀ (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) := by
    have h := (p.choose_spec c₀).2 u
    change ((e c₀).2 u : ℂ) = _ at h
    rwa [h₀] at h
  apply quasiCharacter_cylinderComponent_isLocalDiffeomorph m.toMonoidHom
    (finitePlace_hasNormTwistCharts F v) c₀
  intro s g
  let d := c₀ * quasiCharacter_normPower m s
  suffices h : e.symm (QuotientAddGroup.mk s, κ) = d from
    DFunLike.congr_fun h g
  apply e.injective
  rw [e.apply_symm_apply]
  symm
  refine Prod.ext (((p.choose_spec d).1 s).mpr ?_) ?_
  · have hq : (1 : ℝ) < v.asIdeal.absNorm := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    change c₀ π * (‖π.val‖ : ℂ) ^ s = _
    rw [hπ₀, one_mul, hπ, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (zero_le_one.trans hq.le), Complex.cpow_neg]
  · ext1 u
    apply Circle.ext
    rw [(p.choose_spec d).2 u, hκ u]
    let x := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
    have hx : ‖x.val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
      (finitePlace_integerUnit_valuation F v u)
    change c₀ x * (‖x.val‖ : ℂ) ^ s = c₀ x
    rw [hx, Complex.ofReal_one, Complex.one_cpow, mul_one]

/-- Paper: Equation (3.1.2.3), p. 87. A continuous splitting of the normalized absolute
value identifies the surface with a complex plane for each character of the norm-one group.
Deviation: This statement allows any continuous homomorphic splitting. The positive real
section and its analytic coordinate maps are given below. -/
theorem infinitePlace_quasiCharacterParametrization (w : InfinitePlace F)
    (σ : ℝ≥0ˣ →ₜ* w.Completionˣ) (hσ : RightInverse σ (infiniteNorm(w))) :
    let n : w.Completionˣ →* ℝ≥0ˣ := infiniteNorm(w)
    ∃ e : QuasiCharacter w.Completionˣ ≃ₜ (ℂ × PontryaginDual n.ker), ∀ c,
      (∀ t : ℝ≥0ˣ, c (σ t) = (((t : ℝ≥0) : ℝ) : ℂ) ^ (e c).1) ∧
        ∀ u : n.ker, ((e c).2 u : ℂ) = c u.val := by
  let n : w.Completionˣ →* ℝ≥0ˣ := infiniteNorm(w)
  have hi := InfinitePlace.Completion.isometry_extensionEmbedding w
  let : ProperSpace w.Completion :=
    LipschitzWith.properSpace hi.isClosedEmbedding.isProperMap hi.lipschitzWith
  have hker (u : w.Completionˣ) : u ∈ n.ker ↔ ‖(u : w.Completion)‖ = 1 := by
    rw [MonoidHom.mem_ker, ← Units.val_inj, ← NNReal.coe_inj]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg _) w.mult_ne_zero
  let : CompactSpace n.ker := by
    apply isCompact_iff_compactSpace.mp
    apply Units.isEmbedding_val₀.isInducing.isCompact_iff.mpr
    have himage : Units.val '' (n.ker : Set w.Completionˣ) = Metric.sphere 0 1 := by
      ext x
      rw [mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact (hker u).mp hu
      · intro hx
        have hne : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
        exact ⟨Units.mk0 x hne, (hker _).mpr hx, rfl⟩
    rw [himage]
    exact isCompact_sphere _ _
  exact quasiCharacterParametrization_of_split n
    ((continuous_nnNorm.units_map nnNormHom.toMonoidHom).pow w.mult) σ hσ

/-- Paper: Equation (3.1.2.3), p. 87. At an infinite place the normalized absolute value
gives complex exponent charts. Its multiplicity is one at real places and two at complex places. -/
theorem infinitePlace_hasNormTwistCharts (w : InfinitePlace F) :
    HasNormTwistCharts (infiniteNorm(w) : w.Completionˣ →* ℝ≥0ˣ) := by
  have htwo : 1 < ‖(2 : w.Completion)‖ := by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) (2 : w.Completion), map_ofNat]
    norm_num
  let : NontriviallyNormedField w.Completion := ⟨⟨2, htwo⟩⟩
  let : ProperSpace w.Completion :=
    .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace w.Completion
  apply hasNormTwistCharts_of_proper _ (isProperMap_units_nnNorm_pow w.mult w.mult_ne_zero)
  let u := Units.mk0 (2 : w.Completion) (by rintro h; rw [h, norm_zero] at htwo; linarith)
  refine ⟨u, fun he ↦ ?_⟩
  have hv := congrArg (fun y : ℝ≥0ˣ ↦ ((y : ℝ≥0) : ℝ)) he
  change ‖(2 : w.Completion)‖ ^ w.mult = 1 at hv
  exact (one_lt_pow₀ htwo w.mult_ne_zero).ne' hv

/-- On a fixed norm-one fiber, changing the exponent multiplies the character
by the norm raised to the difference of exponents. -/
private theorem quasiCharacter_split_eq_mul {G : Type*} [CommGroup G] [TopologicalSpace G]
    (m : G →* ℝ≥0ˣ) (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m)
    (e : QuasiCharacter G ≃ₜ (ℂ × PontryaginDual m.ker))
    (he : ∀ c, (∀ t : ℝ≥0ˣ, c (σ t) = (((t : ℝ≥0) : ℝ) : ℂ) ^ (e c).1) ∧
      ∀ u : m.ker, ((e c).2 u : ℂ) = c u.val)
    (c d : QuasiCharacter G) (h : (e d).2 = (e c).2) (g : G) :
    d g = c g * (((m g : ℝ≥0) : ℝ) : ℂ) ^ ((e d).1 - (e c).1) := by
  let u : m.ker := ⟨g / σ (m g), by
    show m (g / σ (m g)) = 1
    rw [map_div, hσ, div_self']⟩
  have hval (b : QuasiCharacter G) : b g = ((e b).2 u : ℂ) * b (σ (m g)) := by
    rw [(he b).2, ← map_mul]
    exact congrArg b (div_mul_cancel g (σ (m g))).symm
  have hm : (((m g : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (m g).ne_zero)
  rw [hval d, hval c, h, (he d).1, (he c).1, mul_assoc, ← Complex.cpow_add _ _ hm,
    show (e c).1 + ((e d).1 - (e c).1) = (e d).1 by abel]

/-- Each inverse plane coordinate of a split character space is a family of norm twists. -/
private theorem quasiCharacter_split_isLocalDiffeomorph {G : Type*}
    [CommGroup G] [TopologicalSpace G] (m : G →* ℝ≥0ˣ) (hm : HasNormTwistCharts m)
    (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m) (e : QuasiCharacter G ≃ₜ (ℂ × PontryaginDual m.ker))
    (he : ∀ c, (∀ t : ℝ≥0ˣ, c (σ t) = (((t : ℝ≥0) : ℝ) : ℂ) ^ (e c).1) ∧
      ∀ u : m.ker, ((e c).2 u : ℂ) = c u.val) (κ : PontryaginDual m.ker) :
    letI := quasiCharacterChartedSpace m hm
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ e.symm (s, κ)) := by
  apply quasiCharacter_cylinderComponent_isLocalDiffeomorph m hm (e.symm (0, κ))
  intro s g
  have h := quasiCharacter_split_eq_mul m σ hσ e he (e.symm (0, κ)) (e.symm (s, κ))
    (by rw [e.apply_symm_apply, e.apply_symm_apply]) g
  simpa only [e.apply_symm_apply, sub_zero] using h

/-- Paper: Equation (3.1.2.3), p. 87. Evaluation on the positive real section, given by
t at a real place and √t at a complex place, determines the exponent. With the norm-one
character fixed, the inverse plane coordinate is a local analytic isomorphism. -/
theorem infinitePlace_positive_quasiCharacterParametrization (w : InfinitePlace F) :
    let n : w.Completionˣ →* ℝ≥0ˣ := infiniteNorm(w)
    letI := quasiCharacterChartedSpace n (infinitePlace_hasNormTwistCharts F w)
    ∃ e : QuasiCharacter w.Completionˣ ≃ₜ (ℂ × PontryaginDual n.ker),
      (∀ c, (∀ t : ℝ≥0ˣ, c (infinitePlaceRealPower F w (w.mult : ℝ)⁻¹ t) =
        (((t : ℝ≥0) : ℝ) : ℂ) ^ (e c).1) ∧ ∀ u : n.ker, ((e c).2 u : ℂ) = c u.val) ∧
      ∀ κ, IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ e.symm (s, κ)) := by
  let σ : ℝ≥0ˣ →ₜ* w.Completionˣ :=
    ⟨infinitePlaceRealPower F w (w.mult : ℝ)⁻¹, by
      apply Continuous.of_coeHom_comp
      apply (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.continuous_iff.mpr
      change Continuous (fun t : ℝ≥0ˣ ↦
        InfinitePlace.Completion.extensionEmbedding w
          (infinitePlaceRealPower F w (w.mult : ℝ)⁻¹ t).val)
      simp only [infinitePlaceRealPower_apply]
      exact Complex.continuous_ofReal.comp
        ((Real.continuous_rpow_const (by positivity : 0 ≤ (w.mult : ℝ)⁻¹)).comp
          (NNReal.continuous_coe.comp Units.continuous_val))⟩
  have hσ : RightInverse σ (infiniteNorm(w)) := by
    intro t
    change (finiteNorm (σ t)) ^ w.mult = t
    rw [← ideleClassNorm_ofCompletion F w]
    exact singlePlaceIdeleNormSection_rightInverse F w t
  obtain ⟨e, he⟩ := infinitePlace_quasiCharacterParametrization F w σ hσ
  exact ⟨e, he, quasiCharacter_split_isLocalDiffeomorph _
    (infinitePlace_hasNormTwistCharts F w) σ hσ e he⟩

/-- Paper: §3.1.2, p. 86. Equip the Hecke characters with the norm-twist atlas. -/
scoped instance heckeCharacterChartedSpace : ChartedSpace ℂ (HeckeCharacter (𝓞 F) F) :=
  quasiCharacterChartedSpace _ (ideleClass_hasNormTwistCharts F)

/-- Paper: Lemma 3.1.2.1, p. 88. Restriction to a finite completion is a local
complex analytic isomorphism in the norm-twist atlases. -/
theorem finitePlaceRestriction_isLocalDiffeomorph (v : Primes(F)) :
    letI := quasiCharacterChartedSpace _ (finitePlace_hasNormTwistCharts F v)
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (finitePlaceRestriction F v) := by
  let i : (v.adicCompletion F)ˣ →ₜ* IdeleClassGroup (𝓞 F) F :=
    ⟨IdeleClassGroup.ofAdicCompletion (𝓞 F) F v, continuous_ideleClass_ofAdicCompletion F v⟩
  exact quasiCharacter_comp_isLocalDiffeomorph (G := IdeleClassGroup (𝓞 F) F)
    (H := (v.adicCompletion F)ˣ) (ideleClassNorm F) finiteNorm i
    (fun x ↦ ideleClassNorm_ofAdicCompletion F v x) (ideleClass_hasNormTwistCharts F)
    (finitePlace_hasNormTwistCharts F v)

/-- Paper: Lemma 3.1.2.1, p. 88. Restriction to an infinite completion is a local
complex analytic isomorphism in the norm-twist atlases. -/
theorem infinitePlaceRestriction_isLocalDiffeomorph (w : InfinitePlace F) :
    letI := quasiCharacterChartedSpace _ (infinitePlace_hasNormTwistCharts F w)
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (infinitePlaceRestriction F w) := by
  let i : w.Completionˣ →ₜ* IdeleClassGroup (𝓞 F) F :=
    ⟨IdeleClassGroup.ofCompletion (𝓞 F) F w, continuous_ideleClass_ofCompletion F w⟩
  exact quasiCharacter_comp_isLocalDiffeomorph (G := IdeleClassGroup (𝓞 F) F)
    (H := w.Completionˣ) (ideleClassNorm F) (infiniteNorm(w)) i
    (fun x ↦ ideleClassNorm_ofCompletion F w x) (ideleClass_hasNormTwistCharts F)
    (infinitePlace_hasNormTwistCharts F w)

/-- Paper: Equation (3.1.2.5), p. 88. A continuous splitting of the S-idelic norm
identifies the surface with a complex plane for each character of its norm-one subgroup.
Evaluation along the splitting and restriction to the kernel determine the two coordinates.
The companion analytic theorem uses each inverse plane coordinate. -/
theorem sIdeleQuotient_quasiCharacterParametrization (σ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S)
    (hσ : RightInverse σ (sIdeleQuotientNorm F S)) :
    let n := sIdeleQuotientNorm F S
    ∃ e : QuasiCharacter (SIdeleQuotient F S) ≃ₜ (ℂ × PontryaginDual n.ker), ∀ c,
      (∀ t : ℝ≥0ˣ, c (σ t) = (((t : ℝ≥0) : ℝ) : ℂ) ^ (e c).1) ∧
        ∀ u : n.ker, ((e c).2 u : ℂ) = c u.val := by
  let n := sIdeleQuotientNorm F S
  have : LocallyCompactSpace (SAdeleRing F S)ˣ := (sIdeleGroup_description F S).2.2.1
  have hp : IsProperMap n := isProperMap_sIdeleQuotientNorm F S
  have : CompactSpace n.ker :=
    isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := 1)))
  exact quasiCharacterParametrization_of_split (G := SIdeleQuotient F S) n hp.continuous σ hσ

/-- Paper: Equation (3.1.2.5), p. 88. The S-idelic module gives complex exponent
charts on the space of quasi-characters of J_{F,S}. -/
theorem sIdeleQuotient_hasNormTwistCharts :
    HasNormTwistCharts (G := SIdeleQuotient F S) (sIdeleQuotientNorm F S) := by
  obtain ⟨σ, hσ⟩ := sIdeleQuotientNorm_exists_section F S
  obtain ⟨t, ht⟩ := exists_ne (1 : ℝ≥0ˣ)
  exact hasNormTwistCharts_of_proper _ (isProperMap_sIdeleQuotientNorm F S)
    ⟨σ t, (hσ t).trans_ne ht⟩

/-- Paper: Equation (3.1.2.5), p. 88. Each inverse plane coordinate of the
split S-idelic parametrization is a local analytic isomorphism. -/
theorem sIdeleQuotient_quasiCharacterParametrization_analytic (σ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S)
    (hσ : RightInverse σ (sIdeleQuotientNorm F S)) (κ : PontryaginDual (sIdeleQuotientNorm F S).ker) :
    letI := quasiCharacterChartedSpace (G := SIdeleQuotient F S) _ (sIdeleQuotient_hasNormTwistCharts F S)
    let e := (sIdeleQuotient_quasiCharacterParametrization F S σ hσ).choose
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ e.symm (s, κ)) := by
  let p := sIdeleQuotient_quasiCharacterParametrization F S σ hσ
  exact quasiCharacter_split_isLocalDiffeomorph _
    (sIdeleQuotient_hasNormTwistCharts F S) σ hσ p.choose p.choose_spec κ

local notation "LocalIntegers(" v ")" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "LocalUnits(" v ")" => (HeightOneSpectrum.adicCompletionIntegers F v)ˣ

open scoped NumberField.AdeleRing in
/-- Send a family of local integer units to its idele class, with all infinite
coordinates equal to one. -/
private def finiteIntegerUnitInsertion : (∀ v : Primes(F), LocalUnits(v)) →ₜ* IdeleClassGroup (𝓞 F) F :=
  let f : (∀ v : Primes(F), LocalIntegers(v)) →* AdeleRing (𝓞 F) F :=
    (1 : _ →* InfiniteAdeleRing F).prod
      { toFun := RestrictedProduct.structureMap (fun v : Primes(F) => v.adicCompletion F)
          (fun v => (LocalIntegers(v) : Set (v.adicCompletion F))) Filter.cofinite
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  ⟨(QuotientGroup.mk' _).comp ((Units.map f).comp
    (ContinuousMulEquiv.piUnits.symm : (∀ v : Primes(F), LocalUnits(v)) ≃ₜ* _).toMonoidHom),
    QuotientGroup.continuous_mk.comp
      ((continuous_const.prodMk RestrictedProduct.isEmbedding_structureMap.continuous).units_map f
        |>.comp (ContinuousMulEquiv.piUnits.symm : (∀ v : Primes(F), LocalUnits(v)) ≃ₜ* _).continuous)⟩

/-- On a family supported at one finite place, the product insertion agrees with
Mathlib's insertion at that place. -/
private theorem finiteIntegerUnitInsertion_mulSingle (v : Primes(F)) (u : LocalUnits(v)) :
    letI := Classical.decEq (Primes(F))
    finiteIntegerUnitInsertion F (Pi.mulSingle v u) =
      IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (LocalIntegers(v)).subtype.toMonoidHom u) := by
  let _ := Classical.decEq (Primes(F))
  apply congrArg (QuotientGroup.mk : IdeleGroup (𝓞 F) F → IdeleClassGroup (𝓞 F) F)
  apply Units.ext
  refine Prod.ext rfl ?_
  apply RestrictedProduct.ext
  intro w
  change (((Pi.mulSingle v u : ∀ w : Primes(F), LocalUnits(w)) w).val : w.adicCompletion F) =
    RestrictedProduct.mulSingle (fun w : Primes(F) => LocalIntegers(w)) v
      (u.val : v.adicCompletion F) w
  rcases eq_or_ne w v with rfl | hw
  · rw [Pi.mulSingle_eq_same]
    exact (RestrictedProduct.mulSingle_eq_same _ _ _).symm
  · rw [Pi.mulSingle_eq_of_ne hw]
    exact (RestrictedProduct.mulSingle_eq_of_ne _ _ hw).symm

/-- Paper: Equation (3.1.2.6), p. 88. The global quasi-characters trivial on the
local integer units at every finite place outside S form an open set. -/
theorem isOpen_unramifiedOutside :
    IsOpen {c : HeckeCharacter (𝓞 F) F | ∀ v ∉ S, c.IsUnramifiedAt v} := by
  classical
  have (v : Primes(F)) : CompactSpace (LocalUnits(v)) := by
    have := compactSpace_adicCompletionIntegers (K := F) v
    exact compactSpace_units_of_compactSpace _
  let cut : (∀ v : Primes(F), LocalUnits(v)) →ₜ* (∀ v : Primes(F), LocalUnits(v)) :=
    ⟨{ toFun := fun u v => if v ∈ S then 1 else u v
       map_one' := by
         funext v
         simp
       map_mul' := fun u w => by
         funext v
         by_cases hv : v ∈ S <;> simp [hv] },
      continuous_pi fun v => by
        by_cases hv : v ∈ S
        · simpa only [hv, ite_true] using continuous_const
        · simpa only [hv, ite_false] using continuous_apply v⟩
  let i := (finiteIntegerUnitInsertion F).comp cut
  have hl (c : HeckeCharacter (𝓞 F) F) (v : Primes(F)) :
      c.IsUnramifiedAt v ↔
        ∀ u : LocalUnits(v), c (finiteIntegerUnitInsertion F (Pi.mulSingle v u)) = 1 := by
    simp only [HeckeCharacter.isUnramifiedAt_iff, finiteIntegerUnitInsertion_mulSingle]
    refine forall_congr' fun u => ?_
    change c.restrict v ↑(Units.map (LocalIntegers(v)).subtype.toMonoidHom u) = 1 ↔ _
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
    rfl
  have hsingle (v : Primes(F)) (u : LocalUnits(v)) :
      cut (Pi.mulSingle v u) = if v ∈ S then 1 else (Pi.mulSingle v u : ∀ w : Primes(F), LocalUnits(w)) := by
    funext w
    change (if w ∈ S then 1 else (Pi.mulSingle v u : ∀ w : Primes(F), LocalUnits(w)) w) = _
    rcases eq_or_ne w v with rfl | h
    · by_cases hv : w ∈ S <;> simp [hv]
    · by_cases hv : v ∈ S <;> simp [hv, Pi.mulSingle_eq_of_ne h]
  have hset : {c : HeckeCharacter (𝓞 F) F | ∀ v ∉ S, c.IsUnramifiedAt v} =
      (fun c => c.comp i) ⁻¹' {1} := by
    ext c
    change (∀ v ∉ S, c.IsUnramifiedAt v) ↔ c.comp i = 1
    simp only [hl]
    constructor
    · intro hc
      ext1 u
      change c (i u) = 1
      -- Finite products of the single-coordinate families converge to the full family.
      have hp : HasProd (fun v => Pi.mulSingle v (u v)) u := by
        refine Pi.hasProd.mpr fun w => ?_
        convert hasProd_ite_eq w (u w) using 1
        funext v
        rcases eq_or_ne v w with rfl | hv
        · simp
        · simp [hv]
      have hmap := hp.map (c.comp i) (c.comp i).continuous
      refine hmap.unique (hasProd_one.congr_fun fun v => ?_)
      change c (finiteIntegerUnitInsertion F (cut (Pi.mulSingle v (u v)))) = 1
      rw [hsingle]
      by_cases hv : v ∈ S
      · simp [hv]
      · simpa [hv] using hc v hv (u v)
    · intro hc v hv u
      have h := DFunLike.congr_fun hc (Pi.mulSingle v u)
      change c (finiteIntegerUnitInsertion F (cut (Pi.mulSingle v u))) = 1 at h
      simpa [hsingle, hv] using h
  rw [hset]
  exact isOpen_singleton_one_complex.preimage i.continuous_comp_left

/-- Paper: Equation (3.1.2.6), p. 88. The open subspace Ω_S(C_F) consists of the
Hecke characters unramified at every finite place outside S. -/
def unramifiedOutside : TopologicalSpace.Opens (HeckeCharacter (𝓞 F) F) :=
  ⟨{c | ∀ v ∉ S, c.IsUnramifiedAt v}, isOpen_unramifiedOutside F S⟩

/-- Paper: Equation (3.1.2.6), p. 88. Membership in Ω_S is equivalent to triviality
of the continuous local restrictions on all integer units outside S. -/
theorem mem_unramifiedOutside_iff (c : HeckeCharacter (𝓞 F) F) :
    c ∈ unramifiedOutside F S ↔ ∀ v ∉ S, ∀ u : (v.adicCompletionIntegers F)ˣ,
      finitePlaceRestriction F v c (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) = 1 := by
  change (∀ v ∉ S, c.IsUnramifiedAt v) ↔ _
  simp only [HeckeCharacter.isUnramifiedAt_iff]
  refine forall_congr' fun v => imp_congr_right fun _ => forall_congr' fun u => ?_
  change c.restrict v ↑(Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) = 1 ↔ _
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  rfl

/-- Paper: Equation (3.1.2.6), p. 88. The open locus of characters unramified outside
S is also closed in the space of Hecke characters. -/
theorem isClosed_unramifiedOutside :
    IsClosed (unramifiedOutside F S : Set (HeckeCharacter (𝓞 F) F)) := by
  have h : (unramifiedOutside F S : Set (HeckeCharacter (𝓞 F) F)) =
      ⋂ v : Primes(F), ⋂ (_ : v ∉ S), ⋂ u : LocalUnits(v),
        {c | finitePlaceRestriction F v c
          (Units.map (LocalIntegers(v)).subtype.toMonoidHom u) = 1} := by
    ext c
    rw [Set.mem_iInter]
    change c ∈ unramifiedOutside F S ↔ _
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using mem_unramifiedOutside_iff F S c
  rw [h]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun u ↦ ?_
  let x := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
    (Units.map (LocalIntegers(v)).subtype.toMonoidHom u)
  change IsClosed ((fun c : HeckeCharacter (𝓞 F) F ↦ c x) ⁻¹' {1})
  exact isClosed_singleton.preimage (continuous_eval_const x)

/-- Paper: Equations (3.1.2.7)–(3.1.2.8), p. 89. Insert an S-idele into the full idele
group by multiplying its single-coordinate insertions over S, including all infinite places. -/
def sIdeleInsertion : (SAdeleRing F S)ˣ →* IdeleGroup (𝓞 F) F :=
  (∏ w : InfinitePlace F, (IdeleGroup.ofCompletion (𝓞 F) F w).comp
    (Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom)) *
  ∏ v : S, (IdeleGroup.ofAdicCompletion (𝓞 F) F v.val).comp
    (Units.map ((Pi.evalRingHom _ v).comp (RingHom.snd _ _)).toMonoidHom)

/-- Paper: Equation (3.1.2.8), p. 89. The inserted idele has the given components in S
and component one at every finite place outside S. -/
theorem sIdeleInsertion_apply (g : (SAdeleRing F S)ˣ) :
    (sIdeleInsertion F S g).val.1 = g.val.1 ∧
    (∀ v : S, (sIdeleInsertion F S g).val.2 v.val = g.val.2 v) ∧
    ∀ v ∉ S, (sIdeleInsertion F S g).val.2 v = 1 := by
  classical
  have hfinite (v : Primes(F)) :
      (sIdeleInsertion F S g).val.2 v =
        ∏ u : S, (FiniteAdeleRing.ofAdicCompletion F u.val (g.val.2 u)) v := by
    let eval : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
      RestrictedProduct.evalRingHom _ v
    change eval (sIdeleInsertion F S g).val.2 =
      ∏ u : S, eval (FiniteAdeleRing.ofAdicCompletion F u.val (g.val.2 u))
    rw [← map_prod]
    apply congrArg eval
    simp [sIdeleInsertion, MonoidHom.finsetProd_apply, AdeleRing, Prod.snd_prod]
  refine ⟨?_, ?_, ?_⟩
  · simp [sIdeleInsertion, MonoidHom.finsetProd_apply, AdeleRing, Prod.fst_prod,
      InfiniteAdeleRing.ofCompletion]
    exact Finset.univ_prod_mulSingle g.val.1
  · intro v
    rw [hfinite, Finset.prod_eq_single_of_mem v (Finset.mem_univ v)]
    · exact RestrictedProduct.mulSingle_eq_same _ _ _
    · intro u _ huv
      have h : v.val ≠ u.val := fun h => huv (Subtype.ext h.symm)
      exact RestrictedProduct.mulSingle_eq_of_ne _ _ h
  · intro v hv
    rw [hfinite]
    apply Finset.prod_eq_one
    intro u _
    have h : v ≠ u.val := fun h => hv (h ▸ u.property)
    exact RestrictedProduct.mulSingle_eq_of_ne _ _ h

/-- The global norm of the idele extended by one equals the product of the norms in S. -/
theorem ideleNorm_sIdeleInsertion (g : (SAdeleRing F S)ˣ) :
    ideleNorm F (sIdeleInsertion F S g) = sIdeleNorm F S g := by
  classical
  let a := sIdeleInsertion F S g
  obtain ⟨harch, hin, hout⟩ := sIdeleInsertion_apply F S g
  have hS : (fun v : Primes(F) ↦ ‖a.val.2 v‖).mulSupport ⊆ (S : Set (Primes(F))) := by
    intro v hv
    by_contra h
    exact hv ((congrArg norm (hout v h)).trans norm_one)
  let ev : ((SAdeleRing F S)ˣ →* ℝ≥0ˣ) →* ℝ := NNReal.toRealHom.toMonoidHom.comp
    ((Units.coeHom ℝ≥0).comp (MonoidHom.eval g))
  apply Units.ext
  apply NNReal.coe_injective
  change ((ideleNorm F a : ℝ≥0) : ℝ) = ev (sIdeleNorm F S)
  rw [((ideleNorm_spec F).1 a).2, finprod_eq_prod_of_mulSupport_subset _ hS,
    ← Finset.prod_coe_sort S (fun v ↦ ‖a.val.2 v‖)]
  change (∏ w : InfinitePlace F, ‖(sIdeleInsertion F S g).val.1 w‖ ^ w.mult) *
    (∏ v : S, ‖(sIdeleInsertion F S g).val.2 v.val‖) = _
  simp_rw [harch, hin]
  simp only [sIdeleNorm, map_mul, map_prod]
  rfl

/-- Paper: Equation (3.1.2.7), p. 89. Extension by one is a closed topological embedding. -/
theorem isClosedEmbedding_sIdeleInsertion : IsClosedEmbedding (sIdeleInsertion F S) := by
  let : T2Space (IdeleGroup (𝓞 F) F) := (ideleGroup_topology F).1
  let j := sIdeleInsertion F S
  let p := Units.map (adeleProjection F S).toMonoidHom
  have hp : Continuous p := by
    apply Continuous.units_map
    exact continuous_fst.prodMk (continuous_pi fun v ↦
      (RestrictedProduct.continuous_eval v.val).comp continuous_snd)
  have hleft : LeftInverse p j := by
    intro g
    apply Units.ext
    exact Prod.ext (sIdeleInsertion_apply F S g).1 (funext (sIdeleInsertion_apply F S g).2.1)
  have hval : Continuous (fun g ↦ (j g).val) := by
    apply Continuous.prodMk
    · exact (continuous_fst.comp Units.continuous_val).congr fun g ↦
        (sIdeleInsertion_apply F S g).1.symm
    · apply continuous_restrictedProduct_of_uniform
      · intro v
        by_cases hv : v ∈ S
        · exact ((continuous_apply (⟨v, hv⟩ : S)).comp
            (continuous_snd.comp Units.continuous_val)).congr fun g ↦
              ((sIdeleInsertion_apply F S g).2.1 ⟨v, hv⟩).symm
        · exact continuous_const.congr fun g ↦ ((sIdeleInsertion_apply F S g).2.2 v hv).symm
      · filter_upwards [S.eventually_cofinite_notMem] with v hv g
        change (sIdeleInsertion F S g).val.2 v ∈ v.adicCompletionIntegers F
        rw [(sIdeleInsertion_apply F S g).2.2 v hv]
        exact (v.adicCompletionIntegers F).one_mem
  apply hleft.isClosedEmbedding hp
  refine Units.continuous_iff.mpr ⟨hval, (hval.comp continuous_inv).congr fun g ↦ ?_⟩
  exact congrArg Units.val (map_inv j g)

local notation "pullbackS(" c ")" => MonoidHom.comp (ContinuousMonoidHom.toMonoidHom c)
  (MonoidHom.comp (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)) (sIdeleInsertion F S))

/-- An unramified character on an idele integral outside S depends only on the S-coordinates. -/
private theorem sIdeleRestriction_agrees_on_projection (c : unramifiedOutside F S)
    (g : (integralAdelesOutside F S)ˣ) :
    c.val (QuotientGroup.mk (Units.map (integralAdelesOutside F S).subtype.toMonoidHom g)) =
      c.val (QuotientGroup.mk (sIdeleInsertion F S (Units.map
        ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom g))) := by
  classical
  let i := (integralAdelesOutside F S).subtype
  let a := Units.map i.toMonoidHom g
  let s := Units.map ((adeleProjection F S).comp i).toMonoidHom g
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  let localEval (v : Primes(F)) (hv : v ∉ S) : integralAdelesOutside F S →+* LocalIntegers(v) :=
    (((RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _)).comp i).codRestrict _
      (fun x => by
        have hx := x.property
        simp only [integralAdelesOutside, Subring.mem_iInf] at hx
        exact hx v hv)
  let outsideUnits (v : Primes(F)) : LocalUnits(v) :=
    if hv : v ∈ S then 1 else Units.map (localEval v hv).toMonoidHom g
  -- Continuity extends triviality on the single-coordinate factors to the whole family.
  have hb : c.val (finiteIntegerUnitInsertion F outsideUnits) = 1 := by
    let χ := c.val.comp (finiteIntegerUnitInsertion F)
    have hp : HasProd (fun v => Pi.mulSingle v (outsideUnits v)) outsideUnits := by
      refine Pi.hasProd.mpr fun w => ?_
      convert hasProd_pi_single w (outsideUnits w) using 1
      funext v
      rcases eq_or_ne v w with rfl | hv
      · simp
      · simp [hv, hv.symm]
    refine (hp.map χ χ.continuous).unique (hasProd_one.congr_fun fun v => ?_)
    change c.val (finiteIntegerUnitInsertion F (Pi.mulSingle v (outsideUnits v))) = 1
    by_cases hv : v ∈ S
    · simp [outsideUnits, hv]
    · rw [finiteIntegerUnitInsertion_mulSingle]
      have hc : ∀ v ∉ S, c.val.IsUnramifiedAt v := c.property
      have h := (hc v hv).restrict_apply_unit_eq_one (outsideUnits v)
      change c.val.restrict v ↑(Units.map (LocalIntegers(v)).subtype.toMonoidHom (outsideUnits v)) = 1 at h
      rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe] at h
      exact h
  have hfactor : q a = q (sIdeleInsertion F S s) * finiteIntegerUnitInsertion F outsideUnits := by
    change q a = q (sIdeleInsertion F S s) * q _
    rw [← map_mul]
    apply congrArg q
    apply Units.ext
    obtain ⟨hinf, hin, hout⟩ := sIdeleInsertion_apply F S s
    refine Prod.ext ?_ ?_
    · change a.val.1 = (sIdeleInsertion F S s).val.1 * 1
      rw [mul_one, hinf]
      rfl
    · apply RestrictedProduct.ext
      intro v
      change a.val.2 v =
        (sIdeleInsertion F S s).val.2 v * ((outsideUnits v).val : v.adicCompletion F)
      by_cases hv : v ∈ S
      · rw [hin ⟨v, hv⟩]
        change a.val.2 v = a.val.2 v * ((outsideUnits v).val : v.adicCompletion F)
        simp [outsideUnits, hv]
      · rw [hout v hv, one_mul]
        dsimp [outsideUnits]
        rw [dite_eq_right hv]
        rfl
  change c.val (q a) = c.val (q (sIdeleInsertion F S s))
  rw [hfactor, map_mul, hb, mul_one]

/-- Paper: Equation (3.1.2.9), p. 89. For a character unramified outside S, pullback
along insertion kills the projected diagonal S-units. -/
theorem sIdeleRestriction_descent (c : unramifiedOutside F S) :
    projectedDiagonal ≤ (pullbackS(c.val)).ker := by
  classical
  rw [sProjectedDiagonal, MonoidHom.map_range]
  rintro _ ⟨u, rfl⟩
  let g := Units.map (integralAdeleDiagonal F S).toMonoidHom u
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  have ha : q (Units.map (integralAdelesOutside F S).subtype.toMonoidHom g) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      ⟨Units.map ((S : Set (Primes(F))).integer F).val.toRingHom.toMonoidHom u, Units.ext rfl⟩
  have h := sIdeleRestriction_agrees_on_projection F S c g
  change c.val (q (Units.map (integralAdelesOutside F S).subtype.toMonoidHom g)) = _ at h
  rw [ha, map_one] at h
  exact h.symm

/-- Paper: Equation (3.1.2.9), p. 89. The S-local restriction is the quotient lift of
the pullback from idele classes. Its domain carries the open subspace topology. -/
def sIdeleRestriction (c : unramifiedOutside F S) : QuasiCharacter (SIdeleQuotient F S) :=
  ⟨QuotientGroup.lift _ (pullbackS(c.val)) (sIdeleRestriction_descent F S c),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (c.val.continuous.comp (QuotientGroup.continuous_mk.comp
        (isClosedEmbedding_sIdeleInsertion F S).continuous))⟩

/-- Paper: Equation (3.1.2.9), p. 89. On an S-idele representative, the restriction
evaluates the original character on the class of the inserted idele. -/
theorem sIdeleRestriction_mk (c : unramifiedOutside F S) (g : (SAdeleRing F S)ˣ) :
    sIdeleRestriction F S c (QuotientGroup.mk g) = c.val (QuotientGroup.mk (sIdeleInsertion F S g)) :=
  rfl

/-- Paper: Lemma 3.1.2.2, p. 89. Every quasi-character of J_{F,S} extends to an
idele class character unramified outside S. -/
theorem sIdeleRestriction_surjective : Surjective (sIdeleRestriction F S) := by
  classical
  intro χ
  let A := integralAdelesOutside F S
  let p := Units.map ((adeleProjection F S).comp A.subtype).toMonoidHom
  obtain ⟨j, hj, _, hjmk⟩ := sIdeleClassGroup_openEmbedding F S
  let πc : SIdeleClassGroup F S →ₜ* SIdeleQuotient F S :=
    ⟨sIdeleClassGroupProjection F S, (sIdeleClassGroup_projection F S).continuous⟩
  let ψ : QuasiCharacter (SIdeleClassGroup F S) := χ.comp πc
  obtain ⟨C, hC⟩ := exists_complexCharacter_extension_of_isOpenEmbedding
    (G := SIdeleClassGroup F S) (H := IdeleClassGroup (𝓞 F) F) j hj ψ
  have hvalue (u : Aˣ) :
      C (QuotientGroup.mk (Units.map A.subtype.toMonoidHom u)) = χ (QuotientGroup.mk (p u)) := by
    rw [← hjmk]
    exact (hC (QuotientGroup.mk u)).trans (congrArg χ (sIdeleClassGroupProjection_mk F S u))
  -- Lift any family of ideles whose coordinates are integral off S, including its inverses.
  have hlift {B : Type _} [Group B] (f : B →* IdeleGroup (𝓞 F) F)
      (hf : ∀ b v, v ∉ S → (f b).val.2 v ∈ v.adicCompletionIntegers F) (b : B) :
      ∃ u : Aˣ, Units.map A.subtype.toMonoidHom u = f b := by
    let φ : B →* A := ((Units.coeHom _).comp f).codRestrict A.toSubmonoid (by
      intro b
      change (f b).val ∈ integralAdelesOutside F S
      simp only [integralAdelesOutside, Subring.mem_iInf]
      intro v hv
      exact hf b v hv)
    exact ⟨φ.toHomUnits b, Units.ext rfl⟩
  have hunram : C ∈ unramifiedOutside F S := by
    apply (mem_unramifiedOutside_iff F S C).mpr
    intro v hv x
    let f := (IdeleGroup.ofAdicCompletion (𝓞 F) F v).comp
      (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom)
    have hfin (b) (w : Primes(F)) (hw : w ≠ v) : (f b).val.2 w = 1 :=
      RestrictedProduct.mulSingle_eq_of_ne _ _ hw
    obtain ⟨u, hu⟩ := hlift f (fun b w _ ↦ by
      by_cases hw : w = v
      · subst w
        change RestrictedProduct.mulSingle _ v (b.val : v.adicCompletion F) v ∈ _
        rw [RestrictedProduct.mulSingle_eq_same]
        exact b.val.property
      · rw [hfin _ w hw]
        exact one_mem _) x
    have hpu : p u = 1 := by
      change Units.map (adeleProjection F S).toMonoidHom (Units.map A.subtype.toMonoidHom u) = 1
      rw [hu]
      apply Units.ext
      exact Prod.ext rfl (funext fun w ↦ hfin x w.val (fun h ↦ hv (h ▸ w.property)))
    change C (QuotientGroup.mk (f x)) = 1
    rw [← hu, hvalue, hpu, QuotientGroup.mk_one]
    exact χ.map_one
  refine ⟨⟨C, hunram⟩, ?_⟩
  ext1 y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rw [sIdeleRestriction_mk]
  obtain ⟨u, hu⟩ := hlift (sIdeleInsertion F S) (fun b v hv ↦ by
    rw [(sIdeleInsertion_apply F S b).2.2 v hv]
    exact one_mem _) g
  have hpu : p u = g := by
    change Units.map (adeleProjection F S).toMonoidHom (Units.map A.subtype.toMonoidHom u) = g
    rw [hu]
    apply Units.ext
    exact Prod.ext (sIdeleInsertion_apply F S g).1 (funext (sIdeleInsertion_apply F S g).2.1)
  change C (QuotientGroup.mk (sIdeleInsertion F S g)) = _
  rw [← hu, hvalue, hpu]

/-- A norm twist restricts to the twist by the same exponent on the S-idelic quotient. -/
private theorem sIdeleRestriction_twist_apply (c y : unramifiedOutside F S) (z : ℂ)
    (h : ∀ t : IdeleClassGroup (𝓞 F) F, y.val t = c.val t *
      (((ideleClassNorm F t : ℝ≥0) : ℝ) : ℂ) ^ z) (x : SIdeleQuotient F S) :
    sIdeleRestriction F S y x = sIdeleRestriction F S c x *
      (((sIdeleQuotientNorm F S x : ℝ≥0) : ℝ) : ℂ) ^ z := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change y.val (QuotientGroup.mk (sIdeleInsertion F S g)) =
    c.val (QuotientGroup.mk (sIdeleInsertion F S g)) * (((sIdeleNorm F S g : ℝ≥0) : ℝ) : ℂ) ^ z
  rw [← ideleNorm_sIdeleInsertion]
  exact h (QuotientGroup.mk (sIdeleInsertion F S g))

/-- Paper: Lemma 3.1.2.2, p. 89. Restriction from the open unramified locus to the
S-idelic character surface is a local complex analytic isomorphism. -/
theorem sIdeleRestriction_isLocalDiffeomorph :
    letI := quasiCharacterChartedSpace (G := SIdeleQuotient F S) _ (sIdeleQuotient_hasNormTwistCharts F S)
    IsLocalDiffeomorph (M := unramifiedOutside F S) (N := QuasiCharacter (SIdeleQuotient F S))
      𝓘(ℂ) 𝓘(ℂ) ω (sIdeleRestriction F S) := by
  exact isLocalDiffeomorph_of_open_normTwists (G := IdeleClassGroup (𝓞 F) F) (H := SIdeleQuotient F S)
    (ideleClassNorm F) (sIdeleQuotientNorm F S) (ideleClass_hasNormTwistCharts F)
    (sIdeleQuotient_hasNormTwistCharts F S) (unramifiedOutside F S) (sIdeleRestriction F S)
    (sIdeleRestriction_twist_apply F S)

section SIdelePicard

open scoped NumberField.AdeleRing WithZero

local notation "PicS" => CommRing.Pic (Set.integer (S : Set (Primes(F))) F)
local notation "outsideInclusion" =>
  Units.map (RingHom.toMonoidHom (Subring.subtype (integralAdelesOutside F S)))

private theorem ideleFiniteValuation_ne_zero (g : IdeleGroup (𝓞 F) F) (v : Primes(F)) :
    Valued.v (g.val.2 v) ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr ((AdeleRing.isUnit_iff.mp g.isUnit).2.1 v)

private theorem ideleExponent_eq_zero_iff (g : IdeleGroup (𝓞 F) F) (v : Primes(F)) :
    ideleExponent F g v = 0 ↔ Valued.v (g.val.2 v) = 1 := by
  rw [ideleExponent, neg_eq_zero, ← WithZero.exp_eq_one,
    WithZero.exp_log (ideleFiniteValuation_ne_zero F g v)]

/-- The finite orders form a divisor, and multiplication of ideles adds these orders. -/
private def ideleDivisor : IdeleGroup (𝓞 F) F →* Multiplicative (Primes(F) →₀ ℤ) where
  toFun g := Multiplicative.ofAdd
    (Finsupp.ofSupportFinite (ideleExponent F g) (eventually_ideleExponent_eq_zero F g))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext v
    change ideleExponent F 1 v = 0
    exact (ideleExponent_eq_zero_iff F 1 v).mpr (map_one _)
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    ext v
    change -WithZero.log (Valued.v (g.val.2 v * h.val.2 v)) =
      -WithZero.log (Valued.v (g.val.2 v)) + -WithZero.log (Valued.v (h.val.2 v))
    rw [map_mul, WithZero.log_mul (ideleFiniteValuation_ne_zero F g v)
      (ideleFiniteValuation_ne_zero F h v), neg_add]

private theorem ideleExponent_principal (a : Fˣ) (v : Primes(F)) :
    ideleExponent F (IdeleGroup.unitEmbedding (𝓞 F) F a) v =
      -WithZero.log (v.valuation F (a : F)) := by
  change -WithZero.log (Valued.v ((a : F) : v.adicCompletion F)) = _
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

/-- Integral units outside S are exactly the ideles with trivial orders there. -/
private theorem ideleExponent_outside_eq_zero_iff (g : IdeleGroup (𝓞 F) F) :
    (∀ v ∉ S, ideleExponent F g v = 0) ↔
      ∃ u : (integralAdelesOutside F S)ˣ, outsideInclusion u = g := by
  simp_rw [ideleExponent_eq_zero_iff]
  constructor
  · intro hg
    have hinv (v : Primes(F)) (hv : v ∉ S) : Valued.v (g.inv.2 v) = 1 := by
      have h := congrArg (fun a : AdeleRing (𝓞 F) F ↦ Valued.v (a.2 v)) g.val_inv
      change Valued.v (g.val.2 v * g.inv.2 v) = Valued.v (1 : v.adicCompletion F) at h
      rwa [map_mul, hg v hv, one_mul, map_one] at h
    have h (a : AdeleRing (𝓞 F) F)
        (ha : ∀ v ∉ S, Valued.v (a.2 v) = 1) : a ∈ integralAdelesOutside F S := by
      simp only [integralAdelesOutside, Subring.mem_iInf]
      exact fun v hv ↦ (ha v hv).le
    let u : (integralAdelesOutside F S)ˣ :=
      ⟨⟨g.val, h _ hg⟩, ⟨g.inv, h _ hinv⟩, Subtype.ext g.val_inv, Subtype.ext g.inv_val⟩
    exact ⟨u, Units.ext rfl⟩
  · rintro ⟨u, rfl⟩ v hv
    let ev := (RestrictedProduct.evalRingHom (fun w : Primes(F) ↦ w.adicCompletion F) v).comp
      (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    let z := Units.map ev.toMonoidHom (outsideInclusion u)
    change Valued.v z.val = 1
    apply (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one (a := z)).mp
    have hm (a : integralAdelesOutside F S) : a.val.2 v ∈ LocalIntegers(v) := by
      have h := a.property
      simp only [integralAdelesOutside, Subring.mem_iInf] at h
      exact h v hv
    exact ⟨hm u.val, hm u.inv⟩

/-- The outside divisor class map is surjective by the finite presentation in Appendix A. -/
private theorem ideleDivisor_pic_surjective :
    Surjective ((CommRing.Pic.mapAlgebra (𝓞 F) ((S : Set (Primes(F))).integer F)).comp
      ((divisorPic F).comp (ideleDivisor F))) := by
  classical
  let C := CommRing.Pic.mapAlgebra (𝓞 F) ((S : Set (Primes(F))).integer F)
  obtain ⟨⟨T, hST, hT⟩, hfinite, _, _⟩ := picard_uniformization F S
  let D := T \ S
  obtain ⟨e, he⟩ := hfinite T hST hT
  -- Realize the local classes in the finite presentation by an idele supported on D.
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective z
  choose x hx using fun v : D ↦ QuotientGroup.mk_surjective (x₀ v)
  have hxy : (fun v : D ↦ QuotientGroup.mk (x v)) = x₀ := funext hx
  rw [← hxy, he]
  let eArch := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
    ((v : D) → v.val.adicCompletion F)
  let eD := ContinuousMulEquiv.piUnits (M := fun v : D ↦ v.val.adicCompletion F)
  let t := eArch.symm (1, eD.symm x)
  let g := sIdeleInsertion F D t
  let n := (ideleDivisor F g).toAdd
  have hout (v : Primes(F)) (hv : v ∉ D) : n v = 0 := by
    change ideleExponent F g v = 0
    apply (ideleExponent_eq_zero_iff F g v).mpr
    rw [(sIdeleInsertion_apply F D t).2.2 v hv, map_one]
  have hin (v : D) : n v.val = -WithZero.log (Valued.v (x v).val) := by
    change -WithZero.log (Valued.v (g.val.2 v.val)) = _
    rw [(sIdeleInsertion_apply F D t).2.1 v]
    rfl
  have hn : n.support ⊆ D := fun v hv ↦
    by_contra fun hvD ↦ (Finsupp.mem_support_iff.mp hv) (hout v hvD)
  refine ⟨g, ?_⟩
  change C (divisorPic F (Multiplicative.ofAdd n)) = C _
  apply congrArg C
  change n.prod _ = _
  rw [Finsupp.prod_of_support_subset n hn _ (fun _ _ ↦ zpow_zero _),
    ← Finset.prod_coe_sort D]
  apply Finset.prod_congr rfl
  intro v _
  rw [hin v]
  rfl

/-- The idele class quotient by the open S-idele class subgroup is the S-Picard group. -/
private theorem exists_sIdelePicardQuotient (j : SIdeleClassGroup F S →* IdeleClassGroup (𝓞 F) F)
    (hj : IsOpenEmbedding j)
    (hjmk : ∀ u : (integralAdelesOutside F S)ˣ, j (QuotientGroup.mk u) =
      QuotientGroup.mk (outsideInclusion u)) :
    letI : TopologicalSpace PicS := ⊥
    ∃ p : IdeleClassGroup (𝓞 F) F →ₜ* PicS,
      Surjective p ∧ p.toMonoidHom.ker = j.range ∧
      ∀ g : IdeleGroup (𝓞 F) F, p (QuotientGroup.mk g) =
        CommRing.Pic.mapAlgebra (𝓞 F) ((S : Set (Primes(F))).integer F)
          (divisorPic F (ideleDivisor F g)) := by
  let C := CommRing.Pic.mapAlgebra (𝓞 F) ((S : Set (Primes(F))).integer F)
  let P := IdeleGroup.principalSubgroup (𝓞 F) F
  let q := QuotientGroup.mk' P
  let d := IdeleGroup.unitEmbedding (𝓞 F) F
  let b := C.comp ((divisorPic F).comp (ideleDivisor F))
  have hprincipal : P ≤ b.ker := by
    rintro _ ⟨a, rfl⟩
    apply (sInteger_divisorPic_eq_one_iff F S _).mpr
    exact ⟨a, fun v _ ↦ ideleExponent_principal F a v⟩
  let p := QuotientGroup.lift P b hprincipal
  have hp (g : IdeleGroup (𝓞 F) F) : p (q g) = C (divisorPic F (ideleDivisor F g)) := rfl
  have hsurj : Surjective p := fun c ↦
    let ⟨g, hg⟩ := ideleDivisor_pic_surjective F S c
    ⟨q g, hg⟩
  have hker : p.ker = j.range := by
    apply le_antisymm
    · intro z hz
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      change p (q g) = 1 at hz
      rw [hp] at hz
      obtain ⟨a, ha⟩ := (sInteger_divisorPic_eq_one_iff F S _).mp hz
      -- Divide by the principal idele with the same orders outside S.
      let x := g / d a
      have hx (v : Primes(F)) (hv : v ∉ S) : ideleExponent F x v = 0 := by
        have hm := congrArg (fun n : Multiplicative (Primes(F) →₀ ℤ) ↦ n.toAdd v)
          (map_div (ideleDivisor F) g (d a))
        change ideleExponent F x v =
          ideleExponent F g v - ideleExponent F (d a) v at hm
        rw [hm, ideleExponent_principal F a v]
        exact sub_eq_zero.mpr (ha v hv)
      obtain ⟨u, hu⟩ := (ideleExponent_outside_eq_zero_iff F S x).mp hx
      refine ⟨QuotientGroup.mk u, ?_⟩
      rw [hjmk u, hu]
      change q (g / d a) = q g
      have hda : q (d a) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
      rw [map_div, hda, div_one]
    · rintro _ ⟨z, rfl⟩
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
      change p (j (QuotientGroup.mk u)) = 1
      rw [hjmk u, show (QuotientGroup.mk (outsideInclusion u) : IdeleClassGroup (𝓞 F) F) =
        q (outsideInclusion u) from rfl, hp]
      apply (sInteger_divisorPic_eq_one_iff F S _).mpr
      refine ⟨1, fun v hv ↦ ?_⟩
      have h := (ideleExponent_outside_eq_zero_iff F S _).mpr ⟨u, rfl⟩ v hv
      change ideleExponent F (outsideInclusion u) v = -WithZero.log (v.valuation F (↑(1 : Fˣ)))
      simpa only [Units.val_one, map_one, WithZero.log_one, neg_zero] using h
  let : TopologicalSpace PicS := ⊥
  let : DiscreteTopology PicS := ⟨rfl⟩
  have hcont : Continuous p := by
    apply continuous_of_continuousAt_one p
    refine (continuousAt_const (y := (1 : PicS))).congr_of_eventuallyEq ?_
    filter_upwards [hj.isOpen_range.mem_nhds (show (1 : IdeleClassGroup (𝓞 F) F) ∈
      Set.range j from ⟨1, map_one j⟩)] with z hz
    change z ∈ p.ker
    rwa [hker]
  exact ⟨⟨p, hcont⟩, hsurj, hker, hp⟩

/-- Restricting an unramified character agrees with restricting to S-idele classes
and then projecting away the outside units. -/
private theorem sIdeleRestriction_on_classes (c : unramifiedOutside F S)
    (j : SIdeleClassGroup F S →* IdeleClassGroup (𝓞 F) F)
    (hjmk : ∀ u : (integralAdelesOutside F S)ˣ, j (QuotientGroup.mk u) =
      QuotientGroup.mk (outsideInclusion u)) (z : SIdeleClassGroup F S) :
    c.val (j z) = sIdeleRestriction F S c (sIdeleClassGroupProjection F S z) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
  rw [hjmk, sIdeleClassGroupProjection_mk, sIdeleRestriction_mk]
  exact sIdeleRestriction_agrees_on_projection F S c u

/-- The characters in a single restriction fiber are the chosen lift times
the characters of the quotient by the S-idele classes. -/
private theorem exists_sIdeleRestriction_fiber_equiv (c₀ : unramifiedOutside F S)
    (j : SIdeleClassGroup F S →* IdeleClassGroup (𝓞 F) F)
    (hjmk : ∀ u : (integralAdelesOutside F S)ˣ, j (QuotientGroup.mk u) =
      QuotientGroup.mk (outsideInclusion u)) :
    letI : TopologicalSpace PicS := ⊥
    ∀ (p : IdeleClassGroup (𝓞 F) F →ₜ* PicS), Surjective p → p.toMonoidHom.ker = j.range →
      ∃ b : PontryaginDual PicS ≃ {c // sIdeleRestriction F S c = sIdeleRestriction F S c₀},
        ∀ χ t, (b χ).val.val t = c₀.val t * (χ (p t) : ℂ) := by
  classical
  let : TopologicalSpace PicS := ⊥
  let : DiscreteTopology PicS := ⟨rfl⟩
  let : Finite PicS := (sIdeleClassGroup_finiteness F S).2.2.2.2.2
  intro p hp hker
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 F) F)
  have hkill (g : IdeleGroup (𝓞 F) F) (hg : ∀ v ∉ S, ideleExponent F g v = 0) :
      p (q g) = 1 := by
    obtain ⟨u, rfl⟩ := (ideleExponent_outside_eq_zero_iff F S g).mp hg
    change p.toMonoidHom (QuotientGroup.mk (outsideInclusion u)) = 1
    rw [← hjmk]
    change j (QuotientGroup.mk u) ∈ p.toMonoidHom.ker
    rw [hker]
    exact ⟨_, rfl⟩
  have hlocal (v : Primes(F)) (u : LocalUnits(v)) :
      p (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (LocalIntegers(v)).subtype.toMonoidHom u)) = 1 := by
    let x := Units.map (LocalIntegers(v)).subtype.toMonoidHom u
    apply hkill (IdeleGroup.ofAdicCompletion (𝓞 F) F v x)
    intro w _
    apply (ideleExponent_eq_zero_iff F _ w).mpr
    change Valued.v (RestrictedProduct.mulSingle (fun w : Primes(F) ↦ LocalIntegers(w)) v x.val w) = 1
    rcases eq_or_ne w v with rfl | hw
    · rw [RestrictedProduct.mulSingle_eq_same]
      exact finitePlace_integerUnit_valuation F _ u
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw, map_one]
  have hinsert (g : (SAdeleRing F S)ˣ) : p (q (sIdeleInsertion F S g)) = 1 := by
    apply hkill
    intro v hv
    apply (ideleExponent_eq_zero_iff F _ v).mpr
    rw [(sIdeleInsertion_apply F S g).2.2 v hv, map_one]
  let coeCircle : Circle →ₜ* ℂ := ⟨Circle.coeHom, continuous_subtype_val⟩
  let lift (χ : PontryaginDual PicS) : unramifiedOutside F S :=
    ⟨c₀.val * coeCircle.comp (χ.comp p), (mem_unramifiedOutside_iff F S _).mpr fun v hv u ↦ by
      let x := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (LocalIntegers(v)).subtype.toMonoidHom u)
      change c₀.val x * (χ (p x) : ℂ) = 1
      have hc := (mem_unramifiedOutside_iff F S c₀.val).mp c₀.property v hv u
      change c₀.val x = 1 at hc
      rw [hc, hlocal v u, map_one, Circle.coe_one, one_mul]⟩
  have hlift (χ : PontryaginDual PicS) (t : IdeleClassGroup (𝓞 F) F) :
      (lift χ).val t = c₀.val t * (χ (p t) : ℂ) := rfl
  let b (χ : PontryaginDual PicS) :
      {c // sIdeleRestriction F S c = sIdeleRestriction F S c₀} :=
    ⟨lift χ, ContinuousMonoidHom.ext fun x ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [sIdeleRestriction_mk, sIdeleRestriction_mk, hlift]
      change c₀.val (q (sIdeleInsertion F S g)) * (χ (p (q (sIdeleInsertion F S g))) : ℂ) = _
      rw [hinsert, map_one, Circle.coe_one, mul_one]
      rfl⟩
  refine ⟨Equiv.ofBijective b ⟨?_, ?_⟩, hlift⟩
  · intro χ ψ heq
    ext1 k
    obtain ⟨t, rfl⟩ := hp k
    apply Circle.ext
    have ht := congrArg (fun c : {c // sIdeleRestriction F S c = sIdeleRestriction F S c₀} ↦
      c.val.val t) heq
    change (lift χ).val t = (lift ψ).val t at ht
    rw [hlift, hlift] at ht
    exact mul_left_cancel₀ ((Group.isUnit t).map c₀.val).ne_zero ht
  · intro c
    let d := c.val.val * c₀.val.comp (ContinuousMonoidHom.inv (IdeleClassGroup (𝓞 F) F))
    have hd (t : IdeleClassGroup (𝓞 F) F) : d t = c.val.val t / c₀.val t := by
      change c.val.val t * c₀.val t⁻¹ = _
      rw [map_inv, div_eq_mul_inv]
    have hle : p.toMonoidHom.ker ≤ d.toMonoidHom.ker := by
      rw [hker]
      rintro _ ⟨z, rfl⟩
      change d (j z) = 1
      rw [hd, sIdeleRestriction_on_classes F S c.val j hjmk z,
        sIdeleRestriction_on_classes F S c₀ j hjmk z, c.property]
      exact div_self ((Group.isUnit _).map (sIdeleRestriction F S c₀)).ne_zero
    let k := QuotientGroup.quotientKerEquivOfSurjective p.toMonoidHom hp
    let χ₀ := (QuotientGroup.lift _ d.toMonoidHom hle).comp k.symm.toMonoidHom
    let χ₁ : QuasiCharacter PicS := ⟨χ₀, continuous_of_discreteTopology⟩
    obtain ⟨χ, hχ⟩ := quasiCharacter_lifts_to_circle χ₁
    refine ⟨χ, Subtype.ext (Subtype.ext (ContinuousMonoidHom.ext fun t ↦ ?_))⟩
    have ht : (χ (p t) : ℂ) = d t := by
      refine (DFunLike.congr_fun hχ (p t)).trans ?_
      change QuotientGroup.lift _ d.toMonoidHom hle (k.symm (k (QuotientGroup.mk t))) = d t
      rw [k.symm_apply_apply]
      rfl
    change (lift χ).val t = c.val.val t
    rw [hlift, ht, hd, mul_comm, div_mul_cancel₀ _ ((Group.isUnit t).map c₀.val).ne_zero]

/-- Norm twisting preserves the unramified condition because finite local integer
units have norm one. -/
private def twistUnramifiedOutside (c : unramifiedOutside F S) (s : ℂ) :
    unramifiedOutside F S :=
  ⟨c.val * quasiCharacter_normPower (continuousIdeleClassNorm F) s,
    (mem_unramifiedOutside_iff F S _).mpr fun v hv u ↦ by
      let x := Units.map (LocalIntegers(v)).subtype.toMonoidHom u
      let t := IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x
      have hx : ‖x.val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
        (finitePlace_integerUnit_valuation F v u)
      have hc := (mem_unramifiedOutside_iff F S c.val).mp c.property v hv u
      change c.val t = 1 at hc
      change c.val t * (((ideleClassNorm F t : ℝ≥0) : ℝ) : ℂ) ^ s = 1
      rw [hc, ideleClassNorm_ofAdicCompletion F v x]
      change 1 * (‖x.val‖ : ℂ) ^ s = 1
      rw [hx, Complex.ofReal_one, Complex.one_cpow, one_mul]⟩

private theorem twistUnramifiedOutside_restrict (c : unramifiedOutside F S) (s : ℂ)
    (x : SIdeleQuotient F S) :
    sIdeleRestriction F S (twistUnramifiedOutside F S c s) x = sIdeleRestriction F S c x *
      (((sIdeleQuotientNorm F S x : ℝ≥0) : ℝ) : ℂ) ^ s :=
  sIdeleRestriction_twist_apply F S c _ s (fun _ ↦ rfl) x

private theorem twistUnramifiedOutside_cancel (c : unramifiedOutside F S) (s : ℂ) :
    twistUnramifiedOutside F S (twistUnramifiedOutside F S c s) (-s) = c := by
  apply Subtype.ext
  ext1 t
  let r := (((ideleClassNorm F t : ℝ≥0) : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (ideleClassNorm F t).ne_zero)
  change c.val t * r ^ s * r ^ (-s) = c.val t
  rw [mul_assoc, ← Complex.cpow_add _ _ hr, add_neg_cancel, Complex.cpow_zero, mul_one]

/-- A split S-idelic component is a plane, with origin at the chosen character. -/
private theorem exists_sIdeleQuotient_component_plane (c : QuasiCharacter (SIdeleQuotient F S)) :
    ∃ a : ℂ ≃ₜ ↥(connectedComponent c),
      ∀ s x, (a s).val x = c x * (((sIdeleQuotientNorm F S x : ℝ≥0) : ℝ) : ℂ) ^ s := by
  let m := sIdeleQuotientNorm F S
  let σ := sIdeleQuotientNormSection F S
  have hσ := sIdeleQuotientNormSection_rightInverse F S
  have : CompactSpace m.ker := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  obtain ⟨e, he⟩ := sIdeleQuotient_quasiCharacterParametrization F S σ hσ
  let a := (e c).1
  let κ := (e c).2
  have hcomp (d : QuasiCharacter (SIdeleQuotient F S)) : d ∈ connectedComponent c ↔ (e d).2 = κ := by
    have h : d ∈ connectedComponent c ↔ e d ∈ connectedComponent (e c) :=
      ⟨fun hd ↦ e.continuous.mapsTo_connectedComponent c hd, fun hd ↦ by
        simpa only [e.symm_apply_apply] using e.symm.continuous.mapsTo_connectedComponent (e c) hd⟩
    rw [h, show e c = (a, κ) from rfl, connectedComponent_prod,
      PreconnectedSpace.connectedComponent_eq_univ,
      connectedComponent_eq_singleton]
    simp
  let t (s : ℂ) := e.symm (a + s, κ)
  have ht (s : ℂ) : e (t s) = (a + s, κ) := e.apply_symm_apply _
  have htκ (s : ℂ) : (e (t s)).2 = (e c).2 := by rw [ht]
  have htU (s : ℂ) : t s ∈ connectedComponent c := (hcomp _).mpr (htκ s)
  let A : ℂ ≃ₜ ↥(connectedComponent c) :=
    { toFun := fun s ↦ ⟨t s, htU s⟩
      invFun := fun d ↦ (e d.val).1 - a
      left_inv s := by
        change (e (t s)).1 - a = s
        rw [ht, add_sub_cancel_left]
      right_inv d := by
        apply Subtype.ext
        apply e.injective
        change e (t ((e d.val).1 - a)) = e d.val
        rw [ht]
        refine Prod.ext ?_ ((hcomp _).mp d.property).symm
        change a + ((e d.val).1 - a) = _
        abel
      continuous_toFun := (e.symm.continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_const)).subtype_mk _
      continuous_invFun := ((continuous_fst.comp e.continuous).comp
        continuous_subtype_val).sub continuous_const }
  refine ⟨A, fun s x ↦ ?_⟩
  have h := quasiCharacter_split_eq_mul m σ hσ e he c (t s) (htκ s) x
  change t s x = _
  simpa only [ht, a, add_sub_cancel_left] using h

/-- Paper: Alternative proof of Lemma 3.1.2.2, p. 89. Restriction evenly covers each target component.
Choosing a lift labels the sheets by characters of the S-ideal class group, acting
on the lift by evaluation on the ideal class of an idele. -/
theorem sIdeleRestriction_componentCover (c₀ : unramifiedOutside F S) :
    let A := (S : Set (Primes(F))).integer F
    letI : TopologicalSpace (CommRing.Pic A) := ⊥
    let f := sIdeleRestriction F S
    let U := connectedComponent (f c₀)
    ∃ e : (U × PontryaginDual (CommRing.Pic A)) ≃ₜ (f ⁻¹' U),
      (∀ p, f (e p).val = p.1.val) ∧ ∀ χ (g : IdeleGroup (𝓞 F) F),
        let n := Finsupp.ofSupportFinite (ideleExponent F g) (eventually_ideleExponent_eq_zero F g)
        let idealClass := CommRing.Pic.mapAlgebra (𝓞 F) A (divisorPic F (Multiplicative.ofAdd n))
        (e (⟨f c₀, mem_connectedComponent⟩, χ)).val.val (QuotientGroup.mk g) =
          c₀.val (QuotientGroup.mk g) * (χ idealClass : ℂ) := by
  classical
  let : TopologicalSpace PicS := ⊥
  let : DiscreteTopology PicS := ⟨rfl⟩
  let : Finite PicS := (sIdeleClassGroup_finiteness F S).2.2.2.2.2
  let f := sIdeleRestriction F S
  let U := connectedComponent (f c₀)
  let V := f ⁻¹' U
  obtain ⟨j, hj, _, hjmk⟩ := sIdeleClassGroup_openEmbedding F S
  obtain ⟨p, hp, hker, hpic⟩ := exists_sIdelePicardQuotient F S j hj hjmk
  obtain ⟨b, hb⟩ := exists_sIdeleRestriction_fiber_equiv F S c₀ j hjmk p hp hker
  obtain ⟨a, ha⟩ := exists_sIdeleQuotient_component_plane F S (f c₀)
  have ha₀ : a 0 = (⟨f c₀, mem_connectedComponent⟩ : U) := by
    apply Subtype.ext
    ext1 x
    simp only [ha, Complex.cpow_zero, mul_one]
  let lift (s : ℂ) (χ : PontryaginDual PicS) := twistUnramifiedOutside F S (b χ).val s
  have hlift (s : ℂ) (χ : PontryaginDual PicS) : f (lift s χ) = (a s).val := by
    ext1 x
    change sIdeleRestriction F S (twistUnramifiedOutside F S (b χ).val s) x = _
    rw [twistUnramifiedOutside_restrict, (b χ).property, ha]
  let E (r : ℂ × PontryaginDual PicS) : V :=
    ⟨lift r.1 r.2, by
      change f (lift r.1 r.2) ∈ U
      rw [hlift]
      exact (a r.1).property⟩
  have hinj : Injective E := by
    rintro ⟨s, χ⟩ ⟨t, ψ⟩ he
    have h := congrArg (fun z : V ↦ f z.val) he
    change f (lift s χ) = f (lift t ψ) at h
    rw [hlift, hlift] at h
    have hst := a.injective (Subtype.ext h)
    subst t
    refine Prod.ext rfl (b.injective (Subtype.ext ?_))
    have h := congrArg (fun z : V ↦ twistUnramifiedOutside F S z.val (-s)) he
    change twistUnramifiedOutside F S (lift s χ) (-s) =
      twistUnramifiedOutside F S (lift s ψ) (-s) at h
    simpa only [lift, twistUnramifiedOutside_cancel] using h
  have hsurj : Surjective E := by
    intro c
    obtain ⟨s, hs⟩ := a.surjective (⟨f c.val, c.property⟩ : U)
    -- Undo the target exponent to return to the fiber labeled by the Picard dual.
    let d := twistUnramifiedOutside F S c.val (-s)
    have hd : f d = f c₀ := by
      ext1 x
      have hx : f c.val x = (a s).val x :=
        congrArg (fun y : U ↦ y.val x) hs.symm
      change sIdeleRestriction F S (twistUnramifiedOutside F S c.val (-s)) x = _
      rw [twistUnramifiedOutside_restrict, hx, ha, mul_assoc, ← Complex.cpow_add _ _
        (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (sIdeleQuotientNorm F S x).ne_zero)),
        add_neg_cancel, Complex.cpow_zero, mul_one]
    obtain ⟨χ, hχ⟩ := b.surjective ⟨d, hd⟩
    refine ⟨(s, χ), Subtype.ext ?_⟩
    change twistUnramifiedOutside F S (b χ).val s = c.val
    rw [congrArg Subtype.val hχ]
    change twistUnramifiedOutside F S (twistUnramifiedOutside F S c.val (-s)) s = c.val
    simpa only [neg_neg] using twistUnramifiedOutside_cancel F S c.val (-s)
  let := quasiCharacterChartedSpace (ideleClassNorm F) (ideleClass_hasNormTwistCharts F)
  -- The label type is discrete, and on every sheet the twist is a local diffeomorphism.
  have hlocal (χ : PontryaginDual PicS) :
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun s : ℂ ↦ (lift s χ).val) :=
    quasiCharacter_cylinderComponent_isLocalDiffeomorph _ (ideleClass_hasNormTwistCharts F)
      (b χ).val.val _ (fun _ _ ↦ rfl)
  have hcont : Continuous E := continuous_prod_of_discrete_right.mpr fun χ ↦
    ((hlocal χ).contMDiff.continuous.subtype_mk _).subtype_mk _
  have hopen : IsOpenMap E := isOpenMap_prod_of_discrete_right.mpr fun χ ↦
    ((hlocal χ).isOpenMap.subtype_mk _).subtype_mk _
  let e := (a.symm.prodCongr (Homeomorph.refl _)).trans
    ((Equiv.ofBijective E ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen)
  refine ⟨e, fun r ↦ ?_, fun χ g ↦ ?_⟩
  · change f (lift (a.symm r.1) r.2) = r.1.val
    rw [hlift, a.apply_symm_apply]
  · have hzero : a.symm (⟨f c₀, mem_connectedComponent⟩ : U) = 0 := a.symm_apply_eq.mpr ha₀.symm
    change (lift (a.symm (⟨f c₀, mem_connectedComponent⟩ : U)) χ).val (QuotientGroup.mk g) = _
    rw [hzero]
    change (b χ).val.val (QuotientGroup.mk g) *
      (((ideleClassNorm F (QuotientGroup.mk g) : ℝ≥0) : ℝ) : ℂ) ^ (0 : ℂ) = _
    rw [Complex.cpow_zero, mul_one, hb, hpic]
    rfl

end SIdelePicard

/-- Paper: §3.1.2.3, p. 89. As S varies, the open loci of characters unramified
outside S cover the entire space of Hecke characters. -/
theorem iUnion_unramifiedOutside :
    (⋃ T : Finset (Primes(F)), (unramifiedOutside F T : Set (HeckeCharacter (𝓞 F) F))) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro c
  have (v : Primes(F)) : CompactSpace (LocalUnits(v)) := by
    have := compactSpace_adicCompletionIntegers (K := F) v
    exact compactSpace_units_of_compactSpace _
  obtain ⟨T, hT⟩ := exists_finset_complexCharacter_eq_one (c.comp (finiteIntegerUnitInsertion F))
  refine Set.mem_iUnion.mpr ⟨T, (mem_unramifiedOutside_iff F T c).mpr ?_⟩
  intro v hv u
  change c (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
    (Units.map (LocalIntegers(v)).subtype.toMonoidHom u)) = 1
  rw [← finiteIntegerUnitInsertion_mulSingle]
  apply hT (Pi.mulSingle v u)
  intro w hw
  have hwv : w ≠ v := fun he ↦ hv (he ▸ hw)
  exact Pi.mulSingle_eq_of_ne hwv _

open scoped RestrictedProduct in
/-- Paper: §3.1.2, p. 86. The value of a global character is the product of its local
values on an idele. Only finitely many finite-place factors differ from one. -/
theorem heckeCharacter_eq_prod_restrictions (c : HeckeCharacter (𝓞 F) F)
    (g : IdeleGroup (𝓞 F) F) :
    let a := fun w : InfinitePlace F => infinitePlaceRestriction F w c
      (Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom g)
    let b := fun v : Primes(F) => finitePlaceRestriction F v c
      (Units.map ((RestrictedProduct.evalRingHom (fun w : Primes(F) => w.adicCompletion F) v).comp
        (RingHom.snd _ _)).toMonoidHom g)
    b.HasFiniteMulSupport ∧ c (QuotientGroup.mk g) = (∏ w, a w) * ∏ᶠ v, b v := by
  classical
  let A (v : Primes(F)) := (v.adicCompletionIntegers F).units
  let X := (w : InfinitePlace F) → w.Completionˣ
  let Y := Πʳ v : Primes(F), [(v.adicCompletion F)ˣ, A v]
  obtain ⟨e, he⟩ := (ideleGroup_topology F).2.2.2.1
  let q : IdeleGroup (𝓞 F) F →ₜ* IdeleClassGroup (𝓞 F) F :=
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let d := (c.comp q).comp (e.symm : (X × Y) →ₜ* IdeleGroup (𝓞 F) F)
  let d₁ := d.comp (ContinuousMonoidHom.inl X Y)
  let d₂ := d.comp (ContinuousMonoidHom.inr X Y)
  let a (w : InfinitePlace F) := infinitePlaceRestriction F w c ((e g).1 w)
  let b (v : Primes(F)) := finitePlaceRestriction F v c ((e g).2 v)
  have harch (w : InfinitePlace F) (u : w.Completionˣ) :
      e (IdeleGroup.ofCompletion (𝓞 F) F w u) = (Pi.mulSingle w u, 1) := by
    refine Prod.ext (funext fun j ↦ Units.ext ?_) ?_
    · rw [(he _).1 j]
      change Pi.mulSingle (M := fun t : InfinitePlace F ↦ t.Completion) w u.val j =
        (Pi.mulSingle (M := fun t : InfinitePlace F ↦ t.Completionˣ) w u j).val
      by_cases hj : j = w
      · subst j
        simp
      · simp [Pi.mulSingle_eq_of_ne hj]
    · apply RestrictedProduct.ext
      exact fun j ↦ Units.ext ((he _).2 j)
  have hfin (v : Primes(F)) (u : (v.adicCompletion F)ˣ) :
      e (IdeleGroup.ofAdicCompletion (𝓞 F) F v u) = (1, RestrictedProduct.mulSingle A v u) := by
    refine Prod.ext (funext fun j ↦ Units.ext ((he _).1 j)) ?_
    apply RestrictedProduct.ext
    intro j
    apply Units.ext
    rw [(he _).2 j]
    change Pi.mulSingle (M := fun t : Primes(F) ↦ t.adicCompletion F) v u.val j =
      (Pi.mulSingle (M := fun t : Primes(F) ↦ (t.adicCompletion F)ˣ) v u j).val
    by_cases hj : j = v
    · subst j
      simp
    · simp [Pi.mulSingle_eq_of_ne hj]
  have h₁ (w : InfinitePlace F) : d₁ (Pi.mulSingle w ((e g).1 w)) = a w := by
    change c (q (e.symm (Pi.mulSingle w ((e g).1 w), 1))) = _
    rw [← harch, e.symm_apply_apply]
    rfl
  have h₂ (v : Primes(F)) : d₂ (RestrictedProduct.mulSingle A v ((e g).2 v)) = b v := by
    change c (q (e.symm (1, RestrictedProduct.mulSingle A v ((e g).2 v)))) = _
    rw [← hfin, e.symm_apply_apply]
    rfl
  -- An idele is integral almost everywhere, and the character is unramified outside a finite set.
  have hc : c ∈ ⋃ T : Finset (Primes(F)), (unramifiedOutside F T : Set _) := by
    rw [iUnion_unramifiedOutside F]
    trivial
  obtain ⟨T, hT⟩ := Set.mem_iUnion.mp hc
  have hsupport : b.HasFiniteMulSupport := by
    apply Filter.eventually_cofinite.mp
    filter_upwards [T.eventually_cofinite_notMem, (e g).2.property] with v hv hu
    let u := (v.adicCompletionIntegers F).toSubmonoid.unitsEquivUnitsType ⟨(e g).2 v, hu⟩
    exact (mem_unramifiedOutside_iff F T c).mp hT v hv u
  have hp := (hasProd_restrictedProduct_mulSingle A (e g).2).map d₂ d₂.continuous
  have hprod : HasProd b (d₂ (e g).2) := hp.congr_fun fun v ↦ (h₂ v).symm
  have hA (w : InfinitePlace F) : (e g).1 w =
      Units.map ((Pi.evalRingHom _ w).comp (RingHom.fst _ _)).toMonoidHom g := Units.ext ((he g).1 w)
  have hB (v : Primes(F)) : (e g).2 v =
      Units.map ((RestrictedProduct.evalRingHom (fun w : Primes(F) ↦ w.adicCompletion F) v).comp
        (RingHom.snd _ _)).toMonoidHom g := Units.ext ((he g).2 v)
  dsimp only
  simp_rw [← hA, ← hB]
  refine ⟨hsupport, ?_⟩
  change c (q g) = (∏ w, a w) * ∏ᶠ v, b v
  have ht : (∏' v, b v) = ∏ᶠ v, b v := tprod_eq_finprod hsupport
  rw [← ht, hprod.tprod_eq]
  have hinf : d₁ (e g).1 = ∏ w, a w := by
    conv_lhs => rw [← Finset.univ_prod_mulSingle (e g).1, map_prod]
    exact Finset.prod_congr rfl fun w _ ↦ h₁ w
  rw [← hinf]
  change c (q g) = d ((e g).1, 1) * d (1, (e g).2)
  rw [← map_mul]
  change c (q g) = c (q (e.symm ((e g).1 * 1, 1 * (e g).2)))
  rw [mul_one, one_mul, Prod.mk.eta, e.symm_apply_apply]

end Ideles

end RiemannMasullo
