module

public import RiemannMasullo.Ch04_ThetaZSpaces.Sec4
public import RiemannMasullo.AppB_AnalyticNT.Sec2

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.TensorProduct.GeneratingSeminorms
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Basic
import RiemannMasullo.Ch07_PeriodicSchauderBases.Sec4
import RiemannMasullo.ForMathlib.Analysis.LocallyConvex.Completion

/-! # Relative chart seminorms and restrictions

Masullo, §6.1, pp. 293–297. -/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set Topology UniformSpace
open scoped NNReal

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] uniformContinuousConstSMul_of_continuousConstSMul

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Jₛ" => SIdeleQuotient F S
local notation "mₛ" => continuousSIdeleQuotientNorm F S
local notation "Ω" => PontryaginDual (sIdeleQuotientNorm F S).ker
local notation "tests" => SchwartzBruhat (Multiplicative (SAdeleRing F S))

local notation "chart(" B ")" => Completion (InductiveTensor (SchwartzBruhat Ω) (SchwartzBergman B))

local notation "surjₛ" => (sIdeleQuotientNormSection_rightInverse F S).surjective
local notation "modₛ" => (show IsModulation mₛ from
  ⟨isProperMap_sIdeleQuotientNorm F S, (surjₛ).exists.mp (exists_ne (1 : ℝ≥0ˣ))⟩)
local notation "coord(" B ", " ho ", " hc ", " hn ")" =>
  (existsUnique_relativeCauchyRealization mₛ modₛ surjₛ B ho hc hn).exists.choose

variable (τ : ℝ≥0ˣ →ₜ* SIdeleQuotient F S) (hτ : RightInverse τ (sIdeleQuotientNorm F S))

local notation "liftχ(" ω ")" => (existsUnique_sLocalNormSectionCharacter τ hτ (ω)).exists.choose

local notation "finiteUnits" => (v : S) →
  (Submonoid.ofClass (HeightOneSpectrum.adicCompletionIntegers F v.val)).units

/-- The idèle class of a finite unit has norm one. -/
theorem sFiniteUnitIdele_norm_one (u : finiteUnits) :
    sIdeleQuotientNorm F S (QuotientGroup.mk (sFiniteUnitIdele u)) = 1 := by
  rw [sIdeleQuotientNorm_mk]
  apply Units.ext
  simp only [sIdeleNorm, MonoidHom.mul_apply, MonoidHom.finsetProd_apply,
    MonoidHom.pow_apply, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val]
  change (∏ w : InfinitePlace F, ‖(sFiniteUnitIdele u).val.1 w‖₊ ^ w.mult) *
    ∏ v : S, ‖(sFiniteUnitIdele u).val.2 v‖₊ = 1
  have hf (v : S) : ‖(u v).val.val‖₊ = 1 := NNReal.eq
    (Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp (u v).property))
  have ha (w : InfinitePlace F) : (1 : InfiniteAdeleRing F) w = 1 := rfl
  rw [sFiniteUnitIdele_val]
  simp [ha, hf]

/-- The continuous homomorphism from the finite units to the norm-one idèle classes. -/
def finiteUnitToNormOne :
    finiteUnits →ₜ* (sIdeleQuotientNorm F S).ker := by
  let A := InfiniteAdeleRing F
  let D := fun v : S ↦ v.val.adicCompletion F
  let e := (ContinuousMulEquiv.prodUnits A ((v : S) → D v)).symm
  let d := (ContinuousMulEquiv.piUnits (M := fun v : S ↦ D v)).symm
  let f : finiteUnits →ₜ* ((v : S) → (D v)ˣ) :=
    ⟨{ toFun := fun u v ↦ (u v).val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl },
      continuous_pi fun v ↦ continuous_subtype_val.comp (continuous_apply v)⟩
  let i : finiteUnits →ₜ* (SAdeleRing F S)ˣ :=
    (⟨e.toMonoidHom, e.continuous⟩ : _ →ₜ* _).comp
      (ContinuousMonoidHom.prod (1 : finiteUnits →ₜ* Aˣ)
        ((⟨d.toMonoidHom, d.continuous⟩ : _ →ₜ* _).comp f))
  let q : (SAdeleRing F S)ˣ →ₜ* Jₛ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let j := q.comp i
  have hj (u : finiteUnits) : j u ∈ (sIdeleQuotientNorm F S).ker :=
    sFiniteUnitIdele_norm_one u
  exact ⟨j.toMonoidHom.codRestrict _ hj, j.continuous.subtype_mk hj⟩

section RelativeChartSeminorms

open scoped ENNReal TensorProduct

section CoordinateTransport

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)
variable (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)
variable (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m) (μ : Measure G) [μ.IsHaarMeasure]

local notation "K" => m.toMonoidHom.ker
local notation "A" => SchwartzBruhat (PontryaginDual K)
local notation "T" => Completion (InductiveTensor A (SchwartzBergman B))
local notation "coord" => (existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn).exists.choose

local notation "FwdSpec(" E ")" =>
  ∀ (f : ModulatedExponentialDecay m B) (c : relativeVerticalStrip m.toMonoidHom hm.1 hm.2 B)
    (ω : PontryaginDual K) (s : ℂ), s.re ∈ B →
    (∀ (k : K) (t : ℝ≥0ˣ), c.val (k.val * σ t) = (ω k : ℂ) * ((t.val : ℝ) : ℂ) ^ s) →
    modulatedFourierMellin m B hm μ f c = (coord (E f) ω).val s

include hσ in
private theorem coordinate_mellin_from_product (μ₁ : Measure K) [μ₁.IsHaarMeasure]
    (hμ : μ = (μ₁.prod positiveRealHaar).map (fun z : K × ℝ≥0ˣ ↦ z.1.val * σ z.2)) :
    ∃ E : ModulatedExponentialDecay m B ≃L[ℂ] T, Injective coord ∧ FwdSpec(E) := by
  let Q := modulatedMellin_tensor_equiv m hm hsurj B ho hc hn σ hσ μ₁ μ hμ
  refine Q.elim fun E h ↦ h.elim fun j hj ↦ ?_
  let J := existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn
  have he : coord = j := J.unique J.exists.choose_spec hj.2.1
  refine ⟨E, he.symm ▸ hj.1, fun f c ω s hs hω ↦ ?_⟩
  exact (hj.2.2 f c ω s hs hω).trans
    (congrArg (fun u : T →L[ℂ] (PontryaginDual K → SchwartzBergman B) ↦ (u (E f) ω).val s) he.symm)

include hσ in
/-- The modulated Mellin equivalence has injective chart coordinates given by the Mellin integral. -/
theorem coordinate_mellin_of_modulation :
    ∃ E : ModulatedExponentialDecay m B ≃L[ℂ] T, Injective coord ∧ FwdSpec(E) := by
  let H := existsUnique_modulatedFourierMellin_compactHaar m hm σ hσ μ
  refine H.exists.elim ?_
  intro μ₁ hμ
  let : μ₁.IsHaarMeasure := hμ.1
  exact coordinate_mellin_from_product m hm hsurj B ho hc hn σ hσ μ μ₁ hμ.2

end CoordinateTransport

section BergmanStripBounds

/-- A Schwartz–Bergman function remains bounded on each closed substrip after weighting by any power of the height. -/
theorem bergman_abs_height_bounded {B : Set ℝ} (f : SchwartzBergman B)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ B) (N : ℕ) :
    ∃ M : ℝ, ∀ s : ℂ, s.re ∈ Icc a b → (1 + |s.im|) ^ N * ‖f.val s‖ ≤ M := by
  obtain ⟨A, hA⟩ := f.property.2.2 a b hab hsub 0
  obtain ⟨C, hC⟩ := f.property.2.2 a b hab hsub N
  refine ⟨2 ^ N * max A C, fun s hs ↦ ?_⟩
  have hA' : ‖f.val s‖ ≤ A := by
    simpa only [pow_zero, one_mul] using hA (mem_image_of_mem _ hs)
  have hC' : ‖s‖ ^ N * ‖f.val s‖ ≤ C := by
    simpa only [norm_mul, norm_pow] using hC (mem_image_of_mem _ hs)
  rcases le_total |s.im| 1 with h | h
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |s.im| ≤ 2) N)
      (hA'.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · calc
      _ ≤ (2 * ‖s‖) ^ N * ‖f.val s‖ := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) _ _) (norm_nonneg _)
        linarith [Complex.abs_im_le_norm s]
      _ = 2 ^ N * (‖s‖ ^ N * ‖f.val s‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC'.trans (le_max_right _ _)) (by positivity)

/-- Evaluation inside the strip is continuous on the Schwartz–Bergman space. -/
theorem bergman_eval_continuous {B : Set ℝ} (ho : IsOpen B) (hc : B.OrdConnected)
    (hn : B.Nonempty) (s : ℂ) (hs : s.re ∈ B) :
    Continuous (fun f : SchwartzBergman B ↦ f.val s) := by
  obtain ⟨T, hT, hEmb⟩ := schwartzBergman_schwartzLine_topology B ho hc hn
  let a : B := ⟨s.re, hs⟩
  let ev := (BoundedContinuousFunction.evalCLM ℂ s.im).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)
  refine (ev.continuous.comp ((continuous_apply a).comp hEmb.continuous)).congr fun f ↦ ?_
  change T f a s.im = f.val s
  simpa only [a, weightedVerticalTrace, pow_zero, one_mul, Complex.re_add_im] using hT f a s.im

end BergmanStripBounds

private theorem le_topology_withSeminorms {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [t : TopologicalSpace E] [IsTopologicalAddGroup E] {u : TopologicalSpace E}
    {P : ι → Seminorm ℂ E} (hP : WithSeminorms (topology := u) P)
    (hc : ∀ i, Continuous[t, _] (P i)) : t ≤ u :=
  continuous_id_iff_le.mp (@WithSeminorms.continuous_of_continuous_comp ℂ ℂ E E ι
    _ _ _ _ _ _ (RingHom.id ℂ) _ P t _ u hP (LinearMap.id (R := ℂ)) hc)

section BergmanStripSeminorms

open Filter

local notation "intervals(" B ")" => {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ B}

private theorem bergman_strip_seminorms (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected)
    (hn : B.Nonempty) :
    ∃ q : (intervals(B) × ℕ) → Seminorm ℂ (SchwartzBergman B), WithSeminorms q ∧
      ∀ (d : intervals(B)) (N : ℕ) (f : SchwartzBergman B),
        IsLUB (range fun s : {s : ℂ // s.re ∈ Icc d.val.1 d.val.2} ↦
          (1 + |s.val.im|) ^ N * ‖f.val s.val‖) (q (d, N) f) := by
  classical
  let v : TopologicalSpace (SchwartzBergman B) := inferInstanceAs (TopologicalSpace (SchwartzBergman B))
  let hX := schwartzBergman_frechet B ho hc hn
  let : IsTopologicalAddGroup (SchwartzBergman B) := hX.1
  let : PolynormableSpace ℂ (SchwartzBergman B) := hX.2.1
  let : ContinuousSMul ℂ (SchwartzBergman B) := PolynormableSpace.continuousSMul ℂ _
  let : UniformSpace (SchwartzBergman B) := IsTopologicalAddGroup.rightUniformSpace (SchwartzBergman B)
  let : IsUniformAddGroup (SchwartzBergman B) := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace (SchwartzBergman B) := hX.2.2.2
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman B) := hX.2.2.1
  have : (uniformity (SchwartzBergman B)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero (SchwartzBergman B)]
    infer_instance
  let : BaireSpace (SchwartzBergman B) := by
    let := UniformSpace.metricSpace (SchwartzBergman B)
    infer_instance
  let ev (s : ℂ) : (SchwartzBergman B) →ₗ[ℂ] ℂ := (LinearMap.proj s).comp (schwartzBergmanSubmodule B).subtype
  let point (d : intervals(B)) (N : ℕ) (s : {s : ℂ // s.re ∈ Icc d.val.1 d.val.2}) : Seminorm ℂ (SchwartzBergman B) :=
    (Real.toNNReal ((1 + |s.val.im|) ^ N)) • (normSeminorm ℂ ℂ).comp (ev s)
  have hpoint (d : intervals(B)) (N : ℕ) (s : {s : ℂ // s.re ∈ Icc d.val.1 d.val.2}) (f : (SchwartzBergman B)) :
      point d N s f = (1 + |s.val.im|) ^ N * ‖f.val s.val‖ := by
    change (↑(Real.toNNReal ((1 + |s.val.im|) ^ N)) : ℝ) * ‖f.val s.val‖ = _
    rw [Real.coe_toNNReal _ (by positivity)]
  have hbd (d : intervals(B)) (N : ℕ) : BddAbove (range (point d N)) := by
    apply Seminorm.bddAbove_range_iff.mpr
    intro f
    obtain ⟨M, hM⟩ := bergman_abs_height_bounded f d.property.1 d.property.2 N
    exact ⟨M, forall_mem_range.mpr fun s ↦ (hpoint d N s f).le.trans (hM s s.property)⟩
  let q (i : intervals(B) × ℕ) := ⨆ s, point i.1 i.2 s
  have hqval (d : intervals(B)) (N : ℕ) (f : (SchwartzBergman B)) :
      IsLUB (range fun s : {s : ℂ // s.re ∈ Icc d.val.1 d.val.2} ↦
        (1 + |s.val.im|) ^ N * ‖f.val s.val‖) (q (d, N) f) := by
    let : Nonempty {s : ℂ // s.re ∈ Icc d.val.1 d.val.2} :=
      ⟨⟨d.val.1, by simpa only [Complex.ofReal_re] using left_mem_Icc.mpr d.property.1⟩⟩
    obtain ⟨M, hM⟩ := bergman_abs_height_bounded f d.property.1 d.property.2 N
    change IsLUB _ ((⨆ s, point d N s) f)
    rw [Seminorm.iSup_apply (hbd d N)]
    simpa only [hpoint] using (isLUB_ciSup (f := fun s ↦ point d N s f)
      (⟨M, forall_mem_range.mpr fun s ↦ (hpoint d N s f).le.trans (hM s s.property)⟩))
  have hqcont (i : intervals(B) × ℕ) : Continuous (q i) := by
    have hcont (s : {s : ℂ // s.re ∈ Icc i.1.val.1 i.1.val.2}) : Continuous (point i.1 i.2 s) :=
      (continuous_const.mul
        ((bergman_eval_continuous ho hc hn s (i.1.property.2 s.property)).norm)).congr
          (fun f ↦ (hpoint i.1 i.2 s f).symm)
    have h := Seminorm.continuous_iSup (point i.1 i.2) hcont (hbd i.1 i.2)
    rwa [← Seminorm.coe_iSup_eq (hbd i.1 i.2)] at h
  let : Nonempty B := hn.to_subtype
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq B
  have hbr (s : B) : (∃ n, (a n : ℝ) < s) ∧ ∃ n, (s : ℝ) < a n := by
    obtain ⟨u, v, hs, huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds s.property)
    obtain ⟨l, hul, hls⟩ := exists_between hs.1
    obtain ⟨r, hsr, hrv⟩ := exists_between hs.2
    exact ⟨ha.exists_mem_open isOpen_Iio ⟨⟨l, huv ⟨hul, hls.trans hs.2⟩⟩, hls⟩,
      ha.exists_mem_open isOpen_Ioi ⟨⟨r, huv ⟨hs.1.trans hsr, hrv⟩⟩, hsr⟩⟩
  obtain ⟨_, p, hp, hpval⟩ := schwartzBergman_lp_generates B ho hc hn a  hbr 2 (by norm_num) (by norm_num)
  let g (x : ℝ) := (1 + ‖x‖)⁻¹
  have hgcont : Continuous g :=
    (continuous_const.add (continuous_norm : Continuous (norm : ℝ → ℝ))).inv₀
      (fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)))
  have hg : MemLp g 2 volume := by
    apply (integrable_norm_rpow_iff hgcont.aestronglyMeasurable (by norm_num) (by norm_num)).mp
    have hnorm (x : ℝ) : ‖g x‖ = g x := Real.norm_of_nonneg (by dsimp [g]; positivity)
    have hlt : (Module.finrank ℝ ℝ : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num [Module.finrank_self]
    simpa only [hnorm, g, Real.rpow_neg_eq_inv_rpow] using
      (integrable_one_add_norm (μ := (volume : Measure ℝ)) hlt)
  have hcomparison (i : ℕ × ℕ) : ∃ j C, p i ≤ (C : ℝ≥0) • q j := by
    let z (x : ℝ) : ℂ := ((a i.1 : ℝ) : ℂ) + x * Complex.I
    let d : intervals(B) := ⟨(a i.1, a i.1), le_rfl, by simp⟩
    let K := (1 + |(a i.1 : ℝ)|) ^ i.2
    let c := K * lpNorm g 2 volume
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hc₀ : 0 ≤ c := mul_nonneg hK lpNorm_nonneg
    refine ⟨(d, i.2 + 1), Real.toNNReal c, fun f ↦ ?_⟩
    let A := q (d, i.2 + 1) f
    let w := weightedVerticalTrace (a i.1) i.2 f.val
    have hwp : p i f = lpNorm w 2 volume := by
      simpa only [ENNReal.toReal_ofReal (apply_nonneg (p i) f), toReal_eLpNorm, w] using
        congrArg ENNReal.toReal (hpval i f)
    have h0 (x : ℝ) : (z x).re ∈ Icc d.val.1 d.val.2 := by simp [z, d]
    have h1 (x : ℝ) : (z x).im = x := by simp [z]
    have hbound (x : ℝ) : ‖w x‖ ≤ (K * A) • g x := by
      have hx : (1 + ‖x‖) ^ (i.2 + 1) * ‖f.val (z x)‖ ≤ A := by
        have hx := (hqval d (i.2 + 1) f).1 (mem_range_self ⟨z x, h0 x⟩)
        simpa only [h1, Real.norm_eq_abs] using hx
      have hz : ‖z x‖ ≤ (1 + |(a i.1 : ℝ)|) * (1 + ‖x‖) := by
        have hb := Complex.norm_le_abs_re_add_abs_im (z x)
        have hza : (z x).re = a i.1 := by simp [z]
        rw [hza, h1, ← Real.norm_eq_abs x] at hb
        nlinarith only [hb, abs_nonneg ((a i.1 : ℝ)), norm_nonneg x,
          mul_nonneg (abs_nonneg ((a i.1 : ℝ))) (norm_nonneg x)]
      change ‖(z x) ^ i.2 * f.val (z x)‖ ≤ K * A * (1 + ‖x‖)⁻¹
      rw [norm_mul, norm_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ ≤ (((1 + |(a i.1 : ℝ)|) * (1 + ‖x‖)) ^ i.2 * ‖f.val (z x)‖) * (1 + ‖x‖) := by gcongr
        _ = K * ((1 + ‖x‖) ^ (i.2 + 1) * ‖f.val (z x)‖) := by rw [mul_pow, pow_succ]; dsimp [K]; ring
        _ ≤ K * A := mul_le_mul_of_nonneg_left hx hK
    have h := lpNorm_mono_real (hg.const_smul (K * A)) hbound
    change p i f ≤ (↑(Real.toNNReal c) : ℝ) * A
    rw [hwp, Real.coe_toNNReal _ hc₀]
    refine h.trans_eq ?_
    rw [lpNorm_const_smul]
    change ‖K * A‖ * lpNorm g 2 volume = c * A
    rw [Real.norm_of_nonneg (mul_nonneg hK (apply_nonneg _ _))]
    dsimp [c]
    ring
  refine ⟨q, ?_, hqval⟩
  let t := (SeminormFamily.moduleFilterBasis (q : SeminormFamily ℂ (SchwartzBergman B) _)).topology
  have ht : WithSeminorms (topology := t) q := ⟨rfl⟩
  refine WithSeminorms.mk (topology := v) ?_
  change v = t
  apply le_antisymm
  · exact @le_topology_withSeminorms (SchwartzBergman B) _ _ _ v hX.1 t q ht hqcont
  · let : TopologicalSpace (SchwartzBergman B) := t
    let : IsTopologicalAddGroup (SchwartzBergman B) := ht.isTopologicalAddGroup
    refine @le_topology_withSeminorms (SchwartzBergman B) _ _ _ t ht.isTopologicalAddGroup v p hp ?_
    intro i
    obtain ⟨j, C, hC⟩ := hcomparison i
    exact Seminorm.continuous_of_le ((ht.continuous_seminorm j).const_smul C) hC

end BergmanStripSeminorms
section AngularRestriction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]

private theorem schwartzBruhat_annihilator_restriction (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ P : SchwartzBruhat (PontryaginDual G) →L[ℂ] SchwartzBruhat (lcaAnnihilator H),
      ∀ (f : SchwartzBruhat (PontryaginDual G)) (χ : lcaAnnihilator H), P f χ = f χ.val := by
  let : IsClosed (H : Set G) := hH
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let η : Measure H := Measure.haar
  let : MeasurableSpace (G ⧸ H) := borel _
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have hQ := weilQuotientMeasure_existsUnique H hH μ η
  let ν := hQ.exists.choose
  let : ν.IsHaarMeasure := hQ.exists.choose_spec.1
  let : ν.Regular := hQ.exists.choose_spec.2.1
  refine (lcaQuotientDual_equiv_annihilator H hH).elim fun e he ↦ ?_
  refine (exists_schwartzBruhat_comp_equivCLM e.symm).elim fun C hC ↦ ?_
  refine (schwartzBruhat_fourier_equiv μ).elim fun F hF ↦ ?_
  refine (schwartzBruhat_fourier_equiv ν).elim fun J hJ ↦ ?_
  refine (schwartzBruhatCosetIntegral_continuousLinear H η hH).elim fun R hR ↦ ?_
  let P := C.comp (J.toContinuousLinearMap.comp (R.comp F.symm.toContinuousLinearMap))
  refine ⟨P, fun f χ ↦ ?_⟩
  let u := F.symm f
  let ψ := e.symm χ
  have heq : (e ψ).val = PontryaginDual.map (⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩ : G →ₜ* G ⧸ H) ψ :=
    PontryaginDual.ext fun x ↦ he ψ x
  change C (J (R u)) χ = f χ.val
  calc
    _ = J (R u) ψ := hC _ _
    _ = lcaFourier ν (lcaCosetIntegral H η u) ψ := by rw [(hJ (R u)).2, hR]; rfl
    _ = lcaFourier μ u (e ψ).val := (lcaFourier_cosetIntegral H hH μ η ν hQ.exists.choose_spec (hF u).1 ψ).trans
      (congrArg (lcaFourier μ u) heq.symm)
    _ = f χ.val := ((hF u).2 _).symm.trans (congrArg₂ (fun (v : SchwartzBruhat (PontryaginDual G)) z ↦ v z)
      (F.apply_symm_apply f) (congrArg Subtype.val (e.apply_symm_apply χ)))

end AngularRestriction

section LevelJointBounds

open Filter

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "K" => m.toMonoidHom.ker
local notation "Γ" => PontryaginDual K

/-- Relative chart values on a character level are bounded with joint word-length and height weights. -/
theorem relativeChart_joint_values_bounded
    (Λ : Subgroup Γ) (R : SchwartzBruhat Γ →L[ℂ] SchwartzBruhat Λ) (hR : ∀ f w, R f w = f w.val)
    {ι : Type*} [Finite ι] (gen : Group.Generators Λ ι)
    (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)
    (a : Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman B)))
    {l r : ℝ} (hlr : l ≤ r) (hsub : Icc l r ⊆ B) (j N : ℕ) :
    ∃ C : ℝ, ∀ (ω : Λ) (s : ℂ), s.re ∈ Icc l r →
      (1 + (gen.wordLength ω : ℝ)) ^ j * (1 + |s.im|) ^ N *
        ‖relativeCauchyTensorValue m hm hsurj B ho hc hn a s ω.val‖ ≤ C := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  refine (exists_characterStage_wordLength_seminorms gen).elim fun p hp ↦ ?_
  refine (exists_relativeCauchy_characterStage m hm hsurj B ho hc hn a).elim fun L hdata ↦ ?_
  refine hdata.elim fun hL hw ↦ ?_
  refine hw.elim fun F hF ↦ ?_
  refine (exists_characterStage_zeroExtension m hm hsurj L hL).elim fun I hI ↦ ?_
  let Q := (p j).comp (R.comp I).toLinearMap
  have hQ : Continuous Q := (hp.1.continuous_seminorm j).comp (R.continuous.comp I.continuous)
  refine (hF.2.1 l r hlr hsub Q hQ N).elim fun C hC ↦ ⟨C, fun ω s hs ↦ ?_⟩
  have hval : R (I (F s)) ω = relativeCauchyTensorValue m hm hsurj B ho hc hn a s ω.val := by
    refine (hR (I (F s)) ω).trans ?_
    by_cases hx : ω.val ∈ L
    · let w : L := ⟨ω.val, hx⟩
      exact ((hI.2 (F s)).1 w).trans ((hF.2.2 s (hsub hs)).1 w)
    · exact ((hI.2 (F s)).2 ω.val hx).trans ((hF.2.2 s (hsub hs)).2 ω.val hx).symm
  have hword := (hp.2 j (R (I (F s)))).1 (mem_range_self ω)
  have he : (s.re : ℂ) + (s.im : ℂ) * Complex.I = s := Complex.re_add_im s
  have hc' : (1 + |s.im|) ^ N * Q (F s) ≤ C := by
    simpa only [he] using hC s.re hs s.im
  calc
    _ = (1 + |s.im|) ^ N * ((1 + (gen.wordLength ω : ℝ)) ^ j * ‖R (I (F s)) ω‖) := by rw [hval]; ring
    _ ≤ (1 + |s.im|) ^ N * Q (F s) := mul_le_mul_of_nonneg_left hword (by positivity)
    _ ≤ C := hc'

end LevelJointBounds
section SupEvaluationSeminorm

private theorem weighted_evaluation_sup_seminorm {X ι : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [BarrelledSpace ℂ X] [Nonempty ι]
    (e : ι → X →L[ℂ] ℂ) (w : ι → ℝ≥0)
    (h : ∀ x, BddAbove (range fun i ↦ (w i : ℝ) * ‖e i x‖)) :
    ∃ q : Seminorm ℂ X, Continuous q ∧ ∀ x,
      IsLUB (range fun i ↦ (w i : ℝ) * ‖e i x‖) (q x) := by
  let p (i : ι) := w i • (normSeminorm ℂ ℂ).comp (e i).toLinearMap
  have hp (i : ι) (x : X) : p i x = (w i : ℝ) * ‖e i x‖ := rfl
  have hb (x : X) : BddAbove (range fun i ↦ p i x) := h x
  have hbd : BddAbove (range p) := Seminorm.bddAbove_range_iff.mpr hb
  have hc := Seminorm.continuous_iSup p (fun i ↦ continuous_const.mul (e i).continuous.norm) hbd
  rw [← Seminorm.coe_iSup_eq hbd] at hc
  refine ⟨⨆ i, p i, hc, fun x ↦ ?_⟩
  rw [Seminorm.iSup_apply hbd]
  simpa only [hp] using isLUB_ciSup (hb x)

end SupEvaluationSeminorm
/-- Continuous linear maps from the completed inductive tensor product agree if they agree on pure tensors. -/
theorem relativeTensor_hom_ext {X Y E : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [PolynormableSpace ℂ Y]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E]
    {A B : Completion (InductiveTensor X Y) →L[ℂ] E}
    (h : ∀ x y, A (Completion.coe' (α := InductiveTensor X Y) (x ⊗ₜ[ℂ] y)) =
      B (Completion.coe' (α := InductiveTensor X Y) (x ⊗ₜ[ℂ] y))) : A = B := by
  let j : InductiveTensor X Y →L[ℂ] Completion (InductiveTensor X Y) := Completion.toComplL
  have hcomp : (A.comp j).toLinearMap = (B.comp j).toLinearMap := TensorProduct.ext' h
  exact ContinuousLinearMap.ext (Completion.ext' A.continuous B.continuous (LinearMap.congr_fun hcomp))

section TensorLevelProjection

open scoped TensorProduct

/-- An angular retraction extends to the completed tensor product as projection onto the supported coordinates. -/
theorem completedTensor_left_retract {A X B ι : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [PolynormableSpace ℂ A] [T2Space A]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [PolynormableSpace ℂ B] [T2Space B]
    (i : A →L[ℂ] X) (r : X →L[ℂ] A) (hr : LeftInverse r i)
    (L : Set ι) [DecidablePred (· ∈ L)] (ev : X → ι → ℂ)
    (hL : ∀ x w, ev (i (r x)) w = if w ∈ L then ev x w else 0)
    (j : Completion (InductiveTensor X B) →L[ℂ] (ι → B))
    (hj : ∀ x b w, j (Completion.coe' (α := InductiveTensor X B) (x ⊗ₜ[ℂ] b)) w = ev x w • b) :
    ∃ (I : Completion (InductiveTensor A B) →L[ℂ] Completion (InductiveTensor X B))
      (R : Completion (InductiveTensor X B) →L[ℂ] Completion (InductiveTensor A B)),
      LeftInverse R I ∧ (∀ a b, I (Completion.coe' (α := InductiveTensor A B) (a ⊗ₜ[ℂ] b)) =
        Completion.coe' (α := InductiveTensor X B) (i a ⊗ₜ[ℂ] b)) ∧ ∀ x w, j (I (R x)) w = if w ∈ L then j x w else 0 := by
  classical
  let idB := ContinuousLinearMap.id ℂ B
  let inc : InductiveTensor A B →L[ℂ] InductiveTensor X B :=
    ⟨inductiveTensorMap i.toLinearMap idB.toLinearMap, inductiveTensorMap_continuous i idB⟩
  let res : InductiveTensor X B →L[ℂ] InductiveTensor A B :=
    ⟨inductiveTensorMap r.toLinearMap idB.toLinearMap, inductiveTensorMap_continuous r idB⟩
  let I := inc.completion
  let R := res.completion
  let ca (a : A) (b : B) := Completion.coe' (α := InductiveTensor A B) (a ⊗ₜ[ℂ] b)
  let cx (x : X) (b : B) := Completion.coe' (α := InductiveTensor X B) (x ⊗ₜ[ℂ] b)
  have hI (a : A) (b : B) : I (ca a b) = cx (i a) b := inc.completion_apply_coe (a ⊗ₜ[ℂ] b)
  have hR (x : X) (b : B) : R (cx x b) = ca (r x) b := res.completion_apply_coe (x ⊗ₜ[ℂ] b)
  have hre : R.comp I = ContinuousLinearMap.id ℂ _ := by
    apply relativeTensor_hom_ext
    intro a b
    change R (I (ca a b)) = ca a b
    rw [hI, hR, hr]
  refine ⟨I, R, DFunLike.congr_fun hre, hI, fun x w ↦ ?_⟩
  let e := (ContinuousLinearMap.proj (R := ℂ) w).comp j
  let P := e.comp (I.comp R)
  let Q : Completion (InductiveTensor X B) →L[ℂ] B := if w ∈ L then e else 0
  have he : P = Q := by
    apply relativeTensor_hom_ext
    intro a b
    change j (I (R (cx a b))) w = Q (cx a b)
    rw [hR, hI, hj, hL]
    by_cases hw : w ∈ L
    · rw [ite_eq_left hw]
      change ev a w • b = (if w ∈ L then e else 0) (cx a b)
      rw [ite_eq_left hw]
      exact (hj a b w).symm
    · simp [Q, hw]
  change P x = _
  rw [he]
  by_cases hw : w ∈ L <;> simp [Q, e, hw]

end TensorLevelProjection
private theorem barrelled_of_linear_equiv {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [BarrelledSpace ℂ A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] (e : A ≃L[ℂ] B) : BarrelledSpace ℂ B := by
  refine ⟨fun p hp ↦ ?_⟩
  have h := BarrelledSpace.continuous_of_lowerSemicontinuous
    (p.comp e.toLinearMap) (hp.comp e.continuous)
  exact (h.comp e.symm.continuous).congr fun x ↦ congrArg p (e.apply_symm_apply x)

section SupportedChart

open scoped TensorProduct

private theorem dense_tensors_in_supported_chart {A X B D : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [PolynormableSpace ℂ A] [T2Space A]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [PolynormableSpace ℂ X] [T2Space X]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [PolynormableSpace ℂ B] [T2Space B]
    (i : A →L[ℂ] X) (r : X →L[ℂ] A) (hr : LeftInverse r i)
    (L : Set D) [DecidablePred (· ∈ L)] (ev : X → D → ℂ)
    (hL : ∀ x w, ev (i (r x)) w = if w ∈ L then ev x w else 0)
    (j : Completion (InductiveTensor X B) →L[ℂ] (D → B)) (hinj : Injective j)
    (hj : ∀ x b w, j (Completion.coe' (α := InductiveTensor X B) (x ⊗ₜ[ℂ] b)) w = ev x w • b)
    (W : Submodule ℂ (Completion (InductiveTensor X B)))
    (hW : ∀ x, x ∈ W ↔ ∀ w ∉ L, j x w = 0) :
    ∃ v : InductiveTensor A B →L[ℂ] W, DenseRange v ∧
      ∀ a b w, j (v (a ⊗ₜ[ℂ] b)).val w = ev (i a) w • b := by
  obtain ⟨I, R, hRI, hI, hP⟩ := completedTensor_left_retract i r hr L ev hL j hj
  have hmem (y : Completion (InductiveTensor A B)) : I y ∈ W := by
    refine (hW _).mpr fun w hw ↦ ?_
    have h := hP (I y) w
    rwa [hRI y, ite_eq_right hw] at h
  let u := I.codRestrict W hmem
  have hu : Surjective u := by
    intro x
    refine ⟨R x.val, Subtype.ext (hinj (funext fun w ↦ ?_))⟩
    change j (I (R x.val)) w = j x.val w
    rw [hP]
    split_ifs with h
    · rfl
    · exact ((hW _).mp x.property _ h).symm
  let v := u.comp Completion.toComplL
  refine ⟨v, hu.denseRange.comp (Completion.denseRange_coe) u.continuous, fun a b w ↦ ?_⟩
  change j (I (Completion.coe' (α := InductiveTensor A B) (a ⊗ₜ[ℂ] b))) w = _
  rw [hI, hj]

end SupportedChart

section ChartCoordinates

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "K" => m.toMonoidHom.ker
local notation "Γ" => PontryaginDual K

include hm in
/-- Restriction to a subgroup of the norm-one dual acts continuously on angular Schwartz–Bruhat tests. -/
theorem chart_angular_restriction (Λ : Subgroup Γ) :
    ∃ R : SchwartzBruhat Γ →L[ℂ] SchwartzBruhat Λ, ∀ f w, R f w = f w.val := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let H := lcaDualAnnihilator Λ
  have hH : IsClosed (H : Set K) := by
    have he : (H : Set K) = ⋂ χ : Λ, χ.val ⁻¹' ({1} : Set Circle) := by
      ext x
      rw [Set.mem_iInter]
      exact mem_lcaDualAnnihilator_iff Λ x
    rw [he]
    exact isClosed_iInter fun χ ↦ isClosed_singleton.preimage χ.val.continuous
  have he : lcaAnnihilator H = Λ := lcaAnnihilator_dualAnnihilator_of_open _ (isOpen_discrete _)
  rw [← he]
  exact schwartzBruhat_annihilator_restriction H hH

end ChartCoordinates

/-- A countable defining family of seminorms makes the Schwartz–Bruhat space on a discrete group Fréchet. -/
theorem schwartz_word_frechet {A : Type*} [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] {p : ℕ → Seminorm ℂ (SchwartzBruhat A)} (hp : WithSeminorms p) :
    IsFrechetTVS (SchwartzBruhat A) := by
  let X := SchwartzBruhat A
  let : T2Space X := schwartzBruhat_t2_of_stages
  let : FirstCountableTopology X := hp.firstCountableTopology
  let : (uniformity X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : MetricSpace X := UniformSpace.metricSpace X
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact schwartzBruhat_complete

section ChartSeminormFamily

local notation "intervals(" B ")" => {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ B}
local notation "strip(" d ")" => {s : ℂ // s.re ∈ Icc (d).val.1 (d).val.2}

private theorem chart_seminorm_family {A Γ T ι : Type*} [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [SecondCountableTopology A] [Finite ι] (gen : Group.Generators A ι)
    [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    [PolynormableSpace ℂ T] [BarrelledSpace ℂ T]
    (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)
    (f : A → Γ) (j : T →L[ℂ] (Γ → SchwartzBergman B)) (W : Submodule ℂ T)
    (v : InductiveTensor (SchwartzBruhat A) (SchwartzBergman B) →L[ℂ] W) (hd : DenseRange v)
    (hv : ∀ (x : SchwartzBruhat A) y w, j (v (x ⊗ₜ[ℂ] y)).val (f w) = x w • y)
    (hb : ∀ (d : intervals(B)) (k N : ℕ) (u : T), ∃ C : ℝ, ∀ (w : A) (s : strip(d)),
      (1 + (gen.wordLength w : ℝ)) ^ k * (1 + |s.val.im|) ^ N * ‖(j u (f w)).val s‖ ≤ C) :
    ∃ p : intervals(B) × ℕ × ℕ → Seminorm ℂ W, WithSeminorms p ∧
      ∀ (d : intervals(B)) (k N : ℕ) (u : W),
        IsLUB {r : ℝ | ∃ (w : A) (s : ℂ), s.re ∈ Icc d.val.1 d.val.2 ∧
          r = (1 + (gen.wordLength w : ℝ)) ^ k * (1 + |s.im|) ^ N * ‖(j u.val (f w)).val s‖}
          (p (d, k, N) u) := by
  classical
  let X := SchwartzBruhat A
  let Y := SchwartzBergman B
  let : T2Space X := schwartzBruhat_t2_of_stages
  let hY := schwartzBergman_frechet B ho hc hn
  let : TopologicalSpace.MetrizableSpace Y := hY.2.2.1
  let aw (k : ℕ) (w : A) : ℝ≥0 := (1 + gen.wordLength w) ^ k
  let bw (N : ℕ) (s : ℂ) : ℝ≥0 := (1 + ‖s.im‖₊) ^ N
  have haw (k : ℕ) (w : A) : (aw k w : ℝ) = (1 + (gen.wordLength w : ℝ)) ^ k := by simp [aw]
  have hbw (N : ℕ) (s : ℂ) : (bw N s : ℝ) = (1 + |s.im|) ^ N := by simp [bw, Real.norm_eq_abs]
  let evalA (w : A) : X →ₗ[ℂ] ℂ := (LinearMap.proj w).comp
    ((schwartzBruhatSubmodule A).subtype.comp (SchwartzBruhat.toSubmodule A).toLinearMap)
  let evA (w : A) : X →L[ℂ] ℂ := ⟨evalA w, SchwartzBruhat.continuous_of_continuous_comp_ofStage
    (evalA w) (fun u e ↦ continuous_schwartzBruhatStage_eval u e w)⟩
  let evB (d : intervals(B)) (s : strip(d)) : Y →L[ℂ] ℂ :=
    ⟨(LinearMap.proj s.val).comp (schwartzBergmanSubmodule B).subtype,
      bergman_eval_continuous ho hc hn s.val (d.property.2 s.property)⟩
  let a (k : ℕ) (w : A) := ((aw k w : ℝ) : ℂ) • evA w
  let b (i : intervals(B) × ℕ) (s : strip(i.1)) := ((bw i.2 s.val : ℝ) : ℂ) • evB i.1 s
  have norm_smul' (t : ℝ≥0) (z : ℂ) : ‖((t : ℝ) : ℂ) • z‖ = (t : ℝ) * ‖z‖ := by
    simp
  obtain ⟨p, hp, hpval⟩ := exists_characterStage_wordLength_seminorms gen
  obtain ⟨q, hq, hqval⟩ := bergman_strip_seminorms B ho hc hn
  have ha (k : ℕ) (x : X) : IsLUB (range fun w ↦ ‖a k w x‖) (p k x) := by
    change IsLUB (range fun w ↦ ‖((aw k w : ℝ) : ℂ) • x w‖) (p k x)
    simp only [norm_smul']
    simpa only [haw] using hpval k x
  have hbf (i : intervals(B) × ℕ) (y : Y) : IsLUB (range fun s ↦ ‖b i s y‖) (q i y) := by
    change IsLUB (range fun s : strip(i.1) ↦ ‖((bw i.2 s.val : ℝ) : ℂ) • y.val s.val‖) (q i y)
    simp only [norm_smul']
    simpa only [hbw] using hqval i.1 i.2 y
  let ev (d : intervals(B)) (z : A × strip(d)) :=
    (evB d z.2).comp ((ContinuousLinearMap.proj (R := ℂ) (f z.1)).comp j)
  let wt (k N : ℕ) (w : A) (s : ℂ) := aw k w * bw N s
  have hs (k : ℕ) (i : intervals(B) × ℕ) :
      ∃ r : Seminorm ℂ T, Continuous r ∧ ∀ x, IsLUB (range fun z : A × strip(i.1) ↦
        (wt k i.2 z.1 z.2.val : ℝ) * ‖ev i.1 z x‖) (r x) := by
    let : Nonempty strip(i.1) := ⟨⟨(i.1.val.1 : ℂ), le_rfl, i.1.property.1⟩⟩
    refine weighted_evaluation_sup_seminorm (ev i.1) (fun z ↦ wt k i.2 z.1 z.2.val) fun x ↦ ?_
    obtain ⟨C, hC⟩ := hb i.1 k i.2 x
    exact ⟨C, forall_mem_range.mpr fun z ↦ by
      change (wt k i.2 z.1 z.2.val : ℝ) * ‖(j x (f z.1)).val z.2.val‖ ≤ C
      simpa only [wt, NNReal.coe_mul, haw, hbw] using hC z.1 z.2⟩
  choose R hR hRv using hs
  let r (i : ℕ × (intervals(B) × ℕ)) := (R i.1 i.2).comp W.subtype
  let c (k : ℕ) (i : intervals(B) × ℕ) (w : A) (s : strip(i.1)) :=
    ((wt k i.2 w s.val : ℝ) : ℂ) • ((ev i.1 (w,s)).toLinearMap.comp W.subtype)
  have hcv (k) (i : intervals(B) × ℕ) (u : W) :
      IsLUB (range fun z : A × strip(i.1) ↦ ‖c k i z.1 z.2 u‖) (r (k,i) u) := by
    change IsLUB (range fun z : A × strip(i.1) ↦ ‖((wt k i.2 z.1 z.2.val : ℝ) : ℂ) • ev i.1 z u.val‖) ((R k i) u.val)
    simpa only [norm_smul'] using hRv k i u.val
  have hct (k) (i : intervals(B) × ℕ) (w) (s : strip(i.1)) (x : X) (y : Y) :
      c k i w s (v (x ⊗ₜ[ℂ] y)) = a k w x * b i s y := by
    change ((wt k i.2 w s.val : ℝ) : ℂ) * (j (v (x ⊗ₜ[ℂ] y)).val (f w)).val s =
      ((aw k w : ℝ) : ℂ) * x w * (((bw i.2 s.val : ℝ) : ℂ) * y.val s)
    rw [hv]
    change _ * (x w * y.val s) = _
    simp only [wt, NNReal.coe_mul, Complex.ofReal_mul]
    ring
  have hr := withSeminorms_of_dense_nuclear_tensor_evaluations (schwartz_word_frechet hp) hY schwartzBruhat_nuclear
    hp hq a b ha hbf v hd c hct r
    (fun i ↦ (hR i.1 i.2).comp continuous_subtype_val) hcv
  let e : (intervals(B) × ℕ × ℕ) ≃ ℕ × (intervals(B) × ℕ) :=
    ⟨fun i ↦ (i.2.1, i.1, i.2.2), fun i ↦ (i.2.1, i.1, i.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨r ∘ e, hr.congr_equiv e, fun d k N u ↦ ?_⟩
  have he : {t : ℝ | ∃ (w : A) (s : ℂ), s.re ∈ Icc d.val.1 d.val.2 ∧
      t = (1 + (gen.wordLength w : ℝ)) ^ k * (1 + |s.im|) ^ N * ‖(j u.val (f w)).val s‖} =
      range (fun z : A × strip(d) ↦ (wt k N z.1 z.2.val : ℝ) * ‖ev d z u.val‖) := by
    ext t
    simp only [wt, NNReal.coe_mul, haw, hbw]
    exact ⟨fun ⟨w,s,hs,h⟩ ↦ ⟨(w,⟨s,hs⟩), h.symm⟩,
      fun ⟨z,h⟩ ↦ ⟨z.1,z.2.val,z.2.property,h.symm⟩⟩
  rw [he]
  exact hRv k (d,N) u.val

end ChartSeminormFamily

section RelativeChartStage

open scoped TensorProduct
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)
  (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)

local notation "K" => m.toMonoidHom.ker
local notation "Γ" => PontryaginDual K
local notation "chart" => Completion (InductiveTensor (SchwartzBruhat Γ) (SchwartzBergman B))
local notation "coords" => (existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn).exists.choose
local notation "intervals" => {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ B}

/-- Weighted coordinate suprema generate the topology of the chart supported on a finitely generated level. -/
theorem relativeChart_supported_seminorms (Λ : Subgroup Γ) (hΛ : Λ.FG)
    {ι : Type*} [Finite ι] (gen : Group.Generators Λ ι)
    (W : Submodule ℂ chart) (hW : ∀ x, x ∈ W ↔ ∀ w ∉ Λ, coords x w = 0)
    (hj : Injective coords) (hcT : BarrelledSpace ℂ chart) :
    ∃ p : intervals × ℕ × ℕ → Seminorm ℂ W, WithSeminorms p ∧
      ∀ (d : intervals) (k N : ℕ) (u : W),
        IsLUB {r : ℝ | ∃ (w : Λ) (s : ℂ), s.re ∈ Icc d.val.1 d.val.2 ∧
          r = (1 + (gen.wordLength w : ℝ)) ^ k * (1 + |s.im|) ^ N * ‖(coords u.val w.val).val s‖}
          (p (d, k, N) u) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology Γ := (ContinuousMonoidHom.isEmbedding_toContinuousMap K Circle).secondCountableTopology
  let : T2Space (SchwartzBruhat Γ) := schwartzBruhat_t2_of_stages
  let : T2Space (SchwartzBruhat Λ) := schwartzBruhat_t2_of_stages
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman B) := (schwartzBergman_frechet B ho hc hn).2.2.1
  let : PolynormableSpace ℂ chart := polynormableSpace_completion
  let : IsTopologicalAddGroup chart := PolynormableSpace.isTopologicalAddGroup ℂ _
  refine (chart_angular_restriction m hm Λ).elim fun R hR ↦ ?_
  refine (exists_characterStage_zeroExtension m hm hsurj Λ hΛ).elim fun I hI ↦ ?_
  have hr : LeftInverse R I := fun x ↦ (SchwartzBruhat.toSubmodule Λ).injective
    (Subtype.ext (funext fun w ↦ (hR (I x) w).trans ((hI.2 x).1 w)))
  have hIR (x : SchwartzBruhat Γ) (w : Γ) : I (R x) w = if w ∈ Λ then x w else 0 := by
    split_ifs with h
    · exact ((hI.2 _).1 ⟨w,h⟩).trans (hR x ⟨w,h⟩)
    · exact (hI.2 _).2 w h
  let H := existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn
  refine (dense_tensors_in_supported_chart I R hr (Λ : Set Γ) (fun x w ↦ x w)
    hIR coords hj H.exists.choose_spec W hW).elim fun v h ↦ ?_
  apply chart_seminorm_family gen B ho hc hn Subtype.val coords W v h.1
  · intro x y w
    exact (h.2 x y w.val).trans (congrArg (· • y) ((hI.2 x).1 w))
  · intro d k N u
    exact (relativeChart_joint_values_bounded m hm hsurj Λ R hR gen B ho hc hn u
      d.property.1 d.property.2 k N).imp fun _ hC w s ↦ hC w s.val s.property

end RelativeChartStage

/-- Relative chart coordinates are injective and the completed chart space is barrelled. -/
theorem relativeChart_coordinates_properties
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)
    (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)
    (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m) :
    Injective (existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn).exists.choose ∧
      BarrelledSpace ℂ (Completion (InductiveTensor (SchwartzBruhat (PontryaginDual m.toMonoidHom.ker))
        (SchwartzBergman B))) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let : BarrelledSpace ℂ (ModulatedExponentialDecay m B) := IsLFSpace.barrelled
    (lfSpace_quotient_properties.1 (modulatedExponentialDecay_strictLF m B hm hc hn σ hσ))
  exact (coordinate_mellin_of_modulation m hm hsurj B ho hc hn σ hσ μ).elim
    fun e he ↦ ⟨he.1, barrelled_of_linear_equiv e⟩

section ChartStageTransport

private theorem isLUB_of_set_eq {s t : Set ℝ} {r : ℝ} (h : s = t) (ht : IsLUB t r) : IsLUB s r :=
  h.symm ▸ ht

private theorem withSeminorms_comp_inducing {X Y K : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (q : SeminormFamily ℂ Y K) (i : X →ₗ[ℂ] Y) (hi : IsInducing i) (hq : WithSeminorms q) :
    WithSeminorms (q.comp i) := by
  rw [hi.eq_induced]
  exact i.withSeminorms_induced hq

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)
  (B : Set ℝ) (ho : IsOpen B) (hc : B.OrdConnected) (hn : B.Nonempty)

local notation "Γ" => PontryaginDual m.toMonoidHom.ker
local notation "T(" D ")" => Completion (InductiveTensor (SchwartzBruhat D) (SchwartzBergman B))
local notation "j" => (existsUnique_relativeCauchyRealization m hm hsurj B ho hc hn).exists.choose
local notation "intervals" => {d : ℝ × ℝ // d.1 ≤ d.2 ∧ Icc d.1 d.2 ⊆ B}

/-- The chart may be presented using a separate angular carrier and a map inducing the
level topology. Evaluations and the word length determine the same strip seminorms. -/
theorem relativeChart_stage_presentation
    (σ : ℝ≥0ˣ →ₜ* G) (hσ : RightInverse σ m)
    (Λ : Subgroup Γ) (hΛ : Λ.FG) {ι : Type*} [Finite ι] (gen : Group.Generators Λ ι)
    (W : Submodule ℂ T(Γ)) (hW : ∀ x, x ∈ W ↔ ∀ w ∉ Λ, j x w = 0)
    {D A : Type*} [CommGroup D] [TopologicalSpace D] [Group A]
    (genA : Group.Generators A ι) (E : Submodule ℂ T(D)) (ev : E → A → ℂ → ℂ)
    (i : E →ₗ[ℂ] W) (hi : IsInducing i) (e : A ≃ Λ)
    (hlen : ∀ w, genA.wordLength w = gen.wordLength (e w))
    (hval : ∀ a w s, ev a w s = (j (i a).val (e w).val).val s) :
    ∃ p : intervals × ℕ × ℕ → Seminorm ℂ E, WithSeminorms p ∧
      ∀ (d : intervals) (k N : ℕ) (a : E),
        IsLUB {r : ℝ | ∃ (w : A) (s : ℂ), s.re ∈ Icc d.val.1 d.val.2 ∧
          r = (1 + (genA.wordLength w : ℝ)) ^ k * (1 + |s.im|) ^ N * ‖ev a w s‖}
          (p (d,k,N) a) := by
  have h := relativeChart_coordinates_properties m hm hsurj B ho hc hn σ hσ
  refine (relativeChart_supported_seminorms m hm hsurj B ho hc hn Λ hΛ gen W hW h.1 h.2).elim
    fun p hp ↦ ?_
  refine ⟨SeminormFamily.comp p i, withSeminorms_comp_inducing p i hi hp.1, fun d k N a ↦ ?_⟩
  have he : {r : ℝ | ∃ (w : A) (s : ℂ), s.re ∈ Icc d.val.1 d.val.2 ∧
      r = (1 + (genA.wordLength w : ℝ)) ^ k * (1 + |s.im|) ^ N * ‖ev a w s‖} =
      {r : ℝ | ∃ (w : Λ) (s : ℂ), s.re ∈ Icc d.val.1 d.val.2 ∧
      r = (1 + (gen.wordLength w : ℝ)) ^ k * (1 + |s.im|) ^ N * ‖(j (i a).val w.val).val s‖} := by
    ext r
    constructor
    · rintro ⟨w,s,hs,hr⟩
      exact ⟨e w,s,hs,by simpa only [hlen, hval] using hr⟩
    · rintro ⟨w,s,hs,hr⟩
      exact ⟨e.symm w,s,hs,by simpa only [hlen,hval,e.apply_symm_apply] using hr⟩
  exact isLUB_of_set_eq he (hp.2 d k N (i a))

end ChartStageTransport

end RelativeChartSeminorms

/-- The section-normalized extension restricts to the original character on the norm-one subgroup. -/
theorem normSectionCharacter_on_ker (ω : Ω) (u : (sIdeleQuotientNorm F S).ker) :
    liftχ(ω) u.val = ω u :=
  DFunLike.congr_fun (existsUnique_sLocalNormSectionCharacter τ hτ ω).exists.choose_spec.1 u

/-- Schwartz–Bergman functions agreeing on their strip are equal. -/
theorem relativeBergman_ext {B : Set ℝ} {a b : SchwartzBergman B}
    (h : EqOn a.val b.val (Complex.re ⁻¹' B)) : a = b := by
  apply Subtype.ext
  funext s
  by_cases hs : s ∈ Complex.re ⁻¹' B
  · exact h hs
  · exact (a.property.1 hs).trans (b.property.1 hs).symm

/-- Section-normalized extension is a homomorphism on the norm-one character group. -/
theorem normalized_character_hom :
    ∃ χ : Ω →* PontryaginDual Jₛ, ∀ w, χ w = liftχ(w) := by
  refine ⟨MonoidHom.mk' (fun w : Ω ↦ liftχ(w)) ?_,fun _ ↦ rfl⟩
  intro a b
  let H := existsUnique_sLocalNormSectionCharacter τ hτ (a*b)
  apply H.unique H.exists.choose_spec
  refine ⟨?_,fun t ↦ ?_⟩
  · ext1 u
    change liftχ(a) u.val * liftχ(b) u.val = a u * b u
    exact congrArg₂ (·*·) (normSectionCharacter_on_ker τ hτ a u) (normSectionCharacter_on_ker τ hτ b u)
  · change liftχ(a) (τ t) * liftχ(b) (τ t) = 1
    rw [(existsUnique_sLocalNormSectionCharacter τ hτ a).exists.choose_spec.2,
      (existsUnique_sLocalNormSectionCharacter τ hτ b).exists.choose_spec.2,one_mul]

section NormOneDual

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "K" => m.toMonoidHom.ker
local notation "Γ" => PontryaginDual K

include hm in
/-- The dual of the norm-one subgroup is countable. -/
theorem normOne_dual_countable : Countable Γ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology Circle := inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology Γ := (ContinuousMonoidHom.isEmbedding_toContinuousMap K Circle).secondCountableTopology
  exact countable_of_Lindelof_of_discrete

end NormOneDual

section RelativeTensorRestriction
open scoped TensorProduct
private theorem scalar_strip_restriction {I J : Set ℝ} (hJI : J ⊆ I)
    (hI : IsOpen I) (hcI : I.OrdConnected) (hnI : I.Nonempty)
    (hJ : IsOpen J) (hcJ : J.OrdConnected) (hnJ : J.Nonempty) :
    ∃ T : SchwartzBergman I →L[ℂ] SchwartzBergman J, ∀ f,
      EqOn (T f).val f.val (Complex.re ⁻¹' J) := by
  let h : logExponentialDecaySubmodule I ≤ logExponentialDecaySubmodule J :=
    fun f hf ↦ (Submodule.mem_iInf _).mpr fun a ↦
      (Submodule.mem_iInf _).mp hf (⟨a.val,hJI a.property⟩ : I)
  let L : PositiveRealExponentialDecay I →ₗ[ℂ] PositiveRealExponentialDecay J := Submodule.inclusion h
  have hc : Continuous L := by
    apply (positiveRealExponentialDecay_isEmbedding J hnJ).continuous_iff.mpr
    apply continuous_pi
    intro a
    let b : I := ⟨a.val, hJI a.property⟩
    refine ((continuous_apply b).comp (positiveRealExponentialDecay_isEmbedding I hnI).continuous).congr ?_
    intro f
    exact SchwartzMap.ext fun t ↦ (logExponentialDecayTwist_apply I b f t).trans
      (logExponentialDecayTwist_apply J a (L f) t).symm
  let M := positiveRealFourierMellin I hI hcI hnI
  let N := positiveRealFourierMellin J hJ hcJ hnJ
  let T := N.toContinuousLinearMap.comp ((⟨L,hc⟩ : _ →L[ℂ] _).comp M.symm.toContinuousLinearMap)
  refine ⟨T, fun f s hs ↦ ?_⟩
  have eq := positiveRealFourierMellin_apply I hI hcI hnI (M.symm f) s (hJI hs)
  exact (positiveRealFourierMellin_apply J hJ hcJ hnJ (L (M.symm f)) s hs).trans
    (eq.symm.trans (congrArg (fun b : SchwartzBergman I ↦ b.val s) (M.apply_symm_apply f)))

section

open scoped TensorProduct

/-- A continuous linear map on the right tensor factor acts coordinatewise on the completion. -/
theorem completed_tensor_map_right {A B C Γ : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A] [PolynormableSpace ℂ A] [T2Space A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B] [PolynormableSpace ℂ B] [T2Space B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C] [PolynormableSpace ℂ C] [T2Space C]
    (ev : A → Γ → ℂ) (f : B →L[ℂ] C)
    (j : Completion (InductiveTensor A B) →L[ℂ] (Γ → B))
    (k : Completion (InductiveTensor A C) →L[ℂ] (Γ → C))
    (hj : ∀ a b w, j (Completion.coe' (α := InductiveTensor A B) (a ⊗ₜ[ℂ] b)) w = ev a w • b)
    (hk : ∀ a c w, k (Completion.coe' (α := InductiveTensor A C) (a ⊗ₜ[ℂ] c)) w = ev a w • c) :
    ∃ T : Completion (InductiveTensor A B) →L[ℂ] Completion (InductiveTensor A C),
      ∀ x w, k (T x) w = f (j x w) := by
  let idA := ContinuousLinearMap.id ℂ A
  let L : InductiveTensor A B →L[ℂ] InductiveTensor A C :=
    ⟨inductiveTensorMap idA.toLinearMap f.toLinearMap, inductiveTensorMap_continuous idA f⟩
  refine ⟨L.completion, fun x w ↦ ?_⟩
  let p := ((ContinuousLinearMap.proj (R := ℂ) w).comp k).comp L.completion
  let q := f.comp ((ContinuousLinearMap.proj (R := ℂ) w).comp j)
  have hpq : p = q := by
    apply relativeTensor_hom_ext
    intro a b
    have hmap : L.completion (Completion.coe' (α := InductiveTensor A B) (a ⊗ₜ[ℂ] b)) =
        Completion.coe' (α := InductiveTensor A C) (a ⊗ₜ[ℂ] f b) := L.completion_apply_coe _
    exact ((congrArg (fun y ↦ k y w) hmap).trans (hk a (f b) w)).trans
      ((map_smul f (ev a w) b).symm.trans (congrArg f (hj a b w)).symm)
  exact DFunLike.congr_fun hpq x

end

section ChartStripRestriction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m) (hsurj : Surjective m)

local notation "D" => PontryaginDual m.toMonoidHom.ker
local notation "A(" S ")" => Completion (InductiveTensor (SchwartzBruhat D) (SchwartzBergman S))
local notation "j(" S ", " ho ", " hc ", " hn ")" =>
  (existsUnique_relativeCauchyRealization m hm hsurj S ho hc hn).exists.choose

/-- Restriction to a smaller strip acts coordinatewise on the completed relative charts. -/
theorem relative_chart_restriction {I J : Set ℝ} (hJI : J ⊆ I)
    (hI : IsOpen I) (hcI : I.OrdConnected) (hnI : I.Nonempty)
    (hJ : IsOpen J) (hcJ : J.OrdConnected) (hnJ : J.Nonempty) :
    ∃ R : A(I) →L[ℂ] A(J), ∀ x w,
      EqOn (j(J,hJ,hcJ,hnJ) (R x) w).val (j(I,hI,hcI,hnI) x w).val (Complex.re ⁻¹' J) := by
  let : T2Space (SchwartzBruhat D) := schwartzBruhat_t2_of_stages
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman I) := (schwartzBergman_frechet I hI hcI hnI).2.2.1
  let : TopologicalSpace.MetrizableSpace (SchwartzBergman J) := (schwartzBergman_frechet J hJ hcJ hnJ).2.2.1
  refine (scalar_strip_restriction hJI hI hcI hnI hJ hcJ hnJ).elim fun f hf ↦ ?_
  refine (completed_tensor_map_right (fun (a : SchwartzBruhat D) w ↦ a w) f
    (j(I,hI,hcI,hnI)) (j(J,hJ,hcJ,hnJ))
    (existsUnique_relativeCauchyRealization m hm hsurj I hI hcI hnI).exists.choose_spec
    (existsUnique_relativeCauchyRealization m hm hsurj J hJ hcJ hnJ).exists.choose_spec).elim fun T hT ↦ ?_
  exact ⟨T, fun x w z hz ↦ (congrArg (fun b : SchwartzBergman J ↦ b.val z) (hT x w)).trans (hf _ hz)⟩

end ChartStripRestriction


end RelativeTensorRestriction

end RiemannMasullo
