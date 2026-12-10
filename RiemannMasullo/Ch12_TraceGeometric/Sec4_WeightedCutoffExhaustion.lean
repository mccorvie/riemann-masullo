module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_TwoTateWeightedCutoff
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ArchimedeanCutoffDecay
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Compactness.SigmaCompact

open Filter Set
open scoped ContDiff Topology

public noncomputable section

namespace RiemannMasullo

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

private def clampRealPart (z : ℂ) : ℂ := Real.smoothTransition z.re

private theorem contDiff_clampRealPart : ContDiff ℝ ∞ clampRealPart :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp Complex.reCLM.contDiff)

private theorem clampRealPart_zero : clampRealPart 0 = 0 := by
  simp [clampRealPart]

private theorem clampRealPart_one : clampRealPart 1 = 1 := by
  simp [clampRealPart]

private theorem clampRealPart_re_nonneg (z : ℂ) : 0 ≤ (clampRealPart z).re := by
  exact Real.smoothTransition.nonneg z.re

private theorem norm_clampRealPart_le (z : ℂ) : ‖clampRealPart z‖ ≤ 1 := by
  rw [clampRealPart, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- A compact set has a compactly supported Schwartz–Bruhat cutoff equal to
one on the set and bounded by one everywhere. -/
theorem exists_schwartzBruhat_compactCutoff {K : Set G} (hK : IsCompact K) :
    ∃ v : SchwartzBruhat G, HasCompactSupport v.val ∧
      (∀ x, ‖v x‖ ≤ 1) ∧ EqOn v (fun _ ↦ 1) K := by
  classical
  choose u huC _ huOne using
    fun x : G ↦ schwartzBruhat_exists_local_unit (U := (univ : Set G)) isOpen_univ (mem_univ x)
  choose v hv using fun x ↦ compact_schwartzBruhat_comp (huC x) contDiff_clampRealPart clampRealPart_zero
  have hvC (x : G) : HasCompactSupport (v x).val := by
    rw [hv x]
    exact (huC x).comp_left clampRealPart_zero
  have hv0 (x y : G) : 0 ≤ (v x y).re := by
    change 0 ≤ ((v x).val y).re
    rw [hv x]
    exact clampRealPart_re_nonneg _
  let U (x : G) := interior {y | v x y = 1}
  have hUx (x : G) : x ∈ U x := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [huOne x] with y hy
    change (v x).val y = 1
    change (u x).val y = 1 at hy
    rw [hv x, Function.comp_apply, hy, clampRealPart_one]
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U (fun _ ↦ isOpen_interior) fun x _ ↦ mem_iUnion.mpr ⟨x, hUx x⟩
  let V (t : Finset G) : SchwartzBruhat G := ∑ x ∈ t, v x
  have hVC (t : Finset G) : HasCompactSupport (V t).val := by
    induction t using Finset.induction_on with
    | empty => simpa [V] using (HasCompactSupport.zero : HasCompactSupport (0 : G → ℂ))
    | insert x t hx ih =>
      rw [show V (insert x t) = v x + V t by simp [V, Finset.sum_insert hx]]
      exact (hvC x).add ih
  obtain ⟨f, hf⟩ := compact_schwartzBruhat_comp (hVC T) contDiff_clampRealPart clampRealPart_zero
  refine ⟨f, hf ▸ (hVC T).comp_left clampRealPart_zero, ?_, ?_⟩
  · intro x
    change ‖f.val x‖ ≤ 1
    rw [hf]
    exact norm_clampRealPart_le _
  · intro x hx
    rcases mem_iUnion₂.mp (hT hx) with ⟨y, hyT, hyU⟩
    have hy : v y x = 1 := interior_subset hyU
    have hsum : 1 ≤ ((V T) x).re := by
      have hApply (t : Finset G) : V t x = ∑ z ∈ t, v z x := by
        induction t using Finset.induction_on with
        | empty => simp [V]
        | insert z t hz ih =>
          rw [show V (insert z t) = v z + V t by simp [V, Finset.sum_insert hz]]
          change v z x + V t x = _
          rw [ih, Finset.sum_insert hz]
      rw [hApply, Complex.re_sum]
      have h := Finset.single_le_sum (f := fun z ↦ (v z x).re) (fun z _ ↦ hv0 z x) hyT
      simpa only [hy, Complex.one_re] using h
    change f.val x = 1
    rw [hf, Function.comp_apply, clampRealPart,
      Real.smoothTransition.one_of_one_le hsum, Complex.ofReal_one]

/-- Compactly supported cutoffs of supremum norm at most one exhaust a
σ-compact Schwartz–Bruhat group pointwise. -/
theorem exists_schwartzBruhat_compactCutoff_exhaustion [SigmaCompactSpace G] :
    ∃ v : ℕ → SchwartzBruhat G,
      (∀ n, HasCompactSupport (v n).val) ∧ (∀ n x, ‖v n x‖ ≤ 1) ∧
      ∀ x : G, ∀ᶠ n in atTop, v n x = 1 := by
  let K := CompactExhaustion.choice G
  choose v hC hB hOne using fun n ↦ exists_schwartzBruhat_compactCutoff (K.isCompact n)
  refine ⟨v, hC, hB, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := K.exists_mem x
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hOne m (K.subset hm hn)

section

variable {m n r : ℕ} {F : Type*} [AddCommGroup F] [TopologicalSpace F]
  [DiscreteTopology F] [Finite F]

/-- A compactly supported function smooth on every fiber has finite weighted partials. -/
private theorem weightedCutoff_elementarySchwartz_of_compactSupport {f : ElementaryLieGroup m n r F → ℂ}
    (hf : ∀ a b, ContDiff ℝ (∞) (fun xt ↦ f (elementaryCover xt a b))) (hc : HasCompactSupport f) :
    f ∈ elementarySchwartzSubmodule m n r F := by
  classical
  refine ⟨hf, fun i ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin m)
  let N := EuclideanSpace ℝ (Fin n)
  let T := Fin n → AddCircle (1 : ℝ)
  let Z := Fin r → ℤ
  let q (v : N) : T := fun j ↦ (v j : AddCircle (1 : ℝ))
  have hq : IsOpenQuotientMap q := (IsOpenQuotientMap.piMap
    (fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk)).comp
    (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).isOpenQuotientMap
  let lift (t : T) := hq.surjective.hasRightInverse.choose t
  have hl (t : T) : q (lift t) = t := hq.surjective.hasRightInverse.choose_spec t
  let d (y : ElementaryLieGroup m n r F) := elementaryPartial f i.2.1 i.2.2.1
    (y.1, lift y.2.1) y.2.2.1 y.2.2.2
  have hd (v : E × N) (z : Z) (b : F) :
      d (elementaryCover v z b) = elementaryPartial f i.2.1 i.2.2.1 v z b := by
    apply (elementaryPartial_descends _ _ _ _ _ (hf z b)).2
    exact Prod.ext rfl (Prod.ext (hl (q v.2)) rfl)
  have hdc : Continuous d := by
    apply (Homeomorph.prodAssoc E T (Z × F)).isQuotientMap.continuous_iff.mpr
    apply continuous_prod_of_discrete_right.mpr
    intro z
    apply (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp
    exact ((elementaryPartial_descends _ _ _ _ _ (hf z.1 z.2)).1.continuous).congr
      (fun w ↦ (hd w z.1 z.2).symm)
  have hdz {y : ElementaryLieGroup m n r F} (hy : y ∉ tsupport f) : d y = 0 := by
    let v : E × N := (y.1, lift y.2.1)
    let p (w : E × N) := elementaryCover w y.2.2.1 y.2.2.2
    have hp : Continuous p := continuous_fst.prodMk ((hq.continuous.comp continuous_snd).prodMk continuous_const)
    have hpv : p v = y := Prod.ext rfl (Prod.ext (hl y.2.1) rfl)
    have hv : v ∉ tsupport (f ∘ p) := fun hv ↦ hy (hpv ▸ tsupport_comp_subset_preimage f hp hv)
    have h0 (j : ℕ) : iteratedFDeriv ℝ j (f ∘ p) v = 0 := by
      by_contra hn
      exact hv (support_iteratedFDeriv_subset j hn)
    dsimp only [d, elementaryPartial]
    change (iteratedFDeriv ℝ _ (f ∘ p) v) _ = 0
    rw [h0]
    rfl
  let w (y : ElementaryLieGroup m n r F) : ℂ :=
    ((∏ j, (y.1 j : ℂ) ^ i.1 j) * (∏ j, (y.2.2.1 j : ℂ) ^ i.2.2.2 j)) * d y
  have hw : Continuous w := by
    apply Continuous.mul _ hdc
    apply Continuous.mul
    · fun_prop
    · exact (continuous_of_discreteTopology (f := fun z : Z ↦ ∏ j, (z j : ℂ) ^ i.2.2.2 j)).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hwK : HasCompactSupport w := HasCompactSupport.intro hc fun y hy ↦ by simp [w, hdz hy]
  obtain ⟨C,hC⟩ := hw.bounded_above_of_compact_support hwK
  apply lt_of_le_of_lt (b := ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
  refine iSup_le fun v ↦ iSup_le fun a ↦ iSup_le fun b ↦ ?_
  rw [ENNReal.coe_nnreal_eq]
  apply ENNReal.ofReal_le_ofReal
  have h := hC (elementaryCover v a b)
  dsimp only [w] at h
  rw [hd] at h
  exact h


end

/-- Compact support descends from a realization to its elementary test. -/
private theorem weightedCutoff_stage_compact_of_realization (a : BruhatStructuralPair G) (e : ElementaryLCAPresentation a.quotient)
    (s : SchwartzBruhatStage e) (h : HasCompactSupport (schwartzBruhatStageRealization a e s)) :
    HasCompactSupport s.val := by
  let R := schwartzBruhatStageRealization a e s
  let ψ (x : a.val.1) := (e.equiv (QuotientGroup.mk x)).toAdd
  have hψ : Continuous ψ := continuous_toAdd.comp (e.equiv.continuous.comp QuotientGroup.continuous_mk)
  have hc : IsCompact (Subtype.val ⁻¹' tsupport R : Set a.val.1) :=
    (a.val.1.isClosed_of_isOpen a.property.1).isClosedEmbedding_subtypeVal.isCompact_preimage h
  apply HasCompactSupport.intro (hc.image hψ)
  intro y hy
  obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective (e.equiv.symm (Multiplicative.ofAdd y))
  have hxy : ψ x = y := congrArg Multiplicative.toAdd ((congrArg e.equiv hx).trans (e.equiv.apply_symm_apply _))
  have hx' : x.val ∉ tsupport R := fun hh ↦ hy ⟨x,hh,hxy⟩
  have he := schwartzBruhatStageRealization_apply a e s x.val
  rw [dite_eq_left x.property] at he
  exact hxy ▸ he.symm.trans (image_eq_zero_of_notMem_tsupport hx')

/-- Realize a product with one compactly supported factor on a common structural stage. -/
private theorem weightedCutoff_schwartzBruhat_mul
    (u v : SchwartzBruhat G) (hu : HasCompactSupport u.val) :
    ∃ w : SchwartzBruhat G, ∀ x, w x = u x * v x := by
  classical
  obtain ⟨a, e, s, hs⟩ := (mem_schwartzBruhatSubmodule_iff u.val).1 u.property
  obtain ⟨b, f, t, ht⟩ := (mem_schwartzBruhatSubmodule_iff v.val).1 v.property
  let : IsDirectedOrder (BruhatStructuralPair G) := bruhatStructuralPair_filtered.2
  obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
  let d := Classical.choice c.elementary
  obtain ⟨i, hi, _⟩ := schwartzBruhatStage_transition hac e d
  obtain ⟨j, hj, _⟩ := schwartzBruhatStage_transition hbc f d
  let p := i s
  let q := j t
  have hp : schwartzBruhatStageRealization c d p = u.val := (hi s).trans hs
  have hq : schwartzBruhatStageRealization c d q = v.val := (hj t).trans ht
  have hpc : HasCompactSupport p.val :=
    weightedCutoff_stage_compact_of_realization c d p (hp.symm ▸ hu)
  let r : SchwartzBruhatStage d :=
    ⟨fun x ↦ p x * q x, weightedCutoff_elementarySchwartz_of_compactSupport
      (fun z k ↦ (p.property.1 z k).mul (q.property.1 z k)) (hpc.mul_right (f' := q.val))⟩
  refine ⟨schwartzBruhatStageInclusion c d r, fun x ↦ ?_⟩
  change schwartzBruhatStageRealization c d r x = u.val x * v.val x
  rw [← hp, ← hq]
  simp only [schwartzBruhatStageRealization_apply]
  split_ifs
  · rfl
  · exact (zero_mul _).symm

section WeightedProductNorm

set_option quotPrecheck false

open MeasureTheory IsDedekindDomain NumberField
open scoped NNReal NumberField.AdeleRing

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "Aₛ" => SAdeleRing F S
local notation "Bₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "prodNorm(" u ")" =>
  ((∏ w : InfinitePlace F, ‖(u : Aₛ).1 w‖ ^ w.mult) * ∏ v : S, ‖(u : Aₛ).2 v‖)
local notation "unitNorm(" g ")" => ((sIdeleNorm F S g).val : ℝ)

private theorem prodNorm_eq_unitNorm (g : Aₛˣ) : prodNorm(g.val) = unitNorm(g) := by
  let evaluate : (Aₛˣ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval g))
  change prodNorm(g.val) = evaluate (sIdeleNorm F S)
  simp only [sIdeleNorm, map_mul, map_prod]
  rfl

private def risingNormCutoff (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * r - 1)

private def weightedNormCutoff (s : ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  risingNormCutoff n r * Complex.exp ((Real.log r : ℂ) * s)

/-- The compact frequency bump multiplied by the rising product-norm phase. -/
def sLocalWeightedFrequencySymbol (s : ℂ) (b : ℕ → Bₛ) (n : ℕ) (u : Aₛ) : ℂ :=
  weightedNormCutoff s n (prodNorm(u)) * b n (Multiplicative.ofAdd u)

/-- The value of the weighted frequency symbol on every additive S-adele. -/
theorem sLocalWeightedFrequencySymbol_apply (s : ℂ) (b : ℕ → Bₛ) (n : ℕ) (u : Aₛ) :
    sLocalWeightedFrequencySymbol s b n u =
      ((Real.smoothTransition (((n : ℝ) + 1) * prodNorm(u) - 1) : ℂ) *
        Complex.exp ((Real.log (prodNorm(u)) : ℂ) * s)) * b n (Multiplicative.ofAdd u) := by
  rw [sLocalWeightedFrequencySymbol, weightedNormCutoff, risingNormCutoff]

private theorem weightedNormCutoff_of_small (s : ℂ) (n : ℕ) {r : ℝ}
    (hr : r ≤ ((n : ℝ) + 1)⁻¹) : weightedNormCutoff s n r = 0 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h := mul_le_mul_of_nonneg_left hr hn.le
  rw [mul_inv_cancel₀ hn.ne'] at h
  simp [weightedNormCutoff, risingNormCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

private theorem contDiff_weightedNormCutoff (s : ℂ) (n : ℕ) :
    ContDiff ℝ (∞ : ℕ∞ω) (weightedNormCutoff s n) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r = 0
  · subst r
    have hh : ∀ᶠ r : ℝ in 𝓝 0, r ≤ ((n : ℝ) + 1)⁻¹ := Iic_mem_nhds (by positivity)
    exact contDiffAt_const.congr_of_eventuallyEq
      (hh.mono fun _ hr' ↦ weightedNormCutoff_of_small s n hr')
  · change ContDiffAt ℝ (∞ : ℕ∞ω) (fun r : ℝ ↦
      (risingNormCutoff n r : ℂ) * Complex.exp ((Real.log r : ℂ) * s)) r
    have h₁ : ContDiff ℝ (∞ : ℕ∞ω) (fun r : ℝ ↦ (risingNormCutoff n r : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))
    have hLog : ContDiffAt ℝ (∞ : ℕ∞ω) (fun x : ℝ ↦ (Real.log x : ℂ)) r :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp r (Real.contDiffAt_log.mpr hr)
    exact h₁.contDiffAt.mul (Complex.contDiff_exp.contDiffAt.comp r (hLog.mul contDiffAt_const))

private theorem eventually_risingNormCutoff_eq_one (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, risingNormCutoff n r = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / r)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs : 2 / r ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hp := (div_le_iff₀ hr).mp hs
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

/-- The compact frequency cutoffs exhaust the additive S-adeles. -/
theorem exists_sAdeleSchwartz_compactCutoff_exhaustion :
    ∃ b : ℕ → Bₛ,
      (∀ n, HasCompactSupport (b n).val) ∧ (∀ n u, ‖b n u‖ ≤ 1) ∧
        ∀ u, ∀ᶠ n in atTop, b n u = 1 := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : T2Space (Multiplicative Aₛ) :=
    inferInstanceAs (T2Space (((w : InfinitePlace F) → w.Completion) × FinitePlaceProduct F S))
  let : LocallyCompactSpace (Multiplicative Aₛ) := inferInstanceAs (LocallyCompactSpace Aₛ)
  let : SigmaCompactSpace (Multiplicative Aₛ) :=
    inferInstanceAs (SigmaCompactSpace (((w : InfinitePlace F) → w.Completion) × FinitePlaceProduct F S))
  exact exists_schwartzBruhat_compactCutoff_exhaustion

set_option maxHeartbeats 600000 in
/-- The explicit weighted frequency symbol has a Schwartz–Bruhat Fourier
realization and its factors tend to one on the S-ideles. -/
theorem exists_sLocal_weightedFrequencyCutoffs_explicit
    (η : Bₛ) (s : ℂ)
    (b : ℕ → Bₛ) (hbC : ∀ n, HasCompactSupport (b n).val)
    (hb : ∀ n u, ‖b n u‖ ≤ 1) (hbLim : ∀ u, ∀ᶠ n in atTop, b n u = 1) :
    ∃ q : ℕ → Aₛˣ → ℂ,
      (∀ n g, sLocalWeightedFrequencySymbol s b n g.val = q n g * (unitNorm(g) : ℂ) ^ s) ∧
      (∀ n g, ‖q n g‖ ≤ 1) ∧ (∀ g, Tendsto (fun n ↦ q n g) atTop (𝓝 1)) ∧
      (∀ n, ∃ h : Bₛ, ∀ u : Aₛ,
        h (Multiplicative.ofAdd u) =
          sLocalWeightedFrequencySymbol s b n u *
            sAdeleSchwartzFourier η (Multiplicative.ofAdd u)) := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let : T2Space (Multiplicative Aₛ) :=
    inferInstanceAs (T2Space (((w : InfinitePlace F) → w.Completion) × FinitePlaceProduct F S))
  let : LocallyCompactSpace (Multiplicative Aₛ) := inferInstanceAs (LocallyCompactSpace Aₛ)
  choose H hH using fun n ↦
    weightedCutoff_schwartzBruhat_mul (b n) (sAdeleSchwartzFourier η) (hbC n)
  have hHC (n : ℕ) : HasCompactSupport (H n).val := by
    have he : (H n).val = (b n).val * (sAdeleSchwartzFourier η).val := funext (hH n)
    exact he.symm ▸ (hbC n).mul_right
  let f (n : ℕ) := sAdeleSchwartzFourier (sAdeleSchwartzFourier (sAdeleSchwartzFourier (H n)))
  have hFourier (n : ℕ) : sAdeleSchwartzFourier (f n) = H n := by
    ext x
    change sAdeleSchwartzFourier (f n) (Multiplicative.ofAdd x.toAdd) =
      H n (Multiplicative.ofAdd x.toAdd)
    dsimp only [f]
    rw [sLocal_fourier_inversion, sLocal_fourier_inversion, neg_neg]
  let q (n : ℕ) (g : Aₛˣ) := (risingNormCutoff n (unitNorm(g)) : ℂ) * b n (Multiplicative.ofAdd g.val)
  have hpos (g : Aₛˣ) : 0 < unitNorm(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro n g
    simp only [sLocalWeightedFrequencySymbol, q, prodNorm_eq_unitNorm, weightedNormCutoff,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hpos g).ne'),
      Complex.ofReal_log (hpos g).le]
    ac_rfl
  · intro n g
    have h₀ := Real.smoothTransition.nonneg (((n : ℝ) + 1) * unitNorm(g) - 1)
    have h₁ := Real.smoothTransition.le_one (((n : ℝ) + 1) * unitNorm(g) - 1)
    dsimp only [q, risingNormCutoff]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    simpa using mul_le_mul h₁ (hb n (Multiplicative.ofAdd g.val)) (norm_nonneg _) zero_le_one
  · intro g
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_risingNormCutoff_eq_one (unitNorm(g)) (hpos g),
      hbLim (Multiplicative.ofAdd g.val)] with n h₁ h₂
    simp [q, h₁, h₂]
  · intro n
    have hplateau : EqOn (weightedNormCutoff s n) (fun _ ↦ weightedNormCutoff s n 0)
        (Icc 0 (((n : ℝ) + 1)⁻¹)) := by
      intro r hr
      rw [weightedNormCutoff_of_small s n hr.2, weightedNormCutoff_of_small s n (by positivity)]
    obtain ⟨g, _, hF, _⟩ := sLocalTraceFourierCutoff_realize_compact_band
      (weightedNormCutoff s n) (contDiff_weightedNormCutoff s n) (by positivity)
      hplateau (f n) (hFourier n ▸ hHC n)
    refine ⟨sAdeleSchwartzFourier g, fun u ↦ ?_⟩
    rw [hF, hFourier, hH]
    exact (mul_assoc _ _ _).symm

/-- A compact Schwartz–Bruhat exhaustion realizes bounded frequency cutoffs
of the product-norm weight. On the S-ideles the cutoff factors tend to one. -/
theorem exists_sLocal_weightedFrequencyCutoffs
    (η : Bₛ) (s : ℂ)
    (b : ℕ → Bₛ) (hbC : ∀ n, HasCompactSupport (b n).val)
    (hb : ∀ n u, ‖b n u‖ ≤ 1) (hbLim : ∀ u, ∀ᶠ n in atTop, b n u = 1) :
    ∃ (ρ : ℕ → Aₛ → ℂ) (q : ℕ → Aₛˣ → ℂ),
      (∀ n g, ρ n g.val = q n g * (unitNorm(g) : ℂ) ^ s) ∧
      (∀ n g, ‖q n g‖ ≤ 1) ∧ (∀ g, Tendsto (fun n ↦ q n g) atTop (𝓝 1)) ∧
      (∀ n, ∃ h : Bₛ, ∀ u : Aₛ,
        h (Multiplicative.ofAdd u) = ρ n u * sAdeleSchwartzFourier η (Multiplicative.ofAdd u)) := by
  obtain ⟨q, hρ, hqBound, hqLim, hRealize⟩ :=
    exists_sLocal_weightedFrequencyCutoffs_explicit η s b hbC hb hbLim
  exact ⟨sLocalWeightedFrequencySymbol s b, q, hρ, hqBound, hqLim, hRealize⟩

local notation "Jₛ" => SIdeleQuotient F S
local notation "chart(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

/-- The actual weighted inverse Fourier cutoffs have a zeta integral limit
with two Tate factors. The additive frequency tests need only be
Schwartz–Bruhat functions. -/
theorem exists_sLocalZetaIntegral_twoTate_weightedFrequencyCutoffs
    (η : Bₛ) (χ : PontryaginDual Jₛ) (w s : ℂ)
    (hw : w.re = 1 / 2) (hs : s.re = 0) :
    ∃ (ρ : ℕ → Aₛ → ℂ) (q : ℕ → Aₛˣ → ℂ),
      (∀ n g, ρ n g.val = q n g * (unitNorm(g) : ℂ) ^ s) ∧
      (∀ n g, ‖q n g‖ ≤ 1) ∧ (∀ g, Tendsto (fun n ↦ q n g) atTop (𝓝 1)) ∧
      (∀ n, ∃ h : Bₛ, ∀ u : Aₛ,
        h (Multiplicative.ofAdd u) = ρ n u * sAdeleSchwartzFourier η (Multiplicative.ofAdd u)) ∧
      Tendsto (fun n ↦ ∫ g : Aₛˣ,
        sLocalTraceFourierCutoff (ρ n) η g.val * chart(χ) w (QuotientGroup.mk g)
          ∂sMultiplicativeTamagawaMeasure F S) atTop
        (𝓝 (sLocalRhoFactor (chart(χ) w) * sLocalRhoFactor (chart(χ⁻¹) (1 + s - w)) *
          sLocalIdelicZetaIntegral η (chart(χ) (w - s)))) := by
  obtain ⟨b, hbC, hb, hbLim⟩ := exists_sAdeleSchwartz_compactCutoff_exhaustion (F := F) (S := S)
  obtain ⟨ρ, q, hρ, hqBound, hqLim, hRealize⟩ := exists_sLocal_weightedFrequencyCutoffs η s b hbC hb hbLim
  exact ⟨ρ, q, hρ, hqBound, hqLim, hRealize,
    tendsto_sLocalZetaIntegral_twoTate_weightedFourierCutoff η χ w s hw hs ρ q hρ hqBound hqLim hRealize⟩

end WeightedProductNorm

end RiemannMasullo

open WithLp
open NumberField NumberField.InfinitePlace
open scoped Classical SchwartzMap

namespace RiemannMasullo

open IsDedekindDomain
open scoped TensorProduct PiTensorProduct NumberField.AdeleRing

set_option maxHeartbeats 1300000 in
/-- The compact frequency exhaustion uses the same fixed smooth bump in each archimedean
block and an increasing ball in each finite completion. -/
theorem exists_sAdeleSchwartz_coordinate_cutoffs
    {F : Type*} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (R : S → ℝ) (hR : ∀ v, 0 ≤ R v) :
    ∃ b : ℕ → SchwartzBruhat (Multiplicative (SAdeleRing F S)),
      (∀ (n : ℕ) (x : SAdeleRing F S), b n (Multiplicative.ofAdd x) =
        ((∏ i, archEuclideanUnitBump (((n : ℝ) + 1)⁻¹ • (archTamagawaEuclideanChart F x.1) i)) : ℝ) *
          ∏ v : S, (Metric.closedBall (0 : v.val.adicCompletion F) (R v + (n : ℝ) + 1)).indicator
            (fun _ ↦ (1 : ℂ)) (x.2 v)) ∧
      (∀ n, HasCompactSupport (b n).val) ∧
      (∀ n x, ‖b n x‖ ≤ 1) ∧
      (∀ x, ∀ᶠ n in atTop, b n x = 1) := by
  classical
  let P := PiLp 2 (ArchEuclideanBlock F)
  let arch (n : ℕ) (x : P) := ∏ i, archEuclideanUnitBump (((n : ℝ) + 1)⁻¹ • x i)
  have hArchSmooth (n : ℕ) : ContDiff ℝ (∞) (fun x : P ↦ (arch n x : ℂ)) := by
    apply Complex.ofRealCLM.contDiff.comp
    apply contDiff_prod
    intro i _
    let A : P →L[ℝ] ArchEuclideanBlock F i :=
      (((n : ℝ) + 1)⁻¹) • PiLp.proj 2 (ArchEuclideanBlock F) i
    have hA : ContDiff ℝ (∞) (fun y : P ↦ A y) := A.contDiff
    exact (contDiff_archEuclideanUnitBump (V := ArchEuclideanBlock F i)).comp hA
  let (i : _ ) : ProperSpace (ArchEuclideanBlock F i) := FiniteDimensional.proper ℝ _
  have hArchCompact (n : ℕ) : HasCompactSupport (fun x : P ↦ (arch n x : ℂ)) := by
    have h := hasCompactSupport_archEuclideanUnitBump_prod (E := ArchEuclideanBlock F)
      (((n : ℝ) + 1)⁻¹) (by positivity)
    have hEq : Function.support (fun x : P ↦ (arch n x : ℂ)) = Function.support (arch n) := by
      ext x
      simp [Function.mem_support]
    change IsCompact (closure (Function.support (fun x : P ↦ (arch n x : ℂ))))
    rw [hEq]
    exact h
  obtain ⟨J, hJ⟩ := archEuclideanSchwartzBruhat_equiv F
  let archB (n : ℕ) := J ((hArchCompact n).toSchwartzMap (hArchSmooth n))
  have hArchEval (n : ℕ) (x : InfiniteAdeleRing F) :
      archB n (Multiplicative.ofAdd x) = (arch n (archTamagawaEuclideanChart F x) : ℂ) := hJ _ _
  let K (n : ℕ) (v : S) := Metric.closedBall (0 : v.val.adicCompletion F) (R v + (n : ℝ) + 1)
  let fin (n : ℕ) (v : S) := (K n v).indicator (fun _ ↦ (1 : ℂ))
  have hK (n : ℕ) (v : S) : IsCompact (K n v) := by
    let : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
    exact isCompact_closedBall _ _
  have hFin (n : ℕ) (v : S) := (mem_finitePlaceSchwartz_iff F v.val (fin n v)).mpr (by
    have hO : IsOpen (K n v) := IsUltrametricDist.isOpen_closedBall _ (by have := hR v; positivity)
    refine ⟨(IsLocallyConstant.iff_exists_open _).mpr ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ K n v
      · exact ⟨K n v, hO, hx, fun y hy ↦ by simp [fin, indicator_of_mem hx, indicator_of_mem hy]⟩
      · exact ⟨(K n v)ᶜ, Metric.isClosed_closedBall.isOpen_compl, hx, fun y hy ↦ by
          simp [fin, indicator_of_notMem hx, indicator_of_notMem hy]⟩
    · apply HasCompactSupport.of_support_subset_isCompact (hK n v)
      intro x hx
      by_contra h
      exact hx (indicator_of_notMem h _))
  choose finB hFinEval using hFin
  obtain ⟨e, he⟩ := sAdeleSchwartz_inductiveTensor_equiv F S
  let b (n : ℕ) := e (archB n ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, finB n v))
  have hb (n : ℕ) (x : SAdeleRing F S) : b n (Multiplicative.ofAdd x) =
      (arch n (archTamagawaEuclideanChart F x.1) : ℂ) * ∏ v, fin n v (x.2 v) := by
    change e (archB n ⊗ₜ[ℂ] (⨂ₜ[ℂ] v, finB n v)) (Multiplicative.ofAdd x) = _
    rw [he, hArchEval]
    simp_rw [hFinEval]
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro n
    let V := ArchEuclideanBlock F
    let D : P ≃L[ℝ] mixedEmbedding.mixedSpace F :=
      (PiLp.continuousLinearEquiv 2 ℝ V).trans
        (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ V)
    let E := (infiniteAdeleHomeomorphMixedSpace F).trans D.symm.toHomeomorph
    have hEA (x : InfiniteAdeleRing F) : E x = archTamagawaEuclideanChart F x := rfl
    let T := E ⁻¹' tsupport (fun x : P ↦ (arch n x : ℂ))
    have hT : IsCompact T := E.isCompact_preimage.mpr (hArchCompact n)
    let U := univ.pi (K n)
    have hU : IsCompact U := isCompact_univ_pi (hK n)
    apply HasCompactSupport.of_support_subset_isCompact (hT.prod hU)
    intro x hx
    have hx' : b n (Multiplicative.ofAdd x) ≠ 0 := hx
    rw [hb] at hx'
    refine ⟨?_, ?_⟩
    · change E x.1 ∈ tsupport (fun x : P ↦ (arch n x : ℂ))
      rw [hEA]
      apply subset_tsupport
      exact left_ne_zero_of_mul hx'
    · change ∀ v ∈ (univ : Set S), x.2 v ∈ K n v
      intro v _
      by_contra hv
      have hz : fin n v (x.2 v) = 0 := indicator_of_notMem hv _
      exact hx' (by rw [Finset.prod_eq_zero (Finset.mem_univ v) hz, mul_zero])
  · intro n x
    rw [show b n x = b n (Multiplicative.ofAdd x.toAdd) from rfl, hb, norm_mul, norm_prod,
      Complex.norm_real, Real.norm_eq_abs]
    have hArchAbs : |arch n (archTamagawaEuclideanChart F x.toAdd.1)| ≤ 1 := by
      change |∏ i, archEuclideanUnitBump (((n : ℝ) + 1)⁻¹ • (archTamagawaEuclideanChart F x.toAdd.1) i)| ≤ 1
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      intro i _
      have hi := archEuclideanUnitBump_mem_Icc ((((n : ℝ) + 1)⁻¹) • (archTamagawaEuclideanChart F x.toAdd.1) i)
      exact (abs_of_nonneg hi.1).trans_le hi.2
    have hFinNorm : (∏ v, ‖fin n v (x.toAdd.2 v)‖) ≤ 1 := by
      apply Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      intro v _
      by_cases hv : x.toAdd.2 v ∈ K n v
      · simp only [fin, indicator_of_mem hv, norm_one, le_refl]
      · simp only [fin, indicator_of_notMem hv, norm_zero, zero_le_one]
    simpa only [one_mul] using mul_le_mul hArchAbs hFinNorm
      (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)) zero_le_one
  · intro x
    have hA (i : _) : ∀ᶠ n : ℕ in atTop, ‖(archTamagawaEuclideanChart F x.toAdd.1) i‖ ≤ (n : ℝ) + 1 := by
      obtain ⟨m, hm⟩ := exists_nat_ge ‖(archTamagawaEuclideanChart F x.toAdd.1) i‖
      exact (eventually_ge_atTop m).mono fun n hn ↦ hm.trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    have hF (v : S) : ∀ᶠ n : ℕ in atTop, x.toAdd.2 v ∈ K n v := by
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x.toAdd.2 v‖
      filter_upwards [eventually_ge_atTop m] with n hn
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hn
      change dist (x.toAdd.2 v) 0 ≤ R v + (n : ℝ) + 1
      rw [dist_zero_right]
      linarith [hR v]
    filter_upwards [eventually_all.mpr hA, eventually_all.mpr hF] with n ha hf
    rw [show b n x = b n (Multiplicative.ofAdd x.toAdd) from rfl, hb]
    have ha' (i : _) : archEuclideanUnitBump (((n : ℝ) + 1)⁻¹ • (archTamagawaEuclideanChart F x.toAdd.1) i) = 1 := by
      apply archEuclideanUnitBump_eq_one
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      exact (div_le_one (by positivity)).mpr (ha i)
    have hArchOne : arch n (archTamagawaEuclideanChart F x.toAdd.1) = 1 :=
      Finset.prod_eq_one (fun i _ ↦ ha' i)
    have hFinOne : (∏ v, fin n v (x.toAdd.2 v)) = 1 :=
      Finset.prod_eq_one (fun v _ ↦ indicator_of_mem (hf v) _)
    rw [hArchOne, hFinOne, Complex.ofReal_one, one_mul]

end RiemannMasullo
