module

public import RiemannMasullo.Ch12_TraceGeometric.Sec2
public import RiemannMasullo.Ch12_TraceGeometric.Sec2_TrueDiagonalCube
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Data.ZMod.Basic
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # A rank-one kernel irregular on the true lifted diagonal

For Proposition 12.2.2.2(4), pp. 508–511, take a two-sheet cover of real
three-space. The two Haar averages are taken at the identity pair. The
quotient average vanishes at each dyadic radius. The lift with a normalized
indentation has no finite limit.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Filter Set Topology
open scoped Pointwise

namespace RiemannMasullo.TrueDiagonal

local notation "X" => Fin 3 → ℝ
local notation "Y" => Multiplicative X
local notation "Z" => Multiplicative (ZMod 2)
local notation "G" => Z × Y

local instance : MeasurableSpace Z := borel Z
local instance : BorelSpace Z := ⟨rfl⟩
local instance : BorelSpace Y := inferInstanceAs (BorelSpace X)

/-- The deck group of the two-sheet covering. -/
def deck : Subgroup G := (MonoidHom.snd Z Y).ker

private def deckPoint (i : ZMod 2) : deck := ⟨(Multiplicative.ofAdd i, 1), rfl⟩

private def deckEquiv : (ZMod 2) ≃ deck where
  toFun := deckPoint
  invFun h := Multiplicative.toAdd h.val.1
  left_inv _ := rfl
  right_inv h := by
    apply Subtype.ext
    exact Prod.ext rfl (show h.val.2 = 1 from h.property).symm

private instance : Fintype deck := Fintype.ofEquiv (ZMod 2) deckEquiv

/-- The finite deck subgroup is closed in the cover. -/
theorem isClosed_deck : IsClosed (deck : Set G) := isClosed_eq continuous_snd continuous_const

/-- The deck subgroup has the discrete topology. -/
theorem discreteTopology_deck : DiscreteTopology deck := inferInstance

private theorem count_deck (f : deck → ℝ) :
    ∫ h, f h ∂Measure.count = f (deckPoint 0) + f (deckPoint 1) := by
  rw [integral_count, ← Equiv.sum_comp deckEquiv f]
  exact Fin.sum_univ_two _

/-- The two complementary values of the indentation on the covering group. -/
def twoSheetIndentation (g : G) : ℝ :=
  if g.1 = 1 then firstSheet (Multiplicative.toAdd g.2) else 1-firstSheet (Multiplicative.toAdd g.2)

private theorem deck_integral_one (g : G) :
    (∫ h : deck, twoSheetIndentation ((h : G)⁻¹ * g) ∂Measure.count) = 1 := by
  rw [count_deck]
  obtain ⟨i,y⟩ := g
  have h (i : ZMod 2) : twoSheetIndentation ((deckPoint 0 : G)⁻¹ * (Multiplicative.ofAdd i, y)) +
      twoSheetIndentation ((deckPoint 1 : G)⁻¹ * (Multiplicative.ofAdd i, y)) = 1 := by
    fin_cases i <;> simp +decide [twoSheetIndentation, deckPoint]
  exact h i.toAdd

private theorem sat_eq (K : Set G) :
    (QuotientGroup.mk' deck) ⁻¹' (QuotientGroup.mk' deck '' K) = univ ×ˢ (Prod.snd '' K) := by
  ext g
  constructor
  · rintro ⟨k,hk,he⟩
    have hz : k.2⁻¹ * g.2 = 1 := QuotientGroup.eq.mp he
    exact ⟨trivial,k,hk,(inv_mul_eq_one.mp hz)⟩
  · rintro ⟨_,k,hk,he⟩
    exact ⟨k,hk,QuotientGroup.eq.mpr (show k.2⁻¹*g.2 = 1 by rw [he,inv_mul_cancel])⟩

/-- This is an indentation in the sense of Definition 12.2.1.3. -/
theorem isIndentation_twoSheet : IsIndentation deck Measure.count twoSheetIndentation := by
  classical
  refine ⟨?_, ?_, ?_, fun x ↦ ⟨Integrable.of_finite, deck_integral_one x⟩⟩
  · let e (i : Z) : ℝ := if i = 1 then 1 else 0
    have he : Continuous (fun g : G ↦ e g.1) := (continuous_of_discreteTopology (f := e)).comp continuous_fst
    have ha := firstSheet_smooth.continuous.comp (continuous_toAdd.comp (continuous_snd : Continuous (Prod.snd : G → Y)))
    convert! (he.mul ha).add (((continuous_const (y := (1 : ℝ))).sub he).mul ((continuous_const (y := (1 : ℝ))).sub ha)) using 1
    ext g
    by_cases h : g.1 = 1 <;> simp [twoSheetIndentation, e, h]
  · intro x
    unfold twoSheetIndentation
    split_ifs
    · exact (firstSheet_mem_Icc _).1
    · exact sub_nonneg.mpr (firstSheet_mem_Icc _).2
  · intro K hK
    rw [sat_eq]
    exact (isCompact_univ.prod (hK.image continuous_snd)).inter_left (isClosed_tsupport _)

/-- Read the base coordinate on the quotient of the two-sheet cover. -/
def baseChart : G ⧸ deck →* Y :=
  QuotientGroup.lift deck (MonoidHom.snd Z Y) (le_refl _)

/-- The quotient rank-one kernel transferred through its group chart. -/
def trueDiagonalQuotientKernel (p : (G ⧸ deck) × (G ⧸ deck)) : ℂ :=
  (quotientKernel ((baseChart p.1).toAdd,(baseChart p.2).toAdd) : ℝ)

/-- Embed the three-dimensional base at sheet identity. -/
def zeroSheet (x : X) : G := (1, Multiplicative.ofAdd x)

/-- At the exceptional point, the two normalized sheet weights have squared sum five eighths. -/
theorem trueDiagonalIndentationWeight_one :
    diagonalIndentationWeight deck Measure.count twoSheetIndentation (1 : G × G) = 5/8 := by
  rw [diagonalIndentationWeight, count_deck]
  norm_num [twoSheetIndentation, deckPoint, firstSheet]

/-- Formula (12.2.2.2) on two copies of the same sheet of the cover. -/
theorem trueDiagonalIndentationLift_apply (x y : X) :
    diagonalIndentationLift deck Measure.count twoSheetIndentation trueDiagonalQuotientKernel
      (zeroSheet x, zeroSheet y) = (sameSheetKernel (x,y) : ℝ) := by
  unfold diagonalIndentationLift diagonalIndentationWeight
  rw [count_deck]
  change (_ : ℂ) * (quotientKernel (x,y) : ℝ) = _
  rw [← Complex.ofReal_mul]
  congr 1
  simp [sameSheetKernel, twoSheetIndentation, zeroSheet, deckPoint]


local instance : MeasurableSpace (G ⧸ deck) := borel _
local instance : BorelSpace (G ⧸ deck) := ⟨rfl⟩

/-- The quotient of the two-sheet cover is homeomorphic to its base. -/
def quotientChart : X ≃ₜ G ⧸ deck where
  toFun x := QuotientGroup.mk (zeroSheet x)
  invFun q := (baseChart q).toAdd
  left_inv _ := rfl
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | _ g => exact QuotientGroup.eq.mpr (show g.2⁻¹ * g.2 = 1 by simp)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk deck).continuous.comp
    (continuous_const.prodMk continuous_ofAdd)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk deck).continuous_iff.mpr
    (continuous_toAdd.comp continuous_snd)

/-- The centered open cube for the maximum norm on real three-space. -/
def cube (r : ℝ) := ball (0 : X) r

/-- Counting measure in the sheet coordinate and Lebesgue measure in the base. -/
def coverHaar : Measure G := (Measure.count : Measure Z).prod (volume : Measure X)

/-- Lebesgue measure in the quotient chart. -/
def quotientHaar : Measure (G ⧸ deck) := Measure.map quotientChart volume

/-- The centered cube in the identity sheet. -/
def coverCube (r : ℝ) : Set G := {1} ×ˢ cube r

open scoped Pointwise ENNReal

private theorem coverCube_inv (r : ℝ) : (coverCube r)⁻¹ = coverCube r := by
  let B : Set Y := cube r
  change (({1} : Set Z) ×ˢ B)⁻¹ = {1} ×ˢ B
  rw [Set.inv_prod]
  congr 1
  · simp
  · change -(ball (0 : X) r) = ball 0 r
    simp

private theorem coverCube_mul (r : ℝ) (hr : 0 < r) : coverCube r * coverCube r = coverCube (2 * r) := by
  let B (t : ℝ) : Set Y := cube t
  change (({1} : Set Z) ×ˢ B r) * ({1} ×ˢ B r) = {1} ×ˢ B (2*r)
  rw [Set.prod_mul_prod_comm]
  congr 1
  · simp
  · change ball (0 : X) r + ball 0 r = ball 0 (2 * r)
    rw [ball_add_ball hr hr, zero_add, two_mul]

private theorem coverCube_mass (r : ℝ) : coverHaar (coverCube r) = volume (ball (0 : X) r) := by
  change ((Measure.count : Measure Z).prod (volume : Measure X)) (({1} : Set Z) ×ˢ ball 0 r) = _
  rw [Measure.prod_prod, Measure.count_singleton, one_mul]

/-- The identity sheet contains the dyadic cubes and is an indentation fundamental domain. -/
theorem trueDiagonal_isDiagonalIndentationSituation :
    IsDiagonalIndentationSituation deck coverHaar (({1} : Set Z) ×ˢ (univ : Set Y))
      (fun k : ℕ ↦ coverCube ((1 / 2 : ℝ) ^ k)) := by
  classical
  let D : Set G := {1} ×ˢ (univ : Set Y)
  have hD : IsOpen D := (isOpen_discrete _).prod isOpen_univ
  have hcD : IsClosed D := isClosed_singleton.prod isClosed_univ
  have hfd : IsIndentationFundamentalDomain deck coverHaar D := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hD.interior_eq]
      exact ⟨1, rfl, trivial⟩
    · intro x
      let h : deck := ⟨(x.1⁻¹, 1), rfl⟩
      refine ⟨h, ⟨inv_mul_cancel _, trivial⟩, ?_⟩
      intro a ha
      apply Subtype.ext
      refine Prod.ext ?_ (show a.val.2 = 1 from a.property)
      exact eq_inv_of_mul_eq_one_left (show a.val.1 * x.1 = 1 from ha.1)
    · intro h hh
      rw [hcD.closure_eq]
      suffices D ∩ h • D = ∅ by rw [this, measure_empty]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, y, hy, hxy⟩
      have h1 : h.val.1 = 1 := by
        have he : h.val.1 * y.1 = x.1 := congrArg Prod.fst hxy
        rw [show y.1 = 1 from hy.1, show x.1 = 1 from hx.1, mul_one] at he
        exact he
      exact hh (Subtype.ext <| Prod.ext h1 (show h.val.2 = 1 from h.property))
  have hopen (r : ℝ) : IsOpen (coverCube r) :=
    (isOpen_discrete ({1} : Set Z)).prod (show IsOpen (ball (0 : X) r) from isOpen_ball)
  have hr (k : ℕ) : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have hpos {r : ℝ} (hr : 0 < r) : 0 < coverHaar (coverCube r) := by
    rw [coverCube_mass]
    exact isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩
  have hfin (r : ℝ) : coverHaar (coverCube r) < ∞ := by
    rw [coverCube_mass]
    exact measure_ball_lt_top
  refine ⟨hfd, ⟨⟨?_, ?_, 9, by norm_num, ?_⟩, ?_⟩, ?_⟩
  · intro k
    exact ⟨⟨rfl, mem_ball_self (hr _)⟩, (hopen _).measurableSet.nullMeasurableSet, hpos (hr _), hfin _⟩
  · intro i j hij
    exact Set.prod_mono Subset.rfl (ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij))
  · intro k
    rw [coverCube_inv, coverCube_mul _ (hr _)]
    refine ⟨hpos (mul_pos two_pos (hr _)), ?_⟩
    rw [coverCube_mass, coverCube_mass, Measure.addHaar_ball_mul_of_pos volume 0 (by norm_num : 0 < (2 : ℝ))]
    simp only [Module.finrank_fin_fun]
    apply ENNReal.mul_lt_mul_left (by simpa only [← coverCube_mass] using (hpos (hr k)).ne')
      (by simpa only [← coverCube_mass] using (hfin ((1/2 : ℝ)^k)).ne)
    norm_num
  · intro W hW
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hW
    change B ∈ 𝓝 (0 : X) at hB
    obtain ⟨ε, hε, hBε⟩ := Metric.mem_nhds_iff.mp hB
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
    exact ⟨k, (Set.prod_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hA))
      ((ball_subset_ball hk.le).trans hBε)).trans hAB⟩
  · intro k
    refine ⟨Set.prod_mono Subset.rfl (subset_univ _), hopen _, ?_, coverCube_inv _⟩
    change IsCompact (closure (({1} : Set Z) ×ˢ (cube ((1/2 : ℝ)^k) : Set Y)))
    rw [closure_prod_eq, isClosed_singleton.closure_eq]
    apply isCompact_singleton.prod
    change IsCompact (closure (ball (0 : X) _))
    exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)

/-- The identity sheet is connected, as required in the original domain condition. -/
theorem isConnected_twoSheetDomain : IsConnected (({1} : Set Z) ×ˢ (univ : Set Y)) :=
  isConnected_singleton.prod (show IsConnected (univ : Set X) from isConnected_univ)

private theorem cover_restrict (r : ℝ) :
    coverHaar.restrict (coverCube r) = (volume.restrict (cube r)).map zeroSheet := by
  change ((Measure.count : Measure Z).prod (volume : Measure X)).restrict (({1} : Set Z) ×ˢ cube r) =
    Measure.map (Prod.mk (1 : Z)) (volume.restrict (cube r))
  rw [← Measure.prod_restrict, Measure.restrict_singleton]
  simp only [Measure.count_singleton, one_smul, Measure.dirac_prod]

private theorem coverCube_image (r : ℝ) :
    QuotientGroup.mk' deck '' coverCube r = quotientChart '' cube r := by
  ext q
  constructor
  · rintro ⟨⟨z,y⟩,⟨hz,hy⟩,rfl⟩
    change z=1 at hz
    subst z
    exact ⟨y.toAdd,hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨zeroSheet x, ⟨rfl,hx⟩,rfl⟩

private theorem chartAverage {G' : Type*} [CommGroup G'] [MeasurableSpace G'] {μ : Measure G'}
    [SFinite μ] {i : X → G'} (hi : MeasurableEmbedding i) {r : ℝ} {U : Set G'}
    (hres : μ.restrict U = Measure.map i (volume.restrict (cube r)))
    (K : G' × G' → ℂ) (f : X × X → ℝ) (hK : ∀ x y, K (i x,i y) = (f (x,y) : ℝ)) :
    dSequenceAverage (μ.prod μ) (U ×ˢ U) K 1 = (cubeMean r f : ℝ) := by
  have hm : μ.real U = volume.real (cube r) := by
    rw [← measureReal_restrict_apply_univ, hres, measureReal_def, Measure.map_apply hi.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, measureReal_def]
  rw [dSequenceAverage, one_smul, setAverage_eq, measureReal_prod_prod, hm, ← Measure.prod_restrict,
    hres, Measure.map_prod_map _ _ hi.measurable hi.measurable, (hi.prodMap hi).integral_map]
  change _ • (∫ p, K (i p.1,i p.2) ∂(volume.restrict (cube r)).prod (volume.restrict (cube r))) = _
  simp_rw [hK]
  rw [integral_complex_ofReal (f := f), Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rw [cubeMean, ← Measure.prod_restrict]
  rw [div_eq_inv_mul, pow_two]
  rfl

private theorem zeroSheet_embedding : MeasurableEmbedding zeroSheet :=
  (measurableEmbedding_prodMk_left (1 : Z)).comp MeasurableEquiv.multiplicative.measurableEmbedding

private instance : SFinite coverHaar := inferInstanceAs (SFinite ((Measure.count : Measure Z).prod (volume : Measure X)))
private instance : SFinite quotientHaar := by unfold quotientHaar; infer_instance

/-- The actual covering Haar averages in Definition 12.1.1.1 on the two copies of
the same lift have divergent real parts. -/
theorem trueDiagonal_coverAverage {r : ℝ} :
    dSequenceAverage (coverHaar.prod coverHaar) (coverCube r ×ˢ coverCube r)
      (diagonalIndentationLift deck Measure.count twoSheetIndentation trueDiagonalQuotientKernel) 1 =
      (cubeMean r sameSheetKernel : ℝ) :=
  chartAverage zeroSheet_embedding (cover_restrict _) _ _ trueDiagonalIndentationLift_apply

private theorem quotient_restrict (r : ℝ) :
    quotientHaar.restrict (QuotientGroup.mk' deck '' coverCube r) =
      Measure.map quotientChart (volume.restrict (cube r)) := by
  have hc : MeasurableEmbedding (quotientChart : X → G ⧸ deck) := quotientChart.toMeasurableEquiv.measurableEmbedding
  rw [coverCube_image, quotientHaar, hc.restrict_map,
    preimage_image_eq _ quotientChart.injective]

/-- The quotient averages vanish at the image of the same point. -/
theorem trueDiagonal_quotientAverage {r : ℝ} (hr : r ≤ 1) :
    let V := QuotientGroup.mk' deck '' coverCube r
    dSequenceAverage (quotientHaar.prod quotientHaar) (V ×ˢ V) trueDiagonalQuotientKernel 1 = 0 := by
  dsimp only
  rw [chartAverage quotientChart.toMeasurableEquiv.measurableEmbedding (quotient_restrict _) _ quotientKernel
    (fun _ _ ↦ rfl), quotientKernel_cubeMean_zero hr, Complex.ofReal_zero]

/-- On the true diagonal the rank-one quotient kernel is regular, while its
two-sheet indentation lift is irregular under the dyadic cube averages. -/
theorem trueDiagonal_regular_downstairs_irregular_upstairs :
    let U (k : ℕ) := coverCube ((1/2 : ℝ)^k)
    let V (k : ℕ) := QuotientGroup.mk' deck '' U k
    (1 : (G ⧸ deck) × (G ⧸ deck)) ∈ dSequenceRegularSet (quotientHaar.prod quotientHaar)
        (fun k ↦ V k ×ˢ V k) trueDiagonalQuotientKernel ∧
    (1 : G × G) ∉ dSequenceRegularSet (coverHaar.prod coverHaar) (fun k ↦ U k ×ˢ U k)
        (diagonalIndentationLift deck Measure.count twoSheetIndentation trueDiagonalQuotientKernel) := by
  dsimp only
  constructor
  · refine ⟨0, ?_⟩
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 0)).congr
      (fun k ↦ (trueDiagonal_quotientAverage (r := (1/2 : ℝ)^k) (pow_le_one₀ (by norm_num) (by norm_num))).symm)
  · rintro ⟨l, hl⟩
    have hr : Tendsto (fun k : ℕ ↦ (1/2 : ℝ)^k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
         .of_forall fun k ↦ (show 0 < (1/2 : ℝ)^k by positivity)⟩
    have hf := Complex.continuous_re.continuousAt.tendsto.comp hl
    simp only [trueDiagonal_coverAverage] at hf
    exact not_tendsto_nhds_of_tendsto_atTop (sameSheetKernel_cubeMean_tendsto.comp hr) l.re hf


private abbrev yVolume : Measure Y := (volume : Measure X)

private instance : SFinite yVolume := inferInstanceAs (SFinite (volume : Measure X))

private theorem baseHaar : yVolume.IsHaarMeasure := by
  let μ : Measure Y := (volume : Measure X)
  have : IsFiniteMeasureOnCompacts μ := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure X))
  have : μ.IsOpenPosMeasure := inferInstanceAs ((volume : Measure X).IsOpenPosMeasure)
  have : μ.IsMulLeftInvariant :=
    ⟨fun g ↦ Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure X)) g.toAdd⟩
  exact ⟨⟩

/-- The covering measure is counting measure on the two sheets times Lebesgue measure. -/
theorem coverHaar_isHaar : coverHaar.IsHaarMeasure := by
  have : yVolume.IsHaarMeasure := baseHaar
  have : (Measure.count : Measure Z).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  exact inferInstanceAs (Measure.IsHaarMeasure ((Measure.count : Measure Z).prod yVolume))

private def chartEquiv : Y ≃* G ⧸ deck where
  toFun y := quotientChart y.toAdd
  invFun := baseChart
  left_inv := quotientChart.left_inv
  right_inv := quotientChart.right_inv
  map_mul' a b := by change QuotientGroup.mk' deck ((1,a)*(1,b)) = _; rw [map_mul]; rfl

/-- The quotient chart transports Lebesgue measure to quotient Haar, with Weil's normalization. -/
theorem quotientHaar_isWeil : IsWeilQuotientMeasure deck coverHaar Measure.count quotientHaar := by
  have : yVolume.IsHaarMeasure := baseHaar
  have : (Measure.count : Measure Z).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  have : coverHaar.IsHaarMeasure := coverHaar_isHaar
  have : DiscreteTopology deck := inferInstance
  have : (Measure.count : Measure deck).IsHaarMeasure := count_isHaarMeasure_of_discreteTopology
  have hμ : quotientHaar.IsHaarMeasure := chartEquiv.isHaarMeasure_map
    yVolume
    (quotientChart.continuous.comp continuous_toAdd) (continuous_ofAdd.comp quotientChart.symm.continuous)
  refine ⟨hμ, Measure.Regular.map quotientChart, ?_⟩
  intro f hf
  have hi := f.continuous.integrable_of_hasCompactSupport (μ := coverHaar) hf
  have hmap : MeasurableEmbedding (quotientChart : X → G ⧸ deck) :=
    quotientChart.toMeasurableEquiv.measurableEmbedding
  rw [quotientHaar, hmap.integral_map]
  change (∫ p : Z × Y, f p ∂(Measure.count : Measure Z).prod yVolume) = _
  rw [integral_prod_symm f hi]
  apply integral_congr_ae (.of_forall fun y ↦ ?_)
  change (∫ i : Z, f (i,y) ∂Measure.count) =
    lcaCosetIntegral deck Measure.count f (QuotientGroup.mk (zeroSheet y.toAdd))
  rw [lcaCosetIntegral_mk deck Measure.count f _ Integrable.of_finite, integral_count, integral_count,
    ← Equiv.sum_comp deckEquiv (fun h : deck ↦ f (zeroSheet y.toAdd * (h : G)))]
  change (∑ i : ZMod 2, f (Multiplicative.ofAdd i,y)) =
    ∑ i : ZMod 2, f (zeroSheet y.toAdd * (deckPoint i : G))
  simp [zeroSheet,deckPoint]


/-- The quotient kernel is the product of two square-integrable functions.
In particular its diagonal is absolutely integrable. -/
theorem trueDiagonalQuotientKernel_factorization :
    ∃ f g : (G ⧸ deck) → ℂ, MemLp f 2 quotientHaar ∧ MemLp g 2 quotientHaar ∧
      (∀ x y, trueDiagonalQuotientKernel (x,y) = f x * g y) ∧
      Integrable (fun q ↦ trueDiagonalQuotientKernel (q,q)) quotientHaar := by
  let f (q : G ⧸ deck) : ℂ := quotientFactor (quotientChart.symm q)
  let g (q : G ⧸ deck) : ℂ := cutoff (quotientChart.symm q)
  have he : MeasurableEmbedding (quotientChart : X → G ⧸ deck) :=
    quotientChart.toMeasurableEquiv.measurableEmbedding
  have hf : MemLp f 2 quotientHaar := by
    rw [quotientHaar, he.memLp_map_measure_iff]
    simpa only [Function.comp_def, f, Homeomorph.symm_apply_apply, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.comp_memLp' quotientFactor_memLp
  have hg : MemLp g 2 quotientHaar := by
    rw [quotientHaar, he.memLp_map_measure_iff]
    have hc : MemLp (fun x : X ↦ cutoff x) 2 volume :=
      cutoff.continuous.memLp_of_hasCompactSupport cutoff.hasCompactSupport
    simpa only [Function.comp_def, g, Homeomorph.symm_apply_apply, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.comp_memLp' hc
  have hfg (x y : G ⧸ deck) : trueDiagonalQuotientKernel (x,y) = f x * g y := by
    exact Complex.ofReal_mul _ _
  refine ⟨f, g, hf, hg, hfg, (hf.integrable_mul hg).congr (.of_forall fun q ↦ ?_)⟩
  change f q * g q = trueDiagonalQuotientKernel (q,q)
  exact (hfg q q).symm


/-- The kernel is locally integrable on the quotient product as required in
Proposition 12.2.2.2(4). -/
theorem trueDiagonalQuotientKernel_locallyIntegrable :
    LocallyIntegrable trueDiagonalQuotientKernel (quotientHaar.prod quotientHaar) := by
  obtain ⟨f,g,hf,hg,hfg,_⟩ := trueDiagonalQuotientKernel_factorization
  have hμ : quotientHaar.IsHaarMeasure := quotientHaar_isWeil.1
  rw [locallyIntegrable_iff]
  intro K hK
  let A := Prod.fst '' K
  let B := Prod.snd '' K
  have : IsFiniteMeasure (quotientHaar.restrict A) :=
    isFiniteMeasure_restrict.mpr ((hK.image continuous_fst).measure_lt_top.ne)
  have : IsFiniteMeasure (quotientHaar.restrict B) :=
    isFiniteMeasure_restrict.mpr ((hK.image continuous_snd).measure_lt_top.ne)
  have ha : IntegrableOn f A quotientHaar := (hf.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hb : IntegrableOn g B quotientHaar := (hg.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have h : IntegrableOn (fun p : (G ⧸ deck) × (G ⧸ deck) ↦ f p.1 * g p.2) (A ×ˢ B)
      (quotientHaar.prod quotientHaar) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    exact ha.mul_prod hb
  apply (h.mono_set (fun p hp ↦ ⟨⟨p,hp,rfl⟩,⟨p,hp,rfl⟩⟩)).congr
  exact .of_forall fun p ↦ (hfg p.1 p.2).symm

/-- At every other quotient diagonal point the kernel is continuous. -/
theorem trueDiagonalQuotientKernel_continuousAt {q : G ⧸ deck} (hq : q ≠ 1) :
    ContinuousAt trueDiagonalQuotientKernel (q,q) := by
  let z := quotientChart.symm q
  have hz : z ≠ 0 := by
    intro h
    apply hq
    calc q = quotientChart z := (quotientChart.apply_symm_apply q).symm
         _ = 1 := by rw [h]; rfl
  have hsing : ContinuousAt singularFactor z := by
    unfold singularFactor
    exact (continuous_apply 0).continuousAt.mul
      ((Real.continuousAt_rpow_const _ _ (.inl (norm_ne_zero_iff.mpr hz))).comp continuous_norm.continuousAt)
  have hleft : ContinuousAt quotientFactor z := cutoff.continuous.continuousAt.mul hsing
  change ContinuousAt (fun p : (G ⧸ deck) × (G ⧸ deck) ↦ ((quotientFactor (quotientChart.symm p.1) *
    cutoff (quotientChart.symm p.2) : ℝ) : ℂ)) (q,q)
  have h1 : ContinuousAt (fun p : (G ⧸ deck) × (G ⧸ deck) ↦ quotientFactor (quotientChart.symm p.1)) (q,q) :=
    hleft.comp (g := quotientFactor) (f := fun p : (G ⧸ deck) × (G ⧸ deck) ↦ quotientChart.symm p.1)
      (x := (q,q)) (quotientChart.symm.continuous.comp continuous_fst).continuousAt
  have h2 : Continuous (fun p : (G ⧸ deck) × (G ⧸ deck) ↦ cutoff (quotientChart.symm p.2)) :=
    cutoff.continuous.comp (quotientChart.symm.continuous.comp continuous_snd)
  exact Complex.continuous_ofReal.continuousAt.comp (h1.mul h2.continuousAt)

private theorem tendsto_dSequenceAverage_of_continuousAt
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] {m : Measure A} [m.IsHaarMeasure]
    {V : ℕ → Set A} (hV : IsDPrimeSequence m V) {f : A → ℂ} {x : A}
    (hf : ContinuousAt f x) (hi : IntegrableAtFilter f (𝓝 x) m) :
    Tendsto (fun k ↦ dSequenceAverage m (V k) f x) atTop (𝓝 (f x)) := by
  obtain ⟨I, hI, hi⟩ := hi
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let W := I ∩ f ⁻¹' closedBall (f x) (ε / 2)
  have hW : W ∈ 𝓝 x := inter_mem hI (hf.preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hε)))
  have hpre : (fun y : A ↦ x * y) ⁻¹' W ∈ 𝓝 (1 : A) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨N, hN⟩ := hV.2 _ hpre
  filter_upwards [eventually_ge_atTop N] with k hk
  have hsub : x • V k ⊆ W := smul_set_subset_iff.mpr fun _ hy ↦ hN (hV.1.2.1 hk hy)
  have hmem := (ae_restrict_mem₀ ((hV.1.1 k).2.1.smul x)).mono fun y hy ↦ (hsub hy).2
  have h₀ : m (x • V k) ≠ 0 := by simpa only [measure_smul] using (hV.1.1 k).2.2.1.ne'
  have hfin : m (x • V k) ≠ ∞ := by simpa only [measure_smul] using (hV.1.1 k).2.2.2.ne
  exact ((convex_closedBall (f x) (ε/2)).set_average_mem isClosed_closedBall h₀ hfin hmem
    (hi.mono_set (hsub.trans inter_subset_left)) : _ ∈ closedBall _ _).trans_lt (half_lt_self hε)

local notation "Q" => G ⧸ deck

/-- The quotient kernel is regular at every point of the quotient diagonal. -/
theorem trueDiagonalQuotientKernel_regular_on_diagonal (q : Q) :
    let V (k : ℕ) := QuotientGroup.mk' deck '' coverCube ((1/2 : ℝ)^k)
    (q,q) ∈ dSequenceRegularSet (quotientHaar.prod quotientHaar) (fun k ↦ V k ×ˢ V k)
      trueDiagonalQuotientKernel := by
  dsimp only
  rcases eq_or_ne q 1 with rfl | hq
  · exact trueDiagonal_regular_downstairs_irregular_upstairs.1
  have : IsClosed (deck : Set G) := isClosed_deck
  have : DiscreteTopology deck := discreteTopology_deck
  have : coverHaar.IsHaarMeasure := coverHaar_isHaar
  have : quotientHaar.IsHaarMeasure := quotientHaar_isWeil.1
  let V (k : ℕ) := QuotientGroup.mk' deck '' coverCube ((1/2 : ℝ)^k)
  have hV : IsDPrimeSequence quotientHaar V :=
    trueDiagonal_isDiagonalIndentationSituation.quotient deck isClosed_deck quotientHaar_isWeil
  have : (quotientHaar.prod quotientHaar).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have rectSeq [mQ : MeasurableSpace (Q × Q)] (hm : mQ = borel _)
      (η : Measure (Q × Q)) [η.IsHaarMeasure]
      (hrect : ∀ s t : Set Q, MeasurableSet s → MeasurableSet t →
        η (s ×ˢ t) = quotientHaar s * quotientHaar t) :
      IsDPrimeSequence η (fun n ↦ V n ×ˢ V n) := by
    subst mQ
    exact IsDPrimeSequence.prod hrect hV hV
  have hVV := rectSeq BorelSpace.measurable_eq _ (fun s t _ _ ↦ Measure.prod_prod s t)
  exact ⟨_, tendsto_dSequenceAverage_of_continuousAt hVV (trueDiagonalQuotientKernel_continuousAt hq)
    (trueDiagonalQuotientKernel_locallyIntegrable (q,q))⟩

end RiemannMasullo.TrueDiagonal
