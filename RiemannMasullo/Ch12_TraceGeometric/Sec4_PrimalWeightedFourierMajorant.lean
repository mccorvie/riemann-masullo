module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_PrimalWeightedCutoffLimit
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedCutoffExhaustion
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SAdeleFourierBlocks
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FiniteLocalCutoffAtoms
import RiemannMasullo.Ch03_IdelicZeta.Sec3
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Uniform primal Fourier bound for the weighted frequency cutoffs

Each finite-place atom has constant norm. The archimedean estimate is uniform
in the resulting finite product norm, so the exact Tamagawa Fubini formula
combines the local bounds. The multiplicative half-density majorant then
passes to the uncut primal Mellin integral.
-/

open Finset Filter IsDedekindDomain MeasureTheory NumberField Set
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical NNReal NumberField.AdeleRing Topology

public noncomputable section

namespace RiemannMasullo

/-- Disjoint finite cells in each coordinate give the exact product-indicator
expansion when the source has the prescribed value on each cell tuple. -/
private theorem eq_sum_prod_indicator_of_disjoint_finiteCells
    {ι U : Type*} [Fintype ι] [DecidableEq ι] {X J : ι → Type*}
    (T : (i : ι) → Finset (J i)) (D : (i : ι) → J i → Set (X i))
    (a : ((i : ι) → J i) → U → ℂ) (f : U → ((i : ι) → X i) → ℂ)
    (hCover : ∀ u x, f u x ≠ 0 → ∀ i, ∃ j ∈ T i, x i ∈ D i j)
    (hValue : ∀ u x j, j ∈ Fintype.piFinset T → (∀ i, x i ∈ D i (j i)) → f u x = a j u)
    (hDisjoint : ∀ i, ∀ j ∈ T i, ∀ k ∈ T i, j ≠ k → Disjoint (D i j) (D i k))
    (u : U) (x : (i : ι) → X i) :
    f u x = ∑ j ∈ Fintype.piFinset T, a j u * ∏ i, (D i (j i)).indicator 1 (x i) := by
  classical
  by_cases h : ∀ i, ∃ j ∈ T i, x i ∈ D i j
  · choose j hj hjx using h
    have hjT : j ∈ Fintype.piFinset T := Fintype.mem_piFinset.mpr hj
    rw [Finset.sum_eq_single j, hValue u x j hjT hjx]
    · have hProd : (∏ i, (D i (j i)).indicator (1 : X i → ℂ) (x i)) = 1 :=
        Finset.prod_eq_one (fun i _ ↦ indicator_of_mem (hjx i) _)
      rw [hProd, mul_one]
    · intro k hk hkj
      have hdiff : ∃ i, k i ≠ j i := by
        by_contra hn
        exact hkj (funext fun i ↦ not_not.mp (not_exists.mp hn i))
      obtain ⟨i, hi⟩ := hdiff
      have hnot : x i ∉ D i (k i) := fun hx ↦
        Set.disjoint_left.mp (hDisjoint i _ (Fintype.mem_piFinset.mp hk i) _ (hj i) hi) hx (hjx i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hnot _), mul_zero]
    · exact fun hz ↦ (hz hjT).elim
  · have hf : f u x = 0 := by by_contra hn; exact h (hCover u x hn)
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [hf]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hh : x i ∉ D i (j i) := fun hx ↦ hi ⟨j i, Fintype.mem_piFinset.mp hj i, hx⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hh _), mul_zero]


end RiemannMasullo

namespace RiemannMasullo

set_option quotPrecheck false


variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "B" => SchwartzBruhat (Multiplicative A)
local notation "P(" x ")" =>
  ((∏ w : InfinitePlace F, ‖(x : A).1 w‖ ^ w.mult) * ∏ v : S, ‖(x : A).2 v‖)

/-- At each fixed compact cutoff stage, the nonzero part of the rising
product-norm cutoff stays above a positive radius at every finite place. -/
private theorem exists_pos_finite_norm_floor_of_compact_product_cutoff
    (b : B) (hb : HasCompactSupport b.val) (n : ℕ) :
    ∃ δ : S → ℝ, (∀ v, 0 < δ v) ∧
      ∀ x : A, b (Multiplicative.ofAdd x) ≠ 0 →
        Real.smoothTransition (((n : ℝ) + 1) * P(x) - 1) ≠ 0 →
        ∀ v : S, δ v < ‖x.2 v‖ := by
  classical
  let rest (v : S) (x : Multiplicative A) :=
    (∏ w : InfinitePlace F, ‖x.toAdd.1 w‖ ^ w.mult) *
      ∏ u ∈ Finset.univ.erase v, ‖x.toAdd.2 u‖
  have hC (v : S) : Continuous (rest v) := by
    change Continuous (fun x : A ↦ _)
    exact (continuous_finsetProd _ (fun w _ ↦ ((continuous_apply w).comp continuous_fst).norm.pow _)).mul
      (continuous_finsetProd _ (fun u _ ↦ ((continuous_apply u).comp continuous_snd).norm))
  obtain ⟨E, hE⟩ : ∃ E : S → ℝ, ∀ v x, x ∈ tsupport b.val → ‖rest v x‖ ≤ E v := by
    choose E hE using fun v ↦ hb.exists_bound_of_continuousOn (hC v).continuousOn
    exact ⟨E, hE⟩
  let C (v : S) := ((n : ℝ) + 1) * max 1 (E v)
  have hCpos (v : S) : 0 < C v := mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨fun v ↦ (C v)⁻¹, fun v ↦ inv_pos.mpr (hCpos v), ?_⟩
  intro x hx hTheta v
  have hPos : 1 < ((n : ℝ) + 1) * P(x) := by
    by_contra h
    exact hTheta (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)))
  have hNorm : P(x) = rest v (Multiplicative.ofAdd x) * ‖x.2 v‖ := by
    change (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) * (∏ u : S, ‖x.2 u‖) =
      ((∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) *
        (∏ u ∈ Finset.univ.erase v, ‖x.2 u‖)) * ‖x.2 v‖
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
  have hRest : rest v (Multiplicative.ofAdd x) ≤ max 1 (E v) :=
    (le_abs_self _).trans ((hE v _ (subset_tsupport _ hx)).trans (le_max_right _ _))
  rw [hNorm, ← mul_assoc] at hPos
  have hp := hPos.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRest (by positivity)) (norm_nonneg _))
  change (C v)⁻¹ < ‖x.2 v‖
  rw [← one_div]
  exact (div_lt_iff₀ (hCpos v)).mpr (by simpa only [C, mul_comm] using hp)


end RiemannMasullo

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "B" => SchwartzBruhat (Multiplicative A)
local notation "A∞" => InfiniteAdeleRing F
local notation "K(" v ")" => ((v : S).val.adicCompletion F)
local notation "μ" => sAdditiveTamagawaMeasure F S
local notation "ν∞" => Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)
local notation "χ" => sAdeleStandardCharacter F S
local notation "P(" x ")" =>
  ((∏ w : InfinitePlace F, ‖(x : A).1 w‖ ^ w.mult) * ∏ v : S, ‖(x : A).2 v‖)
local notation "I" => {w : InfinitePlace F // w.IsReal} ⊕ {w : InfinitePlace F // w.IsComplex}
local notation "M∞(" y ")" => ∏ w : InfinitePlace F, (1 + ‖(y : A).1 w‖ ^ w.mult)⁻¹
local notation "Mf(" y ")" => ∏ v : S, (1 + ‖(y : A).2 v‖)⁻¹
local notation "atom(" D ")" => (D).indicator (fun _ ↦ (1 : ℂ))

local instance instWeightedProductArchCompletionMeasurable (w : InfinitePlace F) :
    MeasurableSpace w.Completion := borel _
local instance instWeightedProductArchCompletionBorel (w : InfinitePlace F) :
    BorelSpace w.Completion := ⟨rfl⟩
local instance instWeightedProductArchCompletionSecondCountable (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
local instance instWeightedProductArchAdelesMeasurable : MeasurableSpace A∞ :=
  inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
local instance instWeightedProductArchCompletionHaar (w : InfinitePlace F) :
    (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
  infiniteLocalAdditiveTamagawaMeasure_haar F w
local instance instWeightedProductFiniteCompletionMeasurable (v : S) : MeasurableSpace K(v) := borel _
local instance instWeightedProductFiniteCompletionBorel (v : S) : BorelSpace K(v) := ⟨rfl⟩
local instance instWeightedProductFiniteCompletionProper (v : S) : ProperSpace K(v) :=
  properSpace_adicCompletion v.val
local instance instWeightedProductFiniteCompletionHaar (v : S) :
    (finiteLocalAdditiveTamagawaMeasure F v.val).IsAddHaarMeasure :=
  finiteLocalAdditiveTamagawaMeasure_isAddHaar F v.val
local instance instWeightedProductSAdeleMeasurable : MeasurableSpace A := instMeasurableSpaceSAdeleRing F S

set_option maxHeartbeats 1600000 in
/-- The actual weighted compact frequency cutoff has one product Fourier majorant
for every stage of the chosen coordinate exhaustion. -/
theorem exists_uniform_tamagawaFourier_weighted_cutoff_majorant
    (s : ℂ) (hs : s.re = 0) (R : S → ℝ) (hR : ∀ v, 0 ≤ R v)
    (b : ℕ → B) (hbC : ∀ n, HasCompactSupport (b n).val)
    (hb : ∀ (n : ℕ) (x : A), b n (Multiplicative.ofAdd x) =
      ((∏ i : I, archEuclideanUnitBump (((n : ℝ) + 1)⁻¹ • (archTamagawaEuclideanChart F x.1) i)) : ℝ) *
        ∏ v : S, atom(Metric.closedBall (0 : K(v)) (R v + (n : ℝ) + 1)) (x.2 v))
    (η : B) :
    let ρ (n : ℕ) (x : A) :=
      (Real.smoothTransition (((n : ℝ) + 1) * P(x) - 1) : ℂ) *
        Complex.exp ((Real.log P(x) : ℂ) * s) * b n (Multiplicative.ofAdd x)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Integrable (fun x ↦ ρ n x * η (Multiplicative.ofAdd x)) μ ∧
      ∀ y : A, ‖tamagawaFourier μ χ (fun x ↦ ρ n x * η (Multiplicative.ofAdd x)) y‖ ≤
        C * (M∞(y) * Mf(y)) := by
  intro ρ
  apply exists_uniform_tamagawaFourier_bound_of_pure ρ (fun y ↦ M∞(y) * Mf(y)) _ η
  intro f g h
  let g₀ (v : S) (x : K(v)) := g v (Multiplicative.ofAdd x)
  have hLocal (v : S) := (mem_finitePlaceSchwartz_iff F v.val (g₀ v)).mp ⟨g v, fun _ ↦ rfl⟩
  choose Ba Ca hBa hCa hAtoms using fun v : S ↦
    exists_selected_finiteLocal_cutoff_atoms v.val (g₀ v) (hLocal v).1 (hLocal v).2
  obtain ⟨BArch, hBArch, hArch⟩ := exists_bound_archFiniteCellCutoffCoefficient F f s hs
  let B₀ := ∏ v, Ba v
  let C₀ := ∏ v, Ca v
  have hB₀ : 0 ≤ B₀ := Finset.prod_nonneg fun v _ ↦ hBa v
  have hC₀ : 0 ≤ C₀ := Finset.prod_nonneg fun v _ ↦ hCa v
  refine ⟨(B₀ * BArch) * C₀, mul_nonneg (mul_nonneg hB₀ hBArch) hC₀, fun n ↦ ?_⟩
  obtain ⟨δ, hδ, hFloor⟩ := exists_pos_finite_norm_floor_of_compact_product_cutoff (b n) (hbC n) n
  let Rₙ (v : S) := R v + (n : ℝ) + 1
  have hRₙ (v : S) : 1 ≤ Rₙ v := by dsimp [Rₙ]; linarith [hR v, Nat.cast_nonneg (α := ℝ) n]
  choose T D l c hDis hCov hConst hCell hTail using fun v : S ↦ hAtoms v (Rₙ v) (δ v) (hRₙ v) (hδ v)
  let J (v : S) := K(v) ⊕ ℕ
  let a (j : (v : S) → J v) := archFiniteCellCutoffCoefficient F f s (∏ v, c v (j v))
    (∏ v, l v (j v)) n
  let d (v : S) (j : J v) := atom(D v j)
  let W (x : A) := ρ n x * h x
  have ha (j : (v : S) → J v) (hj : j ∈ Fintype.piFinset T) :=
    hArch (∏ v, c v (j v)) (∏ v, l v (j v)) n
      (Finset.prod_pos fun v _ ↦ (hCell v (j v) (Fintype.mem_piFinset.mp hj v)).1)
  have hDecomp (x : A) : W x =
      ∑ j ∈ Fintype.piFinset T, a j x.1 * ∏ v, d v (j v) (x.2 v) := by
    apply eq_sum_prod_indicator_of_disjoint_finiteCells T D a (fun u z ↦ W (u, z)) _ _ _ x.1 x.2
    · intro u z hn v
      let x : A := (u, z)
      have hn' : ρ n x * (f (Multiplicative.ofAdd x.1) * ∏ w, g₀ w (x.2 w)) ≠ 0 := hn
      have hg : g₀ v (x.2 v) ≠ 0 := by
        intro hz
        exact hn' (by rw [Finset.prod_eq_zero (Finset.mem_univ v) hz, mul_zero, mul_zero])
      have hρ : ρ n x ≠ 0 := left_ne_zero_of_mul hn'
      have hb₀ : b n (Multiplicative.ofAdd x) ≠ 0 := right_ne_zero_of_mul hρ
      have hΘ : Real.smoothTransition (((n : ℝ) + 1) * P(x) - 1) ≠ 0 := by
        intro hz
        apply hρ
        change (Real.smoothTransition (((n : ℝ) + 1) * P(x) - 1) : ℂ) *
          Complex.exp ((Real.log P(x) : ℂ) * s) * b n (Multiplicative.ofAdd x) = 0
        rw [hz, Complex.ofReal_zero, zero_mul, zero_mul]
      have hRad : ‖x.2 v‖ ≤ Rₙ v := by
        by_contra hnR
        have hz : atom(Metric.closedBall (0 : K(v)) (Rₙ v)) (x.2 v) = 0 := by
          apply indicator_of_notMem
          simpa only [Metric.mem_closedBall, dist_zero_right] using hnR
        exact hb₀ (by rw [hb]; rw [Finset.prod_eq_zero (Finset.mem_univ v) hz, mul_zero])
      exact hCov v _ hg (hFloor x hb₀ hΘ v).le hRad
    · intro u z j hj hmem
      let x : A := (u, z)
      have hcell (v : S) := hConst v (j v) (Fintype.mem_piFinset.mp hj v) (z v) (hmem v)
      have hl (v : S) : ‖z v‖ = l v (j v) := (hcell v).2.2.1
      have hc (v : S) : g₀ v (z v) = c v (j v) := (hcell v).2.2.2
      have hOne : (∏ v : S, atom(Metric.closedBall (0 : K(v)) (Rₙ v)) (z v)) = 1 :=
        Finset.prod_eq_one fun v _ ↦ indicator_of_mem
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hcell v).2.1) _
      have hb₁ : b n (Multiplicative.ofAdd x) =
          ((∏ i : I, archEuclideanUnitBump (((n : ℝ) + 1)⁻¹ • (archTamagawaEuclideanChart F u) i)) : ℝ) := by
        rw [hb]
        change _ * (∏ v : S, atom(Metric.closedBall (0 : K(v)) (Rₙ v)) (z v)) = _
        rw [hOne, mul_one]
      change ρ n x * (f (Multiplicative.ofAdd x.1) * ∏ v, g₀ v (z v)) = a j u
      simp only [ρ, hc, hb₁, archFiniteCellCutoffCoefficient, a,
        archCompletionNormProduct, x, hl, Complex.ofReal_prod]
      ring
    · intro v j hj k hk hne
      exact hDis v hj hk hne
  have hAint (j : (v : S) → J v) (hj : j ∈ Fintype.piFinset T) : Integrable (a j) ν∞ := (ha j hj).1
  have hDint (v : S) (j : J v) (hj : j ∈ T v) :
      Integrable (d v j) (finiteLocalAdditiveTamagawaMeasure F v.val) := (hCell v j hj).2.2
  let t (j : (v : S) → J v) (x : A) := a j x.1 * ∏ v, d v (j v) (x.2 v)
  have hTint (j : (v : S) → J v) (hj : j ∈ Fintype.piFinset T) : Integrable (t j) μ := by
    let bFin (z : (v : S) → K(v)) := ∏ v, d v (j v) (z v)
    let μFin := Measure.pi (fun v : S ↦ finiteLocalAdditiveTamagawaMeasure F v.val)
    have hbFin : Integrable bFin μFin :=
      Integrable.fintype_prod_dep (fun v ↦ hDint v (j v) (Fintype.mem_piFinset.mp hj v))
    change Integrable (fun x : A∞ × ((v : S) → K(v)) ↦ a j x.1 * bFin x.2) (ν∞.prod μFin)
    exact (hAint j hj).mul_prod hbFin
  constructor
  · change Integrable W μ
    have hSum : Integrable (fun x : A ↦ ∑ j ∈ Fintype.piFinset T, t j x) μ :=
      integrable_finsetSum (f := t) (Fintype.piFinset T) hTint
    exact hSum.congr (ae_of_all _ fun x ↦ (hDecomp x).symm)
  · intro y
    apply (norm_tamagawaFourier_sAdele_finiteBlocks_le T a d hDecomp hAint hDint y
      ((B₀ * BArch) * M∞(y)) ?_).trans
    · have hTail' (v : S) := hTail v (y.2 v)
      calc
        _ ≤ ((B₀ * BArch) * M∞(y)) * ∏ v, Ca v / (1 + ‖y.2 v‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (fun v _ ↦ hTail' v)
        _ = _ := by
          simp only [C₀, div_eq_mul_inv, Finset.prod_mul_distrib]
          ring
    · intro j hj
      have hAmp : ‖∏ v, c v (j v)‖ ≤ B₀ := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦
          (hCell v (j v) (Fintype.mem_piFinset.mp hj v)).2.1)
      exact ((ha j hj).2 y.1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAmp hBArch) (by positivity))


end RiemannMasullo

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSAdeleMeasurableSpaceSec1

local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "B" => SchwartzBruhat (Multiplicative A)
local notation "J" => SIdeleQuotient F S
local notation "μS" => sMultiplicativeTamagawaMeasure F S
local notation "P(" x ")" =>
  ((∏ w : InfinitePlace F, ‖(x : A).1 w‖ ^ w.mult) * ∏ v : S, ‖(x : A).2 v‖)
local notation "N(" g ")" => ((sIdeleNorm F S g).val : ℝ)
local notation "W(" x ")" =>
  ((∏ w : InfinitePlace F, (1 + ‖(x : A).1 w‖ ^ w.mult)) * ∏ v : S, (1 + ‖(x : A).2 v‖))
local notation "chart(" χ ")" =>
  quasiCharacterNormTwist (G := J) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

/-- Paper: (12.4.1.22)–(12.4.1.28), pp. 518–519.
Two Tate equations evaluate the uncut primal Mellin integral used in the
orbital comparison. -/
theorem sLocalTraceFourierCutoff_primalZeta_eq_twoTate
    (η : B) (χ : PontryaginDual J) (w s : ℂ) (hw : w.re = 1 / 2) (hs : s.re = 0) :
    let G (g : I) := sLocalTraceFourierCutoff (fun u ↦ ((P(u) : ℝ) : ℂ) ^ s) η g.val *
      chart(χ) w (QuotientGroup.mk g)
    Integrable G μS ∧
      ((∫ g, G g ∂μS) = sLocalRhoFactor (chart(χ) w) *
        sLocalRhoFactor (chart(χ⁻¹) (1 + s - w)) *
        sLocalIdelicZetaIntegral η (chart(χ) (w - s))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A,
        ‖sLocalTraceFourierCutoff (fun u ↦ ((P(u) : ℝ) : ℂ) ^ s) η x‖ ≤ C / W(x) := by
  obtain ⟨b, hbEval, hbC, hb, hbLim⟩ :=
    exists_sAdeleSchwartz_coordinate_cutoffs S (fun _ ↦ 0) (fun _ ↦ le_refl 0)
  obtain ⟨q, hρ, hqB, hqLim, hRealize⟩ := exists_sLocal_weightedFrequencyCutoffs_explicit η s b hbC hb hbLim
  obtain ⟨C, hC, hFourier⟩ := exists_uniform_tamagawaFourier_weighted_cutoff_majorant s hs
    (fun _ ↦ 0) (fun _ ↦ le_refl 0) b hbC hbEval (sAdeleSchwartzFourier η)
  have hStage (n : ℕ) (x : A) :
      ‖sLocalTraceFourierCutoff (sLocalWeightedFrequencySymbol s b n) η x‖ ≤ C / W(x) := by
    have hB := (hFourier n).2 (-x)
    change ‖tamagawaFourier (sAdditiveTamagawaMeasure F S)
      (sAdeleStandardCharacter F S) (fun u ↦ sLocalWeightedFrequencySymbol s b n u *
        sAdeleSchwartzFourier η (Multiplicative.ofAdd u)) (-x)‖ ≤ C / W(x)
    simp_rw [sLocalWeightedFrequencySymbol_apply]
    refine hB.trans_eq ?_
    change C * ((∏ w : InfinitePlace F, (1 + ‖-(x.1 w)‖ ^ w.mult)⁻¹) *
      (∏ v : S, (1 + ‖-(x.2 v)‖)⁻¹)) = _
    rw [div_eq_mul_inv, mul_inv]
    simp only [norm_neg, Finset.prod_inv_distrib]
  let M (g : I) := C * (Real.sqrt N(g) / W(g.val))
  have hM : Integrable M μS := (sLocalTamagawa_integrable_halfDensity_norm (F := F) S).const_mul C
  have hDom (n : ℕ) : ∀ᵐ g ∂μS,
      Real.sqrt N(g) * ‖sLocalTraceFourierCutoff (sLocalWeightedFrequencySymbol s b n) η g.val‖ ≤ M g := by
    apply ae_of_all
    intro g
    refine (mul_le_mul_of_nonneg_left (hStage n g.val) (Real.sqrt_nonneg _)).trans_eq ?_
    dsimp [M]
    ring
  obtain ⟨hInt, hEq⟩ := sLocalTraceFourierCutoff_primalZeta_eq_twoTate_of_dominated η χ w s hw hs
    (sLocalWeightedFrequencySymbol s b) q hρ hqB hqLim hRealize M hM hDom
  refine ⟨hInt, hEq, C, hC, fun x ↦ ?_⟩
  have hPoint := tendsto_sLocalTraceFourierCutoff_productNorm_cpow η s hs
    (sLocalWeightedFrequencySymbol s b) q hρ hqB hqLim hRealize x
  exact le_of_tendsto hPoint.norm (Eventually.of_forall fun n ↦ hStage n x)


end RiemannMasullo
