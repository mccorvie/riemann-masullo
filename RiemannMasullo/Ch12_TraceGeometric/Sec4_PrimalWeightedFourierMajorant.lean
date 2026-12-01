module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_PrimalWeightedCutoffLimit
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_WeightedCutoffExhaustion
import RiemannMasullo.Ch12_TraceGeometric.Sec4_SAdeleFourierBlocks
import RiemannMasullo.Ch12_TraceGeometric.Sec4_FiniteLocalCutoffAtoms
import RiemannMasullo.Ch03_IdelicZeta.Sec3
import Mathlib.MeasureTheory.Integral.Pi
import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Count
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Unique
import RiemannMasullo.ForMathlib.MeasureTheory.Measure.Haar.Units
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import RiemannMasullo.ForMathlib.Topology.Algebra.Group.Units
import RiemannMasullo.ForMathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Algebra.IsOpenUnits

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

section PrimalHalfDensityMajorant

open scoped ENNReal Pointwise WithZero

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ

local instance (w : InfinitePlace F) : MeasurableSpace w.Completion := borel _
local instance (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
local instance : MeasurableSpace (InfiniteAdeleRing F) :=
  inferInstanceAs (MeasurableSpace ((w : InfinitePlace F) → w.Completion))
local instance : MeasurableSpace Aₛ :=
  inferInstanceAs (MeasurableSpace (InfiniteAdeleRing F × ((v : S) → v.val.adicCompletion F)))

private local instance (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
private local instance (w : InfinitePlace F) : BorelSpace w.Completionˣ := ⟨by
  change (borel w.Completion).comap Units.val = _
  rw [← borel_comap, ← (Units.isEmbedding_val₀ (G₀ := w.Completion)).eq_induced]⟩
private local instance (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩
private local instance measurableSpace_finiteAdicUnits (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F)ˣ := borel _
private local instance (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F)ˣ := ⟨rfl⟩

omit [NumberField F] in
/-- A positive norm power at an infinite place becomes integrable against the multiplicative
Tamagawa measure after division by a sufficiently large power at infinity. -/
private theorem primal_infiniteLocalTamagawa_integrable_norm_rpow (w : InfinitePlace F) {σ : ℝ}
    (hσ : 0 < σ) (k : ℕ) (hk : (w.mult : ℝ) * σ < k) :
    SigmaFinite (infiniteLocalMultiplicativeTamagawaMeasure F w) ∧
    Integrable (fun u : w.Completionˣ ↦ ‖u.val‖ ^ ((w.mult : ℝ) * σ) / (max 1 ‖u.val‖) ^ k)
      (infiniteLocalMultiplicativeTamagawaMeasure F w) := by
  -- Convert the density-weighted integral to radial integration for additive Haar measure.
  let d := w.mult
  let ν := infiniteLocalAdditiveTamagawaMeasure F w
  let D (x : w.Completion) := (↑(‖x‖₊ ^ d) : ℝ≥0∞)⁻¹
  let U : Set w.Completion := {0}ᶜ
  have hU : U = range (Units.val : w.Completionˣ → w.Completion) := by
    ext x
    simpa [U] using (Units.exists_iff_ne_zero (p := (· = x))).symm
  have hmU : MeasurableSet U := (measurableSet_singleton (0 : w.Completion)).compl
  have he := (Units.isEmbedding_val₀ (G₀ := w.Completion)).measurableEmbedding (hU ▸ hmU)
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hDf : ∀ᵐ x ∂ν.restrict U, D x < ⊤ := by
    refine (ae_restrict_iff' hmU).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hp : 0 < ‖x‖₊ := NNReal.coe_pos.mp (norm_pos_iff.mpr hx)
    exact ENNReal.inv_lt_top.mpr (by dsimp [D]; positivity)
  have hRad (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
      [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = d) :
      Integrable (fun x : E ↦ ‖x‖ ^ ((d : ℝ) * σ - d) / (max 1 ‖x‖) ^ k) μ := by
    refine (integrable_fun_norm_addHaar μ (f := fun r : ℝ ↦
      r ^ ((d : ℝ) * σ - d) / (max 1 r) ^ k)).mpr ?_
    have hd₀ : 0 < d := InfinitePlace.mult_pos (w := w)
    have heq (r : ℝ) (hr : 0 < r) :
        r ^ (Module.finrank ℝ E - 1) • (r ^ ((d : ℝ) * σ - d) / (max 1 r) ^ k) =
          r ^ ((d : ℝ) * σ - 1) / (max 1 r) ^ k := by
      rw [smul_eq_mul, ← mul_div_assoc, hd, ← Real.rpow_natCast, ← Real.rpow_add hr,
        Nat.cast_sub hd₀, Nat.cast_one]
      congr 2
      ring
    refine IntegrableOn.congr_fun ?_ (fun r hr ↦ (heq r hr).symm) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    apply IntegrableOn.union
    · have hi : IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) * σ - 1)) (Ioc 0 1) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by
          have hp := mul_pos (Nat.cast_pos.mpr hd₀) hσ
          linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm
      refine hi.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      simp [max_eq_left hr.2]
    · have hi : IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) * σ - 1 - k)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
      refine hi.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      have hr' : 0 < r := zero_lt_one.trans hr
      rw [max_eq_right hr.le, ← Real.rpow_natCast, ← Real.rpow_sub hr']
  let f (x : w.Completion) := ‖x‖ ^ ((d : ℝ) * σ - d) / (max 1 ‖x‖) ^ k
  have hν : SigmaFinite ν ∧ Integrable f ν := by
    dsimp only [ν]
    by_cases hw : w.IsReal
    · rw [infiniteLocalAdditiveTamagawaMeasure, dite_eq_left hw]
      let e := (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm
      have hme := e.toHomeomorph.measurableEmbedding
      have hnorm (x : ℝ) : ‖e.toHomeomorph x‖ = ‖x‖ :=
        e.isometry.norm_map_of_map_zero (map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm) x
      exact ⟨hme.sigmaFinite_map, hme.integrable_map_iff.mpr (by
        simpa only [f, Function.comp_def, hnorm] using hRad ℝ volume (by simp [d, hw.mult_eq_one]))⟩
    · rw [infiniteLocalAdditiveTamagawaMeasure, dite_eq_right hw]
      have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
      let e := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw').symm
      have hme := e.toHomeomorph.measurableEmbedding
      have hnorm (x : ℂ) : ‖e.toHomeomorph x‖ = ‖x‖ :=
        e.isometry.norm_map_of_map_zero (map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw').symm) x
      rw [show (2 • (volume : Measure ℂ)) = (2 : ℝ≥0) • volume by
        rw [two_nsmul, ← one_add_one_eq_two, add_smul, one_smul]]
      change SigmaFinite (Measure.map e.toHomeomorph ((2 : ℝ≥0) • volume)) ∧
        Integrable f (Measure.map e.toHomeomorph ((2 : ℝ≥0) • volume))
      have hi : Integrable (f ∘ e.toHomeomorph) volume := by
        simpa only [f, Function.comp_def, hnorm] using
          hRad ℂ volume (by simp [Complex.finrank_real_complex, d, hw'.mult_eq_two])
      exact ⟨hme.sigmaFinite_map, hme.integrable_map_iff.mpr (hi.smul_measure_nnreal (c := 2))⟩
  let : SigmaFinite ν := hν.1
  have hmap : Measure.map Units.val (infiniteLocalMultiplicativeTamagawaMeasure F w) =
      (ν.restrict U).withDensity D := by
    rw [infiniteLocalMultiplicativeTamagawaMeasure, he.map_comap, ← hU,
      restrict_withDensity hmU]
  refine ⟨SigmaFinite.of_map _ he.measurable.aemeasurable (hmap ▸
    (SigmaFinite.withDensity_of_ne_top (hDf.mono fun _ h ↦ h.ne))), ?_⟩
  change Integrable ((fun x : w.Completion ↦
    ‖x‖ ^ ((d : ℝ) * σ) / (max 1 ‖x‖) ^ k) ∘ Units.val) _
  rw [← he.integrable_map_iff, hmap, integrable_withDensity_iff hD hDf]
  refine hν.2.restrict.congr ((ae_restrict_iff' hmU).mpr (ae_of_all _ fun x hx ↦ ?_))
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  dsimp [f, D]
  rw [ENNReal.toReal_inv, ← ENNReal.coe_pow, ENNReal.coe_toReal, NNReal.coe_pow, coe_nnNorm, div_mul_eq_mul_div,
    ← div_eq_mul_inv, Real.rpow_sub hx', Real.rpow_natCast]

/-- Uniformizer translates of the integer units give a geometric majorant
on the finite-place unit ball. -/
private theorem primalFiniteTamagawa_integrable_halfNorm_unitBall
    (v : HeightOneSpectrum (𝓞 F)) :
    SigmaFinite (finiteLocalMultiplicativeTamagawaMeasure F v) ∧
    Integrable ({u : (v.adicCompletion F)ˣ | ‖u.val‖ ≤ 1}.indicator
      (fun u ↦ Real.sqrt ‖u.val‖)) (finiteLocalMultiplicativeTamagawaMeasure F v) := by
  classical
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  let μ := finiteLocalMultiplicativeTamagawaMeasure F v
  let : ProperSpace K := properSpace_adicCompletion v
  let : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  let : SecondCountableTopology Kˣ := (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  let : μ.IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_haar F v
  refine ⟨inferInstance, ?_⟩
  let U : Set Kˣ := O.units
  have hUc : IsCompact U :=
    Submonoid.units_isCompact (isCompact_iff_compactSpace.mpr (compactSpace_adicCompletionIntegers v))
  let val : Valuation K ℤᵐ⁰ := Valued.v
  obtain ⟨π, hπ⟩ := val.exists_isUniformizer_of_isCyclic_of_nontrivial
  let p : Kˣ := Units.mk0 π.val hπ.ne_zero
  let q : ℝ := v.asIdeal.absNorm
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hqpos : 0 < q⁻¹ := inv_pos.mpr (zero_lt_one.trans hq)
  have hqlt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hp : ‖p.val‖ = q⁻¹ := norm_uniformizer_adicCompletion v _ hπ
  obtain ⟨e, hep, heι⟩ := finitePlace_unitDecomposition v p hp
  let ι := Units.map O.subtype.toMonoidHom
  have hdecomp (u : Kˣ) : u = p ^ (e u).1.toAdd * ι (e u).2 := by
    apply e.injective
    rw [map_mul, map_zpow, hep, heι]
    refine Prod.ext ?_ (by simp)
    change (e u).1.toAdd = (e u).1.toAdd * 1 + 0
    simp
  have hnorm (n : ℤ) (u : Kˣ) (hu : u ∈ U) : ‖(p ^ n * u).val‖ = q⁻¹ ^ n := by
    have hu' : ‖u.val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
      (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp hu)
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, hp, hu', mul_one]
  let shell (n : ℕ) := (fun u : Kˣ ↦ p ^ n * u) '' U
  have hshell (n : ℕ) : IsCompact (shell n) := hUc.image (continuous_const.mul continuous_id)
  have hm (n : ℕ) : μ (shell n) = μ U := measure_smul μ (p ^ n) U
  have hcover : {u : Kˣ | ‖u.val‖ ≤ 1} ⊆ ⋃ n : ℕ, shell n := by
    intro u hu
    have hz : ι (e u).2 ∈ U := ⟨(e u).2.val.property, (e u).2.inv.property⟩
    change ‖u.val‖ ≤ 1 at hu
    rw [hdecomp u, hnorm _ _ hz] at hu
    have hk := (zpow_le_one_iff_right_of_lt_one₀ hqpos hqlt).mp hu
    refine mem_iUnion.mpr ⟨(e u).1.toAdd.toNat, ι (e u).2, hz, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    exact (hdecomp u).symm
  have hB : MeasurableSet {u : Kˣ | ‖u.val‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp Units.continuous_val) continuous_const).measurableSet
  rw [integrable_indicator_iff hB]
  let f (u : Kˣ) := Real.sqrt ‖u.val‖
  have hf : Continuous f := (continuous_norm.comp Units.continuous_val).sqrt
  refine (integrableOn_iUnion_of_summable_integral_norm
    (fun n ↦ hf.continuousOn.integrableOn_compact (hshell n)) ?_).mono_set hcover
  have hsum : Summable (fun n : ℕ ↦ Real.sqrt (q⁻¹) ^ n) :=
    summable_geometric_of_lt_one (Real.sqrt_nonneg _) (by
      simpa using Real.sqrt_lt_sqrt hqpos.le hqlt)
  refine (hsum.mul_right (μ.real U)).congr fun n ↦ ?_
  have hEq : Set.EqOn (fun u : Kˣ ↦ ‖f u‖)
      (fun _ ↦ Real.sqrt (q⁻¹) ^ n) (shell n) := by
    rintro _ ⟨u, hu, rfl⟩
    change ‖Real.sqrt ‖(p ^ n * u).val‖‖ = _
    rw [← zpow_natCast, hnorm _ _ hu, zpow_natCast, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Real.sqrt_eq_rpow, Real.rpow_pow_comm hqpos.le]
  rw [setIntegral_congr_fun (hshell _).measurableSet hEq, setIntegral_const]
  change Real.sqrt (q⁻¹) ^ n * (μ U).toReal = (μ (shell n)).toReal * Real.sqrt (q⁻¹) ^ n
  rw [hm, mul_comm]

private theorem sqrt_div_one_add_inv {x : ℝ} (hx : 0 < x) :
    Real.sqrt x⁻¹ / (1 + x⁻¹) = Real.sqrt x / (1 + x) := by
  have hs := Real.sq_sqrt hx.le
  have hsum : (1 + x : ℝ) ≠ 0 := by positivity
  have hinvsum : (1 + x⁻¹ : ℝ) ≠ 0 := by positivity
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [Real.sqrt_inv]
  field_simp [hx.ne', hs0, hsum, hinvsum]
  nlinarith

/-- Inversion reduces the integrability of the symmetric local majorant to its unit ball. -/
private theorem integrable_sqrt_div_one_add_of_inv {G : Type*} [Inv G] [MeasurableSpace G]
    {μ : Measure G} {N : G → ℝ} (hN : Measurable N) (hpos : ∀ u, 0 < N u)
    (hNinv : ∀ u, N u⁻¹ = (N u)⁻¹)
    (hinv : MeasurePreserving (Inv.inv : G → G) μ μ)
    (hsmall : Integrable ({u : G | N u ≤ 1}.indicator (fun u ↦ Real.sqrt (N u))) μ) :
    Integrable (fun u ↦ Real.sqrt (N u) / (1 + N u)) μ := by
  let g : G → ℝ := fun u ↦ Real.sqrt (N u) / (1 + N u)
  let f : G → ℝ := {u : G | N u ≤ 1}.indicator (fun u ↦ Real.sqrt (N u))
  have hg : Measurable g := hN.sqrt.div (measurable_const.add hN)
  have hupper (u : G) : g u ≤ Real.sqrt (N u) :=
    div_le_self (Real.sqrt_nonneg _) (by linarith [hpos u])
  have hsymm (u : G) : g u⁻¹ = g u := by
    change Real.sqrt (N u⁻¹) / (1 + N u⁻¹) = Real.sqrt (N u) / (1 + N u)
    rw [hNinv, sqrt_div_one_add_inv (hpos u)]
  have hfn (u : G) : 0 ≤ f u := indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) _
  have hi : Integrable (fun u ↦ f u + f u⁻¹) μ :=
    hsmall.add (hinv.integrable_comp_of_integrable hsmall)
  refine hi.mono' hg.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ g u from
    div_nonneg (Real.sqrt_nonneg _) (by linarith [hpos u]))]
  by_cases hu : N u ≤ 1
  · have hfu : f u = Real.sqrt (N u) := indicator_of_mem hu _
    rw [hfu]
    exact (hupper u).trans (le_add_of_nonneg_right (hfn _))
  · have hu' : N u⁻¹ ≤ 1 := by
      rw [hNinv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hu)
    have hfu : f u⁻¹ = Real.sqrt (N u⁻¹) := indicator_of_mem hu' _
    rw [hfu, ← hsymm u]
    exact (hupper _).trans (le_add_of_nonneg_left (hfn _))

private theorem finiteLocalTamagawa_integrable_sqrt_div_one_add (v : HeightOneSpectrum (𝓞 F)) :
    Integrable (fun u : (v.adicCompletion F)ˣ ↦ Real.sqrt ‖u.val‖ / (1 + ‖u.val‖))
      (finiteLocalMultiplicativeTamagawaMeasure F v) := by
  let K := v.adicCompletion F
  let μ := finiteLocalMultiplicativeTamagawaMeasure F v
  let : ProperSpace K := properSpace_adicCompletion v
  let : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  let : SecondCountableTopology Kˣ :=
    (Units.isEmbedding_val₀ (G₀ := K)).secondCountableTopology
  let : μ.IsHaarMeasure := finiteLocalMultiplicativeTamagawaMeasure_haar F v
  refine integrable_sqrt_div_one_add_of_inv (continuous_norm.comp Units.continuous_val).measurable
    (fun u ↦ norm_pos_iff.mpr (Units.ne_zero u)) (fun u ↦ ?_)
    (Measure.measurePreserving_inv μ) (primalFiniteTamagawa_integrable_halfNorm_unitBall v).2
  simp only [Units.val_inv_eq_inv_val, norm_inv]

private theorem infiniteLocalTamagawa_integrable_sqrt_div_one_add (w : InfinitePlace F) :
    Integrable (fun u : w.Completionˣ ↦
      Real.sqrt (‖u.val‖ ^ w.mult) / (1 + ‖u.val‖ ^ w.mult))
      (infiniteLocalMultiplicativeTamagawaMeasure F w) := by
  let : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : SecondCountableTopology w.Completionˣ :=
    (Units.isEmbedding_val₀ (G₀ := w.Completion)).secondCountableTopology
  have he := InfinitePlace.Completion.isometry_extensionEmbedding w
  let : ProperSpace w.Completion :=
    LipschitzWith.properSpace he.isClosedEmbedding.isProperMap he.lipschitzWith
  let : LocallyCompactSpace w.Completionˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).locallyCompactSpace
  let μ := infiniteLocalMultiplicativeTamagawaMeasure F w
  let : μ.IsHaarMeasure := infiniteLocalMultiplicativeTamagawaMeasure_haar F w
  have hmult : w.mult ≠ 0 := w.mult_ne_zero
  have hk : (w.mult : ℝ) * (1 / 2 : ℝ) < (↑(w.mult + 1) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) w.mult]
  have hbase := (primal_infiniteLocalTamagawa_integrable_norm_rpow w (σ := (1 / 2 : ℝ))
    (by norm_num) (w.mult + 1) hk).2
  let N : w.Completionˣ → ℝ := fun u ↦ ‖u.val‖ ^ w.mult
  have hN : Measurable N := ((continuous_norm.comp Units.continuous_val).pow _).measurable
  have hsmall : Integrable ({u : w.Completionˣ | N u ≤ 1}.indicator
      (fun u ↦ Real.sqrt (N u))) μ := by
    have hset : MeasurableSet {u : w.Completionˣ | N u ≤ 1} :=
      measurableSet_le hN measurable_const
    have hi := hbase.indicator hset
    refine hi.congr (ae_of_all _ fun u ↦ ?_)
    by_cases hu : N u ≤ 1
    · have hnorm : ‖u.val‖ ≤ 1 :=
        (pow_le_one_iff_of_nonneg (norm_nonneg _) hmult).mp hu
      rw [indicator_of_mem hu, indicator_of_mem hu, max_eq_left hnorm, one_pow, div_one,
        Real.sqrt_eq_rpow]
      exact Real.rpow_natCast_mul (norm_nonneg _) _ _
    · rw [indicator_of_notMem hu, indicator_of_notMem hu]
  refine integrable_sqrt_div_one_add_of_inv hN (fun u ↦ pow_pos
    (norm_pos_iff.mpr (Units.ne_zero u)) _) (fun u ↦ ?_)
    (Measure.measurePreserving_inv μ) hsmall
  simp only [Units.val_inv_eq_inv_val, norm_inv, inv_pow]

section HalfDensityMajorant

variable (S)

/-- The product of symmetric local half-density majorants is integrable on the S-ideles. -/
private theorem sLocalTamagawa_integrable_halfDensity_product :
    Integrable (fun g : Iₛ ↦
      (∏ w : InfinitePlace F,
        Real.sqrt (‖g.val.1 w‖ ^ w.mult) / (1 + ‖g.val.1 w‖ ^ w.mult)) *
      (∏ v : S, Real.sqrt ‖g.val.2 v‖ / (1 + ‖g.val.2 v‖)))
      (sMultiplicativeTamagawaMeasure F S) := by
  classical
  let μa := infiniteLocalMultiplicativeTamagawaMeasure F
  let μb := fun v : S ↦ finiteLocalMultiplicativeTamagawaMeasure F v.val
  let (w : InfinitePlace F) : SigmaFinite (μa w) :=
    (primal_infiniteLocalTamagawa_integrable_norm_rpow w (σ := 1) zero_lt_one (w.mult + 1)
      (by simp)).1
  let (v : S) : SigmaFinite (μb v) :=
    (primalFiniteTamagawa_integrable_halfNorm_unitBall v.val).1
  have hmajor := (Integrable.fintype_prod_dep
    (fun w : InfinitePlace F ↦ infiniteLocalTamagawa_integrable_sqrt_div_one_add w)).mul_prod
      (Integrable.fintype_prod_dep (fun v : S ↦ finiteLocalTamagawa_integrable_sqrt_div_one_add v.val))
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F)
    ((v : S) → v.val.adicCompletion F)
  let eArch := ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F ↦ w.Completion)
  let eS := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
  let E := e.toHomeomorph.trans (eArch.toHomeomorph.prodCongr eS.toHomeomorph)
  have hE : Measurable E := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun w ↦ measurable_comap_iff.mpr
        ((measurable_pi_apply w).comp (measurable_fst.comp MeasurableSpace.le_map_comap))
    · apply Measurable.of_eval
      intro v
      have hborel : borel (v.val.adicCompletion F)ˣ =
          (borel (v.val.adicCompletion F)).comap Units.val := by
        rw [(Units.isEmbedding_val₀ (G₀ := v.val.adicCompletion F)).eq_induced, borel_comap]
      change @Measurable Iₛ _ _ (borel _) _
      rw [hborel]
      exact measurable_comap_iff.mpr
        ((measurable_pi_apply v).comp (measurable_snd.comp MeasurableSpace.le_map_comap))
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    (Units.isEmbedding_val₀ (G₀ := w.Completion)).secondCountableTopology
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (v : S) : SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    (Units.isEmbedding_val₀ (G₀ := v.val.adicCompletion F)).secondCountableTopology
  let : BorelSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (BorelSpace ((w : InfinitePlace F) → w.Completion))
  let : BorelSpace Aₛ :=
    inferInstanceAs (BorelSpace (InfiniteAdeleRing F × ((v : S) → v.val.adicCompletion F)))
  have hE' : Measurable E.symm :=
    measurable_comap_iff.mpr
      ((Units.continuous_val : Continuous (Units.val : Iₛ → Aₛ)).comp E.symm.continuous).measurable
  let em : Iₛ ≃ᵐ _ := ⟨E.toEquiv, hE, hE'⟩
  have hmap : sMultiplicativeTamagawaMeasure F S =
      ((Measure.pi μa).prod (Measure.pi μb)).map em.symm := rfl
  rw [hmap]
  exact em.symm.measurableEmbedding.integrable_map_iff.mpr hmajor

/-- In the product majorant the numerator is the square root of the S-idele module. -/
private theorem primalTamagawa_integrable_halfDensity_norm :
    Integrable (fun g : Iₛ ↦ Real.sqrt (((sIdeleNorm F S g : ℝ≥0ˣ) : ℝ≥0) : ℝ) /
      ((∏ w : InfinitePlace F, (1 + ‖g.val.1 w‖ ^ w.mult)) *
        (∏ v : S, (1 + ‖g.val.2 v‖))))
      (sMultiplicativeTamagawaMeasure F S) := by
  refine (sLocalTamagawa_integrable_halfDensity_product (F := F) S).congr
    (ae_of_all _ fun g ↦ ?_)
  have hnorm : (((sIdeleNorm F S g : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, ‖g.val.1 w‖ ^ w.mult) * ∏ v : S, ‖g.val.2 v‖ := by
    simp [sIdeleNorm, MonoidHom.mul_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
      NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_pow]
  have ha : Real.sqrt (∏ w : InfinitePlace F, ‖g.val.1 w‖ ^ w.mult) =
      ∏ w : InfinitePlace F, Real.sqrt (‖g.val.1 w‖ ^ w.mult) :=
    Real.sqrt_prod Finset.univ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hb : Real.sqrt (∏ v : S, ‖g.val.2 v‖) = ∏ v : S, Real.sqrt ‖g.val.2 v‖ :=
    Real.sqrt_prod Finset.univ (fun _ _ ↦ norm_nonneg _)
  dsimp only
  rw [hnorm, Real.sqrt_mul (by positivity), ha, hb, Finset.prod_div_distrib,
    Finset.prod_div_distrib, div_mul_div_comm]

end HalfDensityMajorant

end PrimalHalfDensityMajorant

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
  have hM : Integrable M μS := (primalTamagawa_integrable_halfDensity_norm (F := F) S).const_mul C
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
