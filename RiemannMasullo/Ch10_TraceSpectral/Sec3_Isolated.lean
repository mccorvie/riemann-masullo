module

public import RiemannMasullo.Ch10_TraceSpectral.Sec3
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_LineGaps
public import RiemannMasullo.ForMathlib.Analysis.InnerProductSpace.GramMatrix
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Holomorphic
import RiemannMasullo.Ch10_TraceSpectral.Sec4b_LineTwo
import RiemannMasullo.ForMathlib.Analysis.InnerProductSpace.RankOneSums
import RiemannMasullo.ForMathlib.Order.SuccPred.LinearLocallyFinite

/-! # The block series of Theorem 10.3.2.1(1): a sufficient majorant and a necessary separation

The recorded gap `spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3` (#7241)
says that, after inserting any fixed compact operator, the traces of the zero blocks of the
spectral convolution are summable. This file proves it from a sufficient condition, a summable
majorant built from the scalar Mellin transform of the test and the norms of the coordinate
functionals and their biorthogonal vectors, and shows what the gap forces: one constant must
bound the Mellin value at every zero times its zeroth jet, relative to the distance of that jet
from the zeroth jet at any other zero. The second statement is where the spacing of the zeros of
the Hecke `L`-functions enters. The majorant is equivalent to a uniform bound for finite
principal Gram matrices of the explicit jets. That bound is kept as a proposition,
`spectralStripConvolution_finiteGram_bound`, which asserts nothing; the theorems that need it
take it as a hypothesis. It is not known whether it holds, and it asks for more than the gap
does. At width zero and Sobolev order two,
`spectralStripConvolution_compact_block_series_forces_trueGaps` shows that the gap forces the
series of that equivalence, with the Mellin value at each zero in place of the maximum on its
circle, over every family of zeros of one angular type whose heights are at least one apart.
Nothing in this file is left unproved. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped BigOperators NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo.Isolated

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" =>
  (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "Q(" a ", " hI ", " hs ")" => spectralSobolevQuotient F a hI hs
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "hs₀(" hs ")" => le_of_lt (zero_lt_one.trans hs)
local notation "shift(" b ", " t ")" => ((b : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I
local notation "order(" χ ", " z ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) z
local notation "mult(" χ ", " z ")" => (order(χ, z)).untop₀.toNat
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ :
  IsModulation m𝔽)
local notation "M(" φ ", " χ ", " z ")" =>
  modulatedFourierMellin m𝔽 univ hm𝔽 μ𝔽
    (φ : BruhatCompactSupport C𝔽).val (ideleClassNormTwist (F := F) χ z)

variable (a : ℝ)

local notation "Z(" χ ", " α ")" => {z : PontryaginDual C₁ × ℝ × ℝ //
  z.2.1 ∈ Icc (-α) α ∧ 0 < order(χ z.1, shift(a + z.2.1, z.2.2))}
local notation "N(" χ ", " α ", " s ", " z ")" => spectralStripMultiplicity α s (z).val.2.1
  (mult(χ (z).val.1, shift(a + (z).val.2.1, (z).val.2.2)))

section Majorant

variable {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s)

local notation "D" => spectralSobolevDualEmbedding F a (hStrip(hα)) hs₀(hs)
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "jet(" z ", " m ")" => ⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩
local notation "J(" χ ")" => SpectralStripJetIndex (F := F) χ a α s

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. If the scalar Mellin bounds on the circles around
the zeros, multiplied by the sums of the products of the norms of the coordinate functionals and
their biorthogonal vectors at each zero, are summable, then the block traces are summable after
inserting any bounded operator, compact or not. -/
theorem spectralStripConvolution_block_series_of_summable_jetNorms
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽) (M : Z(χ, α) → ℝ) (hM : ∀ z, 0 ≤ M z)
    (hMellin : ∀ z : Z(χ, α), ∀ w ∈ Metric.sphere (shift(z.val.2.1, z.val.2.2))
      (2 * Real.exp ((4 * α + s) / 2)),
      ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖ ≤ M z)
    (hcoordinates : Summable (fun z : Z(χ, α) ↦ M z *
      ∑ m : Fin (N(χ, α, s, z)), ‖Λ (jet(z, m))‖ * ‖x (jet(z, m))‖))
    (U : Q(a, hStrip(hα), hs₀(hs)) →L[ℂ] Q(a, hStrip(hα), hs₀(hs))) :
    Summable (fun z : Z(χ, α) ↦ ∑ m : Fin (N(χ, α, s, z)), Λ (jet(z, m))
      (spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ (U (x (jet(z, m)))))) := by
  let A := spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ
  refine Summable.of_norm_bounded (hcoordinates.mul_left (4 * ‖U‖)) fun z ↦ ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hjet := spectralStripConvolution_jet_norm_le_mellin_circle a hα hs χ Λ hj φ z m _ (hM z)
    (hMellin z)
  calc ‖Λ (jet(z, m)) (A (U (x (jet(z, m)))))‖
      = ‖((Λ (jet(z, m))).comp A) (U (x (jet(z, m))))‖ := rfl
    _ ≤ ‖(Λ (jet(z, m))).comp A‖ * (‖U‖ * ‖x (jet(z, m))‖) :=
      ((Λ (jet(z, m))).comp A).le_opNorm_of_le (U.le_opNorm _)
    _ ≤ (4 * M z * ‖Λ (jet(z, m))‖) * (‖U‖ * ‖x (jet(z, m))‖) :=
      mul_le_mul_of_nonneg_right hjet (by positivity)
    _ = 4 * ‖U‖ * (M z * (‖Λ (jet(z, m))‖ * ‖x (jet(z, m))‖)) := by ring

/-- Evaluation on a biorthogonal vector reads its coefficient on the dense span of the jets. -/
private theorem biorthogonal_norm_le_iff_coefficients {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : ι → E} {Λ : ι → StrongDual ℂ E}
    (hb : IsSpectralMarkushevichBasis x Λ) (i : ι) {K : ℝ} (hK : 0 ≤ K) :
    ‖x i‖ ≤ K ↔ ∀ c : ι →₀ ℂ, ‖c i‖ ≤ K * ‖Finsupp.linearCombination ℂ Λ c‖ := by
  classical
  let ev := NormedSpace.inclusionInDoubleDual ℂ E (x i)
  have hsingle : ev.toLinearMap ∘ Λ = Pi.single i (1 : ℂ) := by
    funext j
    change Λ j (x i) = _
    rcases eq_or_ne j i with rfl | hji
    · simp [hb.1]
    · rw [hb.2.1 i j hji.symm, Pi.single_eq_of_ne hji]
  have heval (c : ι →₀ ℂ) : (Finsupp.linearCombination ℂ Λ c) (x i) = c i := by
    change ev.toLinearMap (Finsupp.linearCombination ℂ Λ c) = _
    rw [Finsupp.apply_linearCombination, hsingle]
    simp
  constructor
  · intro h c
    rw [← heval c]
    exact ((Finsupp.linearCombination ℂ Λ c).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (mul_comm _ _))
  · intro h
    apply NormedSpace.norm_le_dual_bound ℂ (x i) hK
    intro f
    apply le_on_closure (s := (Submodule.span ℂ (Set.range Λ) : Set (StrongDual ℂ E)))
      (f := fun g : StrongDual ℂ E ↦ ‖g (x i)‖) (g := fun g ↦ K * ‖g‖) ?_
      ev.continuous.norm.continuousOn (continuous_const.mul continuous_norm).continuousOn
      (hb.2.2.2 f)
    intro g hg
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    change ‖(Finsupp.linearCombination ℂ Λ c) (x i)‖ ≤ K * ‖Finsupp.linearCombination ℂ Λ c‖
    rw [heval]
    exact h c

private theorem biorthogonal_norm_isLUB_coefficients {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : ι → E} {Λ : ι → StrongDual ℂ E}
    (hb : IsSpectralMarkushevichBasis x Λ) (i : ι) :
    IsLUB (Set.range fun c : ι →₀ ℂ ↦ ‖c i‖ / ‖Finsupp.linearCombination ℂ Λ c‖) ‖x i‖ := by
  let L := Finsupp.linearCombination ℂ Λ
  have hcoeff := (biorthogonal_norm_le_iff_coefficients hb i (norm_nonneg (x i))).mp le_rfl
  constructor
  · rintro _ ⟨c, rfl⟩
    rcases eq_or_lt_of_le (norm_nonneg (L c)) with h | h
    · change ‖c i‖ / ‖L c‖ ≤ ‖x i‖
      simp [← h]
    · exact (div_le_iff₀ h).mpr (hcoeff c)
  · intro b hbnd
    have hratio (c : ι →₀ ℂ) : ‖c i‖ / ‖L c‖ ≤ b := hbnd (Set.mem_range_self c)
    apply (biorthogonal_norm_le_iff_coefficients hb i
      ((div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hratio 0))).mpr
    intro c
    rcases eq_or_lt_of_le (norm_nonneg (L c)) with h | h
    · change ‖c i‖ ≤ b * ‖L c‖
      simpa only [← h, mul_zero] using (show ‖c i‖ ≤ ‖x i‖ * ‖L c‖ from hcoeff c)
    · exact (div_le_iff₀ h).mp (hratio c)

private theorem exists_half_sample {C : Type*} [Nonempty C] {v : C → ℝ} {k : ℝ}
    (hs : IsLUB (Set.range v) k) (hv : ∀ c, 0 ≤ v c) : ∃ c, k ≤ 2 * v c := by
  by_contra! h
  have half : k ≤ k / 2 := hs.2 (by rintro _ ⟨c, rfl⟩; linarith [h c])
  obtain ⟨c⟩ := ‹Nonempty C›
  linarith [h c, hv c]

/-- For nonnegative blocks, simultaneous finite samples detect summability. Choose each circle
maximum and a coefficient test within a factor of two of each individual norm. -/
private theorem summable_blocks_iff_finite_samples {Z J W C : Type*}
    (n : Z → ℕ) (jet : (z : Z) → Fin (n z) → J)
    (s : Z → Set W) (v : Z → W → ℝ) (k : J → ℝ) (r : J → C → ℝ)
    (hv : ∀ z w, 0 ≤ v z w) (hk : ∀ j, 0 ≤ k j) (hr : ∀ j c, 0 ≤ r j c)
    (hmax : ∀ z, ∃ w ∈ s z, ∀ t ∈ s z, v z t ≤ v z w)
    (hle : ∀ j c, r j c ≤ k j) (hhalf : ∀ j, ∃ c, k j ≤ 2 * r j c) :
    (∃ M : Z → ℝ, (∀ z, 0 ≤ M z) ∧ (∀ z w, w ∈ s z → v z w ≤ M z) ∧
      Summable (fun z ↦ M z * ∑ m, k (jet z m))) ↔
    ∃ B : ℝ, ∀ (T : Finset Z) (w : Z → W) (c : J → C), (∀ z ∈ T, w z ∈ s z) →
      ∑ z ∈ T, v z (w z) * ∑ m, r (jet z m) (c (jet z m)) ≤ B := by
  constructor
  · rintro ⟨M, hM, hval, hsum⟩
    refine ⟨∑' z, M z * ∑ m, k (jet z m), fun T w c hw ↦ ?_⟩
    refine (Finset.sum_le_sum fun z hz ↦ ?_).trans
      (hsum.sum_le_tsum T fun z _ ↦ mul_nonneg (hM z) (Finset.sum_nonneg fun _ _ ↦ hk _))
    exact mul_le_mul (hval z _ (hw z hz))
      (Finset.sum_le_sum fun m _ ↦ hle (jet z m) _) (Finset.sum_nonneg fun m _ ↦ hr _ _) (hM z)
  · rintro ⟨B, hB⟩
    choose w hw hgreatest using hmax
    choose c hc using hhalf
    refine ⟨fun z ↦ v z (w z), fun z ↦ hv _ _, hgreatest, summable_of_sum_le
      (fun z ↦ mul_nonneg (hv _ _) (Finset.sum_nonneg fun _ _ ↦ hk _)) (c := 2 * B) ?_⟩
    intro T
    calc
      (∑ z ∈ T, v z (w z) * ∑ m, k (jet z m)) ≤
          ∑ z ∈ T, v z (w z) * ∑ m, 2 * r (jet z m) (c (jet z m)) :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ hc (jet z m)) (hv _ _)
      _ = 2 * ∑ z ∈ T, v z (w z) * ∑ m, r (jet z m) (c (jet z m)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ 2 * B := mul_le_mul_of_nonneg_left (hB T w c fun z _ ↦ hw z) (by norm_num)

private theorem stripTest_mellinNorm_continuous (χ : PontryaginDual C𝔽)
    (φ : BruhatCompactSupport C𝔽) :
    Continuous (fun w : ℂ ↦ ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist χ w g ∂μ𝔽‖) := by
  let n (g : C𝔽) : ℝ := (ideleClassNorm F g).val
  let f (g : C𝔽) := φ.val g * (χ g : ℂ)
  have hn : Continuous n := NNReal.continuous_coe.comp
    (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)
  have he (w : ℂ) (g : C𝔽) : f g * (n g : ℂ) ^ w = φ.val g * ideleClassNormTwist χ w g :=
    mul_assoc _ _ _
  have hφ : Continuous φ.val :=
    continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).mp φ.property.1)
  have h := analyticOnNhd_integral_mul_cpow_of_integrable μ𝔽 f n hn.measurable
    (fun g ↦ NNReal.coe_pos.mpr (Units.zero_lt _)) isOpen_univ (fun w _ ↦ by
      simp only [he]
      exact (hφ.mul (ideleClassNormTwist χ w).continuous).integrable_of_hasCompactSupport
        (show HasCompactSupport φ.val from φ.property.2).mul_right)
  simp only [he] at h
  exact (show Differentiable ℂ _ from fun w ↦ (h w (mem_univ _)).differentiableAt).continuous.norm

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. The norm of each biorthogonal vector is the
least upper bound of finite coefficient ratios in the actual weighted jet space. This includes
all the other derivative orders at the same zero as well as the jets at different zeros.
Reconstruction: this expresses the biorthogonal norm needed in (10.3.2.7). -/
theorem spectralStripJet_norm_isLUB_finiteCoefficients
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (i : J(χ)) :
    let u (j : J(χ)) := (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))
    IsLUB (range fun c : J(χ) →₀ ℂ ↦ ‖c i‖ / ‖Finsupp.linearCombination ℂ u c‖) ‖x i‖ := by
  intro u
  have hd := (spectralSobolevDualEmbedding_isometry_range (F := F) a hStrip(hα) hs₀(hs)).1
  have he : D ∘ Λ = u := funext hj
  have hn (c : J(χ) →₀ ℂ) :
      ‖Finsupp.linearCombination ℂ u c‖ = ‖Finsupp.linearCombination ℂ Λ c‖ := by
    rw [← he, ← Finsupp.apply_linearCombination, hd.norm_map_of_map_zero (map_zero D)]
  simpa only [hn] using biorthogonal_norm_isLUB_coefficients hb i

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. The circle majorant of (10.3.2.7) exists
exactly when one constant bounds the displayed finite tests. Pick a point on the Mellin circle
at each of finitely many zeros and, independently for each retained jet there, a finite linear
combination of the explicit weighted jets. The numerator reads one coefficient of that
combination.
Reconstruction: the finite tests express the missing estimate using the scalar Mellin transform
and the explicit jets. A uniform bound for these tests at the genuine zeros remains open. -/
theorem spectralStripConvolution_summable_jetNorms_iff_finite_samples
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))) :
    let u (j : J(χ)) := (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))
    let j (z : Z(χ, α)) (m : Fin (N(χ, α, s, z))) : J(χ) := jet(z, m)
    let v (z : Z(χ, α)) (w : ℂ) := ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖
    let circle (z : Z(χ, α)) := Metric.sphere (shift(z.val.2.1, z.val.2.2))
      (2 * Real.exp ((4 * α + s) / 2))
    let ratio (i : J(χ)) (c : J(χ) →₀ ℂ) := ‖c i‖ / ‖Finsupp.linearCombination ℂ u c‖
    (∃ M : Z(χ, α) → ℝ, (∀ z, 0 ≤ M z) ∧ (∀ z w, w ∈ circle z → v z w ≤ M z) ∧
      Summable (fun z ↦ M z * ∑ m, ‖Λ (j z m)‖ * ‖x (j z m)‖)) ↔
    ∃ B : ℝ, ∀ (T : Finset (Z(χ, α))) (w : Z(χ, α) → ℂ) (c : J(χ) → J(χ) →₀ ℂ),
      (∀ z ∈ T, w z ∈ circle z) →
      ∑ z ∈ T, v z (w z) * ∑ m, ‖u (j z m)‖ * ratio (j z m) (c (j z m)) ≤ B := by
  intro u j v circle ratio
  have hiso := (spectralSobolevDualEmbedding_isometry_range (F := F) a hStrip(hα) hs₀(hs)).1
  have hn (i : J(χ)) : ‖u i‖ = ‖Λ i‖ := by
    change ‖(spectralStripJet_memLp χ hα hs₀(hs) i).toLp (raw(χ, i))‖ = _
    rw [← hj i, hiso.norm_map_of_map_zero (map_zero D)]
  have hlub (i : J(χ)) : IsLUB (range (ratio i)) ‖x i‖ :=
    spectralStripJet_norm_isLUB_finiteCoefficients a hα hs χ x Λ hb hj i
  have hp (i : J(χ)) (c : J(χ) →₀ ℂ) : 0 ≤ ratio i c := div_nonneg (norm_nonneg _) (norm_nonneg _)
  apply summable_blocks_iff_finite_samples (fun z ↦ N(χ, α, s, z)) j circle v
    (fun i ↦ ‖Λ i‖ * ‖x i‖) (fun i c ↦ ‖u i‖ * ratio i c)
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (hp _ _))
  · intro z
    obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (shift(z.val.2.1, z.val.2.2))
      (2 * Real.exp ((4 * α + s) / 2))).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr (by positivity))
      (stripTest_mellinNorm_continuous (χ z.val.1) φ).continuousOn
    exact ⟨w, hw, fun t ht ↦ hmax ht⟩
  · intro i c
    rw [hn]
    exact mul_le_mul_of_nonneg_left ((hlub i).1 (mem_range_self c)) (norm_nonneg _)
  · intro i
    obtain ⟨c, hc⟩ := exists_half_sample (hlub i) (hp i)
    refine ⟨c, ?_⟩
    rw [hn, mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

private theorem spectralStripJet_linearIndependent_of_biorthogonal
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))) :
    LinearIndependent ℂ (fun j : J(χ) ↦ (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))) := by
  have hΛ : LinearIndependent ℂ Λ := LinearIndependent.of_pairwise_dual_eq_zero_one Λ
    (fun j ↦ (NormedSpace.inclusionInDoubleDual ℂ _ (x j)).toLinearMap)
    (fun i j hij ↦ hb.2.1 i j hij) hb.1
  have he : D ∘ Λ = fun j ↦ (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)) := funext hj
  rw [← he]
  exact hΛ.map' D (LinearMap.ker_eq_bot.mpr
    (spectralSobolevDualEmbedding_isometry_range (F := F) a hStrip(hα) hs₀(hs)).1.injective)

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. The norm of the biorthogonal vector
at each retained jet is the supremum of the square roots of its diagonal entries
in the inverses of the finite Gram matrices of the weighted jets.
Reconstruction: this formula computes the coordinate norm needed in (10.3.2.7). -/
theorem spectralStripJet_norm_isLUB_finiteGram
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (i : J(χ)) :
    let u (j : J(χ)) := (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))
    IsLUB (range (finiteGramCoordinate u i)) ‖x i‖ := by
  intro u
  exact (finiteGram_coefficient_isLUB_iff
    (spectralStripJet_linearIndependent_of_biorthogonal a hα hs χ x Λ hb hj) i _).mp
    (spectralStripJet_norm_isLUB_finiteCoefficients a hα hs χ x Λ hb hj i)

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. The circle majorant exists exactly when
one constant bounds the finite sums below. Every term uses a diagonal entry of the
inverse of the same principal Gram matrix on `S`. Jets outside `S` contribute zero.
Reconstruction: this is a finite matrix criterion for the missing bound in (10.3.2.7). -/
theorem spectralStripConvolution_summable_jetNorms_iff_finiteGram
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))) :
    let u (j : J(χ)) := (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))
    let j (z : Z(χ, α)) (m : Fin (N(χ, α, s, z))) : J(χ) := jet(z, m)
    let v (z : Z(χ, α)) (w : ℂ) := ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖
    let circle (z : Z(χ, α)) := Metric.sphere (shift(z.val.2.1, z.val.2.2))
      (2 * Real.exp ((4 * α + s) / 2))
    (∃ M : Z(χ, α) → ℝ, (∀ z, 0 ≤ M z) ∧ (∀ z w, w ∈ circle z → v z w ≤ M z) ∧
      Summable (fun z ↦ M z * ∑ m, ‖Λ (j z m)‖ * ‖x (j z m)‖)) ↔
    ∃ B : ℝ, ∀ (T : Finset (Z(χ, α))) (w : Z(χ, α) → ℂ) (S : Finset (J(χ))),
      (∀ z ∈ T, w z ∈ circle z) →
      ∑ z ∈ T, v z (w z) * ∑ m, ‖u (j z m)‖ * finiteGramCoordinate u (j z m) S ≤ B := by
  classical
  intro u j v circle
  have hu : LinearIndependent ℂ u := spectralStripJet_linearIndependent_of_biorthogonal a hα hs χ x Λ hb hj
  let ratio (i : J(χ)) (c : J(χ) →₀ ℂ) := ‖c i‖ / ‖Finsupp.linearCombination ℂ u c‖
  refine (spectralStripConvolution_summable_jetNorms_iff_finite_samples a hα hs χ φ x Λ hb hj).trans ?_
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun T w S hw ↦ ?_⟩
    choose c _ hc using fun i : J(χ) ↦ (finiteGramCoordinate_isGreatest hu i S).1
    have he (i : J(χ)) : ratio i (c i) = finiteGramCoordinate u i S := hc i
    simp_rw [← he]
    exact hB T w c hw
  · rintro ⟨B, hB⟩
    refine ⟨B, fun T w c hw ↦ ?_⟩
    let S := T.biUnion (fun z ↦ Finset.univ.biUnion (fun m : Fin (N(χ, α, s, z)) ↦ (c (j z m)).support))
    have hle (z : Z(χ, α)) (hz : z ∈ T) (m : Fin (N(χ, α, s, z))) :
        ratio (j z m) (c (j z m)) ≤ finiteGramCoordinate u (j z m) S := by
      apply (finiteGramCoordinate_isGreatest hu (j z m) S).2
      refine ⟨c (j z m), ?_, rfl⟩
      exact fun _ hk ↦ Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hk⟩⟩
    refine (Finset.sum_le_sum fun z hz ↦ ?_).trans (hB T w S hw)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (hle z hz m) (norm_nonneg _)) (norm_nonneg _)

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. A sufficient condition for the recorded gap
`spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3` (#7241), kept as a
proposition: this definition asserts nothing. It says that one constant bounds the finite sums
below, over all finite sets of zeros, all points of the Mellin circles and all finite sets of
jets. `spectralStripConvolution_traceCauchy_compact_block_series_of_summable_jetNorms` proves
the statement of the gap from it. It asks for more than the gap: it controls each biorthogonal
vector, where the gap only needs the whole block at a zero.
Reconstruction: the fixed Mellin circles in (10.3.2.7) and the weighted jets determine
each finite sum below. All coordinate factors come from one principal Gram matrix. The paper
does not state this bound.
It is not known whether the bound holds at the genuine Hecke zeros. The issue is the growth of
the inverse Gram diagonal when zeros cluster. -/
def spectralStripConvolution_finiteGram_bound
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽) : Prop :=
  let u (j : J(χ)) := (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j))
  let j (z : Z(χ, α)) (m : Fin (N(χ, α, s, z))) : J(χ) := jet(z, m)
  let v (z : Z(χ, α)) (w : ℂ) := ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖
  let circle (z : Z(χ, α)) := Metric.sphere (shift(z.val.2.1, z.val.2.2))
    (2 * Real.exp ((4 * α + s) / 2))
  ∃ B : ℝ, ∀ (T : Finset (Z(χ, α))) (w : Z(χ, α) → ℂ) (S : Finset (J(χ))),
    (∀ z ∈ T, w z ∈ circle z) →
    ∑ z ∈ T, v z (w z) * ∑ m, ‖u (j z m)‖ * finiteGramCoordinate u (j z m) S ≤ B

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455.
At width zero and exponent two the finite Gram bound is equivalent to a single
nonnegative series. The summand uses the actual maximum on the Mellin circle and
the nearest actual zeros on the same character. Convergence for general compact
Bruhat tests remains open. -/
theorem spectralStripConvolution_finiteGram_bound_iff_trueGaps
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C𝔽) :
    let u (j : SpectralStripJetIndex χ a 0 2) :=
      (spectralStripJet_memLp χ (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) j).toLp (raw(χ, j))
    let j (z : Z(χ, 0)) (m : Fin (N(χ, 0, 2, z))) : SpectralStripJetIndex χ a 0 2 := jet(z, m)
    let v (z : Z(χ, 0)) (w : ℂ) := ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖
    let circle (z : Z(χ, 0)) := Metric.sphere (shift(z.val.2.1, z.val.2.2)) (2 * Real.exp ((4 * 0 + 2) / 2))
    (∃ B : ℝ, ∀ (T : Finset (Z(χ, 0))) (w : Z(χ, 0) → ℂ)
      (S : Finset (SpectralStripJetIndex χ a 0 2)), (∀ z ∈ T, w z ∈ circle z) →
      ∑ z ∈ T, v z (w z) * ∑ m, ‖u (j z m)‖ * finiteGramCoordinate u (j z m) S ≤ B) ↔
      Summable (fun z : Z(χ, 0) ↦ sSup ((v z) '' circle z) *
        Real.sqrt (spectralLineTrueGramDiagonal χ (spectralLineZeroJet χ z))) := by
  intro u j v circle
  let k (z : Z(χ, 0)) (S : Finset (SpectralStripJetIndex χ a 0 2)) :=
    ‖u (spectralLineZeroJet χ z)‖ * finiteGramCoordinate u (spectralLineZeroJet χ z) S
  have hsum (z : Z(χ, 0)) (S : Finset (SpectralStripJetIndex χ a 0 2)) :
      (∑ m, ‖u (j z m)‖ * finiteGramCoordinate u (j z m) S) = k z S :=
    spectralLine_sum_retainedJets_two χ z (fun i ↦ ‖u i‖ * finiteGramCoordinate u i S)
  simp_rw [hsum]
  apply (summable_maxima_iff_common_finite_bound v circle k _ _ (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ mul_nonneg (norm_nonneg _) (finiteGramCoordinate_nonneg _ _ _)) _ _
    (fun z ↦ spectralLine_finiteGram_isGreatest χ hχ (spectralLineZeroJet χ z))).symm
  · intro z S U hSU
    exact mul_le_mul_of_nonneg_left ((monotone_finiteGramCoordinate
      (spectralStripJet_toLp_linearIndependent χ hχ a (le_refl 0) (by norm_num : (0 : ℝ) ≤ 2)) _) hSU) (norm_nonneg _)
  · intro z
    obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (shift(z.val.2.1, z.val.2.2)) _).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.exp ((4 * 0 + 2) / 2)))
      (stripTest_mellinNorm_continuous (χ z.val.1) φ).continuousOn
    have hg : IsGreatest ((v z) '' circle z) (v z w) :=
      ⟨⟨w, hw, rfl⟩, fun _ ⟨q, hq, he⟩ ↦ he ▸ hmax hq⟩
    rw [hg.csSup_eq]
    exact hg

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455, the estimate of (10.3.2.7) on p. 455 in the
actual norms. For a Markushevich basis realizing the strip jets, some bounds for the scalar
Mellin transform of the test on the circles of the fixed radius around the zeros, multiplied
by the products `‖Λ_{z,m}‖ ‖x_{z,m}‖` of the norms of the coordinate functionals and of their
biorthogonal vectors summed over the jets at each zero, form a summable series.
Reconstruction: The paper does not state this. It is the project's formulation of a majorant
that suffices for `spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3`
(proved below, `spectralStripConvolution_traceCauchy_compact_block_series_of_summable_jetNorms`)
and for `spectralStripConvolution_traceCauchy_of_summable_jetNorms`. It is stronger than that
gap: it controls each biorthogonal vector, where the gap only needs the whole block at a zero.
The scalar Mellin bounds decay rapidly and the zeros are counted classically; what is not known
is a polynomial bound for `‖Λ_{z,m}‖ ‖x_{z,m}‖`. At a site with one surviving jet, `‖x_{z,0}‖` is
the reciprocal of the distance of `Λ_{z,0}` from the span of all the other jets, and by
`spectralStripConvolution_compact_block_series_forces_jet_separation` the gap itself already
forces a lower bound for the distance of `Λ_{z,0}` from each single `Λ_{w,0}`, `w ≠ z`.
It is not known how this statement connects with the rest of the proof in Lean; the pages that
use it are those of `spectralStripConvolution_traceCauchy`, pp. 452–455 and 458–473.
Proved here (#7468) under the hypothesis `spectralStripConvolution_finiteGram_bound`, a
bound for finite Gram matrices of the weighted jets, to which it is proved equivalent in this
file. No bound for the biorthogonal vectors of the zero jets is known when zeros cluster. At
width zero it needs at least a lower bound, polynomial in the height, for the distance between
distinct zeros of a Hecke `L`-function on the line (see #7241). No such bound is known to us
even for the Riemann zeta function, unconditionally or on the Riemann hypothesis. -/
theorem spectralStripConvolution_summable_jetNorms (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (_hχ : IsSpectralBasepointChoice (F := F) (fun ω ↦ χ ω)) (φ : BruhatCompactSupport C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (_hb : IsSpectralMarkushevichBasis x Λ)
    (_hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (hGram : spectralStripConvolution_finiteGram_bound a hα hs χ φ) :
    ∃ M : Z(χ, α) → ℝ, (∀ z, 0 ≤ M z) ∧
      (∀ z : Z(χ, α), ∀ w ∈ Metric.sphere (shift(z.val.2.1, z.val.2.2))
        (2 * Real.exp ((4 * α + s) / 2)),
        ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖ ≤ M z) ∧
      Summable (fun z : Z(χ, α) ↦ M z *
        ∑ m : Fin (N(χ, α, s, z)), ‖Λ (jet(z, m))‖ * ‖x (jet(z, m))‖) := by
  exact (spectralStripConvolution_summable_jetNorms_iff_finiteGram a hα hs χ φ x Λ _hb _hj).2
    hGram

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. What the recorded gap
`spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3` forces. If the block
traces are summable after every compact insertion, one constant bounds, at every zero `z`, the
Mellin value of the test times the norm of the zeroth jet `Λ_{z,0}`, relative to the distance
from `Λ_{z,0}` to the zeroth jet `Λ_{w,0}` at any other zero `w`. Two zeros whose jets come close
therefore force the Mellin value or the jet norm down. -/
theorem spectralStripConvolution_compact_block_series_forces_jet_separation
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = (spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽)
    (h : ∀ U : compactOperator (RingHom.id ℂ) Q(a, hStrip(hα), hs₀(hs)) Q(a, hStrip(hα), hs₀(hs)),
      Summable (fun z : Z(χ, α) ↦ ∑ m : Fin (N(χ, α, s, z)), Λ (jet(z, m))
        (spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ (U.val (x (jet(z, m))))))) :
    ∃ C > (0 : ℝ), ∀ (z w : Z(χ, α)), w ≠ z → ∀ (hz : 0 < N(χ, α, s, z))
      (hw : 0 < N(χ, α, s, w)),
      ‖M(φ, χ z.val.1, shift(z.val.2.1, z.val.2.2))‖ *
          ‖Λ (jet(z, (⟨0, hz⟩ : Fin (N(χ, α, s, z)))))‖ ≤
        C * ‖Λ (jet(z, (⟨0, hz⟩ : Fin (N(χ, α, s, z))))) -
          Λ (jet(w, (⟨0, hw⟩ : Fin (N(χ, α, s, w)))))‖ := by
  have hrank (v : Q(a, hStrip(hα), hs₀(hs))) (f : StrongDual ℂ Q(a, hStrip(hα), hs₀(hs))) :
      IsCompactOperator (f.smulRight v) := by
    have he : f.smulRight v = (ContinuousLinearMap.toSpanSingleton ℂ v).comp f := by
      ext u
      simp
    rw [he]
    exact (isCompactOperator_of_locallyCompactSpace_dom f).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ v)
  obtain ⟨C, hC, hbound⟩ := spectralStripConvolution_mellin_norm_le_of_summable_rankOne_blocks
    a hα hs χ x Λ hb hj φ (fun v f ↦ h ⟨f.smulRight v, hrank v f⟩)
  refine ⟨C, hC, fun z w hwz hz hw ↦ ?_⟩
  refine (hbound z hz).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (Submodule.subset_span ⟨w, hwz, ⟨0, hw⟩, rfl⟩)

/-- In a Markushevich system every combination of the other functionals vanishes at the
`i`th vector. -/
private theorem spectralSobolevQuotient_markushevich_span_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ι → E) (Λ : ι → StrongDual ℂ E) (hb : IsSpectralMarkushevichBasis x Λ) (i : ι)
    {ℓ : StrongDual ℂ E} (hℓ : ℓ ∈ Submodule.span ℂ (Λ '' {j | j ≠ i})) : ℓ (x i) = 0 := by
  induction hℓ using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    exact hb.2.1 i j (Ne.symm hj)
  | zero => rfl
  | add f g _ _ hf hg => simp [hf, hg]
  | smul c f _ hf => simp [hf]

/-- In any normed space, the `i`th vector of a Markushevich system has norm at least the
reciprocal of the distance of the `i`th functional from the span of the others. -/
private theorem spectralSobolevQuotient_markushevich_le_norm_mul_infDist {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ι → E) (Λ : ι → StrongDual ℂ E) (hb : IsSpectralMarkushevichBasis x Λ) (i : ι) :
    1 ≤ ‖x i‖ * Metric.infDist (Λ i) (Submodule.span ℂ (Λ '' {j | j ≠ i}) : Set _) := by
  have hx : 0 < ‖x i‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    have := hb.1 i
    rw [h, map_zero] at this
    exact zero_ne_one this
  rw [← div_le_iff₀' hx]
  refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun ℓ hℓ ↦ ?_
  rw [div_le_iff₀' hx, dist_eq_norm]
  calc (1 : ℝ) = ‖(Λ i - ℓ) (x i)‖ := by
        simp [hb.1 i, spectralSobolevQuotient_markushevich_span_apply x Λ hb i hℓ]
    _ ≤ ‖Λ i - ℓ‖ * ‖x i‖ := (Λ i - ℓ).le_opNorm _
    _ = ‖x i‖ * ‖Λ i - ℓ‖ := mul_comm _ _

/-- In a space isometric to a Hilbert space the bound of
`spectralSobolevQuotient_markushevich_le_norm_mul_infDist` is an equality: the orthogonal part of
the Riesz vector of the `i`th functional, relative to the others, is a multiple of the `i`th
vector. -/
private theorem spectralSobolevQuotient_markushevich_norm_mul_infDist_le {ι E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : E ≃ₗᵢ[ℂ] H)
    (x : ι → E) (Λ : ι → StrongDual ℂ E) (hb : IsSpectralMarkushevichBasis x Λ) (i : ι) :
    ‖x i‖ * Metric.infDist (Λ i) (Submodule.span ℂ (Λ '' {j | j ≠ i}) : Set _) ≤ 1 := by
  let ψ : H → StrongDual ℂ E := fun w ↦ (InnerProductSpace.toDual ℂ H w).comp
    (e : E →L[ℂ] H)
  have hψ (w v) : ψ w v = inner ℂ w (e v) := InnerProductSpace.toDual_apply_apply
  have hψnorm (w : H) : ‖ψ w‖ = ‖w‖ := by
    simp only [ψ]
    rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, LinearIsometryEquiv.norm_map]
  have hψsub (a b : H) : ψ a - ψ b = ψ (a - b) := by
    ext v; simp [hψ, inner_sub_left]
  have hψcont : Continuous ψ := by
    refine (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).continuous (K := 1)
    rw [dist_eq_norm, hψsub, hψnorm, dist_eq_norm]; simp
  let y : ι → H := fun j ↦ (InnerProductSpace.toDual ℂ H).symm
    ((Λ j).comp (e.symm : H →L[ℂ] E))
  have hy (j) : ψ (y j) = Λ j := by
    ext v
    rw [hψ]
    change (InnerProductSpace.toDual ℂ H (y j)) (e v) = _
    simp [y]
  let S : Submodule ℂ H := Submodule.span ℂ (y '' {j | j ≠ i})
  let SΛ : Submodule ℂ (StrongDual ℂ E) := Submodule.span ℂ (Λ '' {j | j ≠ i})
  have hmap (w : H) (hw : w ∈ S) : ψ w ∈ SΛ := by
    induction hw using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, hj, rfl⟩ := hf
      rw [hy]; exact Submodule.subset_span ⟨j, hj, rfl⟩
    | zero =>
      have : ψ 0 = 0 := by ext v; simp [hψ]
      rw [this]; exact Submodule.zero_mem _
    | add f g _ _ hf hg =>
      have : ψ (f + g) = ψ f + ψ g := by ext v; simp [hψ, inner_add_left]
      rw [this]; exact Submodule.add_mem _ hf hg
    | smul c f _ hf =>
      have : ψ (c • f) = (starRingEnd ℂ c) • ψ f := by ext v; simp [hψ, inner_smul_left]
      rw [this]; exact Submodule.smul_mem _ _ hf
  let K : Submodule ℂ H := S.topologicalClosure
  let p : H := K.starProjection (y i)
  let q : H := y i - p
  have hq : q ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (y i)
  have hpK : p ∈ K := K.starProjection_apply_mem (y i)
  have hpcl : ψ p ∈ closure (SΛ : Set (StrongDual ℂ E)) := by
    have : p ∈ closure (S : Set H) := by
      rw [← Submodule.topologicalClosure_coe]; exact hpK
    exact map_mem_closure hψcont this fun w hw ↦ hmap w hw
  have hdist : Metric.infDist (Λ i) (SΛ : Set _) ≤ ‖q‖ := by
    rw [← Metric.infDist_closure]
    refine (Metric.infDist_le_dist_of_mem hpcl).trans_eq ?_
    rw [← hy, dist_eq_norm, hψsub, hψnorm]
  -- the vector representing `q`
  let v : E := e.symm q
  have hΛv (j) : Λ j v = inner ℂ (y j) q := by
    rw [← hy, hψ]; simp [v]
  have hothers (j) (hj : j ≠ i) : Λ j v = 0 := by
    rw [hΛv]
    exact Submodule.inner_right_of_mem_orthogonal
      (S.le_topologicalClosure (Submodule.subset_span (Set.mem_image_of_mem y hj))) hq
  have hself : Λ i v = (‖q‖ : ℂ) ^ 2 := by
    rw [hΛv]
    have : y i = p + q := by simp [q]
    rw [this, inner_add_left, Submodule.inner_right_of_mem_orthogonal hpK hq, zero_add,
      inner_self_eq_norm_sq_to_K]
    rfl
  have hv : v = ((‖q‖ : ℂ) ^ 2) • x i := by
    have hsep : ∀ j, Λ j (v - ((‖q‖ : ℂ) ^ 2) • x i) = 0 := by
      intro j
      by_cases hij : j = i
      · subst hij; simp [hself, hb.1 j]
      · simp [hothers j hij, hb.2.1 i j (Ne.symm hij)]
    have hz : v - ((‖q‖ : ℂ) ^ 2) • x i = 0 := by
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      have he : ContinuousLinearMap.apply ℂ ℂ (v - ((‖q‖ : ℂ) ^ 2) • x i) =
          ContinuousLinearMap.apply ℂ ℂ (0 : E) := by
        apply ContinuousLinearMap.ext_on hb.2.2.2
        rintro _ ⟨j, rfl⟩
        change Λ j _ = Λ j 0
        rw [hsep j, map_zero]
      exact fun ℓ ↦ DFunLike.congr_fun he ℓ
    exact sub_eq_zero.mp hz
  have hnv : ‖q‖ = ‖q‖ ^ 2 * ‖x i‖ := by
    have h1 : ‖v‖ = ‖q‖ := by simp [v]
    calc ‖q‖ = ‖v‖ := h1.symm
      _ = _ := by rw [hv, norm_smul, norm_pow, Complex.norm_real, norm_norm]
  have hqx : ‖x i‖ * ‖q‖ ≤ 1 := by
    rcases eq_or_ne ‖q‖ 0 with h0 | h0
    · rw [h0, mul_zero]; exact zero_le_one
    · have : ‖q‖ * ‖x i‖ = 1 := by
        have := hnv
        field_simp at this
        nlinarith [this]
      linarith [mul_comm ‖q‖ ‖x i‖]
  exact (mul_le_mul_of_nonneg_left hdist (norm_nonneg _)).trans hqx

/-- Paper: Remark 10.2.1.2, pp. 440–441, with Theorem 10.3.2.1(1), pp. 453–455. In a Markushevich
basis of the strip quotient, the norm of each biorthogonal vector is the reciprocal of the distance
of its coordinate functional from the linear span of all the other coordinate functionals. -/
theorem spectralSobolevQuotient_markushevich_norm_mul_infDist {ι : Type*}
    (x : ι → Q(a, hStrip(hα), hs₀(hs))) (Λ : ι → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ) (i : ι) :
    ‖x i‖ * Metric.infDist (Λ i) (Submodule.span ℂ (Λ '' {j | j ≠ i}) : Set _) = 1 :=
  le_antisymm
    (spectralSobolevQuotient_markushevich_norm_mul_infDist_le
      (globalThetaSobolev F a hStrip(hα) hs₀(hs)).quotientEquivOrthogonal x Λ hb i)
    (spectralSobolevQuotient_markushevich_le_norm_mul_infDist x Λ hb i)

local notation "u(" χ ", " j ")" => ((spectralStripJet_memLp χ hα hs₀(hs) j).toLp (raw(χ, j)) :
  CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s true)

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455, the products `‖Λ_{z,m}‖ ‖x_{z,m}‖` of (10.3.2.7)
without the basis. For a Markushevich basis realizing the strip jets, the product of the norms
of a coordinate functional and of its biorthogonal vector is the norm of the jet in the
reciprocal-weight space divided by its distance there from the linear span of all the other
jets. -/
theorem spectralStripJet_norm_mul_norm_eq_div_infDist (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = u(χ, j)) (j : J(χ)) :
    ‖Λ j‖ * ‖x j‖ = ‖u(χ, j)‖ /
      Metric.infDist (u(χ, j)) (Submodule.span ℂ ((fun k ↦ u(χ, k)) '' {k | k ≠ j}) : Set _) := by
  have hD : Isometry D := (spectralSobolevDualEmbedding_isometry_range (F := F) a
    hStrip(hα) hs₀(hs)).1
  have hnorm : ‖Λ j‖ = ‖u(χ, j)‖ := by
    rw [← hj j, hD.norm_map_of_map_zero (map_zero D)]
  have himage : D '' (Submodule.span ℂ (Λ '' {k | k ≠ j}) : Set _) =
      (Submodule.span ℂ ((fun k ↦ u(χ, k)) '' {k | k ≠ j}) : Set _) := by
    rw [← Submodule.map_coe, Submodule.map_span, Set.image_image]
    congr 2
    exact Set.image_congr fun k _ ↦ hj k
  have hdist : Metric.infDist (u(χ, j))
      (Submodule.span ℂ ((fun k ↦ u(χ, k)) '' {k | k ≠ j}) : Set _) =
      Metric.infDist (Λ j) (Submodule.span ℂ (Λ '' {k | k ≠ j}) : Set _) := by
    rw [← himage, ← hj j, Metric.infDist_image hD]
  have hone := spectralSobolevQuotient_markushevich_norm_mul_infDist a hα hs x Λ hb j
  have hne : Metric.infDist (Λ j) (Submodule.span ℂ (Λ '' {k | k ≠ j}) : Set _) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hone; exact zero_ne_one hone
  rw [hdist, hnorm, eq_div_iff hne, mul_assoc, hone, mul_one]

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. The series of the majorant
`spectralStripConvolution_summable_jetNorms` does not depend on the basis: for any weights `M`, it
converges exactly when the series with `‖Λ_{z,m}‖ ‖x_{z,m}‖` replaced by the norm of the jet
divided by its distance from the span of all the other jets converges. That second series is a
statement about the jets alone, in the reciprocal-weight `L²` space. -/
theorem spectralStripConvolution_summable_jetNorms_iff_jetDistances
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = u(χ, j)) (M : Z(χ, α) → ℝ) :
    Summable (fun z : Z(χ, α) ↦ M z *
        ∑ m : Fin (N(χ, α, s, z)), ‖Λ (jet(z, m))‖ * ‖x (jet(z, m))‖) ↔
      Summable (fun z : Z(χ, α) ↦ M z * ∑ m : Fin (N(χ, α, s, z)),
        ‖u(χ, (jet(z, m) : J(χ)))‖ / Metric.infDist (u(χ, (jet(z, m) : J(χ))))
          (Submodule.span ℂ ((fun k : J(χ) ↦ u(χ, k)) '' {k : J(χ) | k ≠ (jet(z, m) : J(χ))}) : Set _)) := by
  refine Iff.of_eq (congrArg Summable (funext fun z ↦ congrArg (M z * ·)
    (Finset.sum_congr rfl fun m _ ↦ ?_)))
  exact spectralStripJet_norm_mul_norm_eq_div_infDist a hα hs χ x Λ hb hj _

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. A basis-free sufficient condition for the block
series of the recorded gap `spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3`
(#7241), after inserting any bounded operator: Mellin bounds on the circles around the zeros,
times the sums over the jets at each zero of the norm of the jet divided by its distance from
the span of all the other jets in the reciprocal-weight `L²` space, form a summable series. By
`spectralStripConvolution_summable_jetNorms_iff_jetDistances` this is the majorant
`spectralStripConvolution_summable_jetNorms` with the basis removed. -/
theorem spectralStripConvolution_block_series_of_summable_jetDistances
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = u(χ, j))
    (φ : BruhatCompactSupport C𝔽) (M : Z(χ, α) → ℝ) (hM : ∀ z, 0 ≤ M z)
    (hMellin : ∀ z : Z(χ, α), ∀ w ∈ Metric.sphere (shift(z.val.2.1, z.val.2.2))
      (2 * Real.exp ((4 * α + s) / 2)),
      ‖∫ g : C𝔽, φ.val g * ideleClassNormTwist (χ z.val.1) w g ∂μ𝔽‖ ≤ M z)
    (hdistances : Summable (fun z : Z(χ, α) ↦ M z * ∑ m : Fin (N(χ, α, s, z)),
        ‖u(χ, (jet(z, m) : J(χ)))‖ / Metric.infDist (u(χ, (jet(z, m) : J(χ))))
          (Submodule.span ℂ ((fun k : J(χ) ↦ u(χ, k)) '' {k : J(χ) | k ≠ (jet(z, m) : J(χ))}) : Set _)))
    (U : Q(a, hStrip(hα), hs₀(hs)) →L[ℂ] Q(a, hStrip(hα), hs₀(hs))) :
    Summable (fun z : Z(χ, α) ↦ ∑ m : Fin (N(χ, α, s, z)), Λ (jet(z, m))
      (spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ (U (x (jet(z, m)))))) :=
  spectralStripConvolution_block_series_of_summable_jetNorms a hα hs χ x Λ hj φ M hM hMellin
    ((spectralStripConvolution_summable_jetNorms_iff_jetDistances a hα hs χ x Λ hb hj M).2
      hdistances) U

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. What the majorant
`spectralStripConvolution_summable_jetNorms` forces on the spacing of the jets. Choose for every
jet `j` some other jet `c j`. If the series of the majorant converges for nonnegative weights `M`,
so does the series with `‖Λ_{z,m}‖ ‖x_{z,m}‖` replaced by the norm of the jet divided by its
distance from the chosen other jet, in the reciprocal-weight `L²` space. -/
theorem spectralStripConvolution_summable_jetNorms_forces_summable_separation
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J(χ) → Q(a, hStrip(hα), hs₀(hs))) (Λ : J(χ) → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, D (Λ j) = u(χ, j)) (M : Z(χ, α) → ℝ) (hM : ∀ z, 0 ≤ M z)
    (c : J(χ) → J(χ)) (hc : ∀ j, c j ≠ j)
    (hsum : Summable (fun z : Z(χ, α) ↦ M z *
        ∑ m : Fin (N(χ, α, s, z)), ‖Λ (jet(z, m))‖ * ‖x (jet(z, m))‖)) :
    Summable (fun z : Z(χ, α) ↦ M z * ∑ m : Fin (N(χ, α, s, z)),
        ‖u(χ, (jet(z, m) : J(χ)))‖ / ‖u(χ, (jet(z, m) : J(χ))) - u(χ, c (jet(z, m) : J(χ)))‖) := by
  have hle (j : J(χ)) : ‖u(χ, j)‖ / ‖u(χ, j) - u(χ, c j)‖ ≤ ‖Λ j‖ * ‖x j‖ := by
    rw [spectralStripJet_norm_mul_norm_eq_div_infDist a hα hs χ x Λ hb hj j]
    have hpos : 0 < Metric.infDist (u(χ, j))
        (Submodule.span ℂ ((fun k ↦ u(χ, k)) '' {k | k ≠ j}) : Set _) := by
      have h1 : 1 ≤ ‖Λ j‖ * ‖x j‖ := by
        have := (Λ j).le_opNorm (x j)
        rwa [hb.1 j, norm_one] at this
      refine Metric.infDist_nonneg.lt_of_ne fun h ↦ ?_
      have := spectralStripJet_norm_mul_norm_eq_div_infDist a hα hs χ x Λ hb hj j
      rw [← h, div_zero] at this
      linarith
    have hdle : Metric.infDist (u(χ, j))
        (Submodule.span ℂ ((fun k ↦ u(χ, k)) '' {k | k ≠ j}) : Set _) ≤
        ‖u(χ, j) - u(χ, c j)‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (Submodule.subset_span ⟨c j, hc j, rfl⟩)
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hdle
  refine Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (hM z) (Finset.sum_nonneg fun m _ ↦
    div_nonneg (norm_nonneg _) (norm_nonneg _))) (fun z ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun m _ ↦ hle _) (hM z)) hsum

end Majorant

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. The statement of the recorded gap
`spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3` (#7241), word for word,
proved from the majorant `spectralStripConvolution_summable_jetNorms`, under the hypothesis
`spectralStripConvolution_finiteGram_bound`. -/
theorem spectralStripConvolution_traceCauchy_compact_block_series_of_summable_jetNorms
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (_hχ : IsSpectralBasepointChoice (F := F) (fun ω ↦ χ ω))
    {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (x : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → Q(a, hStrip(hα), hs₀(hs)))
    (Λ : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (_hb : IsSpectralMarkushevichBasis x Λ)
    (_hj : ∀ j, spectralSobolevDualEmbedding F a hStrip(hα) hs₀(hs) (Λ j) =
      (spectralStripJet_memLp (F := F) (fun ω ↦ χ ω) hα hs₀(hs) j).toLp
        (spectralZeroJet (F := F) (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (hGram : spectralStripConvolution_finiteGram_bound a hα hs χ φ) :
    let H := Q(a, hStrip(hα), hs₀(hs))
    let A := spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ
    let jet (z : Z(χ, α)) (m : Fin (N(χ, α, s, z))) :
        SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s :=
      ⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩
    ∀ U : compactOperator (RingHom.id ℂ) H H,
      Summable (fun z : Z(χ, α) ↦ ∑ m, Λ (jet z m) (A (U.val (x (jet z m))))) := by
  intro H A jet U
  obtain ⟨M, hM, hMellin, hsum⟩ :=
    spectralStripConvolution_summable_jetNorms a hα hs χ _hχ φ x Λ _hb _hj hGram
  exact spectralStripConvolution_block_series_of_summable_jetNorms a hα hs χ x Λ _hj φ M hM hMellin
    hsum U.val

/-- A real family whose finite partial sums are bounded in absolute value is summable. -/
private theorem spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove_real
    {Z : Type*} (h : Z → ℝ) (C : ℝ) (hb : ∀ K : Finset Z, |∑ z ∈ K, h z| ≤ C) :
    Summable h := by
  classical
  refine Summable.of_abs (summable_of_sum_le (c := C + C) (fun z ↦ abs_nonneg (h z)) fun K ↦ ?_)
  have hsplit : ∑ z ∈ K, |h z| =
      ∑ z ∈ K.filter (fun z ↦ 0 ≤ h z), h z - ∑ z ∈ K.filter (fun z ↦ ¬ 0 ≤ h z), h z := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun z ↦ 0 ≤ h z) (fun z ↦ |h z|)]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun z hz ↦ abs_of_nonneg (Finset.mem_filter.mp hz).2
    · exact Finset.sum_congr rfl fun z hz ↦ abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hz).2)
  rw [hsplit]
  have h1 := (abs_le.mp (hb (K.filter (fun z ↦ 0 ≤ h z)))).2
  have h2 := (abs_le.mp (hb (K.filter (fun z ↦ ¬ 0 ≤ h z)))).1
  linarith

/-- A complex family whose finite partial sums are bounded in norm is summable. -/
private theorem spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove_complex
    {Z : Type*} (g : Z → ℂ) (C : ℝ) (hb : ∀ K : Finset Z, ‖∑ z ∈ K, g z‖ ≤ C) :
    Summable g := by
  have hre := spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove_real
    (fun z ↦ (g z).re) C fun K ↦ by
      rw [← Complex.re_sum]
      exact (Complex.abs_re_le_norm _).trans (hb K)
  have him := spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove_real
    (fun z ↦ (g z).im) C fun K ↦ by
      rw [← Complex.im_sum]
      exact (Complex.abs_im_le_norm _).trans (hb K)
  exact ((Complex.hasSum_iff g ⟨∑' z, (g z).re, ∑' z, (g z).im⟩).mpr
    ⟨hre.hasSum, him.hasSum⟩).summable

/-- Bounded trace norms of the finite block sums give summable block traces after inserting
any bounded operator: the trace of the inserted finite sum is at most the norm of the operator
times the trace norm. -/
private theorem spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove_abstract
    {H J Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (x : J → H) (Λ : J → StrongDual ℂ H)
    (N : Z → ℕ) (jet : (z : Z) → Fin (N z) → J) (R : Z → nuclearEndomorphisms H)
    (hR : ∀ K : Finset Z, (∑ z ∈ K, R z).val = spectralConvolutionFiniteSum A x Λ K N jet)
    (hbound : BddAbove (range fun K : Finset Z ↦ traceNorm (∑ z ∈ K, R z)))
    (U : H →L[ℂ] H) :
    Summable (fun z ↦ ∑ m : Fin (N z), Λ (jet z m) (A (U (x (jet z m))))) := by
  classical
  obtain ⟨c, hc⟩ := hbound
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  let term (j : J) (y : H) : nuclearEndomorphisms H :=
    ⟨((Λ j).comp A).smulRight y, smulRight_mem_nuclearEndomorphisms _ _⟩
  refine spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove_complex _ (‖U‖ * c)
    fun K ↦ ?_
  let T := ∑ z ∈ K, R z
  let D : nuclearEndomorphisms H := ⟨U * T.val, mul_mem_nuclearEndomorphisms_left U T⟩
  have heq : D = ∑ z ∈ K, ∑ m, term (jet z m) (U (x (jet z m))) := by
    apply Subtype.ext
    ext v
    change U (T.val v) = _
    rw [show T.val = spectralConvolutionFiniteSum A x Λ K N jet from hR K]
    simp only [spectralConvolutionFiniteSum, term, Submodule.coe_sum,
      sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul]
  have htrace : hilbertTrace D = ∑ z ∈ K, ∑ m : Fin (N z), Λ (jet z m) (A (U (x (jet z m)))) := by
    rw [← htr, heq, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [htr]
    exact hilbertTrace_smulRight _ _
  rw [← htrace]
  refine (norm_hilbertTrace_le D).trans ((traceNorm_mul_left_le U T).trans ?_)
  exact mul_le_mul_of_nonneg_left (hc ⟨K, rfl⟩) (norm_nonneg U)

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. The statement of the recorded gap
`spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3` (#7241), for every bounded
insertion, follows from a bound for the trace norms of the finite sums of the zero blocks. That
bound is all that `spectralStripConvolution_traceCauchy` uses: in `Sec3` the gap is consumed only
through the private `spectralStripConvolution_traceCauchy_scalar_bound`, which derives this bound
from the gap. With this theorem the two are equivalent, so the gap cannot be weakened by testing
fewer insertions without changing what the rectangles of (10.3.2.1) are asked to do. -/
theorem spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    {α s : ℝ} (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽)
    (x : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → Q(a, hStrip(hα), hs₀(hs)))
    (Λ : SpectralStripJetIndex (F := F) (fun ω ↦ χ ω) a α s → StrongDual ℂ Q(a, hStrip(hα), hs₀(hs)))
    (R : Z(χ, α) → nuclearEndomorphisms Q(a, hStrip(hα), hs₀(hs)))
    (hR : ∀ K : Finset Z(χ, α), (∑ z ∈ K, R z).val =
      spectralConvolutionFiniteSum (spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ) x Λ K
        (fun z ↦ N(χ, α, s, z)) (fun z m ↦ ⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩))
    (hbound : BddAbove (range fun K : Finset Z(χ, α) ↦ traceNorm (∑ z ∈ K, R z)))
    (U : Q(a, hStrip(hα), hs₀(hs)) →L[ℂ] Q(a, hStrip(hα), hs₀(hs))) :
    Summable (fun z : Z(χ, α) ↦ ∑ m : Fin (N(χ, α, s, z)),
      Λ ⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩
        (spectralConvolution (F := F) a hStrip(hα) hs₀(hs) φ
          (U (x ⟨(z.val.1, z.val.2.1, z.val.2.2, m.val), m.isLt⟩)))) :=
  spectralStripConvolution_compact_block_series_of_traceNorm_bddAbove_abstract _ x Λ _ _ R hR
    hbound U

section LineTwoHats

/-! ## Hats on the line at width zero and order two

The hat candidates of `Sec4b_LineTwo` are combinations of three Riesz vectors, so their inner
products are read off the hat at the nodes of the second. -/

open scoped InnerProductSpace

local notation "c𝔽" => (lineTwoScalar F : ℝ)

/-- Pairing the Riesz vector at `δ` with the hat candidate evaluates the hat at `δ`. -/
private theorem lineTwoRiesz_inner_candidate (η : PontryaginDual C𝔽) (δ γ tm tp : ℝ) :
    ⟪lineTwoRiesz η δ, lineTwoCandidate η c𝔽 γ tm tp⟫_ℂ = (hatFn γ tm tp δ : ℂ) := by
  have hc : c𝔽 ≠ 0 := lineTwoScalar_pos.ne'
  rw [lineTwoRiesz_inner, lineTwo_jet_pairing η δ _ _ (hatProfile_continuous _ _ _ _).measurable
    (lineTwoCandidate_ae η _ γ tm tp), fourier_hatProfile hc]
  have hc' : ((c𝔽 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp

/-- The inner product of two hat candidates, read off the Riesz vectors of the second. -/
private theorem lineTwoCandidate_inner (η : PontryaginDual C𝔽) (γ tm tp γ' tm' tp' : ℝ) :
    ⟪lineTwoCandidate η c𝔽 γ tm tp, lineTwoCandidate η c𝔽 γ' tm' tp'⟫_ℂ =
      ((((c𝔽 * Real.pi)⁻¹ : ℝ) *
        ((1 + gapWeight (γ' - tm') + gapWeight (tp' - γ')) * hatFn γ tm tp γ' -
          gapWeight (γ' - tm') * Real.exp (γ' - tm') * hatFn γ tm tp tm' -
          gapWeight (tp' - γ') * Real.exp (tp' - γ') * hatFn γ tm tp tp') : ℝ) : ℂ) := by
  have h (δ : ℝ) : ⟪lineTwoCandidate η c𝔽 γ tm tp, lineTwoRiesz η δ⟫_ℂ = (hatFn γ tm tp δ : ℂ) := by
    rw [← inner_conj_symm, lineTwoRiesz_inner_candidate, Complex.conj_ofReal]
  have hdef : lineTwoCandidate η c𝔽 γ' tm' tp' =
      ((((c𝔽 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (((1 + gapWeight (γ' - tm') + gapWeight (tp' - γ')) : ℝ) : ℂ)) •
          lineTwoRiesz η γ' -
        ((((c𝔽 * Real.pi)⁻¹ : ℝ) : ℂ) * ((gapWeight (γ' - tm') * Real.exp (γ' - tm') : ℝ) : ℂ)) •
          lineTwoRiesz η tm' -
        ((((c𝔽 * Real.pi)⁻¹ : ℝ) : ℂ) * ((gapWeight (tp' - γ') * Real.exp (tp' - γ') : ℝ) : ℂ)) •
          lineTwoRiesz η tp' := rfl
  rw [hdef, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
    h, h, h]
  push_cast
  ring

/-- The squared norm of a hat candidate is `(c π)⁻¹` times its inverse Gram diagonal. -/
private theorem lineTwoCandidate_norm_sq (η : PontryaginDual C𝔽) {γ tm tp : ℝ} (hm : tm ≤ γ)
    (hp : γ ≤ tp) :
    ‖lineTwoCandidate η c𝔽 γ tm tp‖ ^ 2 =
      (c𝔽 * Real.pi)⁻¹ * (1 + gapWeight (γ - tm) + gapWeight (tp - γ)) := by
  have hB : gapWeight (γ - tm) * Real.exp (γ - tm) * hatFn γ tm tp tm = 0 := by
    rcases hm.lt_or_eq with hlt | heq
    · rw [hatFn_eq_zero_of_le hlt hp le_rfl, mul_zero]
    · simp [heq, gapWeight]
  have hC : gapWeight (tp - γ) * Real.exp (tp - γ) * hatFn γ tm tp tp = 0 := by
    rcases hp.lt_or_eq with hlt | heq
    · rw [hatFn_eq_zero_of_ge hm hlt le_rfl, mul_zero]
    · simp [heq, gapWeight]
  have h := lineTwoCandidate_inner η γ tm tp γ tm tp
  rw [hB, hC, hatFn_self hm hp, sub_zero, sub_zero, mul_one] at h
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact Complex.ofReal_re _

/-- Two hat candidates whose nodes are separated, `tm ≤ γ < tp ≤ tm' ≤ γ' ≤ tp'`, are orthogonal. -/
private theorem lineTwoCandidate_inner_eq_zero (η : PontryaginDual C𝔽) {γ tm tp γ' tm' tp' : ℝ}
    (hm : tm ≤ γ) (hp : γ < tp) (h1 : tp ≤ tm') (h2 : tm' ≤ γ') (h3 : γ' ≤ tp') :
    ⟪lineTwoCandidate η c𝔽 γ tm tp, lineTwoCandidate η c𝔽 γ' tm' tp'⟫_ℂ = 0 := by
  rw [lineTwoCandidate_inner, hatFn_eq_zero_of_ge hm hp (h1.trans h2),
    hatFn_eq_zero_of_ge hm hp h1, hatFn_eq_zero_of_ge hm hp (h1.trans (h2.trans h3))]
  simp

end LineTwoHats

section LineTwoLift

open scoped InnerProductSpace

local notation "L" => logIdeleClassNorm F
local notation "c𝔽" => (lineTwoScalar F : ℝ)

/-- Orthogonality of the angular components (a copy of the private `lineTwo_integral_orthogonal`
of `Sec4b_LineTwo`). -/
private theorem lineTwoHat_integral_orthogonal {η θ : PontryaginDual C𝔽}
    (k : (ideleClassNorm F).ker)
    (hk : (η k.val : ℂ) ≠ (θ k.val : ℂ)) (H : ℝ → ℂ) :
    ∫ y, star (η y : ℂ) * H (L y) * (θ y : ℂ) ∂μ𝔽 = 0 := by
  let Fn (y : C𝔽) : ℂ := star (η y : ℂ) * H (L y) * (θ y : ℂ)
  let w : ℂ := star (η k.val : ℂ) * (θ k.val : ℂ)
  have hw : w ≠ 1 := by
    intro h
    apply hk
    have h1 : star (η k.val : ℂ) * (η k.val : ℂ) = 1 := by
      rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    have hne : star (η k.val : ℂ) ≠ 0 := by
      rw [star_ne_zero]; exact Circle.coe_ne_zero _
    exact (mul_left_cancel₀ hne (h1.trans h.symm))
  have he (y : C𝔽) : Fn (k.val * y) = w * Fn y := by
    simp only [Fn, w, lineTwo_logNorm_mul_ker, map_mul, Circle.coe_mul, star_mul']
    ring
  have hI := integral_mul_left_eq_self (μ := μ𝔽) Fn k.val
  rw [funext he, integral_const_mul] at hI
  change ∫ y, Fn y ∂μ𝔽 = 0
  have h0 : (1 - w) * ∫ y, Fn y ∂μ𝔽 = 0 := by rw [sub_mul, one_mul, hI, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hw.symm)

/-- The order-zero jet index at an ordinate of one component (a copy of the private
`lineTwoJetOfSite` of `Sec4b_LineTwo`). -/
private def lineTwoHatJet (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (ω : PontryaginDual (ideleClassNorm F).ker) (p : spectralLineZeroOrdinates (χ ω) a) :
    SpectralStripJetIndex χ a 0 2 :=
  ⟨(ω, 0, p.val, 0), by
    change 0 < spectralStripMultiplicity 0 2 0 ((meromorphicOrderAt (continuedCompletedHeckeL (χ ω))
      (((a + 0 : ℝ) : ℂ) + ((p.val : ℝ) : ℂ) * Complex.I)).untop₀.toNat)
    rw [add_zero, spectralStripMultiplicity_boundary le_rfl (Or.inr rfl)]
    exact (lt_spectralBoundaryMultiplicity _ _ _).mpr ⟨p.property, by norm_num⟩⟩

/-- A Markushevich basis separates points (a copy of the private `lineTwo_eq_of_coords` of
`Sec4b_LineTwo`). -/
private theorem lineTwoHat_eq_of_coords {J Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (basis : J → Q) (coords : J → StrongDual ℂ Q) (h : IsSpectralMarkushevichBasis basis coords)
    {v w : Q} (heq : ∀ j, coords j v = coords j w) : v = w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  have hall : ContinuousLinearMap.apply ℂ ℂ v = ContinuousLinearMap.apply ℂ ℂ w := by
    apply ContinuousLinearMap.ext_on h.2.2.2
    rintro _ ⟨j, rfl⟩
    exact heq j
  exact fun ℓ ↦ DFunLike.congr_fun hall ℓ

/-- The coordinate functional of a jet on the class of a hat candidate of the same component is
the hat at the ordinate of the jet. -/
private theorem lineTwo_functional_candidate (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 2) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (l : SpectralStripJetIndex χ a 0 2) (Λ : StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hΛ : spectralSobolevDualEmbedding F a hI hs Λ =
      (spectralStripJet_memLp χ hα hs l).toLp
        (spectralZeroJet (χ l.val.1) l.val.2.1 l.val.2.2.1 l.val.2.2.2))
    {ω : PontryaginDual (ideleClassNorm F).ker} (hl : l.val.1 = ω) (γ tm tp : ℝ) :
    Λ ((globalThetaSobolev F a hI hs).mkQ (lineTwoCandidate (χ ω) c𝔽 γ tm tp)) =
      (hatFn γ tm tp l.val.2.2.1 : ℂ) := by
  rw [← hl, lineTwo_functional_apply a hα hI hs χ l Λ hΛ, ← lineTwoRiesz_inner,
    lineTwoRiesz_inner_candidate]

/-- At width zero and order two the isometric lift of the basis vector of a jet is the hat
candidate whose nodes are the jet's ordinate and its two true neighbours on the same component.
This sharpens `lineTwo_section_profile_core` of `Sec4b_LineTwo`, whose proof it follows. -/
private theorem lineTwo_section_candidate (hα : (0 : ℝ) ≤ 0) (hI : (-0 : ℝ) ≤ 0)
    (hs : (0 : ℝ) ≤ 2) (χ : PontryaginDual (ideleClassNorm F).ker → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ)
    (x : SpectralStripJetIndex χ a 0 2 → spectralSobolevQuotient F a hI hs)
    (f : SpectralStripJetIndex χ a 0 2 → StrongDual ℂ (spectralSobolevQuotient F a hI hs))
    (hb : IsSpectralMarkushevichBasis x f)
    (hj : ∀ j, spectralSobolevDualEmbedding F a hI hs (f j) =
      (spectralStripJet_memLp χ hα hs j).toLp
        (spectralZeroJet (χ j.val.1) j.val.2.1 j.val.2.2.1 j.val.2.2.2))
    (j : SpectralStripJetIndex χ a 0 2) {ω : PontryaginDual (ideleClassNorm F).ker}
    (hjω : j.val.1 = ω) (p : spectralLineZeroOrdinates (χ ω) a) (hp : p.val = j.val.2.2.1) :
    ((globalThetaSobolev F a hI hs).quotientEquivOrthogonal (x j)).val =
      lineTwoCandidate (χ ω) c𝔽 p.val (Order.pred p).val (Order.succ p).val := by
  classical
  obtain ⟨hj0, hj0', -⟩ := spectralStripJet_data_line_two χ j
  let N := globalThetaSobolev F a hI hs
  have hv := lineTwoCandidate_ae (χ ω) c𝔽 p.val (Order.pred p).val (Order.succ p).val
  set v := lineTwoCandidate (χ ω) c𝔽 p.val (Order.pred p).val (Order.succ p).val with hvdef
  have hR (q : spectralLineZeroOrdinates (χ ω) a) : lineTwoRiesz (χ ω) q.val ∈ Nᗮ := by
    rw [Submodule.mem_orthogonal']
    intro θ hθ
    have h1 := lineTwo_functional_apply a hα hI hs χ (lineTwoHatJet a χ ω q) _
      (hj (lineTwoHatJet a χ ω q)) θ
    have hθ0 : (globalThetaSobolev F a hI hs).mkQ θ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hθ
    rw [hθ0, map_zero] at h1
    rw [lineTwoRiesz_inner]
    exact h1.symm
  have hvN : v ∈ Nᗮ :=
    Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hR p))
      (Submodule.smul_mem _ _ (hR (Order.pred p)))) (Submodule.smul_mem _ _ (hR (Order.succ p)))
  have hcoord : ∀ l, f l (N.mkQ v) = f l (x j) := by
    intro l
    obtain ⟨hl0, hl0', hlz⟩ := spectralStripJet_data_line_two χ l
    by_cases hω : l.val.1 = ω
    · rw [lineTwo_functional_candidate a hα hI hs χ l (f l) (hj l) hω]
      let q : spectralLineZeroOrdinates (χ ω) a := ⟨l.val.2.2.1, hω ▸ hlz⟩
      rcases lt_trichotomy l.val.2.2.1 p.val with hlt | heq | hgt
      · have hqp : q < p := hlt
        have h2 : Order.pred p < p := Order.pred_lt_of_not_isMin hqp.not_isMin
        rw [hatFn_eq_zero_of_le h2 (Order.le_succ p) (Order.le_pred_of_lt hqp)]
        have hne : j ≠ l := fun h ↦ hlt.ne (by rw [hp, h])
        rw [hb.2.1 j l hne]
        simp
      · have hlj : l = j := Subtype.ext (Prod.ext (hω.trans hjω.symm) (Prod.ext (hl0.trans hj0.symm)
          (Prod.ext (heq.trans hp) (hl0'.trans hj0'.symm))))
        rw [heq, hatFn_self (Order.pred_le p) (Order.le_succ p), hlj, hb.1]
        simp
      · have hpq : p < q := hgt
        have h2 : p < Order.succ p := Order.lt_succ_of_not_isMax hpq.not_isMax
        rw [hatFn_eq_zero_of_ge (Order.pred_le p) h2 (Order.succ_le_of_lt hpq)]
        have hne : j ≠ l := fun h ↦ hgt.ne' (by rw [hp, h])
        rw [hb.2.1 j l hne]
        simp
    · rw [lineTwo_functional_apply a hα hI hs χ l (f l) (hj l) v]
      have hne : j ≠ l := fun h ↦ hω (h ▸ hjω)
      rw [hb.2.1 j l hne]
      obtain ⟨k, hk⟩ : ∃ k : (ideleClassNorm F).ker, ω k ≠ l.val.1 k := by
        by_contra! h
        exact hω (ContinuousMonoidHom.ext fun k ↦ (h k).symm)
      have hk' : ((χ ω) k.val : ℂ) ≠ ((χ l.val.1) k.val : ℂ) := by
        rw [show (χ ω) k.val = ω k from DFunLike.congr_fun (hχ ω) k,
          show (χ l.val.1) k.val = l.val.1 k from DFunLike.congr_fun (hχ l.val.1) k]
        exact fun h ↦ hk (Circle.ext h)
      calc ∫ g, v g * spectralZeroJet (χ l.val.1) 0 l.val.2.2.1 0 g ∂μ𝔽 =
            ∫ g, star ((χ ω) g : ℂ) * (fun τ ↦ hatProfile c𝔽 p.val
              (Order.pred p).val (Order.succ p).val τ *
                Complex.exp (↑(l.val.2.2.1 * τ) * Complex.I))
              (L g) * ((χ l.val.1) g : ℂ) ∂μ𝔽 := by
            refine integral_congr_ae (hv.mono fun g hg ↦ ?_)
            dsimp only
            rw [hg, lineTwo_jet_eq]
            ring
        _ = 0 := lineTwoHat_integral_orthogonal k hk' (fun τ ↦ hatProfile c𝔽
              p.val (Order.pred p).val (Order.succ p).val τ *
                Complex.exp (↑(l.val.2.2.1 * τ) * Complex.I))
  have hq : N.mkQ v = x j := lineTwoHat_eq_of_coords x f hb hcoord
  rw [← hq]
  change (N.quotientEquivOrthogonal (Submodule.Quotient.mk v)).val = v
  rw [← N.quotientEquivOrthogonal_symm_eq_mk v hvN, LinearIsometryEquiv.apply_symm_apply]

end LineTwoLift

section GapForcesTrueGaps

/-! ## What the gap forces at width zero and order two -/

open scoped InnerProductSpace

local notation "c𝔽" => (lineTwoScalar F : ℝ)
local notation "jet(" z ", " m ")" => ⟨((z).val.1, (z).val.2.1, (z).val.2.2, (m).val), (m).isLt⟩
local notation "raw(" χ ", " j ")" =>
  spectralZeroJet (F := F) (χ (j).val.1) (j).val.2.1 (j).val.2.2.1 (j).val.2.2.2
local notation "hα₀" => (le_refl (0 : ℝ))
local notation "hs₂" => (one_lt_two : (1 : ℝ) < 2)
local notation "H₀" => Q(a, hStrip(hα₀), hs₀(hs₂))
local notation "Θ₀" => globalThetaSobolev F a hStrip(hα₀) hs₀(hs₂)
local notation "J₀(" χ ")" => SpectralStripJetIndex (F := F) χ a 0 2
local notation "mellin(" φ ", " χ ", " z ")" =>
  (∫ g : C𝔽, (φ : BruhatCompactSupport C𝔽).val g *
    ideleClassNormTwist (χ (z).val.1) (shift((z).val.2.1, (z).val.2.2)) g ∂μ𝔽)

/-- At width zero and order two every zero keeps exactly one jet. -/
private theorem lineTwo_count (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (z : Z(χ, 0)) :
    N(χ, 0, 2, z) = 1 := by
  have h := spectralLine_sum_retainedJets_two χ z (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- At width zero and order two the coordinate functional of the jet at a zero turns the
spectral convolution into multiplication by the Mellin transform of the test at that zero. -/
private theorem lineTwo_functional_convolution (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (x : J₀(χ) → H₀) (f : J₀(χ) → StrongDual ℂ H₀) (hb : IsSpectralMarkushevichBasis x f)
    (hj : ∀ j, spectralSobolevDualEmbedding F a hStrip(hα₀) hs₀(hs₂) (f j) =
      (spectralStripJet_memLp χ hα₀ hs₀(hs₂) j).toLp (raw(χ, j)))
    (φ : BruhatCompactSupport C𝔽) (z : Z(χ, 0)) (h : H₀) :
    f (spectralLineZeroJet χ z) (spectralConvolution (F := F) a hStrip(hα₀) hs₀(hs₂) φ h) =
      mellin(φ, χ, z) * f (spectralLineZeroJet χ z) h := by
  have hcoeff := spectralStripConvolution_jetCoefficients a hα₀ hs₂ χ x f hb hj φ
  have hN := lineTwo_count a χ z
  let m₀ : Fin (N(χ, 0, 2, z)) := ⟨0, by rw [hN]; exact one_pos⟩
  have hext : (f (spectralLineZeroJet χ z)).comp
      (spectralConvolution (F := F) a hStrip(hα₀) hs₀(hs₂) φ) =
      mellin(φ, χ, z) • f (spectralLineZeroJet χ z) := by
    apply ContinuousLinearMap.ext_on hb.2.2.1
    rintro _ ⟨j, rfl⟩
    let w : Z(χ, 0) :=
      ⟨(j.val.1, j.val.2.1, j.val.2.2.1), SpectralStripJetIndex.mem_strip_order_pos hα₀ j⟩
    let n : Fin (N(χ, 0, 2, w)) := ⟨j.val.2.2.2, j.property⟩
    change f jet(z, m₀) (spectralConvolution (F := F) a hStrip(hα₀) hs₀(hs₂) φ (x jet(w, n))) =
      mellin(φ, χ, z) * f jet(z, m₀) (x jet(w, n))
    by_cases hw : w = z
    · subst hw
      have hnm : n = m₀ := Fin.ext (by
        have h1 : n.val < 1 := lt_of_lt_of_eq n.isLt hN
        change n.val = 0
        omega)
      rw [hnm, hb.1, mul_one]
      exact (hcoeff.2 w m₀).trans (spectralConvolution_mellin_integrable φ (χ w.val.1) _).2
    · have hne : (jet(w, n) : J₀(χ)) ≠ jet(z, m₀) := by
        intro heq
        exact hw (Subtype.ext (congrArg (fun i : J₀(χ) ↦ (i.val.1, i.val.2.1, i.val.2.2.1)) heq))
      rw [hb.2.1 _ _ hne, mul_zero]
      exact hcoeff.1 z w (Ne.symm hw) m₀ n
  exact DFunLike.congr_fun hext h

/-- At width zero and order two the squared norm of the basis vector of a jet is `(c π)⁻¹` times
the true inverse Gram diagonal at it. -/
private theorem lineTwo_basis_norm_sq (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (hχ : IsSpectralBasepointChoice χ) (x : J₀(χ) → H₀) (f : J₀(χ) → StrongDual ℂ H₀)
    (hb : IsSpectralMarkushevichBasis x f)
    (hj : ∀ j, spectralSobolevDualEmbedding F a hStrip(hα₀) hs₀(hs₂) (f j) =
      (spectralStripJet_memLp χ hα₀ hs₀(hs₂) j).toLp (raw(χ, j))) (j : J₀(χ)) :
    ‖x j‖ ^ 2 = (c𝔽 * Real.pi)⁻¹ * spectralLineTrueGramDiagonal χ j := by
  let p : spectralLineZeroOrdinates (χ j.val.1) a :=
    ⟨j.val.2.2.1, (spectralStripJet_data_line_two χ j).2.2⟩
  have hlift := lineTwo_section_candidate a hα₀ hStrip(hα₀) hs₀(hs₂) χ hχ x f hb hj j rfl p rfl
  have hn : ‖x j‖ = ‖((Θ₀).quotientEquivOrthogonal (x j)).val‖ :=
    ((Θ₀).quotientEquivOrthogonal.norm_map (x j)).symm
  rw [hn, hlift, lineTwoCandidate_norm_sq _ (Order.pred_le p) (Order.le_succ p)]
  congr 1
  have hgw0 : gapWeight 0 = 0 := by simp [gapWeight]
  change _ = exponentialGramDiagonal (fun q : spectralLineZeroOrdinates (χ j.val.1) a ↦ q.val) p
  unfold exponentialGramDiagonal
  split_ifs with h1 h2 h2
  · rw [h1, h2, sub_self, hgw0]
  · rw [h1, sub_self, hgw0]; simp [gapWeight]
  · rw [h2, sub_self, hgw0]; simp [gapWeight]
  · simp [gapWeight]

local notation "τ₀" => Real.sqrt ((c𝔽 * Real.pi)⁻¹ * (1 + gapWeight (1 / 2) + gapWeight (1 / 2)))

/-- The norm of a test hat of half-width one half is positive. -/
private theorem lineTwo_testHat_norm_pos : (0 : ℝ) < τ₀ := by
  have hgw : 0 < gapWeight (1 / 2) := by
    unfold gapWeight
    have : 1 < Real.exp (2 * (1 / 2)) := Real.one_lt_exp_iff.mpr (by norm_num)
    exact one_div_pos.mpr (by linarith)
  exact Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr (mul_pos lineTwoScalar_pos Real.pi_pos))
    (by linarith))

/-- A test hat of half-width one half has norm `τ₀`, whatever its centre. -/
private theorem lineTwo_testHat_norm (η : PontryaginDual C𝔽) (γ : ℝ) :
    ‖lineTwoCandidate η c𝔽 γ (γ - 1 / 2) (γ + 1 / 2)‖ = τ₀ := by
  have h := lineTwoCandidate_norm_sq η (show γ - 1 / 2 ≤ γ by linarith)
    (show γ ≤ γ + 1 / 2 by linarith)
  rw [show γ - (γ - 1 / 2) = 1 / 2 by ring, show γ + 1 / 2 - γ = 1 / 2 by ring] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Normalised test hats of half-width one half around ordinates at least one apart are
orthonormal. -/
private theorem lineTwo_testHats_orthonormal (η : PontryaginDual C𝔽) {ι : Type*} (γ : ι → ℝ)
    (hsep : ∀ i k, i ≠ k → 1 ≤ |γ i - γ k|) :
    Orthonormal ℂ fun i ↦
      ((τ₀⁻¹ : ℝ) : ℂ) • lineTwoCandidate η c𝔽 (γ i) (γ i - 1 / 2) (γ i + 1 / 2) := by
  have hτ₀ := lineTwo_testHat_norm_pos (F := F)
  refine ⟨fun i ↦ ?_, fun i k hik ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hτ₀.le),
      lineTwo_testHat_norm, inv_mul_cancel₀ hτ₀.ne']
  · dsimp only
    rw [inner_smul_left, inner_smul_right]
    have hs := hsep i k hik
    rcases le_or_gt (γ i) (γ k) with hle | hlt
    · rw [abs_of_nonpos (by linarith)] at hs
      rw [lineTwoCandidate_inner_eq_zero η (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith), mul_zero, mul_zero]
    · rw [abs_of_pos (by linarith)] at hs
      rw [← inner_conj_symm, lineTwoCandidate_inner_eq_zero η (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith), map_zero, mul_zero, mul_zero]

/-- One orthogonal subfamily: if the basis vectors at a family of zeros of one component, with
heights at least one apart, are pairwise orthogonal, the gap forces the series. -/
private theorem lineTwo_gap_forces_of_orthogonal (χ : PontryaginDual C₁ → PontryaginDual C𝔽)
    (φ : BruhatCompactSupport C𝔽) (x : J₀(χ) → H₀) (Λ : J₀(χ) → StrongDual ℂ H₀)
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, spectralSobolevDualEmbedding F a hStrip(hα₀) hs₀(hs₂) (Λ j) =
      (spectralStripJet_memLp χ hα₀ hs₀(hs₂) j).toLp (raw(χ, j)))
    (hgap : ∀ U : compactOperator (RingHom.id ℂ) H₀ H₀,
      Summable (fun z : Z(χ, 0) ↦ ∑ m : Fin (N(χ, 0, 2, z)), Λ (jet(z, m))
        (spectralConvolution (F := F) a hStrip(hα₀) hs₀(hs₂) φ (U.val (x (jet(z, m)))))))
    {ι : Type*} (z : ι → Z(χ, 0)) (ω : PontryaginDual C₁) (hω : ∀ i, (z i).val.1 = ω)
    (hsep : Pairwise fun i k ↦ 1 ≤ |(z i).val.2.2 - (z k).val.2.2|)
    (horth : Pairwise fun i k ↦
      ⟪x (spectralLineZeroJet χ (z i)), x (spectralLineZeroJet χ (z k))⟫_ℂ = 0) :
    Summable (fun i ↦ ‖mellin(φ, χ, z i)‖ * ‖x (spectralLineZeroJet χ (z i))‖) := by
  classical
  let A := spectralConvolution (F := F) a hStrip(hα₀) hs₀(hs₂) φ
  let C := compactOperator (RingHom.id ℂ) H₀ H₀
  have : CompleteSpace C := (show IsClosed (C : Set (H₀ →L[ℂ] H₀)) from
    isClosed_setOfPred_isCompactOperator).completeSpace_coe
  -- The block traces as functionals on the compact operators, bounded uniformly.
  let T (w : Z(χ, 0)) : StrongDual ℂ C := ∑ m : Fin (N(χ, 0, 2, w)),
    (Λ (jet(w, m))).comp (A.comp ((ContinuousLinearMap.apply ℂ H₀ (x (jet(w, m)))).comp C.subtypeL))
  have hT (w : Z(χ, 0)) (U : C) :
      T w U = ∑ m : Fin (N(χ, 0, 2, w)), Λ (jet(w, m)) (A (U.val (x (jet(w, m))))) := by
    simp only [T, sum_apply]
    rfl
  obtain ⟨B, hB⟩ := exists_norm_finset_sum_apply_le_of_summable T fun U ↦ by
    simpa only [hT] using hgap U
  have hT1 (w : Z(χ, 0)) (U : C) :
      T w U = Λ (spectralLineZeroJet χ w) (A (U.val (x (spectralLineZeroJet χ w)))) := by
    rw [hT]
    have hN := lineTwo_count a χ w
    let : Unique (Fin (N(χ, 0, 2, w))) := {
      default := ⟨0, by rw [hN]; exact one_pos⟩
      uniq := fun m ↦ Fin.ext (by
        have hm : m.val < 1 := lt_of_lt_of_eq m.isLt hN
        change m.val = 0
        omega) }
    rw [Fintype.sum_unique]
    rfl
  -- The data at the family.
  let M (i : ι) : ℂ := mellin(φ, χ, z i)
  let ξ (i : ι) : H₀ := x (spectralLineZeroJet χ (z i))
  let γ (i : ι) : ℝ := (z i).val.2.2
  have hsep' (i k : ι) (hik : i ≠ k) : 1 ≤ |γ i - γ k| := hsep hik
  have horth' (i k : ι) (hik : i ≠ k) : ⟪ξ i, ξ k⟫_ℂ = 0 := horth hik
  have hinj : Injective z := fun i k hik ↦ by
    by_contra hne
    have h := hsep' i k hne
    simp only [γ, hik, sub_self, abs_zero] at h
    norm_num at h
  have hξpos (i : ι) : 0 < ‖ξ i‖ := norm_pos_iff.mpr fun h ↦ by
    have h1 := hb.1 (spectralLineZeroJet χ (z i))
    change Λ _ (ξ i) = 1 at h1
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  let y (i : ι) : H₀ := ((‖ξ i‖⁻¹ : ℝ) : ℂ) • ξ i
  have hy : Orthonormal ℂ y := by
    refine ⟨fun i ↦ ?_, fun i k hik ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hξpos i).ne']
    · change ⟪y i, y k⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, horth' i k hik, mul_zero, mul_zero]
  have hyξ (i : ι) : ⟪y i, ξ i⟫_ℂ = (‖ξ i‖ : ℂ) := by
    change ⟪((‖ξ i‖⁻¹ : ℝ) : ℂ) • ξ i, ξ i⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    field_simp [(hξpos i).ne']
  have hyξ' (i k : ι) (hki : k ≠ i) : ⟪y k, ξ i⟫_ℂ = 0 := by
    change ⟪((‖ξ k‖⁻¹ : ℝ) : ℂ) • ξ k, ξ i⟫_ℂ = 0
    rw [inner_smul_left, horth' k i hki, mul_zero]
  -- The test vectors: hats of half-width one half around the ordinates.
  have hτ₀ := lineTwo_testHat_norm_pos (F := F)
  let t (i : ι) : CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-0) 0 2 :=
    lineTwoCandidate (χ ω) c𝔽 (γ i) (γ i - 1 / 2) (γ i + 1 / 2)
  let e (i : ι) := ((τ₀⁻¹ : ℝ) : ℂ) • t i
  have he : Orthonormal ℂ e := lineTwo_testHats_orthonormal (χ ω) γ hsep'
  let q := ((τ₀ : ℝ) : ℂ) • (Θ₀).mkQL
  have hmk : ‖(Θ₀).mkQL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le _ w
  have hq : ‖q‖ ≤ τ₀ := (norm_smul_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_of_nonneg hτ₀.le]
    exact mul_le_of_le_one_right hτ₀.le hmk)
  have hqe (i : ι) : q (e i) = (Θ₀).mkQ (t i) := by
    change ((τ₀ : ℝ) : ℂ) • (Θ₀).mkQ (((τ₀⁻¹ : ℝ) : ℂ) • t i) = _
    rw [← map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hτ₀.ne', Complex.ofReal_one,
      one_smul]
  have hval (i : ι) : Λ (spectralLineZeroJet χ (z i)) ((Θ₀).mkQ (t i)) = 1 := by
    rw [lineTwo_functional_candidate a hα₀ hStrip(hα₀) hs₀(hs₂) χ _ _ (hj _) (hω i)]
    change ((hatFn (γ i) (γ i - 1 / 2) (γ i + 1 / 2) (γ i) : ℝ) : ℂ) = 1
    rw [hatFn_self (by linarith) (by linarith), Complex.ofReal_one]
  -- The phases.
  let β (i : ι) : ℂ := starRingEnd ℂ (M i) / (‖M i‖ : ℂ)
  have hβ (i : ι) : ‖β i‖ ≤ 1 := by
    rcases eq_or_ne (M i) 0 with h0 | h0
    · simp [β, h0]
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hMβ (i : ι) : M i * β i = (‖M i‖ : ℂ) := by
    rcases eq_or_ne (M i) 0 with h0 | h0
    · simp [β, h0]
    · have hn : (‖M i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      simp only [β]
      rw [mul_div_assoc', Complex.mul_conj', div_eq_iff hn]
      ring
  -- The compact operators `h ↦ ∑ βᵢ ⟪yᵢ, h⟫ q eᵢ`.
  let V (s : Finset ι) : H₀ →L[ℂ] H₀ := ∑ i ∈ s, (innerSL ℂ (y i)).smulRight (β i • q (e i))
  let U (s : Finset ι) : C := ⟨V s, sum_smulRight_mem_compactOperator _ _ s⟩
  have hUnorm (s : Finset ι) : ‖U s‖ ≤ τ₀ := (norm_sum_smulRight_innerSL_le hy he hβ q s).trans hq
  have hTi (s : Finset ι) (i : ι) (hi : i ∈ s) :
      T (z i) (U s) = ((‖M i‖ * ‖ξ i‖ : ℝ) : ℂ) := by
    rw [hT1]
    change Λ (spectralLineZeroJet χ (z i)) (A (V s (ξ i))) = _
    rw [lineTwo_functional_convolution a χ x Λ hb hj φ (z i)]
    have hV : V s (ξ i) = (β i * (‖ξ i‖ : ℂ)) • (Θ₀).mkQ (t i) := by
      simp only [V, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [Finset.sum_eq_single_of_mem i hi, hyξ, hqe, smul_smul, mul_comm]
      intro k _ hki
      rw [hyξ' i k hki, zero_smul]
    rw [hV, map_smul, hval, smul_eq_mul, mul_one, ← mul_assoc, hMβ]
    push_cast
    ring
  -- Bounded partial sums.
  have hbound (s : Finset ι) : ∑ i ∈ s, ‖M i‖ * ‖ξ i‖ ≤ |B| * τ₀ := by
    have hsum : ∑ w ∈ s.map ⟨z, hinj⟩, T w (U s) = ((∑ i ∈ s, ‖M i‖ * ‖ξ i‖ : ℝ) : ℂ) := by
      rw [Finset.sum_map, Complex.ofReal_sum]
      simp only [Function.Embedding.coeFn_mk]
      exact Finset.sum_congr rfl fun i hi ↦ hTi s i hi
    have hnn : 0 ≤ ∑ i ∈ s, ‖M i‖ * ‖ξ i‖ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h2 : ‖((∑ i ∈ s, ‖M i‖ * ‖ξ i‖ : ℝ) : ℂ)‖ = ∑ i ∈ s, ‖M i‖ * ‖ξ i‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    have h1 := hB (s.map ⟨z, hinj⟩) (U s)
    rw [hsum, h2] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hUnorm s) (abs_nonneg B)))
  exact summable_of_sum_le (fun i ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbound

/-- Paper: Theorem 10.3.2.1(1), pp. 453–455. What the recorded gap
`spectralStripConvolution_traceCauchy_compact_block_series` of `Sec3` (#7241) forces at width
zero and Sobolev order two. Take zeros `z i` of one angular type `ω` whose heights are pairwise
at least one apart. If the block traces are summable after every compact insertion, then the
Mellin transform of the test at each of these zeros, times the square root of the true inverse
Gram diagonal at it (from its two neighbouring zeros on the same component), is summable over
the family. This is almost the converse of the sufficient condition
`spectralStripConvolution_finiteGram_bound_iff_trueGaps`, whose series takes the maximum of the
Mellin transform on a circle around each zero and runs over all zeros.
The proof inserts compact operators `h ↦ ∑ βᵢ ⟪yᵢ, h⟫ vᵢ`: `yᵢ` is the normalised basis vector at
`z i`, and `vᵢ` the class of a hat of half-width one half around its height. The family is first
split by the parity of the position of each zero among the zeros of the component, so that no two
zeros in one part are neighbours and their basis vectors are orthogonal; Banach–Steinhaus then
bounds the partial sums.
Reconstruction: The paper does not state this. It is a consequence of the project's formulation
of the gap, not a proof of the gap, and it is not known whether the gap holds. -/
theorem spectralStripConvolution_compact_block_series_forces_trueGaps
    (χ : PontryaginDual C₁ → PontryaginDual C𝔽) (hχ : IsSpectralBasepointChoice χ)
    (φ : BruhatCompactSupport C𝔽) (x : J₀(χ) → H₀) (Λ : J₀(χ) → StrongDual ℂ H₀)
    (hb : IsSpectralMarkushevichBasis x Λ)
    (hj : ∀ j, spectralSobolevDualEmbedding F a hStrip(hα₀) hs₀(hs₂) (Λ j) =
      (spectralStripJet_memLp χ hα₀ hs₀(hs₂) j).toLp (raw(χ, j)))
    (hgap : ∀ U : compactOperator (RingHom.id ℂ) H₀ H₀,
      Summable (fun z : Z(χ, 0) ↦ ∑ m : Fin (N(χ, 0, 2, z)), Λ (jet(z, m))
        (spectralConvolution (F := F) a hStrip(hα₀) hs₀(hs₂) φ (U.val (x (jet(z, m)))))))
    {ι : Type*} (z : ι → Z(χ, 0)) (ω : PontryaginDual C₁) (hω : ∀ i, (z i).val.1 = ω)
    (hsep : Pairwise fun i k ↦ 1 ≤ |(z i).val.2.2 - (z k).val.2.2|) :
    Summable (fun i ↦ ‖mellin(φ, χ, z i)‖ *
      Real.sqrt (spectralLineTrueGramDiagonal χ (spectralLineZeroJet χ (z i)))) := by
  classical
  -- The heights as points of the zero set of the component.
  have hmem (i : ι) : (z i).val.2.2 ∈ spectralLineZeroOrdinates (χ ω) a := by
    have h := (spectralStripJet_data_line_two χ (spectralLineZeroJet χ (z i))).2.2
    rw [← hω i]
    exact h
  let p (i : ι) : spectralLineZeroOrdinates (χ ω) a := ⟨(z i).val.2.2, hmem i⟩
  let ξ (i : ι) : H₀ := x (spectralLineZeroJet χ (z i))
  have hlift (i : ι) : ((Θ₀).quotientEquivOrthogonal (ξ i)).val =
      lineTwoCandidate (χ ω) c𝔽 (p i).val (Order.pred (p i)).val (Order.succ (p i)).val :=
    lineTwo_section_candidate a hα₀ hStrip(hα₀) hs₀(hs₂) χ hχ x Λ hb hj _ (hω i) (p i) rfl
  -- Basis vectors at zeros that are not neighbours are orthogonal.
  have hfar (i k : ι) (hik : p i < p k) (hadj : Order.succ (p i) ≠ p k) :
      ⟪ξ i, ξ k⟫_ℂ = 0 := by
    have hnmax : ¬IsMax (p i) := hik.not_isMax
    have h1 : Order.succ (p i) < p k := lt_of_le_of_ne (Order.succ_le_of_lt hik) hadj
    change ⟪(Θ₀).quotientEquivOrthogonal (ξ i), (Θ₀).quotientEquivOrthogonal (ξ k)⟫_ℂ = 0
    rw [Submodule.coe_inner, hlift, hlift]
    exact lineTwoCandidate_inner_eq_zero (χ ω) (Subtype.coe_le_coe.mpr (Order.pred_le (p i)))
      (Subtype.coe_lt_coe.mpr (Order.lt_succ_of_not_isMax hnmax))
      (Subtype.coe_le_coe.mpr (Order.le_pred_of_lt h1))
      (Subtype.coe_le_coe.mpr (Order.pred_le (p k))) (Subtype.coe_le_coe.mpr (Order.le_succ (p k)))
  -- Thin by the parity of the position among the zeros of the component.
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact summable_empty
  let P (i : ι) : Prop := Even (toZ (p i₀) (p i))
  have hadj (u v : ι) (huv : p u < p v) (hP : P u ↔ P v) : Order.succ (p u) ≠ p v := fun h ↦ by
    have h1 := toZ_succ_of_not_isMax (i0 := p i₀) huv.not_isMax
    rw [h] at h1
    have h2 : P v ↔ ¬P u := by
      simp only [P]
      rw [h1, Int.even_add_one]
    tauto
  have horth (i k : ι) (hik : i ≠ k) (hP : P i ↔ P k) : ⟪ξ i, ξ k⟫_ℂ = 0 := by
    have hne : p i ≠ p k := fun h ↦ by
      have hs : 1 ≤ |(z i).val.2.2 - (z k).val.2.2| := hsep hik
      have h' : (z i).val.2.2 = (z k).val.2.2 := congrArg Subtype.val h
      rw [h', sub_self, abs_zero] at hs
      norm_num at hs
    rcases lt_or_gt_of_ne hne with h | h
    · exact hfar i k h (hadj i k h hP)
    · rw [← inner_conj_symm, hfar k i h (hadj k i h hP.symm), map_zero]
  have hclass (S : Set ι) (hS : ∀ i ∈ S, ∀ k ∈ S, P i ↔ P k) :
      Summable (fun i : S ↦ ‖mellin(φ, χ, z i)‖ * ‖ξ i‖) :=
    lineTwo_gap_forces_of_orthogonal a χ φ x Λ hb hj hgap (fun i : S ↦ z i) ω (fun i ↦ hω i)
      (fun i k hik ↦ hsep fun h ↦ hik (Subtype.ext h))
      (fun i k hik ↦ horth i k (fun h ↦ hik (Subtype.ext h)) (hS i i.2 k k.2))
  have hsum : Summable (fun i ↦ ‖mellin(φ, χ, z i)‖ * ‖ξ i‖) :=
    summable_subtype_and_compl.mp ⟨hclass {i | P i} fun i hi k hk ↦ iff_of_true hi hk,
      hclass {i | P i}ᶜ fun i hi k hk ↦ iff_of_false hi hk⟩
  -- The norm of a basis vector is `(c π)^{-1/2}` times the square root of the Gram diagonal.
  have hκ : 0 < Real.sqrt ((c𝔽 * Real.pi)⁻¹) :=
    Real.sqrt_pos.mpr (inv_pos.mpr (mul_pos lineTwoScalar_pos Real.pi_pos))
  have hnorm (i : ι) : ‖ξ i‖ = Real.sqrt ((c𝔽 * Real.pi)⁻¹) *
      Real.sqrt (spectralLineTrueGramDiagonal χ (spectralLineZeroJet χ (z i))) := by
    rw [← Real.sqrt_mul (inv_nonneg.mpr (mul_pos lineTwoScalar_pos Real.pi_pos).le),
      ← lineTwo_basis_norm_sq a χ hχ x Λ hb hj,
      Real.sqrt_sq (norm_nonneg _)]
  refine (hsum.mul_left (Real.sqrt ((c𝔽 * Real.pi)⁻¹))⁻¹).congr fun i ↦ ?_
  rw [hnorm, mul_left_comm, inv_mul_cancel_left₀ hκ.ne']

end GapForcesTrueGaps

end RiemannMasullo.Isolated
