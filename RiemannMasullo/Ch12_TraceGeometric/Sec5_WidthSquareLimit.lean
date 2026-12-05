module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_WidthOrbitalResponse
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_SymbolicCrossingTrace
public import RiemannMasullo.Ch12_TraceGeometric.Sec5

/-! # The two offsets of the common orbital smoothing square

The two arms carry the same window measure. Exchanging them kills the
antisymmetric decoration. On a separated kernel the remaining Haar center
integral depends only on the relative displacement.
-/

public noncomputable section
open Filter MeasureTheory NumberField Set
open scoped Topology NNReal ENNReal NumberField.AdeleRing
namespace RiemannMasullo.Chapter12

/-- After swapping the two offsets, the even translation error is a product
of first differences. This retains the identity contribution explicitly. -/
theorem paired_translation_sub_identity {G R : Type*} [Group G] [Ring R]
    (τ : G →* R) (g : G) :
    τ g + τ g⁻¹ - (1 + 1) = (τ g - 1) * (1 - τ g⁻¹) := by
  have hi : τ g * τ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [sub_mul, mul_sub, mul_one, one_mul, hi]
  abel

/-- A common smoothing square annihilates the antisymmetric part at every
scale. Both terms are integrable on the square under the single hypothesis. -/
theorem integral_smoothing_square_swap_difference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (V : Set X) [SFinite (μ.restrict V)]
    (K : X × X → ℂ) (hK : IntegrableOn K (V ×ˢ V) (μ.prod μ)) :
    (∫ p in V ×ˢ V, K p - K p.swap ∂(μ.prod μ)) = 0 := by
  change Integrable K ((μ.prod μ).restrict (V ×ˢ V)) at hK
  rw [← Measure.prod_restrict] at hK ⊢
  let swap := Measure.measurePreserving_swap (μ := μ.restrict V) (ν := μ.restrict V)
  have hswap : Integrable (fun p : X × X ↦ K p.swap) ((μ.restrict V).prod (μ.restrict V)) :=
    swap.integrable_comp_of_integrable hK
  rw [integral_sub hK hswap]
  exact sub_eq_zero.mpr (swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding K).symm

/-- Integrating a separated decoration over Haar centers first leaves a
single translated row. The offset measure can already include normalization. -/
theorem orbitalSquare_rankOne_center_integral {G : Type*} [CommGroup G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [SFinite μ] [μ.IsMulRightInvariant]
    (ν : Measure (G × G)) [SFinite ν] (u v : G → ℂ)
    (hint : Integrable (fun q : G × (G × G) ↦ u (q.1 * q.2.1) * v (q.1 * q.2.2)) (μ.prod ν)) :
    (∫ x, ∫ p, u (x * p.1) * v (x * p.2) ∂ν ∂μ) =
      ∫ p, ∫ t, u (t * (p.1 / p.2)) * v t ∂μ ∂ν := by
  rw [integral_integral_swap hint]
  apply integral_congr_ae
  filter_upwards with p
  have heq (x : G) : x * p.2 * (p.1 / p.2) = x * p.1 := by
    rw [div_eq_mul_inv, mul_mul_mul_comm]
    simp
  simpa only [heq] using integral_mul_right_eq_self (μ := μ)
    (fun t ↦ u (t * (p.1 / p.2)) * v t) p.2

private theorem squareAverage_tendsto_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [SFinite μ] {U : ℕ → Set G} (hU : IsDPrimeSequence μ U)
    (hm : ∀ n, MeasurableSet (U n)) (f : G × G → ℂ) (hf : Continuous f) :
    Tendsto (fun n ↦ ⨍ p in U n ×ˢ U n, f p ∂(μ.prod μ)) atTop (𝓝 (f (1,1))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨A, hA, B, hB, hab⟩ := mem_nhds_prod_iff.mp
    ((hf.tendsto (1,1)).eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨N, hN⟩ := hU.2 _ (inter_mem hA hB)
  filter_upwards [eventually_ge_atTop N] with n hn
  let S := U n ×ˢ U n
  let η := μ.prod μ
  have hmass : η S ≠ 0 := by
    rw [show η S = μ (U n) * μ (U n) from Measure.prod_prod _ _]
    exact mul_ne_zero (hU.1.1 n).2.2.1.ne' (hU.1.1 n).2.2.1.ne'
  have hfin : η S ≠ ∞ := by
    rw [show η S = μ (U n) * μ (U n) from Measure.prod_prod _ _]
    exact ENNReal.mul_ne_top (hU.1.1 n).2.2.2.ne (hU.1.1 n).2.2.2.ne
  have hpos : 0 < η.real S := ENNReal.toReal_pos hmass hfin
  have hbound : ∀ᵐ p ∂η.restrict S, ‖f p - f (1,1)‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_mem ((hm n).prod (hm n))] with p hp
    have hp' := hab (show p ∈ A ×ˢ B from
      ⟨(hN (hU.1.2.1 hn hp.1)).1, (hN (hU.1.2.1 hn hp.2)).2⟩)
    simpa only [dist_eq_norm] using (show dist (f p) (f (1,1)) < ε/2 from hp').le
  let _ : IsFiniteMeasure (η.restrict S) := ⟨by simpa using hfin.lt_top⟩
  have hc : IntegrableOn (fun _ : G × G ↦ f (1,1)) S η := integrableOn_const hfin
  have hi : IntegrableOn (fun p ↦ f p - f (1,1)) S η :=
    (integrable_const (ε/2)).mono' (hf.sub continuous_const).aestronglyMeasurable hbound
  have hfi : IntegrableOn f S η := (hi.add hc).congr_fun (fun p _ ↦ sub_add_cancel _ _)
    ((hm n).prod (hm n))
  change dist (⨍ p in S, f p ∂η) (f (1,1)) < ε
  rw [dist_eq_norm, ← setAverage_const (μ := η) (s := S) hmass hfin (f (1,1)),
    ← setAverage_sub hfi hc, setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc
    _ ≤ (η.real S)⁻¹ * ((ε/2) * η.real S) :=
      mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const_ae hfin.lt_top hbound)
        (inv_nonneg.mpr hpos.le)
    _ = ε/2 := by field_simp
    _ < ε := half_lt_self hε

set_option quotPrecheck false
attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1
variable {F : Type*} [Field F] [NumberField F]
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "W(" α ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α 3
local notation "τ(" h ")" => hardySobolevTranslation μ𝔽 m𝔽 _ _ 3 (neg_le_self h) (by norm_num)
local notation "left(" L ", " T ")" => (⟨L * (T : nuclearEndomorphisms _).val,
  mul_mem_nuclearEndomorphisms_left L T⟩ : nuclearEndomorphisms _)

/-- For the actual strip translation and a nuclear kernel the average of
the relative-displacement trace tends to the trace at the identity. -/
theorem stripSquare_offsetTrace_tendsto {α : ℝ} (hα : 0 ≤ α) (T : nuclearEndomorphisms W(α))
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    Tendsto (fun n ↦ ⨍ p in U n ×ˢ U n,
      hilbertTrace (left(τ(hα) (p.2 / p.1), T)) ∂((μ𝔽).prod μ𝔽))
      atTop (𝓝 (hilbertTrace T)) := by
  let τ := τ(hα)
  have hc (v : W(α)) : Continuous (fun g ↦ τ g v) :=
    (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α 3 (neg_le_self hα)
      (by norm_num)).choose_spec.2.comp (continuous_id.prodMk continuous_const)
  have hρ := continuous_hilbertTrace_mul_of_strong τ hc T
  have hdiv : Continuous (fun p : C𝔽 × C𝔽 ↦ p.2 / p.1) := by
    simp only [div_eq_mul_inv]
    exact continuous_snd.mul continuous_fst.inv
  have hlim := squareAverage_tendsto_one μ𝔽 hU hm
    (fun p : C𝔽 × C𝔽 ↦ hilbertTrace (left(τ (p.2 / p.1), T)))
    (hρ.comp hdiv)
  have hone : left(τ ((1 : C𝔽) / 1), T) = T := Subtype.ext (by simp)
  simpa only [hone] using hlim

local notation "h₃" => (by norm_num : (0 : ℝ) ≤ 3)
local notation "hs₃" => (by norm_num : (1 : ℝ) < 3)
local notation "tensor(" h ", " φ ")" =>
  stripTestAction_spectralProjection_has_projectiveKernel (F := F) (1/2) h h₃ φ
local notation "geom(" h ", " φ ")" =>
  globalStripGeometricKernel (F := F) (1/2) h hs₃ φ (tensor(h, φ))
local notation "T(" h ", " φ ")" => (⟨spectralConvolution (F := F) (1/2) (neg_le_self h) h₃ φ,
  spectralStripConvolution_nuclear_of_projectiveKernel h hs₃ φ (tensor(h, φ))⟩ :
    nuclearEndomorphisms (spectralSobolevQuotient F (1/2) (neg_le_self h) h₃))

set_option maxHeartbeats 800000 in
/-- For an admissible test the actual smoothed Haar mass is the negative of
the quotient trace with the projective order-three nuclear representative. -/
theorem widthSquare_haar_at_width {α : ℝ} (hα : 0 < α) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ g : C₁, φ.val g = 0) {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U)
    (hm : ∀ n, MeasurableSet (U n)) :
    let d := fun x : C𝔽 ↦ dSequenceKernelSmoothening μ𝔽 U (geom(hα.le, φ)) (x,x)
    Integrable d μ𝔽 ∧ (∫ x, d x ∂μ𝔽) = -hilbertTrace (T(hα.le, φ)) := by
  intro d
  obtain ⟨χ, hχ⟩ := exists_spectralBasepointChoice F
  obtain ⟨hi, _, hgeo⟩ := hasSum_stripZeros_neg_integral_smoothenedDiagonal (F := F)
    φ hφ χ hχ hα (le_rfl (a := (3 : ℝ))) (tensor(hα.le, φ)) U hU hm
  have hspec := (spectralStripConvolution_trace (F := F) (1/2) χ hχ hα.le hs₃ φ
    (T(hα.le, φ)) rfl).2
  exact ⟨hi, neg_eq_iff_eq_neg.mp (hgeo.unique hspec)⟩

private theorem signedMass {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℂ}
    {b c : ℂ} (hb : Integrable f μ ∧ (∫ x, f x ∂μ) = -b)
    (hc : Integrable g μ ∧ (∫ x, g x ∂μ) = -c) :
    Integrable (fun x ↦ f x - g x) μ ∧ (∫ x, f x - g x ∂μ) = c-b := by
  exact ⟨hb.1.sub hc.1, by rw [integral_sub hb.1 hc.1, hb.2, hc.2]; abel⟩

set_option maxHeartbeats 800000 in
/-- The Haar integral of the two specified smoothed diagonals is the signed
width-trace difference, with a projective nuclear representative at both widths. -/
theorem widthSquare_smoothed_haarDifference {β γ : ℝ} (hβ : 0 < β) (h : β ≤ γ)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    let d := fun x : C𝔽 ↦ dSequenceKernelSmoothening μ𝔽 U (geom(hβ.le, φ)) (x,x) -
      dSequenceKernelSmoothening μ𝔽 U (geom(hβ.le.trans h, φ)) (x,x)
    Integrable d μ𝔽 ∧ (∫ x, d x ∂μ𝔽) =
      hilbertTrace (T(hβ.le.trans h, φ)) - hilbertTrace (T(hβ.le, φ)) := by
  intro d
  exact signedMass (widthSquare_haar_at_width hβ φ hφ hU hm)
    (widthSquare_haar_at_width (hβ.trans_le h) φ hφ hU hm)

local notation "action(" h ", " φ ")" =>
  (hardySobolevTestAction μ𝔽 m𝔽 _ _ 3 (neg_le_self h) h₃ φ).comp
    (spectralProjection (F := F) (1/2) h h₃)

set_option maxHeartbeats 800000 in
/-- On the two actual strip kernels, averaging the relative-translation
traces and then shrinking the common window gives exactly the prescribed
smoothed geometric Haar mass difference. -/
theorem widthSquare_relativeTrace_limit_eq_smoothed_mass {β γ : ℝ} (hβ : 0 < β) (h : β ≤ γ)
    (φ : BruhatCompactSupport C𝔽) (hφ : ∀ g : C₁, φ.val g = 0)
    {U : ℕ → Set C𝔽} (hU : IsDPrimeSequence μ𝔽 U) (hm : ∀ n, MeasurableSet (U n)) :
    let hγ := hβ.le.trans h
    ∃ (N : nuclearEndomorphisms W(β)) (P : nuclearEndomorphisms W(γ)),
      N.val = action(hβ.le, φ) ∧ P.val = action(hγ, φ) ∧
      Tendsto (fun n ↦ (⨍ p in U n ×ˢ U n, hilbertTrace (left(τ(hγ) (p.2 / p.1), P)) ∂((μ𝔽).prod μ𝔽)) -
        (⨍ p in U n ×ˢ U n, hilbertTrace (left(τ(hβ.le) (p.2 / p.1), N)) ∂((μ𝔽).prod μ𝔽)))
        atTop (𝓝 (∫ x, dSequenceKernelSmoothening μ𝔽 U (geom(hβ.le, φ)) (x,x) -
          dSequenceKernelSmoothening μ𝔽 U (geom(hγ, φ)) (x,x) ∂μ𝔽)) := by
  intro hγ
  obtain ⟨hn, _, hnt⟩ := stripDiagonal_projective_trace (F := F) (hone_lt_three := hs₃)
    φ hβ (le_rfl (a := (3 : ℝ))) (tensor(hβ.le, φ))
  obtain ⟨hw, _, hwt⟩ := stripDiagonal_projective_trace (F := F) (hone_lt_three := hs₃)
    φ (hβ.trans_le h) (le_rfl (a := (3 : ℝ))) (tensor(hγ, φ))
  let N : nuclearEndomorphisms W(β) := ⟨_, hn⟩
  let P : nuclearEndomorphisms W(γ) := ⟨_, hw⟩
  refine ⟨N, P, rfl, rfl, ?_⟩
  have hn' : hilbertTrace N = hilbertTrace (T(hβ.le, φ)) := hnt
  have hw' : hilbertTrace P = hilbertTrace (T(hγ, φ)) := hwt
  have hval := (widthSquare_smoothed_haarDifference hβ h φ hφ hU hm).2
  have heq := (congrArg₂ (· - ·) hw' hn').trans hval.symm
  exact heq ▸ (stripSquare_offsetTrace_tendsto hγ P hU hm).sub
    (stripSquare_offsetTrace_tendsto hβ.le N hU hm)

end RiemannMasullo.Chapter12
