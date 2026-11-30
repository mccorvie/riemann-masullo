module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_TwoTateWeightedCutoff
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
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let : T2Space (Multiplicative Aₛ) :=
    inferInstanceAs (T2Space (((w : InfinitePlace F) → w.Completion) × FinitePlaceProduct F S))
  let : LocallyCompactSpace (Multiplicative Aₛ) := inferInstanceAs (LocallyCompactSpace Aₛ)
  choose M hM using fun n ↦ schwartzBruhat_compactMultiplier (b n) (hbC n)
  let H (n : ℕ) := M n (sAdeleSchwartzFourier η)
  have hH (n : ℕ) (u : Multiplicative Aₛ) :
      H n u = b n u * sAdeleSchwartzFourier η u := hM n _ u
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
  let ρ (n : ℕ) (u : Aₛ) := weightedNormCutoff s n (prodNorm(u)) * b n (Multiplicative.ofAdd u)
  let q (n : ℕ) (g : Aₛˣ) := (risingNormCutoff n (unitNorm(g)) : ℂ) * b n (Multiplicative.ofAdd g.val)
  have hpos (g : Aₛˣ) : 0 < unitNorm(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  refine ⟨ρ, q, ?_, ?_, ?_, ?_⟩
  · intro n g
    simp only [ρ, q, prodNorm_eq_unitNorm, weightedNormCutoff,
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
