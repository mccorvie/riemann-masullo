module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4
import RiemannMasullo.ForMathlib.Analysis.Fourier.Translation
import RiemannMasullo.ForMathlib.Algebra.Module.ZLattice.Summable
import RiemannMasullo.Ch02_AdelicTheta.Sec1
import RiemannMasullo.Ch02_AdelicTheta.Sec3
import RiemannMasullo.Ch03_IdelicZeta.Sec3
import RiemannMasullo.Ch03_IdelicZeta.Sec3b
import RiemannMasullo.AppA_AlgebraicNT.Sec2b
import RiemannMasullo.AppA_AlgebraicNT.Sec3
import RiemannMasullo.AppB_AnalyticNT.Sec4b
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The small-radius bound for the sharp orbital masses

The cofinal annular families of Theorem 12.4.1.1 (#7354) carry an inner, reciprocal cutoff at
radius `1/L`, and their comparison with the sharp orbital sum needs the sharp masses at small
radii. Every theorem of `Sec4_ConcreteCofinalAnnularFamily`,
`Sec4_CofinalCompressedTraceSharpLimit(Order)` and `Sec4_CofinalPolarTraceLimitOrder` takes this
as the hypothesis `hSharp`. `exists_sLocalTraceSharpMass_smallRadius_bound` proves it for every
compactly supported Bruhat test.

The proof writes each sharp mass as a Fourier coefficient, at the frequency `ξ⁻¹ - 1`, of one
amplitude `h_R = G · ℓ_R(modS)` (`smallRadius_head_coefficient`), the mirror image of the tail
coefficients of `sLocalTraceSharpMass_asymptotic_tail`. Here `G` is the Fourier transform of
the translated test at the unit `1` and `ℓ_R(a) = max(0, log R - log a)`. For `0 < R ≤ 1` the
amplitude has `L¹` norm `O(R^{3/4})` and an `L¹` modulus of continuity `O(‖h‖^{1/2})` uniform in
`R` (`smallRadius_head_bounds`); the second gives Fourier decay `max(1, ‖ξ⁻¹‖)^{-1/2}` uniformly
in `R`, the first the size, and their geometric mean is summable over the S-units.

Several private lemmas of `Ch12_TraceGeometric/Sec4.lean` and one of
`AppB_AnalyticNT/Sec4b.lean` are copied here under private names; each docstring names the
original.
-/

public noncomputable section

open Classical Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ContDiff ENNReal NNReal NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

set_option quotPrecheck false
set_option maxSynthPendingDepth 8

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instSIdeleLocallyCompactSec1
  instFiniteCompletionUnitsLocallyCompactSec4b
  instInfiniteCompletionMeasurableSpaceSec4 instFiniteCompletionMeasurableSec4b
  instFiniteCompletionUnitsMeasurableSec4b

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Hₛ" => sProjectedDiagonal F S
local notation "modS(" x ")" => ((∏ w : InfinitePlace F, ‖(x : Aₛ).1 w‖ ^ w.mult) *
  ∏ v : S, ‖(x : Aₛ).2 v‖)
local notation "normS(" x ")" => (((sIdeleNorm F S x).val : ℝ))
local notation "νₛ" => sAdditiveTamagawaMeasure F S
local notation "μₛ" => sMultiplicativeTamagawaMeasure F S
local notation "volume₁" => ((sLocalNormOneQuotientMeasure F S) univ).toReal
local notation "ψₛ" => sAdeleStandardCharacter F S
local notation "fourierₛ" => tamagawaFourier νₛ ψₛ
local notation "band(" L ")" => sLocalPWProductRegion (F := F) S L
local notation "testₛ" => SchwartzBruhat (Multiplicative Aₛ)
local notation "A∞" => ((w : InfinitePlace F) → w.Completion)
local notation "A𝒻" => ((v : S) → v.val.adicCompletion F)
local notation "places" => InfinitePlace F ⊕ S
-- The sup norm on the product. The norm on `InfiniteAdeleRing` itself is the product modulus.
local notation "Eₛ" => A∞ × A𝒻

local instance instSIdeleT2SharpMassSmallRadius : T2Space Iₛ := (sIdeleGroup_description F S).2.1

/-! ### Dilations by S-units and the affine form of the transformed test -/

/-- Copy of the private `sLocalTrace_unit_norm` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_unit_norm (ξ : Hₛ) : sIdeleNorm F S ξ.val = 1 := by
  obtain ⟨γ, hγ, he⟩ := Subgroup.mem_map.mp ξ.property
  exact he ▸ (sIdeleNorm_spec F S).2 hγ

/-- Copy of the private `sLocalTrace_integral_units` of `Ch12_TraceGeometric/Sec4.lean`.
For an additive integrand vanishing off the units, its multiplicative integral weighted by the
idelic norm is its additive integral times the finite-place measure factor. -/
private theorem smallRadius_integral_units (a : Aₛ → ℂ)
    (ha : ∀ t, t ∉ range (Units.val : Iₛ → Aₛ) → a t = 0) :
    (∫ t : Iₛ, (normS(t) : ℂ) * a t.val ∂μₛ) =
      (sLocalTraceMeasureFactor S : ℂ) * ∫ t, a t ∂νₛ := by
  have : BorelSpace Aₛ := sAdeleRing_borelSpace
  have : BorelSpace Iₛ := sIdeleGroup_borelSpace
  have ho : Topology.IsOpenEmbedding (Units.val : Iₛ → Aₛ) := IsOpenUnits.isOpenEmbedding_unitsVal
    (M := ((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F))
  let n (t : Aₛ) := modS(t)
  have hn (t : Iₛ) : normS(t) = n t.val := by simp [n, sIdeleNorm, Units.coe_prod]
  have hm : Continuous n := by
    unfold n
    exact (continuous_finsetProd _ fun w _ ↦
      (((continuous_apply w).comp continuous_fst).norm.pow _)).mul
      (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)
  let c := sLocalTraceMeasureFactor (F := F) S
  have hc : 0 ≤ c := by
    apply Finset.prod_nonneg
    intro v _
    have hv : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv.le)
  let d (t : Aₛ) := ENNReal.ofReal (c / n t)
  have hd : Measurable d := (measurable_const.div hm.measurable).ennreal_ofReal
  simp_rw [hn]
  rw [← ho.measurableEmbedding.integral_map (μ := μₛ) (fun t ↦ (n t : ℂ) * a t),
    sLocalTrace_measure_density]
  change (∫ t, (n t : ℂ) * a t ∂((νₛ).restrict _).withDensity d) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ha, ← integral_const_mul]
  apply integral_congr_ae
  apply (ae_restrict_iff' ho.isOpen_range.measurableSet).2
  apply ae_of_all
  rintro _ ⟨t, rfl⟩
  have hpos : 0 < n t.val := (hn t) ▸ NNReal.coe_pos.mpr (Units.zero_lt (sIdeleNorm F S t))
  simp only [d, ENNReal.toReal_ofReal (div_nonneg hc hpos.le), Complex.real_smul,
    Complex.ofReal_div]
  change (c : ℂ) / _ * (_ * _) = (c : ℂ) * _
  field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']

/-- Copy of the private `sLocalTrace_integral_inv_dilate` of `Ch12_TraceGeometric/Sec4.lean`.
Inverse dilation by an S-idele introduces its modulus in the additive integral. -/
private theorem smallRadius_integral_inv_dilate (u : Iₛ) (g : Aₛ → ℂ) :
    (∫ y, g ((u⁻¹).val * y) ∂νₛ) = (normS(u) : ℂ) * ∫ y, g y ∂νₛ := by
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  let : BorelSpace Iₛ := sIdeleGroup_borelSpace
  let : (μₛ).IsHaarMeasure := sMultiplicativeTamagawaMeasure_isHaarMeasure
  let U := range (Units.val : Iₛ → Aₛ)
  have ho : Topology.IsOpenEmbedding (Units.val : Iₛ → Aₛ) :=
    IsOpenUnits.isOpenEmbedding_unitsVal (M := ((w : InfinitePlace F) → w.Completion) ×
      ((v : S) → v.val.adicCompletion F))
  have hU : MeasurableSet U := ho.isOpen_range.measurableSet
  have hf : (νₛ).restrict U = νₛ := Measure.restrict_eq_self_of_ae_mem
    (measure_eq_zero_iff_ae_notMem.mp sLocalTrace_nonunits_null |>.mono fun _ h ↦ not_not.mp h)
  have key (k : Aₛ → ℂ) : (∫ t : Iₛ, (normS(t) : ℂ) * k t.val ∂μₛ) =
      (sLocalTraceMeasureFactor S : ℂ) * ∫ y, k y ∂νₛ := by
    have h := smallRadius_integral_units (U.indicator k) (fun _ hy ↦ indicator_of_notMem hy _)
    rw [integral_indicator hU, hf] at h
    have hh (t : Iₛ) : U.indicator k t.val = k t.val := indicator_of_mem (mem_range_self t) _
    simpa only [hh] using h
  have hc : (sLocalTraceMeasureFactor S : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_)
    have hv : (1 : ℝ) < v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    exact div_ne_zero (by linarith) (sub_pos.mpr hv).ne'
  have hpt (t : Iₛ) : (normS(u * t) : ℂ) * g ((u⁻¹).val * (u * t).val) =
      (normS(u) : ℂ) * ((normS(t) : ℂ) * g t.val) := by
    have hn : normS(u * t) = normS(u) * normS(t) := by simp [map_mul]
    rw [hn, Units.val_mul, Units.inv_mul_cancel_left, Complex.ofReal_mul, mul_assoc]
  have h := key (fun y ↦ g ((u⁻¹).val * y))
  rw [← integral_mul_left_eq_self _ u] at h
  simp only [hpt, integral_const_mul] at h
  rw [key] at h
  apply mul_left_cancel₀ hc
  rw [← h]
  ring

/-- Copy of the private `sLocalTrace_integral_dilate_unit` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_integral_dilate_unit (ξ : Hₛ) (g : Aₛ → ℂ) :
    (∫ y, g (ξ.val.val * y) ∂νₛ) = ∫ y, g y ∂νₛ := by
  simpa [smallRadius_unit_norm] using smallRadius_integral_inv_dilate ξ.val⁻¹ g

/-- Copy of the private `sLocalTrace_eta_affine` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_eta_affine (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) (z : Aₛ) :
    sLocalTraceEta f ξ (ξ.val.val * (1 + z) - 1) = sLocalTraceEta f 1 z := by
  have he : 1 + (ξ.val.val * (1 + z) - 1) = ξ.val.val * (1 + z) := by abel
  simp only [sLocalTraceEta, he]
  by_cases h : 1 + z ∈ range (Units.val : Iₛ → Aₛ)
  · obtain ⟨u, hu⟩ := h
    rw [← hu, ← Units.val_mul, Units.val_injective.extend_apply, Units.val_injective.extend_apply]
    simp
  · have h' : ξ.val.val * (1 + z) ∉ range (Units.val : Iₛ → Aₛ) := by
      rintro ⟨u, hu⟩
      exact h ⟨ξ.val⁻¹ * u, by simp [Units.val_mul, hu, ← mul_assoc]⟩
    rw [Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h]

/-- Copy of the private `sLocalTrace_fourier_affine` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_fourier_affine (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) (w : Aₛ) :
    fourierₛ (sLocalTraceEta f ξ) w =
      fourierₛ (sLocalTraceEta f 1) (ξ.val.val * w) * (ψₛ ((1 - ξ.val.val) * w) : ℂ) := by
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  let : (νₛ).IsAddHaarMeasure := sLocalTrace_additiveHaar
  obtain ⟨e, he, _⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let χ := e (Multiplicative.ofAdd (1 : Aₛ))
  have hχ (x : Aₛ) : χ (Multiplicative.ofAdd x) = ψₛ x := by simpa using he 1 x
  let k := fun z : Aₛ ↦ sLocalTraceEta f ξ z * star (ψₛ (z * w) : ℂ)
  have h (z : Aₛ) : k (ξ.val.val * (1 + z) - 1) =
      (sLocalTraceEta f 1 z * star (ψₛ (z * (ξ.val.val * w)) : ℂ)) *
        (ψₛ ((1 - ξ.val.val) * w) : ℂ) := by
    dsimp only [k]
    rw [smallRadius_eta_affine, show (ξ.val.val * (1 + z) - 1) * w =
      z * (ξ.val.val * w) + -((1 - ξ.val.val) * w) by ring]
    simp only [← hχ, ofAdd_add, map_mul, Circle.coe_mul, star_mul', ofAdd_neg, map_inv,
      Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]
    ring
  change (∫ z, k z ∂νₛ) = _
  rw [← integral_sub_right_eq_self k 1, ← smallRadius_integral_dilate_unit ξ,
    ← integral_add_left_eq_self _ (1 : Aₛ)]
  simp_rw [h]
  exact integral_mul_const _ _

/-- Copy of the private `sLocalTrace_modulus_invariant` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_modulus_invariant (ξ : Hₛ) (x : Aₛ) :
    modS(ξ.val.val * x) = modS(x) := by
  have h : modS(ξ.val.val) = normS(ξ.val) := by simp [sIdeleNorm, Units.coe_prod]
  rw [smallRadius_unit_norm] at h
  change _ = 1 at h
  change (∏ w : InfinitePlace F, ‖ξ.val.val.1 w * x.1 w‖ ^ w.mult) *
    (∏ v : S, ‖ξ.val.val.2 v * x.2 v‖) = _
  simp only [norm_mul, mul_pow, Finset.prod_mul_distrib]
  calc _ = modS(ξ.val.val) * modS(x) := by ring
       _ = _ := by rw [h, one_mul]

/-- Copy of the private `SLocalTraceEta.eta_compact` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_eta_compact (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) :
    HasCompactSupport (sLocalTraceEta f ξ) := by
  let φ (g : Iₛ) : Aₛ := (ξ.val * g⁻¹).val - 1
  have hc : Continuous φ :=
    (Units.continuous_val.comp (continuous_const.mul continuous_inv)).sub continuous_const
  apply HasCompactSupport.intro (f.property.2.image hc)
  intro z hz
  unfold sLocalTraceEta
  by_cases hu : 1 + z ∈ range (Units.val : Iₛ → Aₛ)
  · obtain ⟨t, ht⟩ := hu
    rw [← ht, Units.val_injective.extend_apply]
    have hn : (ξ.val⁻¹ * t)⁻¹ ∉ tsupport f.val := by
      intro h
      apply hz
      refine ⟨_, h, ?_⟩
      simp [φ, ht]
    rw [image_eq_zero_of_notMem_tsupport hn, zero_div]
  · exact Function.extend_apply' _ _ _ hu

/-- Copy of the private `SLocalTraceEta.finite_ball_test` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_finite_ball_test (v : S) (a : v.val.adicCompletion F) (r : ℝ) :
    ∃ φ : SchwartzBruhat (Multiplicative (v.val.adicCompletion F)), ∀ y : v.val.adicCompletion F,
      φ (Multiplicative.ofAdd y) = if ‖y-a‖ < r then (1 : ℂ) else 0 := by
  classical
  let : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let U := Metric.ball a r
  have hc : IsClopen U := IsUltrametricDist.isClopen_ball _ _
  apply (mem_finitePlaceSchwartz_iff (F := F) v.val _).2
  constructor
  · apply (IsLocallyConstant.iff_exists_open _).2
    intro x
    by_cases h : x ∈ U
    · refine ⟨U,hc.isOpen,h,fun y hy ↦ ?_⟩
      simp only [Metric.mem_ball, dist_eq_norm, U] at h hy
      simp [h,hy]
    · refine ⟨Uᶜ,hc.isClosed.isOpen_compl,h,fun y hy ↦ ?_⟩
      change y ∉ U at hy
      simp only [Metric.mem_ball, dist_eq_norm, U] at h hy
      simp [h,hy]
  · apply HasCompactSupport.intro (isCompact_closedBall a r)
    intro x hx
    exact ite_eq_right (fun h ↦ hx (Metric.ball_subset_closedBall (by simpa [dist_eq_norm] using h)))

/-! ### Fourier decay from an `L¹` modulus of continuity -/

/-- Copy of the private `sLocalTrace_sqrt_difference` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_sqrt_difference (a b : ℂ) (u v : ℝ) (hu : 0 ≤ u)
    (h : ‖a - b‖ ≤ u * v) :
    ‖a - b‖ ≤ Real.sqrt u * Real.sqrt v * (Real.sqrt ‖a‖ + Real.sqrt ‖b‖) := by
  calc ‖a - b‖ = Real.sqrt ‖a - b‖ * Real.sqrt ‖a - b‖ := (Real.mul_self_sqrt (norm_nonneg _)).symm
       _ ≤ Real.sqrt (u * v) * Real.sqrt (‖a‖ + ‖b‖) := by gcongr; exact norm_sub_le _ _
       _ ≤ _ := by
         rw [Real.sqrt_mul hu]
         gcongr
         apply (Real.sqrt_le_iff).mpr
         refine ⟨by positivity, ?_⟩
         nlinarith [Real.sq_sqrt (norm_nonneg a), Real.sq_sqrt (norm_nonneg b),
           mul_nonneg (Real.sqrt_nonneg ‖a‖) (Real.sqrt_nonneg ‖b‖)]

/-- Copy of the private `sLocalTrace_fourier_lipschitz` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_fourier_lipschitz {E : Type*} [NormedCommRing E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (χ : Multiplicative E →ₜ* Circle) (f : E → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C ≥ 0, ∀ x y : E, ‖tamagawaFourier μ (fun t ↦ χ (Multiplicative.ofAdd t)) f x -
      tamagawaFourier μ (fun t ↦ χ (Multiplicative.ofAdd t)) f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨K, hK, hχ⟩ := exists_circleCharacter_norm_sub_one_le χ
  let g (t : E) : ℂ := χ (Multiplicative.ofAdd t)
  have gc : Continuous g := continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)
  have gnorm (t : E) : ‖g t‖ = 1 := Circle.norm_coe _
  have gsub (u v : E) : ‖g u - g v‖ ≤ K * ‖u - v‖ := by
    have hprod : g (u - v) * g v = g u := by
      change ((χ (Multiplicative.ofAdd (u - v)) * χ (Multiplicative.ofAdd v) : Circle) : ℂ) = _
      rw [← map_mul, ← ofAdd_add, sub_add_cancel]
    rw [← hprod, ← sub_one_mul, norm_mul, gnorm, mul_one]
    exact hχ _
  let k := fun t ↦ ‖f t‖ * ‖t‖
  have hk : Integrable k μ :=
    (hf.norm.mul continuous_norm).integrable_of_hasCompactSupport (hs.norm.mul_right)
  refine ⟨K * (∫ t, k t ∂μ), mul_nonneg hK.le (integral_nonneg fun _ ↦ by dsimp [k]; positivity),
    fun x y ↦ ?_⟩
  let F (x t : E) := f t * star (g (t * x))
  have hF (x : E) : Integrable (F x) μ :=
    (hf.mul ((gc.comp (continuous_id.mul continuous_const)).star)).integrable_of_hasCompactSupport
      hs.mul_right
  change ‖(∫ t, F x t ∂μ) - ∫ t, F y t ∂μ‖ ≤ _
  rw [← integral_sub (hF x) (hF y)]
  calc _ ≤ ∫ t, k t * (K * ‖x - y‖) ∂μ := by
          refine norm_integral_le_of_norm_le (hk.mul_const _) (ae_of_all _ fun t ↦ ?_)
          simp only [F, ← mul_sub, ← star_sub, norm_mul, norm_star]
          calc _ ≤ ‖f t‖ * (K * ‖t * (x - y)‖) := by
                    rw [mul_sub]
                    exact mul_le_mul_of_nonneg_left (gsub _ _) (norm_nonneg _)
               _ ≤ ‖f t‖ * (K * (‖t‖ * ‖x - y‖)) := by gcongr; exact norm_mul_le _ _
               _ = _ := by dsimp [k]; ring
       _ = _ := by rw [integral_mul_const]; ring

/-- Adapted from the private `sLocalTrace_frequency_decay` of `Ch12_TraceGeometric/Sec4.lean`,
where the family is indexed by the radii `R ≥ 1`; here it is indexed by an arbitrary type. A
uniform `L¹` bound and a uniform square-root `L¹` modulus of continuity give a uniform Fourier
decay of order `-1/2`. -/
private theorem smallRadius_frequency_decay {ι E : Type*} [NormedCommRing E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant]
    (χ : Multiplicative E →ₜ* Circle)
    (C : ℝ) (hC : 1 ≤ C)
    (hs : ∀ r : E, r ≠ 0 → ∃ h : E, ‖h‖ ≤ C / ‖r‖ ∧
      1 ≤ C * ‖(χ (Multiplicative.ofAdd (r * h)) : ℂ) - 1‖)
    (k : ι → E → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hk : ∀ i, Integrable (k i) μ ∧ (∫ x, ‖k i x‖ ∂μ) ≤ A ∧
      ∀ h : E, ‖h‖ ≤ 1 → (∫ x, ‖k i (x + h) - k i x‖ ∂μ) ≤ A * Real.sqrt ‖h‖) :
    ∃ B ≥ 0, ∀ (i : ι) (r : E),
      ‖∫ x, k i x * (χ (Multiplicative.ofAdd (x * r)) : ℂ) ∂μ‖ ≤
        B * (Real.sqrt (max 1 ‖r + 1‖))⁻¹ := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let B := A * Real.sqrt (1 + C + ‖(1 : E)‖) + C * A * Real.sqrt (C * (1 + ‖(1 : E)‖))
  refine ⟨B, by dsimp [B]; positivity, fun i r ↦ ?_⟩
  let I := ∫ x, k i x * (χ (Multiplicative.ofAdd (x * r)) : ℂ) ∂μ
  let M := max 1 ‖r + 1‖
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨hi, hb, hd⟩ := hk i
  change ‖I‖ ≤ B * (Real.sqrt M)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hM)]
  by_cases hr : ‖r‖ ≤ C
  · have hab : ‖I‖ ≤ A := (norm_integral_le_of_norm_le hi.norm (ae_of_all _ fun x ↦ by
      simp only [norm_mul, Circle.norm_coe, mul_one, le_refl])).trans hb
    have hM' : M ≤ 1 + C + ‖(1 : E)‖ := max_le (by linarith [norm_nonneg (1 : E)])
      ((norm_add_le _ _).trans (by linarith))
    exact (mul_le_mul hab (Real.sqrt_le_sqrt hM') (Real.sqrt_nonneg _) hA).trans
      (le_add_of_nonneg_right (by positivity))
  · have hr0 : 0 < ‖r‖ := hC0.trans (lt_of_not_ge hr)
    obtain ⟨h, hsmall, hphase⟩ := hs r (norm_pos_iff.mp hr0)
    have hh : ‖h‖ ≤ 1 := hsmall.trans ((div_le_one hr0).mpr (le_of_not_ge hr))
    have hosc := (fourierIntegral_circleCharacter_translation_bound μ χ (k i) hi r h).trans (hd h hh)
    have hmain : ‖I‖ ≤ C * A * Real.sqrt ‖h‖ := by
      have hm := mul_le_mul_of_nonneg_left hphase (norm_nonneg I)
      have hm' := mul_le_mul_of_nonneg_left hosc hC0.le
      change C * (‖I‖ * _) ≤ _ at hm'
      nlinarith
    have hMul : ‖h‖ * M ≤ C * (1 + ‖(1 : E)‖) := by
      have hr1 : 1 ≤ ‖r‖ := hC.trans (le_of_not_ge hr)
      have hM' : M ≤ ‖r‖ * (1 + ‖(1 : E)‖) := by
        apply max_le
        · exact hr1.trans (le_mul_of_one_le_right hr0.le (by linarith [norm_nonneg (1 : E)]))
        · exact (norm_add_le _ _).trans (by
            nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (norm_nonneg (1 : E))])
      calc _ ≤ C / ‖r‖ * (‖r‖ * (1 + ‖(1 : E)‖)) := mul_le_mul hsmall hM' hM.le (by positivity)
           _ = _ := by field_simp
    calc _ ≤ (C * A * Real.sqrt ‖h‖) * Real.sqrt M := by gcongr
         _ = C * A * Real.sqrt (‖h‖ * M) := by rw [Real.sqrt_mul (norm_nonneg _)]; ring
         _ ≤ C * A * Real.sqrt (C * (1 + ‖(1 : E)‖)) := by gcongr
         _ ≤ B := le_add_of_nonneg_left (by positivity)

/-! ### The frequency step at a dominant place -/

/-- Copy of the private `sLocalTrace_arch_single` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_arch_single (w : InfinitePlace F) (t : w.Completion) :
    ψₛ ((Pi.single w t, 0) : Aₛ) = adeleStandardCharacter F (Pi.single w t, 0) := by
  classical
  let A (q : InfinitePlace F) := adeleStandardCharacter F
    (Pi.single q (Pi.single (M := fun j : InfinitePlace F ↦ j.Completion) w t q), 0)
  have hA : ∏ q, A q = A w := Finset.prod_eq_single w
    (fun q _ hq ↦ by
      change adeleStandardCharacter F (Pi.single q (Pi.single w t q), 0) = 1
      rw [Pi.single_eq_of_ne hq, Pi.single_zero]
      exact adeleStandardCharacter_zero F) (by simp)
  have hB : (∏ v : S, finiteLocalStandardCharacter F v.val 0) = 1 :=
    Finset.prod_eq_one fun v _ ↦ finiteLocalStandardCharacter_zero F v.val
  change (∏ q, A q) * (∏ v : S, finiteLocalStandardCharacter F v.val 0) = _
  rw [hA, hB, mul_one]
  dsimp only [A]
  rw [Pi.single_eq_same]

/-- Copy of the private `sLocalTrace_arch_character` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_arch_character (w : InfinitePlace F) (x : Aₛ) (t : w.Completion) :
    ψₛ (x * ((Pi.single w t, 0) : Aₛ)) =
      adeleStandardCharacter F (Pi.single w (x.1 w * t), 0) := by
  have h : x * ((Pi.single w t, 0) : Aₛ) = ((Pi.single w (x.1 w * t), 0) : Aₛ) :=
    Prod.ext (Pi.single_mul_right (f := (x.1 : A∞)) t).symm (mul_zero x.2)
  exact (congrArg ψₛ h).trans (smallRadius_arch_single w _)

/-- Copy of the private `sLocalTrace_fin_character` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_fin_character (v : S) (x : Aₛ) (t : v.val.adicCompletion F) :
    ψₛ (x * ((0, Pi.single v t) : Aₛ)) = finiteLocalStandardCharacter F v.val (x.2 v * t) := by
  have h : x * ((0, Pi.single v t) : Aₛ) = ((0, Pi.single v (x.2 v * t)) : Aₛ) :=
    Prod.ext (mul_zero x.1) (Pi.single_mul_right (f := x.2) t).symm
  exact (congrArg ψₛ h).trans (sAdeleStandardCharacter_single_finite F S v _)

/-- Copy of the private `sLocalTrace_radii` of `Ch12_TraceGeometric/Sec4.lean`. -/
private def smallRadius_radii (x : Eₛ) : places → ℝ :=
  Sum.elim (fun w ↦ ‖x.1 w‖) (fun v ↦ ‖x.2 v‖)

/-- Copy of the private `sLocalTrace_character_nontrivial` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_character_nontrivial {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) (ψ : K → Circle)
    (h : IsTamagawaSelfDual μ ψ) : ∃ t, (ψ t : ℂ) ≠ 1 := by
  by_contra! ht
  obtain ⟨e, he, _⟩ := h
  have h1 : e (Multiplicative.ofAdd (1 : K)) = 1 := by
    ext t
    change (e (Multiplicative.ofAdd (1 : K)) t : ℂ) = 1
    exact (congrArg (fun z : Circle ↦ (z : ℂ)) (he 1 t.toAdd)).trans (ht _)
  exact (one_ne_zero : (1 : K) ≠ 0) (congrArg Multiplicative.toAdd (e.map_eq_one_iff.mp h1))

/-- Copy of the private `sLocalTrace_frequency_step` of `Ch12_TraceGeometric/Sec4.lean`.
A frequency with a large local coordinate has a small translation with a nontrivial
character value. -/
private theorem smallRadius_frequency_step :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : Eₛ, r ≠ 0 → ∃ h : Eₛ,
      ‖h‖ ≤ C / ‖r‖ ∧ 1 ≤ C * ‖(ψₛ (r * h) : ℂ) - 1‖ := by
  classical
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (v : S) : BorelSpace (v.val.adicCompletion F) := ⟨rfl⟩
  let χ (w : InfinitePlace F) (z : w.Completion) := adeleStandardCharacter F (Pi.single w z, 0)
  choose z hz using fun w : InfinitePlace F ↦ smallRadius_character_nontrivial _ _
    (infiniteLocalAdditiveTamagawaMeasure_selfDual w)
  choose t ht using fun v : S ↦ smallRadius_character_nontrivial _ _
    (finiteLocalAdditiveTamagawaMeasure_selfDual F v.val)
  let A (w : InfinitePlace F) := ‖z w‖ + ‖(χ w (z w) : ℂ) - 1‖⁻¹
  let B (v : S) := ‖t v‖ + ‖(finiteLocalStandardCharacter F v.val (t v) : ℂ) - 1‖⁻¹
  have hA (w) : 0 ≤ A w := by dsimp [A]; positivity
  have hB (v) : 0 ≤ B v := by dsimp [B]; positivity
  let U := 1 + (∑ w, A w) + ∑ v, B v
  have hU : 1 ≤ U := by
    dsimp only [U]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun w _ ↦ hA w),
      Finset.sum_nonneg (s := Finset.univ) (fun v _ ↦ hB v)]
  have ha (w) : A w ≤ U := by
    dsimp only [U]
    linarith [Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_univ w),
      Finset.sum_nonneg (s := Finset.univ) (fun v _ ↦ hB v)]
  have hb (v) : B v ≤ U := by
    dsimp only [U]
    linarith [Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_univ v),
      Finset.sum_nonneg (s := Finset.univ) (fun w _ ↦ hA w)]
  refine ⟨2 * U, by linarith, fun r hr ↦ ?_⟩
  have hr0 := norm_pos_iff.mpr hr
  have hi : ∃ i : places, ‖r‖ / 2 < smallRadius_radii r i := by
    by_contra! h
    have H : ‖r‖ ≤ ‖r‖ / 2 := norm_prod_le_iff.mpr
      ⟨(pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun w ↦ h (.inl w)),
       (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun v ↦ h (.inr v))⟩
    linarith
  obtain ⟨w|v, hi⟩ := hi
  · change ‖r‖ / 2 < ‖r.1 w‖ at hi
    have h0 : r.1 w ≠ 0 := norm_pos_iff.mp (by linarith)
    let h : Eₛ := (Pi.single w (z w / r.1 w), 0)
    have hv : ψₛ (r * h) = χ w (z w) := by
      have he := smallRadius_arch_character (S := S) w r (z w / r.1 w)
      rw [mul_div_cancel₀ _ h0] at he
      exact he
    have hzz : 0 < ‖(χ w (z w) : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz w))
    refine ⟨h, ?_, ?_⟩
    · change max ‖Pi.single (M := fun w : InfinitePlace F ↦ w.Completion) w (z w / r.1 w)‖
        ‖(0 : A𝒻)‖ ≤ _
      rw [norm_zero, max_eq_left (norm_nonneg _), Pi.norm_single, norm_div]
      rw [div_le_div_iff₀ (norm_pos_iff.mpr h0) hr0]
      have H : ‖z w‖ ≤ U := (le_add_of_nonneg_right (inv_nonneg.mpr hzz.le)).trans (ha w)
      nlinarith [mul_le_mul_of_nonneg_right H hr0.le, mul_nonneg (by linarith : 0 ≤ U)
        (by linarith : 0 ≤ 2 * ‖r.1 w‖ - ‖r‖)]
    · rw [hv, ← div_le_iff₀ hzz, one_div]
      have H := (le_add_of_nonneg_left (norm_nonneg (z w))).trans (ha w)
      linarith
  · change ‖r‖ / 2 < ‖r.2 v‖ at hi
    have h0 : r.2 v ≠ 0 := norm_pos_iff.mp (by linarith)
    let h : Eₛ := (0, Pi.single v (t v / r.2 v))
    have hv : ψₛ (r * h) = finiteLocalStandardCharacter F v.val (t v) := by
      have he := smallRadius_fin_character (F := F) v r (t v / r.2 v)
      rw [mul_div_cancel₀ _ h0] at he
      exact he
    have hzz : 0 < ‖(finiteLocalStandardCharacter F v.val (t v) : ℂ) - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (ht v))
    refine ⟨h, ?_, ?_⟩
    · change max ‖(0 : A∞)‖
        ‖Pi.single (M := fun v : S ↦ v.val.adicCompletion F) v (t v / r.2 v)‖ ≤ _
      rw [norm_zero, max_eq_right (norm_nonneg _), Pi.norm_single, norm_div]
      rw [div_le_div_iff₀ (norm_pos_iff.mpr h0) hr0]
      have H : ‖t v‖ ≤ U := (le_add_of_nonneg_right (inv_nonneg.mpr hzz.le)).trans (hb v)
      nlinarith [mul_le_mul_of_nonneg_right H hr0.le, mul_nonneg (by linarith : 0 ≤ U)
        (by linarith : 0 ≤ 2 * ‖r.2 v‖ - ‖r‖)]
    · rw [hv, ← div_le_iff₀ hzz, one_div]
      have H := (le_add_of_nonneg_left (norm_nonneg (t v))).trans (hb v)
      linarith

/-! ### Summation over the S-units -/

/-- Copy of the private `sLocalTrace_log_proper` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_log_proper : IsProperMap (sIdeleLog F S) := by
  let L (v : S) (u : (v.val.adicCompletion F)ˣ) := Real.log ‖u.val‖
  have hL (v : S) : IsProperMap (L v) := by
    let := properSpace_adicCompletion (K := F) v.val
    have hn : IsProperMap (fun x : v.val.adicCompletion F ↦ ‖x‖) := by
      convert isProperMap_dist (0 : v.val.adicCompletion F) using 1
      exact funext fun x ↦ (dist_zero_left x).symm
    let radii (x : ℝ) := (Real.exp x, Real.exp (-x))
    refine isProperMap_of_comp_of_t2
      (Units.continuous_val.norm.log (fun u ↦ norm_ne_zero_iff.mpr u.ne_zero))
      (g := radii) (Real.continuous_exp.prodMk (Real.continuous_exp.comp continuous_neg)) ?_
    convert (hn.prodMap (hn.comp MulOpposite.opHomeomorph.symm.isProperMap)).comp
      (Units.isClosedEmbedding_embedProduct (α := v.val.adicCompletion F)).isProperMap using 1
    funext u
    change radii (L v u) = (‖u.val‖, ‖u.inv‖)
    simp [radii, L, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr u.ne_zero), Units.inv_eq_val_inv]
  let e := ContinuousMulEquiv.prodUnits (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)
  let ef := ContinuousMulEquiv.piUnits (M := fun v : S ↦ v.val.adicCompletion F)
  exact Homeomorph.sumArrowHomeomorphProdArrow.symm.isProperMap.comp
    (((infiniteIdeleLog_proper F).prodMap ((IsProperMap.pi_map hL).comp
      ef.toHomeomorph.isProperMap)).comp e.toHomeomorph.isProperMap)

/-- Copy of the private `sLocalTrace_log_mul` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_log_mul (g h : Iₛ) :
    sIdeleLog F S (g * h) = sIdeleLog F S g + sIdeleLog F S h := by
  funext v
  rcases v with w | v
  · let p := Units.map (RingHom.fst (InfiniteAdeleRing F)
      ((v : S) → v.val.adicCompletion F)).toMonoidHom
    exact congrFun (infiniteIdeleLog_mul F (p g) (p h)) w
  · let p : Iₛ →* (v.val.adicCompletion F)ˣ :=
      Units.map ((Pi.evalRingHom _ v).comp (RingHom.snd (InfiniteAdeleRing F) _)).toMonoidHom
    change Real.log ‖(p g).val * (p h).val‖ = Real.log ‖(p g).val‖ + Real.log ‖(p h).val‖
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (p g).ne_zero)
      (norm_ne_zero_iff.mpr (p h).ne_zero)]

/-- Adapted from the private `sLocalTrace_height_summable` of `Ch12_TraceGeometric/Sec4.lean`,
which sums the first power: the cube root of the inverse square root of the height is summable
on the diagonal S-units. -/
private theorem smallRadius_height_summable :
    Summable fun ξ : Hₛ ↦
      ((Real.sqrt (max 1 ‖(show Eₛ from ξ.val.val)‖))⁻¹) ^ (1 / 3 : ℝ) := by
  classical
  let : DiscreteTopology Hₛ := discreteTopology_sProjectedDiagonal
  let : DiscreteTopology (Additive Hₛ) := inferInstanceAs (DiscreteTopology Hₛ)
  let l : Additive Hₛ →+ (places → ℝ) :=
    { toFun := fun ξ ↦ sIdeleLog F S ξ.toMul.val
      map_zero' := by
        have h := smallRadius_log_mul (F := F) (S := S) 1 1
        simpa using h
      map_add' := fun x y ↦ smallRadius_log_mul _ _ }
  have hl : IsProperMap l := (smallRadius_log_proper (F := F) (S := S)).comp
    isClosed_sProjectedDiagonal.isClosedEmbedding_subtypeVal.isProperMap
  let n : ℝ := Fintype.card (InfinitePlace F ⊕ S) + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hsum := summable_exp_neg_mul_norm_of_isProperMap l hl (c := 1 / (12 * n)) (by positivity)
  change Summable (fun ξ : Additive Hₛ ↦
    ((Real.sqrt (max 1 ‖(show Eₛ from ξ.toMul.val.val)‖))⁻¹) ^ (1 / 3 : ℝ))
  apply hsum.of_nonneg_of_le (fun _ ↦ by positivity)
  intro ξ
  let a : Eₛ := ξ.toMul.val.val
  let M := max 1 ‖a‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hMl := Real.log_nonneg hM
  have hcoord (i : places) : l ξ i ≤ 2 * Real.log M := by
    cases i with
    | inl w =>
      have h0 : 0 < ‖ξ.toMul.val.val.1 w‖ := norm_pos_iff.mpr
        (((ξ.toMul.val.isUnit.map (RingHom.fst _ _)).map (Pi.evalRingHom _ w)).ne_zero)
      have hb : ‖ξ.toMul.val.val.1 w‖ ≤ M :=
        ((norm_le_pi_norm (ξ.toMul.val.val.1 : A∞) w).trans
          (norm_fst_le a)).trans (le_max_right _ _)
      change w.mult * Real.log ‖ξ.toMul.val.val.1 w‖ ≤ _
      calc _ ≤ (w.mult : ℝ) * Real.log M :=
            mul_le_mul_of_nonneg_left (Real.log_le_log h0 hb) (Nat.cast_nonneg _)
           _ ≤ _ := mul_le_mul_of_nonneg_right
            (by rw [InfinitePlace.mult]; split_ifs <;> norm_num) hMl
    | inr v =>
      have h0 : 0 < ‖ξ.toMul.val.val.2 v‖ := norm_pos_iff.mpr
        (((ξ.toMul.val.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero)
      have hb : ‖ξ.toMul.val.val.2 v‖ ≤ M :=
        ((norm_le_pi_norm ξ.toMul.val.val.2 v).trans
          (norm_snd_le a)).trans (le_max_right _ _)
      exact (Real.log_le_log h0 hb).trans (by linarith)
  have hz : ∑ i, l ξ i = 0 := by
    change ∑ i, sIdeleLog F S ξ.toMul.val i = 0
    rw [sIdeleLog_sum, smallRadius_unit_norm]
    simp
  have hsize : ‖l ξ‖ ≤ n * (2 * Real.log M) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have H := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ ↦ hcoord j)
    have hi := Finset.sum_erase_add (s := Finset.univ) (f := l ξ) (Finset.mem_univ i)
    rw [hz] at hi
    simp only [Finset.sum_const, nsmul_eq_mul] at H
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ n := by
      refine (Nat.cast_le.mpr (Finset.card_erase_le)).trans ?_
      simp [n]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * Real.log M)]
    · exact (hcoord i).trans (le_mul_of_one_le_left (by positivity) hn)
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM'
  have hpos : 0 < ((Real.sqrt M)⁻¹) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (inv_pos.mpr hsM) _
  change ((Real.sqrt M)⁻¹) ^ (1 / 3 : ℝ) ≤ Real.exp _
  rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_rpow (inv_pos.mpr hsM), Real.log_inv,
    Real.log_sqrt hM'.le]
  have h12 : ‖l ξ‖ / (12 * n) ≤ Real.log M / 6 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have e : -(1 / (12 * n) * ‖l ξ‖) = -(‖l ξ‖ / (12 * n)) := by ring
  rw [e]
  linarith

/-! ### Product weights and their integrability -/

/-- Copy of the private `sLocalTrace_norm_le_mixed` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_norm_le_mixed (a : InfiniteAdeleRing F) (w : InfinitePlace F) :
    ‖a w‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace F a‖ := by
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  by_cases hw : w.IsReal
  · refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ ⟨w, hw⟩).trans (norm_fst_le _))
    exact ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) (a w)).symm
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ ⟨w, hc⟩).trans (norm_snd_le _))
    exact ((InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) (a w)).symm

/-- Copy of the private `sLocalTrace_one_add_pow_le` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_one_add_pow_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (1 + t) ^ k ≤ 2 ^ k * (1 + t ^ k) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * (1 + t ^ k) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht k])
  · calc (1 + t) ^ k ≤ (2 * t) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * t ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + t ^ k) := by gcongr; linarith

/-- The product weight `∏_w (1 + ‖y_w‖)⁻⁴ · ∏_{v ∈ S} 1{‖y_v‖ ≤ ρ}` on the S-adeles. -/
private def smallRadiusWeight (ρ : ℝ) (y : Eₛ) : ℝ :=
  (∏ w : InfinitePlace F, ((1 + ‖y.1 w‖) ^ 4)⁻¹) *
    ∏ v : S, {b : v.val.adicCompletion F | ‖b‖ ≤ ρ}.indicator (fun _ ↦ (1 : ℝ)) (y.2 v)

private theorem smallRadiusWeight_nonneg (ρ : ℝ) (y : Eₛ) : 0 ≤ smallRadiusWeight ρ y :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (Finset.prod_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private theorem smallRadiusWeight_le_one (ρ : ℝ) (y : Eₛ) : smallRadiusWeight ρ y ≤ 1 := by
  have hA : ∏ w : InfinitePlace F, ((1 + ‖y.1 w‖) ^ 4)⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun w _ ↦
      inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hB0 : 0 ≤ ∏ v : S,
      {b : v.val.adicCompletion F | ‖b‖ ≤ ρ}.indicator (fun _ ↦ (1 : ℝ)) (y.2 v) :=
    Finset.prod_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hB : ∏ v : S,
      {b : v.val.adicCompletion F | ‖b‖ ≤ ρ}.indicator (fun _ ↦ (1 : ℝ)) (y.2 v) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun v _ ↦ by
      unfold Set.indicator
      split_ifs <;> norm_num
  calc smallRadiusWeight ρ y ≤ 1 * 1 := mul_le_mul hA hB hB0 zero_le_one
    _ = 1 := one_mul 1

private theorem smallRadiusWeight_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y : Eₛ) :
    smallRadiusWeight ρ y ≤ smallRadiusWeight ρ' y := by
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun v _ ↦ ?_)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact indicator_le_indicator_of_subset
    (show {b : v.val.adicCompletion F | ‖b‖ ≤ ρ} ⊆ {b : v.val.adicCompletion F | ‖b‖ ≤ ρ'} from
      fun b hb ↦ (show ‖b‖ ≤ ρ' from (show ‖b‖ ≤ ρ from hb).trans h)) (fun _ ↦ zero_le_one) _

/-- A translation of sup norm at most one changes the weight by a bounded factor, at the cost of
enlarging the finite-place balls by one. -/
private theorem smallRadiusWeight_shift (ρ : ℝ) (x y : Eₛ) (hy : ‖y‖ ≤ 1) :
    smallRadiusWeight ρ x ≤
      16 ^ Fintype.card (InfinitePlace F) * smallRadiusWeight (ρ + 1) (x + y) := by
  have hw (w : InfinitePlace F) :
      ((1 + ‖x.1 w‖) ^ 4)⁻¹ ≤ 16 * ((1 + ‖(x + y).1 w‖) ^ 4)⁻¹ := by
    have hyw : ‖y.1 w‖ ≤ 1 := ((norm_le_pi_norm (y.1 : A∞) w).trans (norm_fst_le y)).trans hy
    have hxy : ‖(x + y).1 w‖ ≤ ‖x.1 w‖ + ‖y.1 w‖ := by
      simpa using norm_add_le (x.1 w) (y.1 w)
    have h1 : 1 + ‖(x + y).1 w‖ ≤ 2 * (1 + ‖x.1 w‖) := by linarith [norm_nonneg (x.1 w)]
    have hp : 0 < (1 + ‖x.1 w‖) ^ 4 := by positivity
    have hq : 0 < (1 + ‖(x + y).1 w‖) ^ 4 := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp hq, one_mul]
    calc (1 + ‖(x + y).1 w‖) ^ 4 ≤ (2 * (1 + ‖x.1 w‖)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ = 16 * (1 + ‖x.1 w‖) ^ 4 := by ring
  have hv (v : S) : {b : v.val.adicCompletion F | ‖b‖ ≤ ρ}.indicator (fun _ ↦ (1 : ℝ)) (x.2 v) ≤
      {b : v.val.adicCompletion F | ‖b‖ ≤ ρ + 1}.indicator (fun _ ↦ (1 : ℝ)) ((x + y).2 v) := by
    by_cases hx : ‖x.2 v‖ ≤ ρ
    · have hyv : ‖y.2 v‖ ≤ 1 := ((norm_le_pi_norm y.2 v).trans (norm_snd_le y)).trans hy
      have hxy : ‖(x + y).2 v‖ ≤ ‖x.2 v‖ + ‖y.2 v‖ := by
        simpa using norm_add_le (x.2 v) (y.2 v)
      rw [indicator_of_mem (show x.2 v ∈ {b : v.val.adicCompletion F | ‖b‖ ≤ ρ} from hx),
        indicator_of_mem (show (x + y).2 v ∈ {b : v.val.adicCompletion F | ‖b‖ ≤ ρ + 1} by
          change ‖(x + y).2 v‖ ≤ ρ + 1
          linarith)]
    · rw [indicator_of_notMem (show x.2 v ∉ {b : v.val.adicCompletion F | ‖b‖ ≤ ρ} from hx)]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hA : ∏ w : InfinitePlace F, ((1 + ‖x.1 w‖) ^ 4)⁻¹ ≤
      ∏ w : InfinitePlace F, 16 * ((1 + ‖(x + y).1 w‖) ^ 4)⁻¹ :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ hw w
  have hB : ∏ v : S, {b : v.val.adicCompletion F | ‖b‖ ≤ ρ}.indicator (fun _ ↦ (1 : ℝ)) (x.2 v) ≤
      ∏ v : S, {b : v.val.adicCompletion F | ‖b‖ ≤ ρ + 1}.indicator (fun _ ↦ (1 : ℝ))
        ((x + y).2 v) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun v _ ↦ hv v
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hA
  unfold smallRadiusWeight
  calc _ ≤ (16 ^ Fintype.card (InfinitePlace F) *
        ∏ w : InfinitePlace F, ((1 + ‖(x + y).1 w‖) ^ 4)⁻¹) *
        ∏ v : S, {b : v.val.adicCompletion F | ‖b‖ ≤ ρ + 1}.indicator (fun _ ↦ (1 : ℝ))
          ((x + y).2 v) :=
        mul_le_mul hA hB (Finset.prod_nonneg fun _ _ ↦ indicator_nonneg
          (fun _ _ ↦ zero_le_one) _) (by positivity)
    _ = _ := by ring

/-- Adapted from the private `sLocalTrace_fourier_decay_bound` of
`Ch12_TraceGeometric/Sec4.lean`, which has the first power of the weight: the Fourier transform
of the translated test at the unit `1` is bounded by a constant times the square of the product
weight. -/
private theorem smallRadius_fourier_decay_bound (f : BruhatCompactSupport Iₛ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ ∀ y : Eₛ, ‖fourierₛ (sLocalTraceEta f 1) y‖ ≤
      C * smallRadiusWeight ρ y ^ 2 := by
  obtain ⟨η, hη⟩ := SLocalTraceEta.eta_test f 1
  let g : testₛ := sAdeleSchwartzFourier η
  have hg (y : Aₛ) : fourierₛ (sLocalTraceEta f 1) y = g (Multiplicative.ofAdd y) := by
    change _ = tamagawaFourier νₛ ψₛ (fun x ↦ η (Multiplicative.ofAdd x)) y
    rw [show (fun x ↦ η (Multiplicative.ofAdd x)) = sLocalTraceEta f 1 from funext hη]
  obtain ⟨K, hK, hKz, hdec⟩ := sAdeleSchwartz_exists_decay_bound F S g
  let k := 8 * Fintype.card (InfinitePlace F)
  obtain ⟨B0, hB0, h0⟩ := hdec 0
  obtain ⟨B1, hB1, h1⟩ := hdec k
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨2 ^ k * (B0 + B1), R, mul_nonneg (by positivity) (add_nonneg hB0 hB1), fun y ↦ ?_⟩
  rw [hg]
  by_cases hy : y.2 ∈ K
  · have hP : ∏ v : S, {b : v.val.adicCompletion F | ‖b‖ ≤ R}.indicator
        (fun _ ↦ (1 : ℝ)) (y.2 v) = 1 := by
      refine Finset.prod_eq_one fun v _ ↦ indicator_of_mem ?_ _
      exact (norm_le_pi_norm y.2 v).trans (mem_closedBall_zero_iff.mp (hR hy))
    have hWpos : 0 < ∏ w : InfinitePlace F, (1 + ‖y.1 w‖) ^ 4 :=
      Finset.prod_pos fun w _ ↦ by positivity
    have hweight : smallRadiusWeight R y = (∏ w : InfinitePlace F, (1 + ‖y.1 w‖) ^ 4)⁻¹ := by
      rw [smallRadiusWeight, hP, mul_one, Finset.prod_inv_distrib]
    rw [hweight, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos 2)]
    set t := ‖InfiniteAdeleRing.ringEquiv_mixedSpace F y.1‖
    have ht : 0 ≤ t := norm_nonneg _
    have hW : (∏ w : InfinitePlace F, (1 + ‖y.1 w‖) ^ 4) ^ 2 ≤ (1 + t) ^ k := by
      rw [← Finset.prod_pow]
      calc ∏ w : InfinitePlace F, ((1 + ‖y.1 w‖) ^ 4) ^ 2
          ≤ ∏ _w : InfinitePlace F, ((1 + t) ^ 4) ^ 2 := by
            gcongr with w
            exact smallRadius_norm_le_mixed y.1 w
        _ = (1 + t) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul]
            congr 1
            dsimp only [k]
            ring
    have hb0 := h0 y
    have hb1 := h1 y
    rw [pow_zero, mul_one] at hb0
    have hn := norm_nonneg (g (Multiplicative.ofAdd y))
    calc ‖g (Multiplicative.ofAdd y)‖ * (∏ w : InfinitePlace F, (1 + ‖y.1 w‖) ^ 4) ^ 2
        ≤ ‖g (Multiplicative.ofAdd y)‖ * (2 ^ k * (1 + t ^ k)) :=
          mul_le_mul_of_nonneg_left (hW.trans (smallRadius_one_add_pow_le ht k)) hn
      _ = 2 ^ k * (‖g (Multiplicative.ofAdd y)‖ + ‖g (Multiplicative.ofAdd y)‖ * t ^ k) := by
          ring
      _ ≤ 2 ^ k * (B0 + B1) := by gcongr
  · rw [hKz y hy, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg hB0 hB1)) (sq_nonneg _)

/-- Copy of the private `sLocalTrace_infinite_sigmaFinite` of `Ch12_TraceGeometric/Sec4.lean`. -/
private theorem smallRadius_infinite_sigmaFinite (w : InfinitePlace F) :
    SigmaFinite (infiniteLocalAdditiveTamagawaMeasure F w) := by
  let : BorelSpace w.Completion := ⟨rfl⟩
  by_cases hw : w.IsReal
  · let j := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let m := j.symm.toHomeomorph.toMeasurableEquiv
    have hμ : infiniteLocalAdditiveTamagawaMeasure F w = (volume : Measure ℝ).map m :=
      dite_eq_left hw
    rw [hμ]
    exact m.sigmaFinite_map
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let j := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc
    let m := j.symm.toHomeomorph.toMeasurableEquiv
    have hμ : infiniteLocalAdditiveTamagawaMeasure F w = (2 • (volume : Measure ℂ)).map m :=
      dite_eq_right hw
    rw [hμ, two_smul]
    exact m.sigmaFinite_map

/-- On a real normed space of dimension one or two, `(1 + ‖t‖)⁻⁴ ‖t‖^{-a}` is integrable for
additive Haar measure when `0 ≤ a < dim`. -/
private theorem smallRadius_rpow_integrable_model {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (h1 : 1 ≤ Module.finrank ℝ E)
    (h2 : Module.finrank ℝ E ≤ 2) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < Module.finrank ℝ E) :
    Integrable (fun t : E ↦ ((1 + ‖t‖) ^ 4)⁻¹ * ‖t‖ ^ (-a)) μ := by
  have hm : Measurable (fun t : E ↦ ((1 + ‖t‖) ^ 4)⁻¹ * ‖t‖ ^ (-a)) := by fun_prop
  have hw : Integrable (fun t : E ↦ ((1 + ‖t‖) ^ 4)⁻¹) μ := by
    have h2' : (Module.finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast h2
    refine (integrable_one_add_norm (μ := μ) (r := 4) (by linarith)).congr
      (ae_of_all _ fun t ↦ ?_)
    change (1 + ‖t‖) ^ (-(4 : ℝ)) = ((1 + ‖t‖) ^ 4)⁻¹
    rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hball : IntegrableOn (fun t : E ↦ ((1 + ‖t‖) ^ 4)⁻¹ * ‖t‖ ^ (-a)) (Metric.ball 0 1) μ := by
    refine integrableOn_ball_of_norm_le_rpow (μ := μ) h1 (C := 1) (α := a) ha
      (ae_of_all _ fun t ↦ ?_) hm.aestronglyMeasurable
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    exact mul_le_of_le_one_left (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg t))))
  have hout : IntegrableOn (fun t : E ↦ ((1 + ‖t‖) ^ 4)⁻¹ * ‖t‖ ^ (-a))
      (Metric.ball 0 1)ᶜ μ := by
    refine Integrable.mono' hw.integrableOn hm.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_ball.compl).mpr (ae_of_all _ fun t ht ↦ ?_))
    have h1t : 1 ≤ ‖t‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos h1t (by linarith))
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : E) 1)]
  exact hball.union hout

/-- At an infinite place, `(1 + ‖t‖)⁻⁴ ‖t‖^{-a}` is integrable for additive Tamagawa measure
when `0 ≤ a ≤ (3/4) mult w`. -/
private theorem smallRadius_infinite_rpow_integrable (w : InfinitePlace F) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a ≤ 3 / 4 * (w.mult : ℝ)) :
    Integrable (fun t : w.Completion ↦ ((1 + ‖t‖) ^ 4)⁻¹ * ‖t‖ ^ (-a))
      (infiniteLocalAdditiveTamagawaMeasure F w) := by
  let : BorelSpace w.Completion := ⟨rfl⟩
  by_cases hw : w.IsReal
  · let e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    let j := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let m := j.symm.toHomeomorph.toMeasurableEquiv
    have hμ : infiniteLocalAdditiveTamagawaMeasure F w = (volume : Measure ℝ).map m :=
      dite_eq_left hw
    have hnorm (t : ℝ) : ‖m t‖ = ‖t‖ := by
      change ‖j.symm t‖ = ‖t‖
      rw [← dist_zero_right, ← dist_zero_right t, ← j.symm.dist_eq t 0,
        show j.symm 0 = 0 from map_zero e.symm]
    have hmult : (w.mult : ℝ) = 1 := by rw [InfinitePlace.mult, ite_eq_left hw]; norm_num
    have h := smallRadius_rpow_integrable_model (volume : Measure ℝ) (by simp) (by simp) ha0
      (show a < (Module.finrank ℝ ℝ : ℝ) by rw [Module.finrank_self, Nat.cast_one]; linarith)
    rw [hμ, integrable_map_equiv m]
    exact h.congr (ae_of_all _ fun t ↦ by simp only [Function.comp_apply, hnorm])
  · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
    let j := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc
    let m := j.symm.toHomeomorph.toMeasurableEquiv
    have hμ : infiniteLocalAdditiveTamagawaMeasure F w = (2 • (volume : Measure ℂ)).map m :=
      dite_eq_right hw
    have hnorm (t : ℂ) : ‖m t‖ = ‖t‖ := by
      change ‖j.symm t‖ = ‖t‖
      rw [← dist_zero_right, ← dist_zero_right t, ← j.symm.dist_eq t 0,
        show j.symm 0 = 0 from map_zero e.symm]
    have hmult : (w.mult : ℝ) = 2 := by rw [InfinitePlace.mult, ite_eq_right hw]; norm_num
    have h := smallRadius_rpow_integrable_model (volume : Measure ℂ)
      (by simp [Complex.finrank_real_complex]) (by simp [Complex.finrank_real_complex]) ha0
      (show a < (Module.finrank ℝ ℂ : ℝ) by
        rw [Complex.finrank_real_complex]; push_cast; linarith)
    rw [hμ, integrable_map_equiv m, two_smul]
    exact (h.add_measure h).congr (ae_of_all _ fun t ↦ by simp only [Function.comp_apply, hnorm])

local notation "μ𝔭(" v ")" => finiteLocalMultiplicativeTamagawaMeasure F v
local notation "ν𝔭(" v ")" => finiteLocalAdditiveTamagawaMeasure F v

/-- Copy of the private `finiteLocal_units_integrable_iff` of `AppB_AnalyticNT/Sec4b.lean`.
Multiplicative integrability on the units is additive integrability against the inverse norm. -/
private theorem smallRadius_units_integrable_iff (v : V) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : v.adicCompletion F → E) :
    Integrable (fun u : (v.adicCompletion F)ˣ ↦ g u.val) μ𝔭(v) ↔
      Integrable (fun y ↦ ‖y‖⁻¹ • g y) ν𝔭(v) := by
  let K := v.adicCompletion F
  let : BorelSpace K := ⟨rfl⟩
  let : BorelSpace Kˣ := ⟨rfl⟩
  have hval := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  let c : ENNReal := (↑v.asIdeal.absNorm / (↑v.asIdeal.absNorm - 1) : ENNReal)
  let d : K → ENNReal := fun x ↦ (↑‖x‖₊ : ENNReal)⁻¹
  have hd : Measurable d := by fun_prop
  have hdlt : ∀ᵐ y ∂(ν𝔭(v).restrict (range (Units.val : Kˣ → K))), d y < ⊤ := by
    refine ae_restrict_of_forall_mem hval.measurableSet_range fun y ⟨u, hu⟩ ↦ ?_
    exact ENNReal.inv_lt_top.mpr (by simp [← hu])
  have hdy (y : K) : (d y).toReal = ‖y‖⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal, coe_nnNorm]
  have hq : (1 : ENNReal) < v.asIdeal.absNorm := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hc0 : c ≠ 0 :=
    (ENNReal.div_pos (zero_lt_one.trans hq).ne'
      (ENNReal.sub_ne_top (ENNReal.natCast_ne_top _))).ne'
  have hct : c ≠ ⊤ :=
    (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (tsub_pos_of_lt hq).ne').ne
  have hsupp : support (fun y ↦ ‖y‖⁻¹ • g y) ⊆ range (Units.val : Kˣ → K) := by
    intro y hy
    have : y ≠ 0 := by rintro rfl; simp at hy
    exact ⟨Units.mk0 y this, rfl⟩
  rw [finiteLocalMultiplicativeTamagawaMeasure_eq_withDensity]
  rw [integrable_smul_measure hc0 hct, show (fun u : Kˣ ↦ g u.val) = g ∘ Units.val from rfl,
    ← hval.integrable_map_iff (g := g), hval.map_comap,
    restrict_withDensity hval.measurableSet_range,
    integrable_withDensity_iff_integrable_smul' hd hdlt,
    ← integrableOn_iff_integrable_of_support_subset hsupp]
  simp_rw [hdy]
  rfl

/-- The local zeta integrand of a finite-place test at a positive real exponent, written
additively, as in the private `finiteLog_integrable_mul_test` of `AppB_AnalyticNT/Sec4b.lean`. -/
private theorem smallRadius_finite_zeta_integrable (v : V)
    (g : SchwartzBruhat (Multiplicative (v.adicCompletion F))) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y : v.adicCompletion F ↦
      ‖y‖⁻¹ • (‖g (Multiplicative.ofAdd y)‖ * ‖y‖ ^ σ)) ν𝔭(v) := by
  let K := v.adicCompletion F
  refine (smallRadius_units_integrable_iff v
    (fun y : K ↦ ‖g (Multiplicative.ofAdd y)‖ * ‖y‖ ^ σ)).mp ?_
  have hz := finiteLocalIdelicZetaIntegral_integrable v g 1 (s := (σ : ℂ)) (by simpa using hσ)
  refine hz.norm.congr (ae_of_all _ fun u ↦ ?_)
  change ‖g (Multiplicative.ofAdd u.val) * _‖ = ‖g (Multiplicative.ofAdd u.val)‖ * ‖u.val‖ ^ σ
  rw [norm_mul]
  congr 1
  change ‖((1 : PontryaginDual Kˣ) u : ℂ) *
    ((((Units.map (nnNormHom : K →*₀ ℝ≥0).toMonoidHom u : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℂ) ^ (σ : ℂ)‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)),
    Complex.ofReal_re]
  rfl

/-- At a finite place, `1{‖t‖ ≤ ρ} ‖t‖^{-b}` is integrable for additive Tamagawa measure when
`0 ≤ b < 1`: Tate's local zeta integral of a ball indicator converges at `s = 1 - b > 0`. -/
private theorem smallRadius_finite_rpow_integrable (v : S) {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1)
    (ρ : ℝ) :
    Integrable (fun t : v.val.adicCompletion F ↦
      {c : v.val.adicCompletion F | ‖c‖ ≤ ρ}.indicator (fun _ ↦ (1 : ℝ)) t * ‖t‖ ^ (-b))
      ν𝔭(v.val) := by
  let K := v.val.adicCompletion F
  let : ProperSpace K := properSpace_adicCompletion v.val
  let : BorelSpace K := ⟨rfl⟩
  let : (finiteLocalAdditiveTamagawaMeasure F v.val).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v.val
  let s : Set K := {c : K | ‖c‖ ≤ ρ}
  have hs : MeasurableSet s := measurableSet_le continuous_norm.measurable measurable_const
  have hsfin : ν𝔭(v.val) s ≠ ⊤ := by
    have : s = Metric.closedBall 0 ρ := by ext c; simp [s]
    rw [this]
    exact (isCompact_closedBall 0 ρ).measure_lt_top.ne
  have hon : IntegrableOn (fun t : K ↦ ‖t‖ ^ (-b)) s ν𝔭(v.val) := by
    rcases hb0.eq_or_lt with h0 | hpos
    · subst h0
      simp only [neg_zero, Real.rpow_zero]
      exact integrableOn_const hsfin
    · obtain ⟨g, hg⟩ := smallRadius_finite_ball_test v 0 (|ρ| + 1)
      have hI := smallRadius_finite_zeta_integrable v.val g (σ := 1 - b) (by linarith)
      refine hI.integrableOn.congr_fun (fun t ht ↦ ?_) hs
      have ht' : ‖t‖ ≤ ρ := ht
      have hgt : ‖g (Multiplicative.ofAdd t)‖ = 1 := by
        rw [hg, sub_zero, ite_eq_left (by linarith [le_abs_self ρ])]
        exact norm_one
      show ‖t‖⁻¹ • (‖g (Multiplicative.ofAdd t)‖ * ‖t‖ ^ (1 - b)) = ‖t‖ ^ (-b)
      rw [hgt, one_mul, smul_eq_mul]
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [norm_zero, Real.zero_rpow (neg_ne_zero.mpr hpos.ne'), inv_zero, zero_mul]
      · have hpos' : 0 < ‖t‖ := norm_pos_iff.mpr ht0
        rw [Real.rpow_sub hpos', Real.rpow_one, Real.rpow_neg hpos'.le, ← mul_div_assoc,
          inv_mul_cancel₀ hpos'.ne', one_div]
  refine ((integrable_indicator_iff hs).mpr hon).congr (ae_of_all _ fun t ↦ ?_)
  change s.indicator (fun t ↦ ‖t‖ ^ (-b)) t = s.indicator (fun _ ↦ (1 : ℝ)) t * ‖t‖ ^ (-b)
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht, indicator_of_mem ht, one_mul]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]

/-- The product weight times a product of local negative powers `‖x_w‖^{-a_w} ‖x_v‖^{-b_v}`
is integrable when `0 ≤ a_w ≤ (3/4) mult w` and `0 ≤ b_v ≤ 3/4`. -/
private theorem smallRadius_weighted_integrable (ρ : ℝ) (a : InfinitePlace F → ℝ) (b : S → ℝ)
    (ha : ∀ w, 0 ≤ a w ∧ a w ≤ 3 / 4 * (w.mult : ℝ)) (hb : ∀ v, 0 ≤ b v ∧ b v ≤ 3 / 4) :
    Integrable (fun x : Eₛ ↦ smallRadiusWeight ρ x *
      ((∏ w : InfinitePlace F, ‖x.1 w‖ ^ (-a w)) * ∏ v : S, ‖x.2 v‖ ^ (-b v))) νₛ := by
  classical
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let (w : InfinitePlace F) : BorelSpace w.Completion := ⟨rfl⟩
  let (v : S) : BorelSpace (v.val.adicCompletion F) := ⟨rfl⟩
  let (w : InfinitePlace F) : (infiniteLocalAdditiveTamagawaMeasure F w).IsAddHaarMeasure :=
    infiniteLocalAdditiveTamagawaMeasure_haar F w
  let (v : S) : (finiteLocalAdditiveTamagawaMeasure F v.val).IsAddHaarMeasure :=
    finiteLocalAdditiveTamagawaMeasure_isAddHaar F v.val
  let (w : InfinitePlace F) : SigmaFinite (infiniteLocalAdditiveTamagawaMeasure F w) :=
    smallRadius_infinite_sigmaFinite w
  have hinf (w : InfinitePlace F) :=
    smallRadius_infinite_rpow_integrable (F := F) w (ha w).1 (ha w).2
  have hfin (v : S) :=
    smallRadius_finite_rpow_integrable v (hb v).1 (by linarith [(hb v).2]) ρ
  have hprod := (Integrable.fintype_prod_dep hinf).mul_prod (Integrable.fintype_prod_dep hfin)
  change Integrable _ ((Measure.pi (infiniteLocalAdditiveTamagawaMeasure F)).prod
    (Measure.pi fun v : S ↦ finiteLocalAdditiveTamagawaMeasure F v.val))
  refine hprod.congr (ae_of_all _ fun x ↦ ?_)
  simp only [smallRadiusWeight, Finset.prod_mul_distrib]
  ring

/-- `Λ(x) = Σ_w mult_w ‖x_w‖^{-1/2} + Σ_v ‖x_v‖^{-1/2}`. -/
private def smallRadiusInvSqrt (x : Eₛ) : ℝ :=
  (∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.sqrt ‖x.1 w‖)⁻¹) +
    ∑ v : S, (Real.sqrt ‖x.2 v‖)⁻¹

private theorem smallRadiusInvSqrt_nonneg (x : Eₛ) : 0 ≤ smallRadiusInvSqrt (F := F) (S := S) x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private theorem smallRadius_invSqrt_integrable (ρ : ℝ) :
    Integrable (fun x : Eₛ ↦ smallRadiusWeight ρ x * smallRadiusInvSqrt x) νₛ := by
  classical
  have hrw (t : ℝ) (ht : 0 ≤ t) : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht]
  have hw (u : InfinitePlace F) :
      Integrable (fun x : Eₛ ↦ smallRadiusWeight ρ x * (Real.sqrt ‖x.1 u‖)⁻¹) νₛ := by
    refine (smallRadius_weighted_integrable ρ (fun w ↦ if w = u then 1 / 2 else 0) (fun _ ↦ 0)
      (fun w ↦ ?_) (fun _ ↦ ⟨le_rfl, by norm_num⟩)).congr (ae_of_all _ fun x ↦ ?_)
    · have hm : (1 : ℝ) ≤ w.mult := by rw [InfinitePlace.mult]; split_ifs <;> norm_num
      split_ifs <;> constructor <;> linarith
    · simp only [neg_zero, Real.rpow_zero, Finset.prod_const_one, mul_one]
      rw [Finset.prod_eq_single u, ite_eq_left rfl, hrw _ (norm_nonneg _)]
      · intro w _ hw
        simp [hw]
      · simp
  have hv (u : S) :
      Integrable (fun x : Eₛ ↦ smallRadiusWeight ρ x * (Real.sqrt ‖x.2 u‖)⁻¹) νₛ := by
    refine (smallRadius_weighted_integrable ρ (fun _ ↦ 0) (fun v ↦ if v = u then 1 / 2 else 0)
      (fun _ ↦ ⟨le_rfl, by positivity⟩) (fun v ↦ ?_)).congr (ae_of_all _ fun x ↦ ?_)
    · split_ifs <;> constructor <;> norm_num
    · simp only [neg_zero, Real.rpow_zero, Finset.prod_const_one, one_mul]
      rw [Finset.prod_eq_single u, ite_eq_left rfl, hrw _ (norm_nonneg _)]
      · intro v _ hv
        simp [hv]
      · simp
  have hsw : Integrable (fun x : Eₛ ↦ ∑ w : InfinitePlace F,
      (w.mult : ℝ) * (smallRadiusWeight ρ x * (Real.sqrt ‖x.1 w‖)⁻¹)) νₛ :=
    integrable_finsetSum _ fun w _ ↦ (hw w).const_mul (w.mult : ℝ)
  have hsv : Integrable (fun x : Eₛ ↦ ∑ v : S,
      smallRadiusWeight ρ x * (Real.sqrt ‖x.2 v‖)⁻¹) νₛ :=
    integrable_finsetSum _ fun v _ ↦ hv v
  have h := hsw.add hsv
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [smallRadiusInvSqrt, mul_add, Finset.mul_sum, Pi.add_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The negative power of the S-modulus as a product of local negative powers. -/
private theorem smallRadius_modS_rpow (x : Eₛ) (σ : ℝ) :
    modS(x) ^ (-σ) = (∏ w : InfinitePlace F, ‖x.1 w‖ ^ (-(σ * w.mult))) *
      ∏ v : S, ‖x.2 v‖ ^ (-σ) := by
  change ((∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) * ∏ v : S, ‖x.2 v‖) ^ (-σ) = _
  rw [Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
    ← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity),
    ← Real.finsetProd_rpow _ _ (fun _ _ ↦ norm_nonneg _)]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Real.rpow_natCast_mul (norm_nonneg _)]
  congr 1
  ring

private theorem smallRadius_modS_rpow_integrable (ρ : ℝ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 3 / 4) :
    Integrable (fun x : Eₛ ↦ smallRadiusWeight ρ x * modS(x) ^ (-σ)) νₛ := by
  refine (smallRadius_weighted_integrable ρ (fun w ↦ σ * w.mult) (fun _ ↦ σ)
    (fun w ↦ ⟨mul_nonneg hσ0 (Nat.cast_nonneg _), mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)⟩)
    (fun _ ↦ ⟨hσ0, hσ⟩)).congr (ae_of_all _ fun x ↦ ?_)
  exact congrArg (smallRadiusWeight ρ x * ·) (smallRadius_modS_rpow x σ).symm

/-! ### The head weight `ℓ_R` -/

/-- `ℓ_R(a) = max(0, log R - log a)`, the weight of the sharp mass on its band. -/
private def smallRadiusLog (R a : ℝ) : ℝ := max 0 (Real.log R - Real.log a)

private theorem smallRadiusLog_nonneg (R a : ℝ) : 0 ≤ smallRadiusLog R a := le_max_left _ _

private theorem smallRadiusLog_le_quarter {R a : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (ha : 0 ≤ a) :
    smallRadiusLog R a ≤ 4 * a ^ (-(1 / 4 : ℝ)) := by
  rcases ha.eq_or_lt with rfl | hpos
  · rw [smallRadiusLog, Real.log_zero, sub_zero, max_eq_left (Real.log_nonpos hR.le hR1),
      Real.zero_rpow (show (-(1 / 4 : ℝ)) ≠ 0 by norm_num), mul_zero]
  · apply max_le (mul_nonneg (by norm_num) (Real.rpow_nonneg ha _))
    have h1 : Real.log R ≤ 0 := Real.log_nonpos hR.le hR1
    have h2 : -Real.log a ≤ (a⁻¹) ^ (1 / 4 : ℝ) / (1 / 4) := by
      rw [← Real.log_inv]
      exact Real.log_le_rpow_div (inv_nonneg.mpr ha) (by norm_num)
    rw [Real.inv_rpow ha, ← Real.rpow_neg ha] at h2
    have e : a ^ (-(1 / 4 : ℝ)) / (1 / 4) = 4 * a ^ (-(1 / 4 : ℝ)) := by ring
    linarith

private theorem smallRadiusLog_le_threeQuarter {R a : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (ha : 0 ≤ a) : smallRadiusLog R a ≤ 4 / 3 * R ^ (3 / 4 : ℝ) * a ^ (-(3 / 4 : ℝ)) := by
  rcases ha.eq_or_lt with rfl | hpos
  · rw [smallRadiusLog, Real.log_zero, sub_zero, max_eq_left (Real.log_nonpos hR.le hR1),
      Real.zero_rpow (show (-(3 / 4 : ℝ)) ≠ 0 by norm_num), mul_zero]
  · apply max_le (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg ha _))
    have h := Real.log_le_rpow_div (div_pos hR hpos).le (show (0 : ℝ) < 3 / 4 by norm_num)
    rw [Real.log_div hR.ne' hpos.ne', Real.div_rpow hR.le hpos.le] at h
    have e : R ^ (3 / 4 : ℝ) / a ^ (3 / 4 : ℝ) / (3 / 4) =
        4 / 3 * R ^ (3 / 4 : ℝ) * a ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg hpos.le]; ring
    linarith

private theorem smallRadiusLog_sub_le (R a b : ℝ) :
    |smallRadiusLog R a - smallRadiusLog R b| ≤ |Real.log a - Real.log b| := by
  have h := abs_max_sub_max_le_abs (Real.log R - Real.log a) (Real.log R - Real.log b) 0
  simp only [smallRadiusLog]
  rw [max_comm 0, max_comm 0]
  calc _ ≤ |(Real.log R - Real.log a) - (Real.log R - Real.log b)| := h
    _ = |Real.log a - Real.log b| := by
      rw [show (Real.log R - Real.log a) - (Real.log R - Real.log b) =
        -(Real.log a - Real.log b) by ring, abs_neg]

/-- `|log a - log b| ≤ 3 √s (a^{-1/2} + b^{-1/2})` when `|a - b| ≤ s`. -/
private theorem smallRadius_abs_log_sub_le {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : |a - b| ≤ s) :
    |Real.log a - Real.log b| ≤ 3 * Real.sqrt s * ((Real.sqrt a)⁻¹ + (Real.sqrt b)⁻¹) := by
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → b ≤ a → a - b ≤ s →
      Real.log a - Real.log b ≤ 3 * Real.sqrt s * (Real.sqrt b)⁻¹ := by
    intro a b ha hb hba hs
    have hs0 : 0 ≤ s := (sub_nonneg.mpr hba).trans hs
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    rw [← Real.log_div ha.ne' hb.ne']
    rcases le_or_gt s b with hsb' | hsb'
    · have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
      have h2 : a / b - 1 ≤ s / b := by
        rw [div_sub_one hb.ne']
        exact div_le_div_of_nonneg_right hs hb.le
      have h3 : s / b ≤ Real.sqrt s * (Real.sqrt b)⁻¹ := by
        have hq : Real.sqrt s / Real.sqrt b ≤ 1 :=
          (div_le_one hsb).mpr (Real.sqrt_le_sqrt hsb')
        have hq0 : 0 ≤ Real.sqrt s / Real.sqrt b := by positivity
        have he : s / b = (Real.sqrt s / Real.sqrt b) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hs0, Real.sq_sqrt hb.le]
        rw [he, ← div_eq_mul_inv]
        nlinarith
      have h4 : 0 ≤ Real.sqrt s * (Real.sqrt b)⁻¹ := by positivity
      linarith
    · have h1 : Real.log (a / b) ≤ 2 * Real.sqrt (a / b) := by
        have h := Real.log_le_rpow_div (div_pos ha hb).le (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← Real.sqrt_eq_rpow] at h
        linarith
      have ha2 : a ≤ 2 * s := by linarith
      have h2 : Real.sqrt (a / b) ≤ Real.sqrt 2 * Real.sqrt s * (Real.sqrt b)⁻¹ := by
        rw [Real.sqrt_div' a hb.le, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha2) (by positivity)
      have h3 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h4 : 0 ≤ Real.sqrt s * (Real.sqrt b)⁻¹ := by positivity
      nlinarith
  rcases le_total b a with hba | hab'
  · have hs : a - b ≤ s := by rwa [abs_of_nonneg (sub_nonneg.mpr hba)] at hab
    calc |Real.log a - Real.log b| = Real.log a - Real.log b :=
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba))
      _ ≤ 3 * Real.sqrt s * (Real.sqrt b)⁻¹ := key ha hb hba hs
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (inv_nonneg.mpr (Real.sqrt_nonneg a))) (by positivity)
  · have hs : b - a ≤ s := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab')] at hab
    calc |Real.log a - Real.log b| = Real.log b - Real.log a := by
          rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab'))
      _ ≤ 3 * Real.sqrt s * (Real.sqrt a)⁻¹ := key hb ha hab' hs
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg b))) (by positivity)

/-- The logarithm of the S-modulus is the weighted sum of the local logarithms, so its
difference at two points with nonzero coordinates is bounded by the local differences. -/
private theorem smallRadius_log_modS_sub (x z : Eₛ) (hx1 : ∀ w, x.1 w ≠ 0)
    (hx2 : ∀ v, x.2 v ≠ 0) (hz1 : ∀ w, z.1 w ≠ 0) (hz2 : ∀ v, z.2 v ≠ 0) :
    |Real.log (modS(z)) - Real.log (modS(x))| ≤
      (∑ w : InfinitePlace F, (w.mult : ℝ) * |Real.log ‖z.1 w‖ - Real.log ‖x.1 w‖|) +
        ∑ v : S, |Real.log ‖z.2 v‖ - Real.log ‖x.2 v‖| := by
  have hlog (p : Eₛ) (h1 : ∀ w, p.1 w ≠ 0) (h2 : ∀ v, p.2 v ≠ 0) :
      Real.log (modS(p)) = (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log ‖p.1 w‖) +
        ∑ v : S, Real.log ‖p.2 v‖ := by
    change Real.log ((∏ w : InfinitePlace F, ‖p.1 w‖ ^ w.mult) * ∏ v : S, ‖p.2 v‖) = _
    have hA : (∏ w : InfinitePlace F, ‖p.1 w‖ ^ w.mult) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (h1 w))
    have hB : (∏ v : S, ‖p.2 v‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ norm_ne_zero_iff.mpr (h2 v)
    rw [Real.log_mul hA hB, Real.log_prod (fun w _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (h1 w))),
      Real.log_prod (fun v _ ↦ norm_ne_zero_iff.mpr (h2 v))]
    simp only [Real.log_pow]
  rw [hlog z hz1 hz2, hlog x hx1 hx2]
  have e : ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log ‖z.1 w‖) + ∑ v : S, Real.log ‖z.2 v‖) -
      ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log ‖x.1 w‖) + ∑ v : S, Real.log ‖x.2 v‖) =
      (∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log ‖z.1 w‖ - Real.log ‖x.1 w‖)) +
        ∑ v : S, (Real.log ‖z.2 v‖ - Real.log ‖x.2 v‖) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun w _ ↦ ?_)) (Finset.abs_sum_le_sum_abs _ _))
  rw [abs_mul, Nat.abs_cast]

/-- The logarithm of the S-modulus has a square-root modulus of continuity weighted by `Λ`. -/
private theorem smallRadius_log_modS_bound (x z : Eₛ) (hx1 : ∀ w, x.1 w ≠ 0)
    (hx2 : ∀ v, x.2 v ≠ 0) (hz1 : ∀ w, z.1 w ≠ 0) (hz2 : ∀ v, z.2 v ≠ 0) {s : ℝ}
    (hs : ‖z - x‖ ≤ s) :
    |Real.log (modS(z)) - Real.log (modS(x))| ≤
      3 * Real.sqrt s * (smallRadiusInvSqrt z + smallRadiusInvSqrt x) := by
  refine (smallRadius_log_modS_sub x z hx1 hx2 hz1 hz2).trans ?_
  have hcw (w : InfinitePlace F) : |Real.log ‖z.1 w‖ - Real.log ‖x.1 w‖| ≤
      3 * Real.sqrt s * ((Real.sqrt ‖z.1 w‖)⁻¹ + (Real.sqrt ‖x.1 w‖)⁻¹) := by
    refine smallRadius_abs_log_sub_le (norm_pos_iff.mpr (hz1 w)) (norm_pos_iff.mpr (hx1 w)) ?_
    refine (abs_norm_sub_norm_le _ _).trans ?_
    calc ‖z.1 w - x.1 w‖ = ‖(z - x).1 w‖ := rfl
      _ ≤ ‖z - x‖ := (norm_le_pi_norm ((z - x).1 : A∞) w).trans (norm_fst_le (z - x))
      _ ≤ s := hs
  have hcv (v : S) : |Real.log ‖z.2 v‖ - Real.log ‖x.2 v‖| ≤
      3 * Real.sqrt s * ((Real.sqrt ‖z.2 v‖)⁻¹ + (Real.sqrt ‖x.2 v‖)⁻¹) := by
    refine smallRadius_abs_log_sub_le (norm_pos_iff.mpr (hz2 v)) (norm_pos_iff.mpr (hx2 v)) ?_
    refine (abs_norm_sub_norm_le _ _).trans ?_
    calc ‖z.2 v - x.2 v‖ = ‖(z - x).2 v‖ := rfl
      _ ≤ ‖z - x‖ := (norm_le_pi_norm (z - x).2 v).trans (norm_snd_le (z - x))
      _ ≤ s := hs
  calc _ ≤ (∑ w : InfinitePlace F, (w.mult : ℝ) *
        (3 * Real.sqrt s * ((Real.sqrt ‖z.1 w‖)⁻¹ + (Real.sqrt ‖x.1 w‖)⁻¹))) +
        ∑ v : S, 3 * Real.sqrt s * ((Real.sqrt ‖z.2 v‖)⁻¹ + (Real.sqrt ‖x.2 v‖)⁻¹) :=
      add_le_add (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hcw w) (Nat.cast_nonneg _))
        (Finset.sum_le_sum fun v _ ↦ hcv v)
    _ = _ := by
      simp only [smallRadiusInvSqrt]
      rw [show ∀ (a b c d : ℝ), 3 * Real.sqrt s * ((a + b) + (c + d)) =
          (3 * Real.sqrt s * a + 3 * Real.sqrt s * c) + (3 * Real.sqrt s * b + 3 * Real.sqrt s * d)
          from fun a b c d ↦ by ring]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### The head amplitude -/

/-- The head amplitude `G(x) ℓ_R(modS(x))`, `G` the Fourier transform of the translated test at
the unit `1`. -/
private def smallRadiusHead (f : BruhatCompactSupport Iₛ) (R : ℝ) (x : Aₛ) : ℂ :=
  fourierₛ (sLocalTraceEta f 1) x * (smallRadiusLog R (modS(x)) : ℂ)

/-- Paper: (12.4.1.23)–(12.4.1.24), p. 518. Every sharp mass is a Fourier coefficient of the
head amplitude at the frequency `ξ⁻¹ - 1`.
Deviation: This is the mirror image, on the band `{modS ≤ R}`, of the private
`sLocalTrace_tail_coefficient` of `Ch12_TraceGeometric/Sec4.lean`, which treats `{modS > R}`. -/
private theorem smallRadius_head_coefficient (f : BruhatCompactSupport Iₛ) (ξ : Hₛ) {R : ℝ}
    (hR : 0 < R) :
    sLocalTraceSharpMass f ξ R = (volume₁ : ℂ) *
      ∫ x, smallRadiusHead f R x * (ψₛ (x * ((ξ⁻¹).val.val - 1)) : ℂ) ∂νₛ := by
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  have hm : Continuous fun w : Aₛ ↦ modS(w) :=
    (continuous_finsetProd _ fun w _ ↦ (((continuous_apply w).comp continuous_fst).norm.pow _)).mul
      (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)
  have hband : MeasurableSet (band(R)) := (isClosed_le hm continuous_const).measurableSet
  have hfull : ∀ᵐ w ∂νₛ, w ∈ range (Units.val : Iₛ → Aₛ) :=
    measure_eq_zero_iff_ae_notMem.mp sLocalTrace_nonunits_null |>.mono fun _ h ↦ not_not.mp h
  have hU : (νₛ).restrict (range (Units.val : Iₛ → Aₛ)) = νₛ :=
    Measure.restrict_eq_self_of_ae_mem hfull
  rw [sLocalTraceSharpMass, ← Measure.restrict_restrict hband, hU]
  congr 1
  rw [← smallRadius_integral_dilate_unit ξ
      (fun x ↦ smallRadiusHead f R x * (ψₛ (x * ((ξ⁻¹).val.val - 1)) : ℂ)),
    ← integral_indicator hband]
  refine integral_congr_ae (hfull.mono fun w hw ↦ ?_)
  obtain ⟨u, rfl⟩ := hw
  have hpos : 0 < modS(u.val) := by
    have hn : normS(u) = modS(u.val) := by simp [sIdeleNorm, Units.coe_prod]
    exact hn ▸ NNReal.coe_pos.mpr (Units.zero_lt (sIdeleNorm F S u))
  dsimp only [smallRadiusHead]
  rw [smallRadius_modulus_invariant, show ξ.val.val * u.val * ((ξ⁻¹).val.val - 1) =
      (1 - ξ.val.val) * u.val by
    change ξ.val.val * u.val * ((ξ.val⁻¹).val - 1) = _
    rw [mul_sub, mul_one, show ξ.val.val * u.val * (ξ.val⁻¹).val =
        (ξ.val.val * (ξ.val⁻¹).val) * u.val by ring, Units.mul_inv, one_mul, sub_mul, one_mul]]
  by_cases hh : u.val ∈ band(R)
  · have hle : modS(u.val) ≤ R := hh
    rw [indicator_of_mem hh, smallRadius_fourier_affine, smallRadiusLog,
      max_eq_right (sub_nonneg.mpr (Real.log_le_log hpos hle))]
    ring
  · have hlt : R < modS(u.val) := lt_of_not_ge hh
    rw [indicator_of_notMem hh, smallRadiusLog,
      max_eq_left (sub_nonpos.mpr (Real.log_le_log hR hlt.le))]
    simp

/-- For `0 < R ≤ 1` the head amplitude is integrable with `L¹` norm `O(R^{3/4})`, and its `L¹`
modulus of continuity is `O(‖h‖^{1/2})` uniformly in `R`. -/
private theorem smallRadius_head_bounds (f : BruhatCompactSupport Iₛ) :
    ∃ A ≥ 0, ∀ R : ℝ, 0 < R → R ≤ 1 →
      Integrable (fun x : Eₛ ↦ smallRadiusHead f R x) νₛ ∧
      (∫ x : Eₛ, ‖smallRadiusHead f R x‖ ∂νₛ) ≤ A * R ^ (3 / 4 : ℝ) ∧
      ∀ h : Eₛ, ‖h‖ ≤ 1 →
        (∫ x : Eₛ, ‖smallRadiusHead f R (x + h) - smallRadiusHead f R x‖ ∂νₛ) ≤
          A * Real.sqrt ‖h‖ := by
  classical
  let : BorelSpace Eₛ := sAdeleRing_borelSpace
  let : (νₛ).IsAddHaarMeasure := sLocalTrace_additiveHaar
  let χ : Multiplicative Eₛ →ₜ* Circle :=
    (sAdditiveTamagawaMeasure_selfDual F S).choose (Multiplicative.ofAdd (1 : Aₛ))
  have hχ (x : Eₛ) : χ (Multiplicative.ofAdd x) = ψₛ x := by
    exact ((sAdditiveTamagawaMeasure_selfDual F S).choose_spec.1 1 x).trans
      (congrArg ψₛ (one_mul _))
  have he : (fun x : Eₛ ↦ χ (Multiplicative.ofAdd x)) = ψₛ := funext hχ
  obtain ⟨η, hη⟩ := SLocalTraceEta.eta_test f (1 : Hₛ)
  let s := sAdeleSchwartzFourier η
  let G (x : Eₛ) : ℂ := fourierₛ (sLocalTraceEta f 1) x
  have hg (x : Eₛ) : G x = s (Multiplicative.ofAdd x) := by
    change _ = fourierₛ (fun y ↦ η (Multiplicative.ofAdd y)) x
    rw [funext hη]
  have hGc : Continuous G :=
    ((schwartzBruhat_continuous s).comp continuous_ofAdd).congr fun x ↦ (hg x).symm
  have hc : Continuous (sLocalTraceEta f 1 : Eₛ → ℂ) :=
    ((schwartzBruhat_continuous η).comp continuous_ofAdd).congr hη
  obtain ⟨K, hK, hLip⟩ := smallRadius_fourier_lipschitz (E := Eₛ) νₛ χ _
    hc (smallRadius_eta_compact f 1)
  rw [he] at hLip
  obtain ⟨C, ρ, hC, hdec⟩ := smallRadius_fourier_decay_bound f
  have hG2 (x : Eₛ) : Real.sqrt ‖G x‖ ≤ Real.sqrt C * smallRadiusWeight ρ x := by
    calc Real.sqrt ‖G x‖ ≤ Real.sqrt (C * smallRadiusWeight ρ x ^ 2) :=
          Real.sqrt_le_sqrt (hdec x)
      _ = Real.sqrt C * smallRadiusWeight ρ x := by
          rw [Real.sqrt_mul hC, Real.sqrt_sq (smallRadiusWeight_nonneg ρ x)]
  have hG3 (x : Eₛ) : ‖G x‖ ≤ C * smallRadiusWeight ρ x := by
    refine (hdec x).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have h0 := smallRadiusWeight_nonneg ρ x
    have h1 := smallRadiusWeight_le_one ρ x
    nlinarith
  let m (x : Eₛ) : ℝ := modS(x)
  have hm : Continuous m :=
    (continuous_finsetProd _ fun w _ ↦ (((continuous_apply w).comp continuous_fst).norm.pow _)).mul
      (continuous_finsetProd _ fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm)
  have hm0 (x : Eₛ) : 0 ≤ m x := mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hheadm (R : ℝ) : Measurable (fun x : Eₛ ↦ smallRadiusHead f R x) := by
    change Measurable (fun x : Eₛ ↦ G x * ((max 0 (Real.log R - Real.log (m x)) : ℝ) : ℂ))
    exact hGc.measurable.mul (Complex.measurable_ofReal.comp
      (measurable_const.max (measurable_const.sub (Real.measurable_log.comp hm.measurable))))
  let T : ℝ := 16 ^ Fintype.card (InfinitePlace F)
  have hT : 0 ≤ T := by positivity
  let P (x : Eₛ) : ℝ := smallRadiusWeight ρ x
  let P' (x : Eₛ) : ℝ := smallRadiusWeight (ρ + 1) x
  let Λ (x : Eₛ) : ℝ := smallRadiusInvSqrt x
  have hP0 (x : Eₛ) : 0 ≤ P x := smallRadiusWeight_nonneg ρ x
  have hP'0 (x : Eₛ) : 0 ≤ P' x := smallRadiusWeight_nonneg (ρ + 1) x
  have hΛ0 (x : Eₛ) : 0 ≤ Λ x := smallRadiusInvSqrt_nonneg x
  have hI3 : Integrable (fun x : Eₛ ↦ P x * m x ^ (-(3 / 4 : ℝ))) νₛ :=
    smallRadius_modS_rpow_integrable ρ (by norm_num) le_rfl
  have hI1 : Integrable (fun x : Eₛ ↦ P' x * m x ^ (-(1 / 4 : ℝ))) νₛ :=
    smallRadius_modS_rpow_integrable (ρ + 1) (by norm_num) (by norm_num)
  have hIΛ : Integrable (fun x : Eₛ ↦ P x * Λ x) νₛ := smallRadius_invSqrt_integrable ρ
  have hIΛ' : Integrable (fun x : Eₛ ↦ P' x * Λ x) νₛ := smallRadius_invSqrt_integrable (ρ + 1)
  let W₁ (z : Eₛ) : ℝ := 4 * Real.sqrt K * Real.sqrt C * (1 + T) * (P' z * m z ^ (-(1 / 4 : ℝ))) +
    3 * C * T * (P' z * Λ z)
  let W₂ (x : Eₛ) : ℝ := 3 * C * (P x * Λ x)
  have hW₁ : Integrable W₁ νₛ := (hI1.const_mul _).add (hIΛ'.const_mul _)
  have hW₂ : Integrable W₂ νₛ := hIΛ.const_mul _
  have hW₁0 (z : Eₛ) : 0 ≤ W₁ z :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (by linarith))
      (mul_nonneg (hP'0 z) (Real.rpow_nonneg (hm0 z) _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hT) (mul_nonneg (hP'0 z) (hΛ0 z)))
  have hW₂0 (x : Eₛ) : 0 ≤ W₂ x :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (hP0 x) (hΛ0 x))
  let μ : Measure Eₛ := νₛ
  let : MeasurableAdd Eₛ := ⟨fun h ↦ (continuous_const.add continuous_id).measurable,
    fun h ↦ (continuous_id.add continuous_const).measurable⟩
  have hLeft : μ.IsAddLeftInvariant := show (νₛ).IsAddLeftInvariant from inferInstance
  let : μ.IsAddRightInvariant :=
    ⟨fun h ↦ by simpa only [add_comm] using hLeft.map_add_left_eq_self h⟩
  let A₁ : ℝ := C * (4 / 3) * ∫ x, P x * m x ^ (-(3 / 4 : ℝ)) ∂μ
  let A₂ : ℝ := (∫ x, W₁ x ∂μ) + ∫ x, W₂ x ∂μ
  have hA₁ : 0 ≤ A₁ := mul_nonneg (mul_nonneg hC (by norm_num))
    (integral_nonneg fun x ↦ mul_nonneg (hP0 x) (Real.rpow_nonneg (hm0 x) _))
  have hA₂ : 0 ≤ A₂ := add_nonneg (integral_nonneg hW₁0) (integral_nonneg hW₂0)
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, fun R hR hR1 ↦ ?_⟩
  -- The pointwise size bound.
  have hpt1 (x : Eₛ) : ‖smallRadiusHead f R x‖ ≤
      R ^ (3 / 4 : ℝ) * (C * (4 / 3) * (P x * m x ^ (-(3 / 4 : ℝ)))) := by
    change ‖G x * (smallRadiusLog R (m x) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (smallRadiusLog_nonneg _ _)]
    have hl := smallRadiusLog_le_threeQuarter hR hR1 (hm0 x)
    calc ‖G x‖ * smallRadiusLog R (m x)
        ≤ (C * P x) * (4 / 3 * R ^ (3 / 4 : ℝ) * m x ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul (hG3 x) hl (smallRadiusLog_nonneg _ _) (mul_nonneg hC (hP0 x))
      _ = _ := by ring
  have hmaj : Integrable (fun x : Eₛ ↦
      R ^ (3 / 4 : ℝ) * (C * (4 / 3) * (P x * m x ^ (-(3 / 4 : ℝ))))) μ :=
    (hI3.const_mul _).const_mul _
  have hint : Integrable (fun x : Eₛ ↦ smallRadiusHead f R x) μ :=
    hmaj.mono' (hheadm R).aestronglyMeasurable (ae_of_all _ hpt1)
  refine ⟨hint, ?_, fun y hy ↦ ?_⟩
  · calc (∫ x : Eₛ, ‖smallRadiusHead f R x‖ ∂μ)
        ≤ ∫ x : Eₛ, R ^ (3 / 4 : ℝ) * (C * (4 / 3) * (P x * m x ^ (-(3 / 4 : ℝ)))) ∂μ :=
          integral_mono hint.norm hmaj hpt1
      _ = R ^ (3 / 4 : ℝ) * A₁ := by rw [integral_const_mul, integral_const_mul]
      _ ≤ (A₁ + A₂) * R ^ (3 / 4 : ℝ) := by
          nlinarith [Real.rpow_nonneg hR.le (3 / 4 : ℝ)]
  -- The translation bound.
  have hU : ∀ᵐ x : Eₛ ∂μ, (x : Aₛ) ∈ range (Units.val : Iₛ → Aₛ) :=
    measure_eq_zero_iff_ae_notMem.mp sLocalTrace_nonunits_null |>.mono fun _ h ↦ not_not.mp h
  have hU' : ∀ᵐ x : Eₛ ∂μ, ((x + y : Eₛ) : Aₛ) ∈ range (Units.val : Iₛ → Aₛ) :=
    (measurePreserving_add_right μ y).quasiMeasurePreserving.ae hU
  have hpt : ∀ᵐ x : Eₛ ∂μ, ‖smallRadiusHead f R (x + y) - smallRadiusHead f R x‖ ≤
      Real.sqrt ‖y‖ * (W₁ (x + y) + W₂ x) := by
    filter_upwards [hU, hU'] with x hx hxy
    obtain ⟨u, hu⟩ := hx
    obtain ⟨u', hu'⟩ := hxy
    have hx1 (w : InfinitePlace F) : x.1 w ≠ 0 := by
      rw [← hu]
      exact ((u.isUnit.map (RingHom.fst _ _)).map (Pi.evalRingHom _ w)).ne_zero
    have hx2 (v : S) : x.2 v ≠ 0 := by
      rw [← hu]
      exact ((u.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero
    have hz1 (w : InfinitePlace F) : (x + y).1 w ≠ 0 := by
      rw [← hu']
      exact ((u'.isUnit.map (RingHom.fst _ _)).map (Pi.evalRingHom _ w)).ne_zero
    have hz2 (v : S) : (x + y).2 v ≠ 0 := by
      rw [← hu']
      exact ((u'.isUnit.map (RingHom.snd _ _)).map (Pi.evalRingHom _ v)).ne_zero
    have hmz : 0 < m (x + y) := by
      refine mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (norm_pos_iff.mpr (hz1 w)) _)
        (Finset.prod_pos fun v _ ↦ norm_pos_iff.mpr (hz2 v))
    change ‖G (x + y) * (smallRadiusLog R (m (x + y)) : ℂ) -
      G x * (smallRadiusLog R (m x) : ℂ)‖ ≤ _
    have hsplit : G (x + y) * (smallRadiusLog R (m (x + y)) : ℂ) -
        G x * (smallRadiusLog R (m x) : ℂ) =
        (G (x + y) - G x) * (smallRadiusLog R (m (x + y)) : ℂ) +
          G x * ((smallRadiusLog R (m (x + y)) - smallRadiusLog R (m x) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (smallRadiusLog_nonneg _ _), Real.norm_eq_abs]
    have hsy : 0 ≤ Real.sqrt ‖y‖ := Real.sqrt_nonneg _
    -- the variation of `G`
    have hA : ‖G (x + y) - G x‖ * smallRadiusLog R (m (x + y)) ≤ Real.sqrt ‖y‖ *
        (4 * Real.sqrt K * Real.sqrt C * (1 + T) * (P' (x + y) * m (x + y) ^ (-(1 / 4 : ℝ)))) := by
      have hl : ‖G (x + y) - G x‖ ≤ K * ‖y‖ := by
        have := hLip (x + y) x
        rwa [add_sub_cancel_left] at this
      have hsq := smallRadius_sqrt_difference (G (x + y)) (G x) K ‖y‖ hK hl
      have hb1 : Real.sqrt ‖G (x + y)‖ ≤ Real.sqrt C * P' (x + y) :=
        (hG2 _).trans (mul_le_mul_of_nonneg_left (smallRadiusWeight_mono (by linarith) _)
          (Real.sqrt_nonneg _))
      have hb2 : Real.sqrt ‖G x‖ ≤ Real.sqrt C * (T * P' (x + y)) :=
        (hG2 x).trans (mul_le_mul_of_nonneg_left (smallRadiusWeight_shift ρ x y hy)
          (Real.sqrt_nonneg _))
      have hlog := smallRadiusLog_le_quarter hR hR1 (hm0 (x + y))
      have hnn : 0 ≤ Real.sqrt K * Real.sqrt ‖y‖ *
          (Real.sqrt C * P' (x + y) + Real.sqrt C * (T * P' (x + y))) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hsy) (add_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (hP'0 _))
          (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hT (hP'0 _))))
      calc ‖G (x + y) - G x‖ * smallRadiusLog R (m (x + y))
          ≤ (Real.sqrt K * Real.sqrt ‖y‖ *
              (Real.sqrt C * P' (x + y) + Real.sqrt C * (T * P' (x + y)))) *
            (4 * m (x + y) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul (hsq.trans (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2)
              (mul_nonneg (Real.sqrt_nonneg _) hsy))) hlog (smallRadiusLog_nonneg _ _) hnn
        _ = _ := by ring
    -- the variation of the logarithm
    have hB : ‖G x‖ * |smallRadiusLog R (m (x + y)) - smallRadiusLog R (m x)| ≤
        Real.sqrt ‖y‖ * (3 * C * T * (P' (x + y) * Λ (x + y)) + 3 * C * (P x * Λ x)) := by
      have h1 := smallRadiusLog_sub_le R (m (x + y)) (m x)
      have h2 : |Real.log (m (x + y)) - Real.log (m x)| ≤
          3 * Real.sqrt ‖y‖ * (Λ (x + y) + Λ x) :=
        smallRadius_log_modS_bound x (x + y) hx1 hx2 hz1 hz2 (by rw [add_sub_cancel_left])
      have hGx : ‖G x‖ ≤ C * (T * P' (x + y)) :=
        (hG3 x).trans (mul_le_mul_of_nonneg_left (smallRadiusWeight_shift ρ x y hy) hC)
      calc ‖G x‖ * |smallRadiusLog R (m (x + y)) - smallRadiusLog R (m x)|
          ≤ ‖G x‖ * (3 * Real.sqrt ‖y‖ * (Λ (x + y) + Λ x)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
        _ = 3 * Real.sqrt ‖y‖ * (‖G x‖ * Λ (x + y) + ‖G x‖ * Λ x) := by ring
        _ ≤ 3 * Real.sqrt ‖y‖ * (C * (T * P' (x + y)) * Λ (x + y) + C * P x * Λ x) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_right hGx (hΛ0 _)
            · exact mul_le_mul_of_nonneg_right (hG3 x) (hΛ0 _)
        _ = _ := by ring
    calc ‖G (x + y) - G x‖ * smallRadiusLog R (m (x + y)) +
          ‖G x‖ * |smallRadiusLog R (m (x + y)) - smallRadiusLog R (m x)|
        ≤ Real.sqrt ‖y‖ * (4 * Real.sqrt K * Real.sqrt C * (1 + T) *
            (P' (x + y) * m (x + y) ^ (-(1 / 4 : ℝ)))) +
          Real.sqrt ‖y‖ * (3 * C * T * (P' (x + y) * Λ (x + y)) + 3 * C * (P x * Λ x)) :=
          add_le_add hA hB
      _ = Real.sqrt ‖y‖ * (W₁ (x + y) + W₂ x) := by
          dsimp only [W₁, W₂]
          ring
  have hW₁' : Integrable (fun x : Eₛ ↦ W₁ (x + y)) μ :=
    (measurePreserving_add_right μ y).integrable_comp_of_integrable hW₁
  have hmaj' : Integrable (fun x : Eₛ ↦ Real.sqrt ‖y‖ * (W₁ (x + y) + W₂ x)) μ :=
    (hW₁'.add hW₂).const_mul _
  have hint' : Integrable (fun x : Eₛ ↦
      ‖smallRadiusHead f R (x + y) - smallRadiusHead f R x‖) μ :=
    (((measurePreserving_add_right μ y).integrable_comp_of_integrable hint).sub hint).norm
  calc (∫ x : Eₛ, ‖smallRadiusHead f R (x + y) - smallRadiusHead f R x‖ ∂μ)
      ≤ ∫ x : Eₛ, Real.sqrt ‖y‖ * (W₁ (x + y) + W₂ x) ∂μ := integral_mono_ae hint' hmaj' hpt
    _ = Real.sqrt ‖y‖ * A₂ := by
        rw [integral_const_mul, integral_add hW₁' hW₂, integral_add_right_eq_self]
    _ ≤ (A₁ + A₂) * Real.sqrt ‖y‖ := by nlinarith [Real.sqrt_nonneg ‖y‖]

/-- `c ≤ X` and `c ≤ Y` give `c ≤ X^{2/3} Y^{1/3}`. -/
private theorem smallRadius_interpolate {c X Y : ℝ} (hc : 0 ≤ c) (hX : c ≤ X) (hY : c ≤ Y) :
    c ≤ X ^ (2 / 3 : ℝ) * Y ^ (1 / 3 : ℝ) := by
  calc c = c ^ (2 / 3 : ℝ) * c ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add' hc (by norm_num)]; norm_num
    _ ≤ X ^ (2 / 3 : ℝ) * Y ^ (1 / 3 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hc hX (by norm_num)) (Real.rpow_le_rpow hc hY (by norm_num))
          (Real.rpow_nonneg hc _) (Real.rpow_nonneg (hc.trans hX) _)

/-- Paper: (12.4.1.23)–(12.4.1.28), pp. 518–519. The sharp orbital masses at small radii are
absolutely summable over the S-units, and their sum is `O(R^{1/2})` as `R → 0`: there is `C ≥ 0`
with `Σ_ξ |sharp_ξ(R)| ≤ C R^{1/2}` for all `0 < R ≤ 1`.
Reconstruction: The paper treats only large radii `R = λλ'`. This bound is what the inner,
reciprocal cutoff of the cofinal annular families of Theorem 12.4.1.1 needs, and it is the
hypothesis `hSharp` of `exists_sLocalTrace_sqrtPath_compressedTrace_sub_sharpMass_tendsto_zero`
and of the theorems it rests on.
Deviation: The true size is `R · polylog(1/R)`; the exponent `1/2` is the one those theorems use.
The proof writes each mass as a Fourier coefficient at `ξ⁻¹ - 1` of one amplitude
(`smallRadius_head_coefficient`), bounds it by `O(R^{3/4})` and by `O(max(1, ‖ξ⁻¹‖)^{-1/2})`
uniformly in `R` (`smallRadius_head_bounds`), and sums the geometric mean over the S-units. -/
theorem exists_sLocalTraceSharpMass_smallRadius_bound (f : BruhatCompactSupport Iₛ) :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      Summable (fun ξ : Hₛ ↦ ‖sLocalTraceSharpMass f ξ R‖) ∧
      (∑' ξ : Hₛ, ‖sLocalTraceSharpMass f ξ R‖) ≤ C * R ^ (1 / 2 : ℝ) := by
  classical
  let : BorelSpace Eₛ := sAdeleRing_borelSpace
  let : (νₛ).IsAddHaarMeasure := sLocalTrace_additiveHaar
  let χ : Multiplicative Eₛ →ₜ* Circle :=
    (sAdditiveTamagawaMeasure_selfDual F S).choose (Multiplicative.ofAdd (1 : Aₛ))
  have hχ (x : Eₛ) : χ (Multiplicative.ofAdd x) = ψₛ x := by
    exact ((sAdditiveTamagawaMeasure_selfDual F S).choose_spec.1 1 x).trans
      (congrArg ψₛ (one_mul _))
  obtain ⟨A, hA, hbd⟩ := smallRadius_head_bounds f
  obtain ⟨D, hD, hs⟩ := smallRadius_frequency_step (F := F) (S := S)
  simp_rw [← hχ] at hs
  obtain ⟨B, hB, hdec⟩ := smallRadius_frequency_decay (E := Eₛ) νₛ χ D hD hs
    (fun i : {R : ℝ // 0 < R ∧ R ≤ 1} ↦ fun x : Eₛ ↦ smallRadiusHead f i.val x) A hA
    (fun i ↦ ⟨(hbd i.val i.2.1 i.2.2).1,
      (hbd i.val i.2.1 i.2.2).2.1.trans (mul_le_of_le_one_right hA
        (Real.rpow_le_one i.2.1.le i.2.2 (by norm_num))),
      (hbd i.val i.2.1 i.2.2).2.2⟩)
  let w (ξ : Hₛ) : ℝ :=
    ((Real.sqrt (max 1 ‖(show Eₛ from (ξ⁻¹).val.val)‖))⁻¹) ^ (1 / 3 : ℝ)
  have hw : Summable w := (smallRadius_height_summable (F := F) (S := S)).comp_injective
    (inv_injective : Injective (Inv.inv : Hₛ → Hₛ))
  have hw0 (ξ : Hₛ) : 0 ≤ w ξ := Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  let K : ℝ := ‖(volume₁ : ℂ)‖ * (A ^ (2 / 3 : ℝ) * B ^ (1 / 3 : ℝ))
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))
  refine ⟨K * ∑' ξ, w ξ, mul_nonneg hK (tsum_nonneg hw0), fun {R} hR hR1 ↦ ?_⟩
  have hξ (ξ : Hₛ) : ‖sLocalTraceSharpMass f ξ R‖ ≤ K * R ^ (1 / 2 : ℝ) * w ξ := by
    let a : Eₛ := (ξ⁻¹).val.val
    let r : Eₛ := a - 1
    let I : ℂ := ∫ x : Eₛ, smallRadiusHead f R x * (ψₛ (x * r) : ℂ) ∂νₛ
    have hI1 : ‖I‖ ≤ A * R ^ (3 / 4 : ℝ) := by
      obtain ⟨hint, hL1, -⟩ := hbd R hR hR1
      refine (norm_integral_le_of_norm_le hint.norm (ae_of_all _ fun x ↦ ?_)).trans hL1
      simp only [norm_mul, Circle.norm_coe, mul_one, le_refl]
    have hI2 : ‖I‖ ≤ B * (Real.sqrt (max 1 ‖(show Eₛ from (ξ⁻¹).val.val)‖))⁻¹ := by
      have h := hdec ⟨R, hR, hR1⟩ r
      simp_rw [hχ] at h
      rwa [show r + 1 = (ξ⁻¹).val.val from sub_add_cancel _ _] at h
    have hint := smallRadius_interpolate (norm_nonneg I) hI1 hI2
    have e1 : (A * R ^ (3 / 4 : ℝ)) ^ (2 / 3 : ℝ) = A ^ (2 / 3 : ℝ) * R ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
      norm_num
    have e2 : (B * (Real.sqrt (max 1 ‖(show Eₛ from (ξ⁻¹).val.val)‖))⁻¹) ^ (1 / 3 : ℝ) =
        B ^ (1 / 3 : ℝ) * w ξ :=
      Real.mul_rpow hB (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [e1, e2] at hint
    rw [smallRadius_head_coefficient f ξ hR, norm_mul]
    change ‖(volume₁ : ℂ)‖ * ‖I‖ ≤ _
    calc ‖(volume₁ : ℂ)‖ * ‖I‖
        ≤ ‖(volume₁ : ℂ)‖ * (A ^ (2 / 3 : ℝ) * R ^ (1 / 2 : ℝ) * (B ^ (1 / 3 : ℝ) * w ξ)) :=
          mul_le_mul_of_nonneg_left hint (norm_nonneg _)
      _ = K * R ^ (1 / 2 : ℝ) * w ξ := by
          dsimp only [K]
          ring
  have hsum : Summable (fun ξ : Hₛ ↦ K * R ^ (1 / 2 : ℝ) * w ξ) := hw.mul_left _
  have hsum' : Summable (fun ξ : Hₛ ↦ ‖sLocalTraceSharpMass f ξ R‖) :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hξ
  refine ⟨hsum', ?_⟩
  calc (∑' ξ : Hₛ, ‖sLocalTraceSharpMass f ξ R‖)
      ≤ ∑' ξ : Hₛ, K * R ^ (1 / 2 : ℝ) * w ξ := Summable.tsum_le_tsum hξ hsum' hsum
    _ = K * R ^ (1 / 2 : ℝ) * ∑' ξ, w ξ := tsum_mul_left
    _ = K * (∑' ξ, w ξ) * R ^ (1 / 2 : ℝ) := by ring

end RiemannMasullo
