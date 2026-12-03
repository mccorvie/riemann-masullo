module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_MultiTypeTraceLimitOrder
import RiemannMasullo.Ch12_TraceGeometric.Sec4_AnnularWeightTransport
import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space

/-!
# The compression of the operator of a lift to the band of one angular type

Row C2 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354), second half. Let `K_f` be the order-`s` kernel of the operator of a lift and
`K_ω` a square-integrable kernel such that averaging `K_f` in its first variable against the
character `ω` over a finite measure `μ₁` on the norm-one classes gives `K_ω`:
`∫ conj ω(h) K_f(h⁻¹ x, y) dμ₁(h) = μ₁(J₁) K_ω(x, y)` (this is
`integral_star_character_mul_sLocalTraceOrbitKernel` for the orbit kernels of the normal angular
lifts). Then for every vector `u` of angular type `ω`, `⟪u, C_f z⟫ = ⟪u, C_ω z⟫`
(`inner_integralKernelOperator_eq_of_integral_star_character`): the translations by norm-one
classes preserve the Sobolev measure (`measurePreserving_sobolev_mul_normOne`), so each
translate of the integrand `conj u(x) K_f(h⁻¹ x, y) z(y)` integrates to `conj ω(h)⁻¹ ⟪u, C_f z⟫`,
and Fubini's theorem on `J₁ × J × J` exchanges the average over `h` with the integral over
`(x, y)`.

The generators of the full band of type `ω` have type `ω` (`fullPWTheta_angularType`), so the
projection to the band does not see the difference: `P_ω C_f = P_ω C_ω`
(`starProjection_comp_integralKernelOperator_eq_of_integral_star_character`), and the traces
of the compressions of `C_f` and `C_ω` to the band agree
(`hilbertTrace_compress_sLocalFullPWSobolev_eq_of_integral_star_character`).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace RiemannMasullo

section KernelInner

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [Measure.InnerRegular μ]

/-- Paper: (C.3.7.1), p. 708. The inner product of `u` with the image of `z` under the integral
operator of a square-integrable kernel `K` is the integral of `conj (u x) K(x, y) z(y)` over the
product, and this integrand is integrable. -/
theorem inner_integralKernelOperator_eq_integral {K : X × X → ℂ} (hK : MemLp K 2 (μ.prod μ))
    (u z : Lp ℂ 2 μ) :
    Integrable (fun p : X × X ↦ conj ((u : X → ℂ) p.1) * K p * (z : X → ℂ) p.2) (μ.prod μ) ∧
      ⟪u, (integralKernelOperator μ (hK.toLp K)).val z⟫_ℂ =
        ∫ p, conj ((u : X → ℂ) p.1) * K p * (z : X → ℂ) p.2 ∂μ.prod μ := by
  -- The integrand is the product of the kernel with an outer product of `u` and `z`.
  obtain ⟨T, hT, -⟩ := L2.exists_outerProduct (μ := μ) (ν := μ) z u
  have hKs : MemLp (K ∘ Prod.swap) 2 (μ.prod μ) :=
    hK.comp_measurePreserving Measure.measurePreserving_swap
  have hint : Integrable
      (fun p : X × X ↦ conj ((u : X → ℂ) p.1) * K p * (z : X → ℂ) p.2) (μ.prod μ) := by
    rw [← integrable_swap_iff]
    refine ((Lp.memLp T).integrable_mul hKs).congr ?_
    filter_upwards [hT] with p hp
    simp only [Pi.mul_apply, comp_apply, hp, Prod.fst_swap, Prod.snd_swap, RCLike.inner_apply]
    ring
  refine ⟨hint, ?_⟩
  have hrow : ∀ᵐ x ∂μ, (integralKernelOperator μ (hK.toLp K)).val z x =
      ∫ y, K (x, y) * (z : X → ℂ) y ∂μ :=
    (integralKernelOperator_apply_representatives μ hK z EventuallyEq.rfl).mono fun _ hx ↦ hx.2
  rw [L2.inner_def, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hrow] with x hx
  rw [RCLike.inner_apply, hx, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  ring

end KernelInner

section AngularBand

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}

set_option quotPrecheck false

local notation "J" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "P(" s ")" => ((ν(s) : Measure J).prod ν(s))
local notation "band(" s ", " hs ", " o ", " B ")" =>
  Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs one_half_pos o B

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1 instMultiTypeOrderFinite instMultiTypeOrderInnerRegular

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. Left translation by a norm-one class preserves the
quotient Sobolev measure `ν(s)`: Haar measure is invariant, and the density of `ν(s)` depends
only on the norm (`density_normOne_translate`). -/
theorem measurePreserving_sobolev_mul_normOne (s : ℝ) (h : J₁) :
    MeasurePreserving (fun x : J ↦ h.val * x) ν(s) ν(s) := by
  let w : J → ℝ≥0 := fun q ↦ (intervalSobolevDensity 0 0 s (ℓ q)).toNNReal
  have hw : Measurable fun q ↦ (w q : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (continuous_real_toNNReal.comp
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)).measurable
  have hν : (ν(s) : Measure J) = (μJ).withDensity (fun q ↦ (w q : ℝ≥0∞)) := rfl
  have hinv (x : J) : (w (h.val * x) : ℝ≥0∞) = w x := by
    have hd := density_normOne_translate (F := F) (S := S) s h⁻¹ x
    rw [Subgroup.coe_inv, inv_inv] at hd
    simp only [w, hd]
  have hm : Measurable fun x : J ↦ h.val * x := measurable_const_mul _
  refine ⟨hm, ?_⟩
  rw [hν]
  ext t ht
  rw [Measure.map_apply hm ht, withDensity_apply _ (hm ht), withDensity_apply _ ht,
    ← (measurePreserving_mul_left μJ h.val).setLIntegral_comp_preimage ht hw]
  simp only [hinv]

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. Averaging the kernel over the norm-one classes
against a type `ω` does not change the operator seen by vectors of type `ω`. Let `K_f` and `K_ω`
be square-integrable kernels for `ν(s) × ν(s)`, with `K_f` measurable, and `μ₁` a finite nonzero
measure on the norm-one classes such that `∫ conj ω(h) K_f(h⁻¹ x, y) dμ₁(h) = μ₁(J₁) K_ω(x, y)`
for all `x, y`. Then `⟪u, C_f z⟫ = ⟪u, C_ω z⟫` for every `u` of angular type `ω` and every `z`,
where `C_f` and `C_ω` are the integral operators of the kernels on `W(s)`.
Reconstruction: the paper treats a test of one angular type. This is how the operator of a lift
of a test with infinitely many types is compressed to the band of one type. -/
theorem inner_integralKernelOperator_eq_of_integral_star_character {s : ℝ}
    (om : PontryaginDual J₁) (μ₁ : Measure J₁) [IsFiniteMeasure μ₁] [NeZero μ₁]
    (Kf Kω : J × J → ℂ) (hKfm : Measurable Kf) (hKf : MemLp Kf 2 P(s)) (hKω : MemLp Kω 2 P(s))
    (havg : ∀ x y : J, ∫ h, star (om h : ℂ) * Kf (h.val⁻¹ * x, y) ∂μ₁ =
      (μ₁.real univ : ℂ) * Kω (x, y))
    {u : W(s)}
    (hu : ∀ h : J₁, ∀ᵐ x ∂μJ, (u : J → ℂ) (h.val⁻¹ * x) = (om h : ℂ) * (u : J → ℂ) x)
    (z : W(s)) :
    ⟪u, (integralKernelOperator ν(s) (hKf.toLp Kf)).val z⟫_ℂ =
      ⟪u, (integralKernelOperator ν(s) (hKω.toLp Kω)).val z⟫_ℂ := by
  obtain ⟨hF0, hIf⟩ := inner_integralKernelOperator_eq_integral ν(s) hKf u z
  obtain ⟨-, hIω⟩ := inner_integralKernelOperator_eq_integral ν(s) hKω u z
  let Ψ (h : J₁) (p : J × J) : ℂ := conj ((u : J → ℂ) p.1) *
    (star (om h : ℂ) * Kf (h.val⁻¹ * p.1, p.2)) * (z : J → ℂ) p.2
  -- Translation of the first variable by a norm-one class.
  let e (h : J₁) : J × J ≃ᵐ J × J :=
    (MeasurableEquiv.mulLeft h.val).prodCongr (MeasurableEquiv.refl J)
  have he (h : J₁) : MeasurePreserving (e h) P(s) P(s) :=
    (measurePreserving_sobolev_mul_normOne s h).prod (MeasurePreserving.id _)
  -- After the translation, `Ψ h` is the integrand of `⟪u, C_f z⟫`.
  have hΨe (h : J₁) : (fun p ↦ Ψ h (e h p)) =ᵐ[P(s)]
      fun p ↦ conj ((u : J → ℂ) p.1) * Kf p * (z : J → ℂ) p.2 := by
    have hx : ∀ᵐ x ∂ν(s), (u : J → ℂ) (h.val * x) = star (om h : ℂ) * (u : J → ℂ) x := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [hu h⁻¹] with x hx
      rwa [Subgroup.coe_inv, inv_inv, map_inv, Circle.coe_inv_eq_conj, starRingEnd_apply] at hx
    have hc : (om h : ℂ) * star (om h : ℂ) = 1 := by
      rw [← starRingEnd_apply, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx] with p hp
    change conj ((u : J → ℂ) (h.val * p.1)) *
      (star (om h : ℂ) * Kf (h.val⁻¹ * (h.val * p.1), p.2)) * (z : J → ℂ) p.2 = _
    rw [inv_mul_cancel_left, Prod.mk.eta, hp]
    simp only [map_mul, starRingEnd_apply, star_star]
    linear_combination (star ((u : J → ℂ) p.1) * Kf p * (z : J → ℂ) p.2) * hc
  have hΨint (h : J₁) : Integrable (Ψ h) P(s) := by
    rw [← (he h).integrable_comp_emb (e h).measurableEmbedding]
    exact hF0.congr (hΨe h).symm
  have hΨval (h : J₁) : ∫ p, Ψ h p ∂P(s) =
      ⟪u, (integralKernelOperator ν(s) (hKf.toLp Kf)).val z⟫_ℂ := by
    rw [← (he h).integral_comp' (Ψ h), integral_congr_ae (hΨe h), hIf]
  have hΨnorm (h : J₁) : ∫ p, ‖Ψ h p‖ ∂P(s) =
      ∫ p, ‖conj ((u : J → ℂ) p.1) * Kf p * (z : J → ℂ) p.2‖ ∂P(s) := by
    rw [← (he h).integral_comp' (fun p ↦ ‖Ψ h p‖)]
    exact integral_congr_ae ((hΨe h).mono fun p hp ↦ congrArg norm hp)
  -- Fubini on `J₁ × (J × J)`.
  have hmeas : AEStronglyMeasurable (uncurry Ψ) (μ₁.prod P(s)) := by
    have hU : AEStronglyMeasurable (fun q : J₁ × (J × J) ↦ conj ((u : J → ℂ) q.2.1))
        (μ₁.prod P(s)) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hZ : AEStronglyMeasurable (fun q : J₁ × (J × J) ↦ (z : J → ℂ) q.2.2) (μ₁.prod P(s)) :=
      ((Lp.aestronglyMeasurable z).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hmap : Measurable fun q : J₁ × (J × J) ↦ (q.1.val⁻¹ * q.2.1, q.2.2) :=
      ((measurable_subtype_coe.comp measurable_fst).inv.mul
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
    have hK : AEStronglyMeasurable
        (fun q : J₁ × (J × J) ↦ star (om q.1 : ℂ) * Kf (q.1.val⁻¹ * q.2.1, q.2.2))
        (μ₁.prod P(s)) :=
      (((continuous_star.comp (continuous_subtype_val.comp om.continuous)).measurable.comp
        measurable_fst).mul (hKfm.comp hmap)).aestronglyMeasurable
    exact (hU.mul hK).mul hZ
  have hint : Integrable (uncurry Ψ) (μ₁.prod P(s)) := by
    refine (integrable_prod_iff hmeas).mpr ⟨ae_of_all _ hΨint, ?_⟩
    simp only [uncurry_apply_pair, hΨnorm]
    exact integrable_const _
  have hL : ∫ h, ∫ p, Ψ h p ∂P(s) ∂μ₁ =
      (μ₁.real univ : ℂ) * ⟪u, (integralKernelOperator ν(s) (hKf.toLp Kf)).val z⟫_ℂ := by
    simp only [hΨval, integral_const, Complex.real_smul]
  have hR : ∫ p, ∫ h, Ψ h p ∂μ₁ ∂P(s) =
      (μ₁.real univ : ℂ) * ⟪u, (integralKernelOperator ν(s) (hKω.toLp Kω)).val z⟫_ℂ := by
    have hp (p : J × J) : ∫ h, Ψ h p ∂μ₁ =
        (μ₁.real univ : ℂ) * (conj ((u : J → ℂ) p.1) * Kω p * (z : J → ℂ) p.2) := by
      simp only [Ψ]
      rw [integral_mul_const, integral_const_mul, havg, Prod.mk.eta]
      ring
    simp only [hp]
    rw [integral_const_mul, hIω]
  have hvol : (μ₁.real univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_ne_zero
  exact mul_left_cancel₀ hvol (hL.symm.trans ((integral_integral_swap hint).trans hR))

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. Under the averaging hypothesis of
`inner_integralKernelOperator_eq_of_integral_star_character`, the orthogonal projection to the
full band of type `ω` and radius `B` composed with the integral operator of `K_f` equals its
composition with the integral operator of `K_ω`: the generators of the band have type `ω`
(`fullPWTheta_angularType`).
Reconstruction: the paper treats a test of one angular type. This is how the operator of a lift
of a test with infinitely many types is compressed to the band of one type. -/
theorem starProjection_comp_integralKernelOperator_eq_of_integral_star_character {s : ℝ}
    (hs : 0 ≤ s) (om : PontryaginDual J₁) (B : ℝ) (μ₁ : Measure J₁) [IsFiniteMeasure μ₁]
    [NeZero μ₁] (Kf Kω : J × J → ℂ) (hKfm : Measurable Kf) (hKf : MemLp Kf 2 P(s))
    (hKω : MemLp Kω 2 P(s))
    (havg : ∀ x y : J, ∫ h, star (om h : ℂ) * Kf (h.val⁻¹ * x, y) ∂μ₁ =
      (μ₁.real univ : ℂ) * Kω (x, y))
    [band(s, hs, om, B).HasOrthogonalProjection] :
    band(s, hs, om, B).starProjection ∘L (integralKernelOperator ν(s) (hKf.toLp Kf)).val =
      band(s, hs, om, B).starProjection ∘L (integralKernelOperator ν(s) (hKω.toLp Kω)).val := by
  ext1 z
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← sub_eq_zero, ← map_sub,
    Submodule.starProjection_apply_eq_zero_iff]
  have hmem : (integralKernelOperator ν(s) (hKf.toLp Kf)).val z -
      (integralKernelOperator ν(s) (hKω.toLp Kω)).val z ∈
      ((sLocalPWTests (F := F) (S := S) (T := S) le_rfl (sLocalPWProductRegion S B)).map
        (Isolated.sLocalFullPWThetaSobolevMap (F := F) (S := S) (s := s) one_half_pos om))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨f, -, rfl⟩ := Submodule.mem_map.mp hw
    rw [inner_sub_right, sub_eq_zero]
    exact inner_integralKernelOperator_eq_of_integral_star_character om μ₁ Kf Kω hKfm hKf hKω
      havg (fun h ↦ fullPWTheta_angularType om f h) z
  rw [← Submodule.orthogonal_closure] at hmem
  exact hmem

/-- Paper: Theorem 12.4.1.1, Step II, p. 516. Under the averaging hypothesis of
`inner_integralKernelOperator_eq_of_integral_star_character`, two nuclear operators of `W(s)`
given by the integral operators of `K_f` and `K_ω` have the same compressed trace on the full band
of type `ω` and radius `B`.
Reconstruction: the paper treats a test of one angular type. This identifies the trace of the
operator of a lift of a test with infinitely many types on the band of one type with the trace of
the operator of its piece of that type. -/
theorem hilbertTrace_compress_sLocalFullPWSobolev_eq_of_integral_star_character {s : ℝ}
    (hs : 0 ≤ s) (om : PontryaginDual J₁) (B : ℝ) (μ₁ : Measure J₁) [IsFiniteMeasure μ₁]
    [NeZero μ₁] (Kf Kω : J × J → ℂ) (hKfm : Measurable Kf) (hKf : MemLp Kf 2 P(s))
    (hKω : MemLp Kω 2 P(s))
    (havg : ∀ x y : J, ∫ h, star (om h : ℂ) * Kf (h.val⁻¹ * x, y) ∂μ₁ =
      (μ₁.real univ : ℂ) * Kω (x, y))
    (Cf Cω : nuclearEndomorphisms W(s))
    (hCf : Cf.val = (integralKernelOperator ν(s) (hKf.toLp Kf)).val)
    (hCω : Cω.val = (integralKernelOperator ν(s) (hKω.toLp Kω)).val)
    [band(s, hs, om, B).HasOrthogonalProjection] :
    hilbertTrace (Isolated.nuclearCompress band(s, hs, om, B).starProjection Cf) =
      hilbertTrace (Isolated.nuclearCompress band(s, hs, om, B).starProjection Cω) := by
  have hP := starProjection_comp_integralKernelOperator_eq_of_integral_star_character hs om B μ₁
    Kf Kω hKfm hKf hKω havg
  congr 1
  apply Subtype.ext
  change _ * Cf.val * _ = _ * Cω.val * _
  rw [hCf, hCω]
  simp only [ContinuousLinearMap.mul_def, hP]

end AngularBand

end RiemannMasullo
