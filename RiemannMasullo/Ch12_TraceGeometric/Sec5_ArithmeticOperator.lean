module

public import RiemannMasullo.ForMathlib.MeasureTheory.Function.L2Space.NormalizedPullback
public import RiemannMasullo.AppA_AlgebraicNT.Sec5a
public import RiemannMasullo.Ch10_TraceSpectral.Sec4a
public import RiemannMasullo.Ch12_TraceGeometric.Sec4
public import RiemannMasullo.Ch04_PeriodicSchauderBases.Sec3b
import Mathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import RiemannMasullo.ForMathlib.MeasureTheory.Function.ContinuousMapDense
import RiemannMasullo.ForMathlib.MeasureTheory.Integral.Prod

/-! Native weighted quotient transport of the arithmetic strip operator. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace RiemannMasullo

public noncomputable section

section CompactFixedRange

open Filter Function MeasureTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal InnerProductSpace NNReal

/-- Continuous compactly supported representatives constant on the quotient fibres
lie in the weighted quotient pullback range. -/
private theorem mem_normalizedLpPullback_range_of_continuous
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {c : ℝ≥0} {q : X → Y} (hq : IsOpenQuotientMap q)
    (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) (hc : c ≠ 0)
    (f : Lp ℂ 2 μ) (g : X → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgf : (f : X → ℂ) =ᵐ[μ] g)
    (hfibre : ∀ x y, q x = q y → g x = g y) :
    f ∈ (normalizedLpPullback h hc).toLinearMap.range := by
  obtain ⟨j, hj⟩ := hq.surjective.hasRightInverse
  let a : ℂ := (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹)
  have hroot : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.2
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc))
  have ha : a ≠ 0 := by simp [a, hroot.ne']
  let v : Y → ℂ := fun y ↦ a⁻¹ * g (j y)
  have hvq (x : X) : v (q x) = a⁻¹ * g x := by
    change a⁻¹ * g (j (q x)) = _
    rw [hfibre (j (q x)) x (hj (q x))]
  have hv : Continuous v := hq.continuous_comp_iff.mp
    ((continuous_const.mul hg).congr fun x ↦ (hvq x).symm)
  have hcpt : IsCompact (q '' tsupport g) := hgc.image hq.continuous
  have hvc : HasCompactSupport v := by
    apply hcpt.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hcpt.isClosed
    intro y hy
    refine ⟨j y, subset_tsupport _ ?_, hj y⟩
    intro hz
    exact hy (by simp [v, hz])
  have hmem : MemLp v 2 ν := hv.memLp_of_hasCompactSupport hvc
  let x := hmem.toLp v
  refine ⟨x, ?_⟩
  have hac : ((c : ℝ≥0∞) • ν) ≪ ν := Measure.smul_absolutelyContinuous
  have hrep := h.quasiMeasurePreserving.ae_eq_comp (hac.ae_le hmem.coeFn_toLp)
  apply Lp.ext
  filter_upwards [normalizedLpPullback_ae h hc x, hrep, hgf] with t ht hx hf
  change (normalizedLpPullback h hc x : X → ℂ) t = f t
  change x (q t) = v (q t) at hx
  rw [ht, hx, hvq, ← mul_assoc, show (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹) = a from rfl,
    mul_inv_cancel₀ ha, one_mul, hf]


variable {G Y : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure G} {ν : Measure Y}
  (q : G →ₜ* Y)

local notation "Kq" => q.toMonoidHom.ker
local notation "W" => Lp ℂ 2 μ

variable [hKc : CompactSpace q.toMonoidHom.ker] (κ : Measure q.toMonoidHom.ker)
  [hκprob : IsProbabilityMeasure κ]

omit [T2Space G] [LocallyCompactSpace G] [IsTopologicalGroup Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The product integrand of kernel translation remains in L². -/
private theorem compactKernelTranslate_memLp_prod [SFinite μ]
    (hshift : ∀ k : Kq, MeasurePreserving (fun x : G ↦ (k : G)⁻¹ * x) μ μ)
    (f : W) : MemLp (fun p : Kq × G ↦ f ((p.1 : G)⁻¹ * p.2)) 2 (κ.prod μ) := by
  have hskew : MeasurePreserving (fun p : Kq × G ↦ (p.1, (p.1 : G)⁻¹ * p.2))
      (κ.prod μ) (κ.prod μ) :=
    (MeasurePreserving.id κ).skew_product (g := fun k x ↦ (k : G)⁻¹ * x)
      (by unfold uncurry; fun_prop) (ae_of_all _ fun k ↦ (hshift k).map_eq)
  exact ((Lp.memLp f).comp_snd κ).comp_measurePreserving hskew

omit [T2Space G] [LocallyCompactSpace G] [IsTopologicalGroup Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- A Bochner average of L² translates is represented by the scalar kernel average. -/
private theorem compactKernelBochnerAverage_ae [SigmaFinite μ]
    (hshift : ∀ k : Kq, MeasurePreserving (fun x : G ↦ (k : G)⁻¹ * x) μ μ)
    (u : Kq → W) (f : W) (hu : Integrable u κ)
    (hrep : ∀ k, (u k : G → ℂ) =ᵐ[μ] fun x ↦ f ((k : G)⁻¹ * x)) :
    ((∫ k, u k ∂κ : W) : G → ℂ) =ᵐ[μ] fun x ↦ ∫ k : Kq, f ((k : G)⁻¹ * x) ∂κ := by
  let B : Kq → G → ℂ := fun k x ↦ f ((k : G)⁻¹ * x)
  have hFin (s : Set G) (hμs : μ s < ∞) :
      Integrable (uncurry B) (κ.prod (μ.restrict s)) := by
    have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs.ne
    have h₂ := (compactKernelTranslate_memLp_prod q κ hshift f).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := s)))
    exact h₂.integrable (by norm_num)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun s _ hs ↦ integrableOn_Lp_of_measure_ne_top _ (by norm_num) hs.ne
  · exact fun s _ hs ↦ (hFin s hs).integral_prod_right
  · intro s hs hμs
    let e := indicatorConstLp (μ := μ) 2 hs hμs.ne (1 : ℂ)
    have he (v : W) : ⟪e, v⟫_ℂ = ∫ x in s, v x ∂μ := by
      simpa [e] using L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs hμs.ne (1 : ℂ) v
    rw [← he]
    change ⟪e, ∫ k, u k ∂κ⟫_ℂ = ∫ x in s, ∫ k, B k x ∂κ ∂μ
    rw [← integral_inner hu e, ← integral_integral_swap (hFin s hμs)]
    exact integral_congr_ae (ae_of_all _ fun k ↦
      (he (u k)).trans (integral_congr_ae (ae_restrict_of_ae (hrep k))))

variable [SigmaFinite μ]

omit [T2Space G] [LocallyCompactSpace G] [IsTopologicalGroup Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- A compact kernel has a continuous average on its ambient L² representation. -/
private theorem exists_compactKernelL2Average
    (ρ : Kq →* (W →L[ℂ] W)) (hρ : Continuous fun p : Kq × W ↦ ρ p.1 p.2)
    (hshift : ∀ k : Kq, MeasurePreserving (fun x : G ↦ (k : G)⁻¹ * x) μ μ)
    (hrep : ∀ k f, (ρ k f : G → ℂ) =ᵐ[μ] fun x ↦ f ((k : G)⁻¹ * x)) :
    ∃ A : W →L[ℂ] W,
      (∀ f, (A f : G → ℂ) =ᵐ[μ] fun x ↦ ∫ k : Kq, f ((k : G)⁻¹ * x) ∂κ) ∧
      ∀ f, (∀ k, ρ k f = f) → A f = f := by
  have hi (f : W) : Integrable (fun k ↦ ρ k f) κ :=
    (hρ.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : W →ₗ[ℂ] W :=
    { toFun := fun f ↦ ∫ k, ρ k f ∂κ
      map_add' := fun f g ↦ by
        simpa only [map_add] using integral_add (hi f) (hi g)
      map_smul' := fun a f ↦ by
        simp only [map_smul, RingHom.id_apply, integral_smul] }
  have hnorm (k : Kq) (f : W) : ‖ρ k f‖ = ‖f‖ := by
    let V := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ (hshift k)
    have he : ρ k f = V f := Lp.ext ((hrep k f).trans
      (Lp.coeFn_compMeasurePreserving f (hshift k)).symm)
    rw [he, V.norm_map]
  have hk : κ.real univ = 1 := by simp
  let A := L.mkContinuous 1 fun f ↦ by
    change ‖∫ k, ρ k f ∂κ‖ ≤ 1 * ‖f‖
    simpa only [hk, mul_one, one_mul] using
      norm_integral_le_of_norm_le_const (ae_of_all κ fun k ↦ (hnorm k f).le)
  refine ⟨A, ?_, ?_⟩
  · intro f
    exact compactKernelBochnerAverage_ae q κ hshift _ f (hi f) (fun k ↦ hrep k f)
  · intro f hf
    change (∫ k, ρ k f ∂κ) = f
    simp only [hf, integral_const, hk, one_smul]

variable [hκ : κ.IsHaarMeasure]

include hKc hκprob hκ in
/-- Local weighted L² pulls back onto the entire kernel-fixed subspace. -/
theorem normalizedLpPullback_range_eq_kernelFixed [μ.Regular] [IsFiniteMeasureOnCompacts ν]
    (hq : IsOpenQuotientMap q) (hp : IsProperMap q)
    {c : ℝ≥0} (h : MeasurePreserving q μ ((c : ℝ≥0∞) • ν)) (hc : c ≠ 0)
    (ρ : Kq →* (W →L[ℂ] W)) (hρ : Continuous fun p : Kq × W ↦ ρ p.1 p.2)
    (hshift : ∀ k : Kq, MeasurePreserving (fun x : G ↦ (k : G)⁻¹ * x) μ μ)
    (hrep : ∀ k f, (ρ k f : G → ℂ) =ᵐ[μ] fun x ↦ f ((k : G)⁻¹ * x)) :
    (normalizedLpPullback h hc).toLinearMap.range = actionIsotype ρ 1 := by
  let U := normalizedLpPullback h hc
  obtain ⟨A, hA, hAfixed⟩ := exists_compactKernelL2Average q κ ρ hρ hshift hrep
  apply le_antisymm
  · rintro f ⟨g, rfl⟩
    apply (mem_actionIsotype ρ 1 _).2
    intro k
    simp only [PontryaginDual.one_apply, Circle.coe_one, one_smul]
    change ρ k (U g) = U g
    have hk : q (k : G) = 1 := MonoidHom.mem_ker.mp k.property
    apply Lp.ext
    filter_upwards [hrep k (U g), (hshift k).quasiMeasurePreserving.ae_eq_comp
      (normalizedLpPullback_ae h hc g), normalizedLpPullback_ae h hc g]
      with x hx ht hu
    exact hx.trans (ht.trans (by
      simpa only [Function.comp_apply, map_mul, map_inv, hk, inv_one, one_mul] using hu.symm))
  · intro f hf
    have hfix : ∀ k, ρ k f = f := fun k ↦ by
      simpa only [PontryaginDual.one_apply, Circle.coe_one, one_smul]
        using (mem_actionIsotype ρ 1 f).1 hf k
    rw [← hAfixed f hfix]
    let D := {u : W | ∃ g : G →C_c ℂ, (u : G → ℂ) =ᵐ[μ] g}
    have hdense : Dense D := by
      intro u
      apply EMetric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, hδε⟩ := exists_between hε
      obtain ⟨g, hgc, hgδ, hg, hmem⟩ :=
        (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ.ne'
      refine ⟨hmem.toLp g, ⟨⟨⟨g, hg⟩, hgc⟩, hmem.coeFn_toLp⟩, ?_⟩
      rw [Lp.edist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub hmem.coeFn_toLp)]
      exact hgδ.trans_lt hδε
    have hclosed : IsClosed {u : W | A u ∈ U.toLinearMap.range} := by
      change IsClosed (A ⁻¹' Set.range U)
      exact U.isometry.isClosedEmbedding.isClosed_range.preimage A.continuous
    refine closure_minimal ?_ hclosed (hdense f)
    rintro u ⟨g, hg⟩
    have hK : IsClosed (Kq : Set G) := isClosed_eq q.continuous continuous_const
    let Q : TopologicalGroup.IsSES (Kq).subtype q.toMonoidHom :=
      ⟨hK.isClosedEmbedding_subtypeVal, hq, by
        intro z
        exact ⟨fun hz ↦ ⟨⟨z, MonoidHom.mem_ker.mpr hz⟩, rfl⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ MonoidHom.mem_ker.mp k.property⟩⟩
    let g' := Q.pushforward κ g
    have hg' (x : G) : (∫ k : Kq, g ((k : G)⁻¹ * x) ∂κ) = g' (q x) := by
      change _ = Q.pushforward κ g (q.toMonoidHom x)
      rw [Q.pushforward_apply_apply]
      have hinv (k : Kq) : Q.pullback g x k⁻¹ = g ((k : G)⁻¹ * x) := by
        rw [Q.pullback_def]
        simp [mul_comm]
      simpa only [hinv] using integral_inv_eq_self (Q.pullback g x) κ
    have hF : MeasurableSet {p : Kq × G | u ((p.1 : G)⁻¹ * p.2) = g ((p.1 : G)⁻¹ * p.2)} := by
      have hu : Measurable (fun p : Kq × G ↦ u ((p.1 : G)⁻¹ * p.2)) :=
        (Lp.stronglyMeasurable u).measurable.comp (by fun_prop)
      exact measurableSet_eq_fun hu (by fun_prop)
    have hfg : ∀ᵐ x ∂μ, ∀ᵐ k : Kq ∂κ, u ((k : G)⁻¹ * x) = g ((k : G)⁻¹ * x) :=
      (Measure.ae_ae_comm hF).mp (ae_of_all _ fun k ↦ (hshift k).quasiMeasurePreserving.ae_eq_comp hg)
    have hav : (A u : G → ℂ) =ᵐ[μ] (g' : Y → ℂ) ∘ q :=
      (hA u).trans (hfg.mono fun x hx ↦ (integral_congr_ae hx).trans (hg' x))
    have hcpt : HasCompactSupport ((g' : Y → ℂ) ∘ q) := by
      apply HasCompactSupport.intro (hp.isCompact_preimage g'.hasCompactSupport)
      intro x hx
      exact notMem_support.mp (fun he ↦ hx (subset_tsupport _ he))
    exact mem_normalizedLpPullback_range_of_continuous hq h hc (A u) _
      (g'.continuous.comp q.continuous) hcpt hav (fun x y hxy ↦ congrArg g' hxy)

end CompactFixedRange

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A unitary preserving a subspace in both directions commutes with its projection. -/
private theorem starProjection_commutes_unitary (N : Submodule ℂ H) [N.HasOrthogonalProjection]
    (V : H ≃ₗᵢ[ℂ] H) (hV : ∀ x ∈ N, V x ∈ N) (hV' : ∀ x ∈ N, V.symm x ∈ N)
    (f : H) : N.starProjection (V f) = V (N.starProjection f) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hV _ (N.starProjection_apply_mem f)) fun z hz ↦ ?_
  rw [← V.map_sub]
  nth_rw 1 [← V.apply_symm_apply z]
  rw [V.inner_map_map]
  exact N.starProjection_inner_eq_zero f _ (hV' z hz)

end Projection


section IntervalTransport

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ" => SIdeleQuotient F S
local notation "μG" => ideleClassTamagawaMeasure F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "νG(" a "," b "," s ")" => intervalSobolevMeasure μG (logIdeleClassNorm F) a b s
local notation "νJ(" a "," b "," s ")" => intervalSobolevMeasure μJ (logSIdeleQuotientNorm F S) a b s

private theorem continuous_intervalDensity_arithmetic (a b s : ℝ) :
    Continuous (intervalSobolevDensity a b s) := by
  unfold intervalSobolevDensity
  have ha : Continuous fun t : ℝ ↦ Real.exp (2 * a * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hb : Continuous fun t : ℝ ↦ Real.exp (2 * b * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine (ha.max hb).mul (Continuous.rpow_const (continuous_const.add (continuous_id.pow 2))
    fun t ↦ Or.inl ?_)
  positivity

/-- Any norm-compatible arithmetic quotient map transports the interval Sobolev measure
with the same scalar as its Haar pushforward. -/
theorem measurePreserving_globalToSemilocalInterval
    (q : C𝔽 →ₜ* Jₛ)
    (hn : ∀ x, sIdeleQuotientNorm F S (q x) = ideleClassNorm F x)
    {c : ℝ≥0} (hmap : (μG).map q = (c : ℝ≥0∞) • μJ) (a b s : ℝ) :
    MeasurePreserving q (νG(a,b,s)) ((c : ℝ≥0∞) • νJ(a,b,s)) := by
  let w : Jₛ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (intervalSobolevDensity a b s (logSIdeleQuotientNorm F S y))
  have hlog : Continuous (logSIdeleQuotientNorm F S) := by
    have hm : Continuous (fun y : Jₛ ↦ ((sIdeleQuotientNorm F S y).val : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp (continuousSIdeleQuotientNorm F S).continuous)
    exact hm.log fun y ↦ (NNReal.coe_pos.mpr (Units.zero_lt (sIdeleQuotientNorm F S y))).ne'
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp ((continuous_intervalDensity_arithmetic a b s).comp hlog).measurable
  have heq : w ∘ q = fun g ↦ ENNReal.ofReal
      (intervalSobolevDensity a b s (logIdeleClassNorm F g)) := by
    funext g
    exact congrArg
      (fun n : ℝ≥0ˣ ↦ ENNReal.ofReal (intervalSobolevDensity a b s (Real.log (n.val : ℝ))))
      (hn g)
  refine ⟨q.continuous.measurable, ?_⟩
  have h := map_withDensity_comp_of_map_eq_smul (q := (q : C𝔽 → Jₛ))
    q.continuous.measurable hmap w hw
  rw [heq] at h
  exact h

/-- A norm-compatible arithmetic quotient map is proper because the global norm is proper. -/
theorem isProperMap_globalToSemilocal
    (q : C𝔽 →ₜ* Jₛ)
    (hn : ∀ x, sIdeleQuotientNorm F S (q x) = ideleClassNorm F x) : IsProperMap q := by
  have heq : (sIdeleQuotientNorm F S : Jₛ → ℝ≥0ˣ) ∘ q = ideleClassNorm F := funext hn
  have hm : Continuous (sIdeleQuotientNorm F S) := (isProperMap_sIdeleQuotientNorm F S).continuous
  exact isProperMap_of_comp_of_t2 q.continuous hm (by rw [heq]; exact isProperMap_ideleClassNorm F)

/-- A compactly supported semilocal test pulls back to a compactly supported global test. -/
theorem hasCompactSupport_comp_globalToSemilocal
    (q : C𝔽 →ₜ* Jₛ)
    (hn : ∀ x, sIdeleQuotientNorm F S (q x) = ideleClassNorm F x)
    {φ : Jₛ → ℂ} (hφ : HasCompactSupport φ) : HasCompactSupport (φ ∘ q) := by
  apply HasCompactSupport.intro ((isProperMap_globalToSemilocal q hn).isCompact_preimage hφ)
  intro x hx
  exact notMem_support.mp (fun he ↦ hx (subset_tsupport _ he))

end IntervalTransport


section NormOneTransport

open Classical Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ContDiff ENNReal NNReal NumberField.AdeleRing Topology InnerProductSpace

set_option quotPrecheck false
set_option maxSynthPendingDepth 8

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instSIdeleLocallyCompactSec1
  instFiniteCompletionUnitsLocallyCompactSec4b

local notation "Jₛ" => SIdeleQuotient F S
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S



section NormOne

attribute [local instance] instIdeleClassBorelSpaceSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "μG" => ideleClassTamagawaMeasure F
local notation "ℓG" => logIdeleClassNorm F
local notation "mG" => continuousIdeleClassNorm F
local notation "W(" a "," b "," s ")" => CompactIntervalSobolev μG ℓG a b s
local notation "WJ(" a "," b "," s ")" =>
  CompactIntervalSobolev μJ (logSIdeleQuotientNorm F S) a b s
local notation "ν(" a "," b "," s ")" => intervalSobolevMeasure μG ℓG a b s

set_option maxHeartbeats 600000 in
theorem measurePreserving_normOneWeightedMul (l r s : ℝ) (g : C𝔽)
    (hg : ideleClassNorm F g = 1) :
    MeasurePreserving (fun x : C𝔽 ↦ g⁻¹ * x) (ν(l,r,s)) (ν(l,r,s)) := by
  let q := fun x : C𝔽 ↦ g⁻¹ * x
  let w : C𝔽 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (intervalSobolevDensity l r s (ℓG x))
  have h := measurePreserving_mul_left μG g⁻¹
  have hlog : Continuous ℓG := by
    have hm : Continuous (fun x : C𝔽 ↦ ((ideleClassNorm F x).val : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp (continuousIdeleClassNorm F).continuous)
    exact hm.log fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne'
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp ((continuous_intervalDensity_arithmetic l r s).comp hlog).measurable
  have hwq : w ∘ q = w := by
    funext x
    have hn : ideleClassNorm F (g⁻¹ * x) = ideleClassNorm F x := by simp [hg]
    change ENNReal.ofReal (intervalSobolevDensity l r s
      (Real.log (((ideleClassNorm F (g⁻¹ * x)).val : ℝ)))) = _
    rw [hn]
  refine ⟨h.measurable, ?_⟩
  change ((μG).withDensity w).map q = (μG).withDensity w
  have hmap : (μG).map q = (1 : ℝ≥0∞) • μG := by simpa using h.map_eq
  have he := map_withDensity_comp_of_map_eq_smul (q := q) h.measurable hmap w hw
  rw [hwq, one_smul] at he
  exact he

theorem hardySobolevTranslation_normOne_isometry {l r s : ℝ} (hlr : l ≤ r) (hs : 0 ≤ s)
    (g : C𝔽) (hg : ideleClassNorm F g = 1) :
    Isometry (hardySobolevTranslation μG mG l r s hlr hs g) := by
  let h := measurePreserving_normOneWeightedMul l r s g hg
  let U := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) _ h
  have he : (hardySobolevTranslation μG mG l r s hlr hs g : W(l,r,s) → W(l,r,s)) = U := by
    funext f
    apply Lp.ext
    have hac : (ν(l,r,s)) ≪ μG := withDensity_absolutelyContinuous _ _
    exact Filter.EventuallyEq.trans
      (hac.ae_le (hardySobolevTranslation_apply μG mG l r s hlr hs g f))
      (Lp.coeFn_compMeasurePreserving f h).symm
  rw [he]
  exact U.isometry

private def unitaryHardySobolevTranslation {l r s : ℝ} (hlr : l ≤ r) (hs : 0 ≤ s)
    (g : C𝔽) (hg : ideleClassNorm F g = 1) : W(l,r,s) ≃ₗᵢ[ℂ] W(l,r,s) :=
  let T := hardySobolevTranslation μG mG l r s hlr hs
  { toLinearEquiv :=
      { (T g).toLinearMap with
        invFun := T g⁻¹
        left_inv := fun x ↦ by
          change (T g⁻¹) ((T g) x) = x
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
          rfl
        right_inv := fun x ↦ by
          change (T g) ((T g⁻¹) x) = x
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
          rfl }
    norm_map' := fun f ↦ (AddMonoidHomClass.isometry_iff_norm _).mp
      (hardySobolevTranslation_normOne_isometry hlr hs g hg) f }

/-- In the literal global weighted model, the spectral projection preserves every
outside-unit-fixed subspace because it commutes with every norm-one translation. -/
theorem spectralProjection_commutes_normOneTranslation
    (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (g : C𝔽) (hg : ideleClassNorm F g = 1) (f : W(-α,α,s)) :
    spectralProjection (F := F) a hα hs
      (hardySobolevTranslation μG mG (-α) α s (neg_le_self hα) hs g f) =
    hardySobolevTranslation μG mG (-α) α s (neg_le_self hα) hs g
      (spectralProjection (F := F) a hα hs f) := by
  let N := globalThetaSobolev F a (neg_le_self hα) hs
  let Ug := unitaryHardySobolevTranslation (neg_le_self hα) hs g hg
  obtain ⟨ρ, hρ, _, _⟩ := exists_globalThetaSobolevAction (F := F) a (neg_le_self hα) hs
  have hV (x : W(-α,α,s)) (hx : x ∈ N) : Ug x ∈ N := by
    change hardySobolevTranslation μG mG (-α) α s (neg_le_self hα) hs g x ∈ N
    rw [← hρ g (⟨x, hx⟩ : N)]
    exact (ρ g ⟨x, hx⟩).property
  have hV' (x : W(-α,α,s)) (hx : x ∈ N) : Ug.symm x ∈ N := by
    change hardySobolevTranslation μG mG (-α) α s (neg_le_self hα) hs g⁻¹ x ∈ N
    rw [← hρ g⁻¹ (⟨x, hx⟩ : N)]
    exact (ρ g⁻¹ ⟨x, hx⟩).property
  have hcomm := starProjection_commutes_unitary N Ug hV hV' f
  change (Nᗮ).starProjection (Ug f) = Ug ((Nᗮ).starProjection f)
  rw [Submodule.starProjection_orthogonal', sub_apply,
    sub_apply, one_apply_eq_self, one_apply_eq_self,
    map_sub, hcomm]

theorem spectralProjection_mem_quotientFixed
    (q : C𝔽 →ₜ* Jₛ)
    (hn : ∀ g, sIdeleQuotientNorm F S (q g) = ideleClassNorm F g)
    (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (f : W(-α,α,s))
    (hf : ∀ g : q.toMonoidHom.ker,
      hardySobolevTranslation μG mG (-α) α s (neg_le_self hα) hs g.val f = f) :
    ∀ g : q.toMonoidHom.ker,
      hardySobolevTranslation μG mG (-α) α s (neg_le_self hα) hs g.val
        (spectralProjection (F := F) a hα hs f) = spectralProjection (F := F) a hα hs f := by
  intro g
  have hg : ideleClassNorm F g.val = 1 := by
    rw [← hn g.val]
    change sIdeleQuotientNorm F S (q.toMonoidHom g.val) = 1
    rw [MonoidHom.mem_ker.mp g.property, map_one]
  rw [← spectralProjection_commutes_normOneTranslation a hα hs g.val hg f, hf g]

set_option maxHeartbeats 900000 in
/-- The normalized native weighted quotient pullback has exactly the global
outside-unit-fixed isotype as its range. -/
theorem normalizedWeightedPullback_range_eq_quotientFixed
    (q : C𝔽 →ₜ* Jₛ) (hq : IsOpenQuotientMap q)
    (hn : ∀ g, sIdeleQuotientNorm F S (q g) = ideleClassNorm F g)
    (c : ℝ≥0) (hc : c ≠ 0) (hmap : (μG).map q = (c : ℝ≥0∞) • μJ)
    {l r s : ℝ} (hlr : l ≤ r) (hs : 0 ≤ s) :
    let Tg := hardySobolevTranslation μG mG l r s hlr hs
    ∃ U : CompactIntervalSobolev μJ (logSIdeleQuotientNorm F S) l r s →ₗᵢ[ℂ] W(l,r,s),
      (∀ f, (U f : C𝔽 → ℂ) =ᵐ[ν(l,r,s)]
        fun x ↦ (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹) * f (q x)) ∧
      U.toLinearMap.range = actionIsotype (Tg.comp q.toMonoidHom.ker.subtype) 1 := by
  intro Tg
  let : BorelSpace Jₛ := ⟨rfl⟩
  let : T2Space Jₛ := instSIdeleQuotientT2Sec1
  let : (μJ).IsHaarMeasure := (sLocalQuotientTamagawaMeasure_isWeil (F := F) (S := S)).1
  let νJ := intervalSobolevMeasure μJ (logSIdeleQuotientNorm F S) l r s
  have hlogJ : Continuous (logSIdeleQuotientNorm F S) := by
    have hm : Continuous (fun y : Jₛ ↦ ((sIdeleQuotientNorm F S y).val : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp (continuousSIdeleQuotientNorm F S).continuous)
    exact hm.log fun y ↦ (NNReal.coe_pos.mpr (Units.zero_lt (sIdeleQuotientNorm F S y))).ne'
  have hlogG : Continuous ℓG := by
    have hm : Continuous (fun x : C𝔽 ↦ ((ideleClassNorm F x).val : ℝ)) :=
      NNReal.continuous_coe.comp (Units.continuous_val.comp (continuousIdeleClassNorm F).continuous)
    exact hm.log fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne'
  let : IsLocallyFiniteMeasure νJ :=
    IsLocallyFiniteMeasure.withDensity_ofReal ((continuous_intervalDensity_arithmetic l r s).comp hlogJ)
  let : IsLocallyFiniteMeasure (ν(l,r,s)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal ((continuous_intervalDensity_arithmetic l r s).comp hlogG)
  have hpres : MeasurePreserving q (ν(l,r,s)) ((c : ℝ≥0∞) • νJ) :=
    measurePreserving_globalToSemilocalInterval q hn hmap l r s
  have hp : IsProperMap q := isProperMap_globalToSemilocal q hn
  let K := q.toMonoidHom.ker
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (hp.isCompact_preimage (isCompact_singleton (x := 1)))
  let κ : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  let : IsProbabilityMeasure κ := ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  let ρ := Tg.comp K.subtype
  have hρ : Continuous (fun p : K × W(l,r,s) ↦ ρ p.1 p.2) :=
    (exists_hardySobolevTranslation μG mG l r s hlr hs).choose_spec.2.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hshift (k : K) : MeasurePreserving (fun x : C𝔽 ↦ (k : C𝔽)⁻¹ * x)
      (ν(l,r,s)) (ν(l,r,s)) := by
    have hqk : q (k : C𝔽) = 1 := MonoidHom.mem_ker.mp k.property
    have hnk : ideleClassNorm F (k : C𝔽) = 1 := by rw [← hn, hqk, map_one]
    exact measurePreserving_normOneWeightedMul (F := F) l r s (k : C𝔽) hnk
  have hrep (k : K) (f : W(l,r,s)) :
      (ρ k f : C𝔽 → ℂ) =ᵐ[ν(l,r,s)] fun x ↦ f ((k : C𝔽)⁻¹ * x) :=
    (withDensity_absolutelyContinuous μG _).ae_le
      (hardySobolevTranslation_apply μG mG l r s hlr hs k f)
  exact ⟨normalizedLpPullback hpres hc, normalizedLpPullback_ae hpres hc,
    normalizedLpPullback_range_eq_kernelFixed q κ hq hp hpres hc ρ hρ hshift hrep⟩

end NormOne

end NormOneTransport


section ConvolutionTransport

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

set_option quotPrecheck false

section Rows

variable {X Y : Type*} [MeasurableSpace X]
  [CommGroup Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {μ νX : Measure X} {ν νY : Measure Y} [IsFiniteMeasureOnCompacts νY]
  {q : X → Y} {c : ℝ≥0}

/-- Sewing an operator whose physical Haar rows descend to a quotient.
This also gives the factorization through the orthogonal projection onto
the pullback range. No compact averaging or range characterization is needed. -/
theorem weightedOperator_sews_of_quotient_rows
    (h : MeasurePreserving q νX ((c : ℝ≥0∞) • νY)) (hc : c ≠ 0)
    (w : Y → ℝ≥0) (hw : Continuous w) (hp : ∀ y, 0 < w y)
    (hX : νX = μ.withDensity (fun x ↦ (w (q x) : ℝ≥0∞)))
    (hY : νY = ν.withDensity (fun y ↦ (w y : ℝ≥0∞)))
    (φ : Y → ℂ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (A : Lp ℂ 2 νX →L[ℂ] Lp ℂ 2 νX) (B : Lp ℂ 2 νY →L[ℂ] Lp ℂ 2 νY)
    (hA : ∀ f, (A f : X → ℂ) =ᵐ[μ]
      fun x ↦ ∫ y, φ (q x / q y) * f y ∂μ)
    (hB : ∀ f, (B f : Y → ℂ) =ᵐ[ν]
      fun x ↦ ∫ y, φ (x / y) * f y ∂ν) :
    let U := (normalizedLpPullback h hc).toContinuousLinearMap
    A = ((c : ℝ) : ℂ) • (U ∘L B ∘L U.adjoint) := by
  intro U
  let s : ℂ := (Complex.ofReal (Real.sqrt (c : ℝ))⁻¹)
  have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hss : s * s = ((c : ℝ) : ℂ)⁻¹ := by
    rw [show s = ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ from Complex.ofReal_inv _]
    rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hcpos.le]
  have hcn : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
  have hShew : ((c : ℝ) : ℂ) * (s * s) = 1 := by rw [hss, mul_inv_cancel₀ hcn]
  have hμX : μ ≪ νX := by
    rw [hX]
    exact withDensity_absolutelyContinuous'
      (ENNReal.continuous_coe.measurable.comp (hw.measurable.comp h.measurable)).aemeasurable
      (.of_forall fun x ↦ ENNReal.coe_ne_zero.mpr (hp (q x)).ne')
  have hνY : ν ≪ νY := by
    rw [hY]
    exact withDensity_absolutelyContinuous'
      (ENNReal.continuous_coe.measurable.comp hw.measurable).aemeasurable
      (.of_forall fun z ↦ ENNReal.coe_ne_zero.mpr (hp z).ne')
  have hXμ : νX ≪ μ := hX ▸ withDensity_absolutelyContinuous _ _
  have hYν : νY ≪ ν := hY ▸ withDensity_absolutelyContinuous _ _
  have hevalX (g : X → ℂ) : (∫ x, g x ∂νX) = ∫ x, w (q x) • g x ∂μ := by
    rw [hX]
    exact integral_withDensity_eq_integral_smul
      (show Measurable (fun x : X ↦ w (q x)) from hw.measurable.comp h.measurable) g
  have hevalY (g : Y → ℂ) : (∫ y, g y ∂νY) = ∫ y, w y • g y ∂ν := by
    rw [hY, integral_withDensity_eq_integral_smul hw.measurable]
  have lift_ae {P : Y → Prop} (hP : ∀ᵐ y ∂νY, P y) : ∀ᵐ x ∂νX, P (q x) :=
    h.quasiMeasurePreserving.ae (Measure.smul_absolutelyContinuous.ae_le hP)
  let rfun (z y : Y) : ℂ := (((w y : ℝ) : ℂ)⁻¹) * star (φ (z / y))
  have hrow (z : Y) : MemLp (rfun z) 2 νY := by
    have hinv : Continuous (fun y ↦ (((w y : ℝ) : ℂ)⁻¹)) :=
      (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp hw)).inv₀
        (fun y ↦ Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (hp y)).ne')
    have hz : Continuous (fun y : Y ↦ z / y) := by
      simpa only [Homeomorph.coe_divLeft] using (Homeomorph.divLeft z).continuous
    have hcomp : Continuous (fun y : Y ↦ star (φ (z / y))) :=
      continuous_star.comp (hφ.comp hz)
    have hcs : HasCompactSupport (fun y : Y ↦ star (φ (z / y))) := by
      have h' := hφc.comp_homeomorph (Homeomorph.divLeft z)
      rw [hasCompactSupport_iff_eventuallyEq] at h' ⊢
      exact h'.mono fun y hzero ↦ by
        change φ (z / y) = 0 at hzero
        simp [hzero]
    exact (hinv.mul hcomp).memLp_of_hasCompactSupport hcs.mul_left
  have hrconst (z y : Y) :
      star (rfun z y) = (((w y : ℝ) : ℂ)⁻¹) * φ (z / y) := by
    simp [rfun, star_mul, star_inv₀, mul_comm]
  ext f : 1
  apply Lp.ext
  let v := U.adjoint f
  let a := B v
  have hUa : (U a : X → ℂ) =ᵐ[νX] fun x ↦ s * a (q x) :=
    normalizedLpPullback_ae h hc a
  filter_upwards [hXμ.ae_le (hA f), lift_ae (hYν.ae_le (hB v)),
    Lp.coeFn_smul ((c : ℝ) : ℂ) (U a), hUa] with x hAx hBx hsmul hUx
  let r : Lp ℂ 2 νY := (hrow (q x)).toLp (rfun (q x))
  have hr : (r : Y → ℂ) =ᵐ[νY] rfun (q x) := (hrow (q x)).coeFn_toLp
  have hinnerY : ⟪r, v⟫_ℂ = ∫ y, φ (q x / y) * v y ∂ν := by
    rw [L2.inner_def, hevalY]
    apply integral_congr_ae
    filter_upwards [hνY.ae_le hr] with y hy
    have hwn : ((w y : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (hp y)).ne'
    rw [RCLike.inner_apply, hy]
    change w y • (v y * star (rfun (q x) y)) = _
    rw [hrconst]
    change ((w y : ℝ) : ℂ) * (v y * ((((w y : ℝ) : ℂ)⁻¹) * φ (q x / y))) = _
    field_simp
  have hinnerX : ⟪U r, f⟫_ℂ = s * ∫ y, φ (q x / q y) * f y ∂μ := by
    rw [L2.inner_def, hevalX, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hμX.ae_le (normalizedLpPullback_ae h hc r),
      hμX.ae_le (lift_ae (show ∀ᵐ y ∂νY, r y = rfun (q x) y from hr))] with y hy hz
    change (U r : X → ℂ) y = s * r (q y) at hy
    have hwn : ((w (q y) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (hp (q y))).ne'
    rw [RCLike.inner_apply, hy, hz]
    have hstar : star (s * rfun (q x) (q y)) =
        s * ((((w (q y) : ℝ) : ℂ)⁻¹) * φ (q x / q y)) := by
      rw [star_mul, hrconst]
      simp [s, mul_comm]
    change w (q y) • (f y * star (s * rfun (q x) (q y))) = _
    rw [hstar]
    change ((w (q y) : ℝ) : ℂ) *
      (f y * (s * ((((w (q y) : ℝ) : ℂ)⁻¹) * φ (q x / q y)))) = _
    field_simp
  change (A f : X → ℂ) x = ((((c : ℝ) : ℂ) • U a : Lp ℂ 2 νX) : X → ℂ) x
  rw [hAx, hsmul, Pi.smul_apply, smul_eq_mul, hUx, show a (q x) = _ from hBx, ← hinnerY,
      show ⟪r, v⟫_ℂ = ⟪U r, f⟫_ℂ from U.adjoint_inner_right r f, hinnerX]
  simp only [← mul_assoc, hShew, one_mul]


end Rows


section HardySobolev

variable {G J : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [CommGroup J] [TopologicalSpace J] [IsTopologicalGroup J]
  [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J]
  [MeasurableSpace J] [BorelSpace J]
  {μG : Measure G} [μG.IsHaarMeasure]
  {μJ : Measure J} [μJ.IsHaarMeasure]

private theorem lcaConvolution_haar_input (φ u : G → ℂ) (x : G) :
    lcaConvolution μG φ u x = ∫ y, φ (x / y) * u y ∂μG := by
  let f : G → ℂ := fun g ↦ φ g * u (g⁻¹ * x)
  change (∫ g, f g ∂μG) = _
  rw [← integral_div_left_eq_self f μG x]
  apply integral_congr_ae
  exact ae_of_all _ fun y ↦ by simp [f, div_eq_mul_inv, mul_assoc]

variable (mG : G →ₜ* ℝ≥0ˣ) (mJ : J →ₜ* ℝ≥0ˣ)
local notation "νG(" a "," b "," s ")" =>
  intervalSobolevMeasure μG (fun x ↦ Real.log ((mG x).val : ℝ)) a b s
local notation "νJ(" a "," b "," s ")" =>
  intervalSobolevMeasure μJ (fun x ↦ Real.log ((mJ x).val : ℝ)) a b s

set_option maxHeartbeats 600000 in
/-- Hardy–Sobolev convolution at the common compact interval descends for a
quotient test, with the pushforward Haar volume quotient as its sole scalar. -/
theorem hardySobolevConvolution_sews_normalizedPullback
    (q : G →* J) (hqnorm : ∀ x, mG x = mJ (q x)) {c : ℝ≥0} (hc : c ≠ 0)
    (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s)
    (hW : MeasurePreserving q (νG(a,b,s)) ((c : ℝ≥0∞) • νJ(a,b,s)))
    (φ : J → ℂ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφGc : HasCompactSupport (φ ∘ q)) (hB : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C) :
    let U := (normalizedLpPullback hW hc).toContinuousLinearMap
    let AG := hardySobolevConvolution μG mG a b s hab hs (φ ∘ q)
      (hφ.measurable.comp hW.measurable).aemeasurable hφGc
      (hB.elim fun C hC ↦ ⟨C, fun x ↦ hC (q x)⟩)
    let AJ := hardySobolevConvolution μJ mJ a b s hab hs φ hφ.measurable.aemeasurable hφc hB
    AG = ((c : ℝ) : ℂ) • (U ∘L AJ ∘L U.adjoint) := by
  intro U AG AJ
  let wt (y : J) : ℝ := intervalSobolevDensity a b s (Real.log ((mJ y).val : ℝ))
  have hwpos (y : J) : 0 < wt y := by
    unfold wt intervalSobolevDensity
    exact mul_pos (lt_max_of_lt_left (Real.exp_pos _))
      (Real.rpow_pos_of_pos (by positivity) _)
  have hlog : Continuous (fun x : J ↦ Real.log ((mJ x).val : ℝ)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp mJ.continuous)).log
      (fun x ↦ NNReal.coe_ne_zero.mpr (mJ x).ne_zero)
  have hwc : Continuous wt := by
    have hWcut : Continuous (intervalSobolevDensity a b s) := by
      unfold intervalSobolevDensity
      have ha : Continuous (fun t : ℝ ↦ Real.exp (2 * a * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have hb : Continuous (fun t : ℝ ↦ Real.exp (2 * b * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      refine (ha.max hb).mul (Continuous.rpow_const (by fun_prop) (fun t ↦ Or.inl ?_))
      positivity
    exact hWcut.comp hlog
  let w (y : J) : ℝ≥0 := ⟨wt y, (hwpos y).le⟩
  have hw : Continuous w := hwc.subtype_mk _
  let : IsLocallyFiniteMeasure (νJ(a,b,s)) := IsLocallyFiniteMeasure.withDensity_ofReal hwc
  have hGwt : νG(a,b,s) = μG.withDensity (fun x ↦ (w (q x) : ℝ≥0∞)) := by
    change μG.withDensity (fun x : G ↦
      ENNReal.ofReal (intervalSobolevDensity a b s (Real.log ((mG x).val : ℝ)))) = _
    apply congrArg μG.withDensity
    funext x
    rw [hqnorm]
    exact ENNReal.ofReal_eq_coe_nnreal (hwpos (q x)).le
  have hJwt : νJ(a,b,s) = μJ.withDensity (fun y ↦ (w y : ℝ≥0∞)) := by
    change μJ.withDensity (fun y : J ↦ ENNReal.ofReal (wt y)) = _
    apply congrArg μJ.withDensity
    funext y
    exact ENNReal.ofReal_eq_coe_nnreal (hwpos y).le
  have hGsymbol : ∀ x y, (φ ∘ q) (x / y) = φ (q x / q y) := by
    intro x y
    simp only [Function.comp_apply, map_div]
  have hAG : ∀ f, (AG f : G → ℂ) =ᵐ[μG]
      fun x ↦ ∫ y, φ (q x / q y) * f y ∂μG := by
    intro f
    have hA := hardySobolevConvolution_apply μG mG a b s hab hs (φ ∘ q)
      (hφ.measurable.comp hW.measurable).aemeasurable hφGc
      (hB.elim fun C hC ↦ ⟨C, fun x ↦ hC (q x)⟩) f
    filter_upwards [hA] with x hx
    change (AG f : G → ℂ) x = _
    rw [show (AG f : G → ℂ) x = _ from hx.2, lcaConvolution_haar_input]
    simp_rw [hGsymbol]
  have hAJ : ∀ f, (AJ f : J → ℂ) =ᵐ[μJ]
      fun x ↦ ∫ y, φ (x / y) * f y ∂μJ := by
    intro f
    filter_upwards [hardySobolevConvolution_apply μJ mJ a b s hab hs φ
      hφ.measurable.aemeasurable hφc hB f] with x hx
    exact hx.2.trans (lcaConvolution_haar_input φ f x)
  exact weightedOperator_sews_of_quotient_rows hW hc w hw
    (fun y ↦ NNReal.coe_pos.mp (hwpos y)) hGwt hJwt φ hφ hφc AG AJ hAG hAJ

end HardySobolev

end ConvolutionTransport


section StageData

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal InnerProductSpace NumberField.AdeleRing Pointwise

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ" => SIdeleQuotient F S
local notation "μG" => ideleClassTamagawaMeasure F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "mG" => continuousIdeleClassNorm F
local notation "mJ" => continuousSIdeleQuotientNorm F S
local notation "νG(" a "," b "," s ")" => intervalSobolevMeasure μG (logIdeleClassNorm F) a b s
local notation "νJ(" a "," b "," s ")" => intervalSobolevMeasure μJ (logSIdeleQuotientNorm F S) a b s
local notation "WG(" a "," b "," s ")" => CompactIntervalSobolev μG (logIdeleClassNorm F) a b s
local notation "WJ(" a "," b "," s ")" => CompactIntervalSobolev μJ (logSIdeleQuotientNorm F S) a b s

/-- The same arithmetic quotient map and normalization are used for Haar differentiation
and every Sobolev interval. -/
structure ArithmeticSynchronizedStage (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) where
  quotient : (IdeleClassGroup (𝓞 F) F) →ₜ* (SIdeleQuotient F S)
  isOpenQuotient : IsOpenQuotientMap quotient
  preservesNorm : ∀ x, sIdeleQuotientNorm F S (quotient x) = ideleClassNorm F x
  quotient_on_representatives : ∀ u : (integralAdelesOutside F S)ˣ,
    quotient (QuotientGroup.mk (integralIdeleInsertion F S u)) =
      QuotientGroup.mk (Units.map
        ((adeleProjection F S).comp (integralAdelesOutside F S).subtype).toMonoidHom u)
  haarFactor : ℝ≥0
  haarFactor_ne_zero : haarFactor ≠ 0
  map_haar : (ideleClassTamagawaMeasure F).map quotient = (haarFactor : ℝ≥0∞) • (sLocalQuotientTamagawaMeasure F S)
  normOne_mass : normOneIdeleClassTamagawaMeasure F univ =
    (haarFactor : ℝ≥0∞) * sLocalNormOneQuotientMeasure F S univ
  globalWindow : ℕ → Set (IdeleClassGroup (𝓞 F) F)
  localWindow : ℕ → Set (SIdeleQuotient F S)
  global_dPrime : IsDPrimeSequence (ideleClassTamagawaMeasure F) globalWindow
  local_dPrime : IsDPrimeSequence (sLocalQuotientTamagawaMeasure F S) localWindow
  isOpen_window : ∀ n, IsOpen (globalWindow n) ∧ IsOpen (localWindow n)
  image_window : ∀ n, quotient '' globalWindow n = localWindow n
  map_normalized_window : ∀ n,
    ((((ideleClassTamagawaMeasure F) (globalWindow n))⁻¹ • (ideleClassTamagawaMeasure F).restrict (globalWindow n)).map quotient) =
      ((sLocalQuotientTamagawaMeasure F S) (localWindow n))⁻¹ • (sLocalQuotientTamagawaMeasure F S).restrict (localWindow n)

variable (D : ArithmeticSynchronizedStage F S)

/-- The Haar factor of the arithmetic stage also transports the native interval measure. -/
theorem ArithmeticSynchronizedStage.measurePreserving_interval (a b s : ℝ) :
    MeasurePreserving D.quotient (νG(a,b,s)) ((D.haarFactor : ℝ≥0∞) • νJ(a,b,s)) :=
  measurePreserving_globalToSemilocalInterval D.quotient D.preservesNorm D.map_haar a b s

end StageData


section StripOperator

open MeasureTheory NumberField Set

set_option quotPrecheck false
set_option maxSynthPendingDepth 8
open scoped ENNReal NNReal InnerProductSpace

variable {F : Type*} [Field F] [NumberField F] {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ" => SIdeleQuotient F S
local notation "μG" => ideleClassTamagawaMeasure F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "mG" => continuousIdeleClassNorm F
local notation "mJ" => continuousSIdeleQuotientNorm F S
local notation "νG(" a "," b "," s ")" => intervalSobolevMeasure μG (logIdeleClassNorm F) a b s
local notation "νJ(" a "," b "," s ")" => intervalSobolevMeasure μJ (logSIdeleQuotientNorm F S) a b s

local notation "WG(" a "," b "," s ")" =>
  CompactIntervalSobolev μG (logIdeleClassNorm F) a b s
local notation "WJ(" a "," b "," s ")" =>
  CompactIntervalSobolev μJ (logSIdeleQuotientNorm F S) a b s

set_option maxHeartbeats 2500000 in
/-- At a fixed arithmetic stage and common interval, convolution after projection
is the isometric transport of the inherited local compression, scaled by the
Haar volume ratio. The local projection is inherited from the global one. -/
theorem arithmetic_projectedConvolution_sews
    (q : C𝔽 →ₜ* Jₛ) (hq : IsOpenQuotientMap q)
    (hn : ∀ g, sIdeleQuotientNorm F S (q g) = ideleClassNorm F g)
    {c : ℝ≥0} (hc : c ≠ 0) (hmap : (μG).map q = c • μJ)
    (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hW : MeasurePreserving q (νG(-α,α,s)) ((c : ℝ≥0∞) • νJ(-α,α,s)))
    (φ : Jₛ → ℂ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφG : HasCompactSupport (φ ∘ q)) (hB : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C) :
    let U : WJ(-α,α,s) →ₗᵢ[ℂ] WG(-α,α,s) := normalizedLpPullback hW hc
    let V : WJ(-α,α,s) →L[ℂ] WG(-α,α,s) := U.toContinuousLinearMap
    let PG : WG(-α,α,s) →L[ℂ] WG(-α,α,s) := spectralProjection (F := F) a hα hs
    let PJ : WJ(-α,α,s) →L[ℂ] WJ(-α,α,s) := V.adjoint ∘L PG ∘L V
    let AG : WG(-α,α,s) →L[ℂ] WG(-α,α,s) := hardySobolevConvolution μG mG (-α) α s (neg_le_self hα) hs (φ ∘ q)
      (hφ.measurable.comp hW.measurable).aemeasurable hφG
      (hB.elim fun C hC ↦ ⟨C, fun x ↦ hC (q x)⟩)
    let AJ : WJ(-α,α,s) →L[ℂ] WJ(-α,α,s) := hardySobolevConvolution μJ mJ (-α) α s (neg_le_self hα) hs φ
      hφ.measurable.aemeasurable hφc hB
    AG ∘L PG =
      ((c : ℝ) : ℂ) • (V ∘L (AJ ∘L PJ) ∘L V.adjoint) := by
  intro U V PG PJ AG AJ
  let Tg := hardySobolevTranslation μG mG (-α) α s (neg_le_self hα) hs
  obtain ⟨U₀, hrep, hrange⟩ := normalizedWeightedPullback_range_eq_quotientFixed q hq hn c hc
    hmap (neg_le_self hα) hs
  have heq : U = U₀ := by
    ext f : 1
    exact Lp.ext ((normalizedLpPullback_ae hW hc f).trans (hrep f).symm)
  have hRange : U.toLinearMap.range = actionIsotype (Tg.comp q.toMonoidHom.ker.subtype) 1 :=
    heq.symm ▸ hrange
  have hPrange (x : Lp ℂ 2 (νJ(-α,α,s))) : PG (U x) ∈ U.toLinearMap.range := by
    have hx : U x ∈ U.toLinearMap.range := ⟨x, rfl⟩
    rw [hRange] at hx ⊢
    have hfix (g : q.toMonoidHom.ker) : Tg g.val (U x) = U x := by
      simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, PontryaginDual.one_apply,
        Circle.coe_one, one_smul] using (mem_actionIsotype _ _ _).1 hx g
    apply (mem_actionIsotype _ _ _).2
    intro g
    simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, PontryaginDual.one_apply,
      Circle.coe_one, one_smul] using spectralProjection_mem_quotientFixed q hn a hα hs (U x) hfix g
  have hunit : V.adjoint ∘L V = ContinuousLinearMap.id ℂ _ :=
    (ContinuousLinearMap.isometry_iff_adjoint_comp_self V).mp U.isometry
  have hPU : PG ∘L V = V ∘L PJ := by
    ext x : 1
    obtain ⟨y, hy⟩ := hPrange x
    change V y = PG (V x) at hy
    change PG (V x) = V (V.adjoint (PG (V x)))
    rw [← hy, show V.adjoint (V y) = y from DFunLike.congr_fun hunit y]
  have hsew : AG = ((c : ℝ) : ℂ) • (V ∘L AJ ∘L V.adjoint) :=
    hardySobolevConvolution_sews_normalizedPullback mG mJ q.toMonoidHom
      (fun g ↦ (hn g).symm) hc (-α) α s (neg_le_self hα) hs hW φ hφ hφc hφG hB
  have hPG : PG.adjoint = PG := isSelfAdjoint_starProjection _
  have hPJ : PJ.adjoint = PJ := by
    dsimp [PJ]
    simp only [ContinuousLinearMap.adjoint_comp, hPG, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  have hPV : V.adjoint ∘L PG = PJ ∘L V.adjoint := by
    simpa only [ContinuousLinearMap.adjoint_comp, hPG, hPJ] using
      congrArg ContinuousLinearMap.adjoint hPU
  rw [hsew]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hPV]

end StripOperator


section PublishedAction

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal InnerProductSpace NumberField.AdeleRing Pointwise

set_option quotPrecheck false
set_option maxSynthPendingDepth 8

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instSIdeleQuotientMeasurableSpaceSec1 instSIdeleQuotientBorelSpaceSec1
  instSIdeleQuotientT2Sec1 instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Jₛ" => SIdeleQuotient F S
local notation "μG" => ideleClassTamagawaMeasure F
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "mG" => continuousIdeleClassNorm F
local notation "mJ" => continuousSIdeleQuotientNorm F S
local notation "νG(" a "," b "," s ")" => intervalSobolevMeasure μG (logIdeleClassNorm F) a b s
local notation "νJ(" a "," b "," s ")" => intervalSobolevMeasure μJ (logSIdeleQuotientNorm F S) a b s
local notation "WG(" a "," b "," s ")" => CompactIntervalSobolev μG (logIdeleClassNorm F) a b s
local notation "WJ(" a "," b "," s ")" => CompactIntervalSobolev μJ (logSIdeleQuotientNorm F S) a b s

local notation "AP(" a "," hα "," hs "," φ ")" =>
  (hardySobolevTestAction μG mG _ _ _ (neg_le_self hα) hs φ).comp
    (spectralProjection (F := F) a hα hs)

/-- The auxiliary convolution at the quotient agrees with the actual Bruhat
convolution after the global spectral projection is applied. -/
theorem ArithmeticSynchronizedStage.stripTestAction_sews (D : ArithmeticSynchronizedStage F S)
    (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (φ : BruhatCompactSupport C𝔽) (φJ : Jₛ → ℂ) (hφJ : Continuous φJ)
    (hφJc : HasCompactSupport φJ) (hdesc : φ.val = φJ ∘ D.quotient) :
    let hW := D.measurePreserving_interval (-α) α s
    let U : WJ(-α,α,s) →ₗᵢ[ℂ] WG(-α,α,s) := normalizedLpPullback hW D.haarFactor_ne_zero
    let V : WJ(-α,α,s) →L[ℂ] WG(-α,α,s) := U.toContinuousLinearMap
    let PJ : WJ(-α,α,s) →L[ℂ] WJ(-α,α,s) :=
      V.adjoint ∘L (spectralProjection (F := F) a hα hs) ∘L V
    let AJ : WJ(-α,α,s) →L[ℂ] WJ(-α,α,s) := hardySobolevConvolution μJ mJ (-α) α s (neg_le_self hα) hs φJ
      hφJ.measurable.aemeasurable hφJc (hφJc.exists_bound_of_continuous hφJ)
    AP(a,hα,hs,φ) = ((D.haarFactor : ℝ) : ℂ) • (V ∘L (AJ ∘L PJ) ∘L V.adjoint) := by
  have hB := hφJc.exists_bound_of_continuous hφJ
  have hGc := hasCompactSupport_comp_globalToSemilocal D.quotient D.preservesNorm hφJc
  have hgm : AEMeasurable φ.val μG := by
    rw [hdesc]
    exact (hφJ.measurable.comp D.quotient.continuous.measurable).aemeasurable
  have hgb : ∃ C : ℝ, ∀ x, ‖φ.val x‖ ≤ C := by
    rw [hdesc]
    exact hB.elim fun C hC ↦ ⟨C, fun x ↦ hC (D.quotient x)⟩
  have ha := hardySobolevConvolution_eq_testAction μG mG (-α) α s (neg_le_self hα) hs φ hgm hgb
  have hf := arithmetic_projectedConvolution_sews D.quotient D.isOpenQuotient D.preservesNorm
    D.haarFactor_ne_zero D.map_haar a hα hs (D.measurePreserving_interval (-α) α s)
    φJ hφJ hφJc hGc hB
  have he : hardySobolevConvolution μG mG (-α) α s (neg_le_self hα) hs (φJ ∘ D.quotient)
      (hφJ.measurable.comp D.quotient.continuous.measurable).aemeasurable hGc
      (hB.elim fun C hC ↦ ⟨C, fun x ↦ hC (D.quotient x)⟩) =
      hardySobolevConvolution μG mG (-α) α s (neg_le_self hα) hs φ.val hgm φ.property.2 hgb := by
    congr 1
    exact hdesc.symm
  dsimp only at hf ⊢
  rw [he, ha] at hf
  exact hf

end PublishedAction

end

end RiemannMasullo
