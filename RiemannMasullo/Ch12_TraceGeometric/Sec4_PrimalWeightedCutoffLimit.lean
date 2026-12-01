module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_TwoTateWeightedCutoff
import RiemannMasullo.ForMathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal NumberField.AdeleRing Topology

public noncomputable section

namespace RiemannMasullo

set_option quotPrecheck false

variable {F : Type*} [Field F] [NumberField F]
variable {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSAdeleMeasurableSpaceSec1

local notation "Aₛ" => SAdeleRing F S
local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Bₛ" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "Jₛ" => SIdeleQuotient F S
local notation "νₛ" => sAdditiveTamagawaMeasure F S
local notation "μₛ" => sMultiplicativeTamagawaMeasure F S
local notation "ψₛ" => sAdeleStandardCharacter F S
local notation "normS(" g ")" => ((sIdeleNorm F S g).val : ℝ)
local notation "prodNorm(" u ")" =>
  ((∏ w : InfinitePlace F, ‖(u : Aₛ).1 w‖ ^ w.mult) * ∏ v : S, ‖(u : Aₛ).2 v‖)
local notation "weight(" s "," u ")" => ((prodNorm(u) : ℝ) : ℂ) ^ s
local notation "mₛ" => sIdeleQuotientNorm F S
local notation "chart(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) mₛ (isProperMap_sIdeleQuotientNorm F S).continuous
    ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)

private theorem primalProdNorm_eq_unitNorm (g : Iₛ) : prodNorm(g.val) = normS(g) := by
  let evaluate : (Iₛ →* ℝ≥0ˣ) →* ℝ :=
    NNReal.toRealHom.toMonoidHom.comp ((Units.coeHom ℝ≥0).comp (MonoidHom.eval g))
  change prodNorm(g.val) = evaluate (sIdeleNorm F S)
  simp only [sIdeleNorm, map_mul, map_prod]
  rfl

private theorem weight_unit (s : ℂ) (g : Iₛ) : weight(s,g.val) = (normS(g) : ℂ) ^ s := by
  rw [primalProdNorm_eq_unitNorm]

private theorem sLocalSchwartzBruhat_additive_integrable (η : Bₛ) :
    Integrable (fun x : Aₛ ↦ η (Multiplicative.ofAdd x)) νₛ := by
  let μ : Measure (Multiplicative Aₛ) := νₛ
  have hν : (νₛ).IsAddHaarMeasure := sLocalTrace_additiveHaar
  let : μ.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hν.toIsFiniteMeasureOnCompacts
      toIsOpenPosMeasure := hν.toIsOpenPosMeasure
      map_mul_left_eq_self := fun x ↦ hν.map_add_left_eq_self x.toAdd }
  let (v : S) : LocallyCompactSpace (v.val.adicCompletion F) := locallyCompactSpace_adicCompletion _
  let : T2Space (Multiplicative Aₛ) := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : LocallyCompactSpace (Multiplicative Aₛ) := inferInstanceAs (LocallyCompactSpace Aₛ)
  let : BorelSpace (Multiplicative Aₛ) := sAdeleRing_borelSpace (F := F) (S := S)
  exact SchwartzBruhat.integrable μ η

private theorem continuous_sLocalTamagawaFourier_of_integrable
    {f : Aₛ → ℂ} (hf : Integrable f νₛ) :
    Continuous (tamagawaFourier νₛ ψₛ f) := by
  let (v : S) : ProperSpace (v.val.adicCompletion F) := properSpace_adicCompletion v.val
  let (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  let : T2Space Aₛ := inferInstanceAs (T2Space
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : LocallyCompactSpace Aₛ := inferInstanceAs (LocallyCompactSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : SigmaCompactSpace Aₛ := inferInstanceAs (SigmaCompactSpace
    (((w : InfinitePlace F) → w.Completion) × ((v : S) → v.val.adicCompletion F)))
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  let : (νₛ).IsAddHaarMeasure := sLocalTrace_additiveHaar
  let G := Multiplicative Aₛ
  let μ : Measure G := νₛ
  let : T2Space G := inferInstanceAs (T2Space Aₛ)
  let : LocallyCompactSpace G := inferInstanceAs (LocallyCompactSpace Aₛ)
  let : BorelSpace G := sAdeleRing_borelSpace (F := F) (S := S)
  let : μ.Regular := addHaar_regular_of_sigmaCompactSpace νₛ
  let fG (x : G) : ℂ := f x.toAdd
  have hfG : Integrable fG μ := hf
  obtain ⟨e, he, _⟩ := sAdditiveTamagawaMeasure_selfDual F S
  have hFourier : tamagawaFourier νₛ ψₛ f =
      fun y : Aₛ => lcaFourier μ fG (e (Multiplicative.ofAdd y)) := by
    funext y
    exact tamagawaFourier_eq_lcaFourier νₛ ψₛ f y (e (Multiplicative.ofAdd y))
      (fun x => (he y x).trans (congrArg ψₛ (mul_comm y x)))
  rw [hFourier]
  exact (continuous_lcaFourier μ hfG).comp (e.continuous.comp continuous_ofAdd)

/-- The uncut imaginary norm power gives a continuous inverse Fourier transform
of the weighted Schwartz–Bruhat source on the additive S-adeles. -/
theorem continuous_sLocalTraceFourierCutoff_productNorm_cpow
    (η : Bₛ) (s : ℂ) (hs : s.re = 0) :
    Continuous (sLocalTraceFourierCutoff (fun u ↦ weight(s,u)) η) := by
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  let p (u : Aₛ) : ℝ := prodNorm(u)
  let a (u : Aₛ) : ℂ := Complex.exp ((Real.log (p u) : ℂ) * s)
  let f (u : Aₛ) : ℂ := sAdeleSchwartzFourier η (Multiplicative.ofAdd u)
  let g (u : Aₛ) : ℂ := a u * f u
  have hp : Continuous p :=
    (continuous_finsetProd _ (fun w _ ↦ ((continuous_apply w).comp continuous_fst).norm.pow _)).mul
      (continuous_finsetProd _ (fun v _ ↦ ((continuous_apply v).comp continuous_snd).norm))
  have ha : Measurable a :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hp.measurable)).mul_const s)
  have hnorm (u : Aₛ) : ‖a u‖ = 1 := by
    simp [a, Complex.norm_exp, Complex.mul_re, hs]
  have hf : Integrable f νₛ := sLocalSchwartzBruhat_additive_integrable _
  have hg : Integrable g νₛ :=
    hf.mono (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun u => by simp [g, hnorm])
  have hUnits : ∀ᵐ u ∂νₛ, u ∈ range (Units.val : Iₛ → Aₛ) :=
    (measure_eq_zero_iff_ae_notMem.mp sLocalTrace_nonunits_null).mono fun _ hu ↦ not_not.mp hu
  have haEq : (fun u => weight(s,u)) =ᵐ[νₛ] a := by
    filter_upwards [hUnits] with u hu
    obtain ⟨z, rfl⟩ := hu
    have hpos : 0 < prodNorm(z.val) := by
      rw [primalProdNorm_eq_unitNorm]
      exact NNReal.coe_pos.mpr (Units.zero_lt _)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      ← Complex.ofReal_log hpos.le]
  have hcut : sLocalTraceFourierCutoff (fun u ↦ weight(s,u)) η =
      fun x : Aₛ => tamagawaFourier νₛ ψₛ g (-x) := by
    funext x
    let k (u : Aₛ) : ℂ := star (ψₛ (u * -x) : ℂ)
    change (∫ u, (weight(s,u) * f u) * k u ∂νₛ) = ∫ u, g u * k u ∂νₛ
    exact integral_congr_ae (haEq.mono fun u hu => congrArg (fun z : ℂ => (z * f u) * k u) hu)
  rw [hcut]
  exact (continuous_sLocalTamagawaFourier_of_integrable hg).comp continuous_neg


set_option maxHeartbeats 600000 in
/-- Bounded cutoffs of the imaginary norm power converge pointwise in the
inverse additive Fourier transform. Only S-idelic convergence and bounds
are needed since the nonunits have additive measure zero. -/
theorem tendsto_sLocalTraceFourierCutoff_productNorm_cpow
    (η : Bₛ) (s : ℂ) (hs : s.re = 0)
    (ρ : ℕ → Aₛ → ℂ) (q : ℕ → Iₛ → ℂ)
    (hρ : ∀ n g, ρ n g.val = q n g * (normS(g) : ℂ) ^ s)
    (hBound : ∀ n g, ‖q n g‖ ≤ 1) (hLim : ∀ g, Tendsto (fun n ↦ q n g) atTop (𝓝 1))
    (hRealize : ∀ n, ∃ h : Bₛ, ∀ u : Aₛ,
      h (Multiplicative.ofAdd u) = ρ n u * sAdeleSchwartzFourier η (Multiplicative.ofAdd u))
    (x : Aₛ) :
    Tendsto (fun n ↦ sLocalTraceFourierCutoff (ρ n) η x) atTop
      (𝓝 (sLocalTraceFourierCutoff (fun u ↦ weight(s,u)) η x)) := by
  let : BorelSpace Aₛ := sAdeleRing_borelSpace
  choose h hH using hRealize
  let f (u : Aₛ) := sAdeleSchwartzFourier η (Multiplicative.ofAdd u)
  have hF : Integrable f νₛ := sLocalSchwartzBruhat_additive_integrable _
  have hUnits : ∀ᵐ u ∂νₛ, u ∈ range (Units.val : Iₛ → Aₛ) :=
    (measure_eq_zero_iff_ae_notMem.mp sLocalTrace_nonunits_null).mono fun _ hu ↦ not_not.mp hu
  obtain ⟨e, he, _⟩ := sAdditiveTamagawaMeasure_selfDual F S
  let k (u : Aₛ) : ℂ := star (ψₛ (u * -x) : ℂ)
  have hk : Continuous k := by
    have heq : k = fun u : Aₛ ↦ star (e (Multiplicative.ofAdd (-x)) (Multiplicative.ofAdd u) : ℂ) := by
      funext u
      rw [he (-x) u, mul_comm]
    rw [heq]
    exact continuous_star.comp (continuous_subtype_val.comp
      ((e (Multiplicative.ofAdd (-x))).continuous.comp continuous_ofAdd))
  change Tendsto (fun n ↦ ∫ u, (ρ n u * f u) * k u ∂νₛ) atTop
    (𝓝 (∫ u, (weight(s,u) * f u) * k u ∂νₛ))
  apply tendsto_integral_of_dominated_convergence (fun u ↦ ‖f u‖)
  · intro n
    refine (((schwartzBruhat_continuous (h n)).comp continuous_ofAdd).mul hk).aestronglyMeasurable.congr ?_
    exact ae_of_all _ fun u ↦ congrArg (· * k u) (hH n u)
  · exact hF.norm
  · intro n
    filter_upwards [hUnits] with u hu
    obtain ⟨g, rfl⟩ := hu
    have hn : ‖(normS(g) : ℂ) ^ s‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)), hs,
        Real.rpow_zero]
    simp only [hρ, norm_mul, hn, mul_one, k, norm_star, Circle.norm_coe]
    exact mul_le_of_le_one_left (norm_nonneg _) (hBound n g)
  · filter_upwards [hUnits] with u hu
    obtain ⟨g, rfl⟩ := hu
    simpa only [hρ, weight_unit, one_mul] using
      (((hLim g).mul_const ((normS(g) : ℂ) ^ s)).mul_const (f g.val)).mul_const (k g.val)

set_option maxHeartbeats 600000 in
/-- A common integrable half-density bound identifies the limit of the
primal cutoff zeta integrals with the uncut primal zeta integral. -/
theorem tendsto_sLocalTraceFourierCutoff_primalZeta_of_dominated
    (η : Bₛ) (χ : PontryaginDual Jₛ) (w s : ℂ) (hw : w.re = 1 / 2) (hs : s.re = 0)
    (ρ : ℕ → Aₛ → ℂ) (q : ℕ → Iₛ → ℂ)
    (hρ : ∀ n g, ρ n g.val = q n g * (normS(g) : ℂ) ^ s)
    (hBound : ∀ n g, ‖q n g‖ ≤ 1) (hLim : ∀ g, Tendsto (fun n ↦ q n g) atTop (𝓝 1))
    (hRealize : ∀ n, ∃ h : Bₛ, ∀ u : Aₛ,
      h (Multiplicative.ofAdd u) = ρ n u * sAdeleSchwartzFourier η (Multiplicative.ofAdd u))
    (M : Iₛ → ℝ) (hM : Integrable M μₛ)
    (hDom : ∀ n, ∀ᵐ g ∂μₛ, Real.sqrt normS(g) *
      ‖sLocalTraceFourierCutoff (ρ n) η g.val‖ ≤ M g) :
    let F (n : ℕ) (g : Iₛ) := sLocalTraceFourierCutoff (ρ n) η g.val *
      chart(χ) w (QuotientGroup.mk g)
    let G (g : Iₛ) := sLocalTraceFourierCutoff (fun u ↦ weight(s,u)) η g.val *
      chart(χ) w (QuotientGroup.mk g)
    Integrable G μₛ ∧
      Tendsto (fun n ↦ ∫ g, F n g ∂μₛ) atTop (𝓝 (∫ g, G g ∂μₛ)) := by
  intro F G
  have hPointwise := tendsto_sLocalTraceFourierCutoff_productNorm_cpow η s hs ρ q
    hρ hBound hLim hRealize
  choose h hH using hRealize
  choose f hF _ using fun n ↦ sLocalTraceFourierCutoff_exists_of_mul_fourier
    (ρ n) η (h n) (hH n)
  have hNorm (g : Iₛ) : ‖chart(χ) w (QuotientGroup.mk g)‖ = Real.sqrt normS(g) := by
    change ‖(χ (QuotientGroup.mk g) : ℂ) *
      (((mₛ (QuotientGroup.mk g)).val : ℝ) : ℂ) ^ w‖ = _
    rw [norm_mul, Circle.norm_coe, one_mul, sIdeleQuotientNorm_mk,
      Complex.norm_cpow_eq_rpow_re_of_pos (NNReal.coe_pos.mpr (Units.zero_lt _)), hw, Real.sqrt_eq_rpow]
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μₛ := by
    refine (sLocalIdelicZetaIntegral_integrable (f n) (chart(χ) w)
      ⟨χ, w, by norm_num [hw], rfl⟩).aestronglyMeasurable.congr ?_
    exact ae_of_all _ fun g ↦ congrArg (· * chart(χ) w (QuotientGroup.mk g)) (hF n g.val).symm
  have hBounds (n : ℕ) : ∀ᵐ g ∂μₛ, ‖F n g‖ ≤ M g := by
    filter_upwards [hDom n] with g hg
    change ‖sLocalTraceFourierCutoff (ρ n) η g.val * chart(χ) w (QuotientGroup.mk g)‖ ≤ _
    rw [norm_mul, hNorm, mul_comm]
    exact hg
  have hPt : ∀ᵐ g ∂μₛ, Tendsto (fun n ↦ F n g) atTop (𝓝 (G g)) :=
    ae_of_all _ fun g ↦ (hPointwise g.val).mul_const _
  refine ⟨hM.mono' (aestronglyMeasurable_of_tendsto_ae _ hMeas hPt) ?_,
    tendsto_integral_of_dominated_convergence M hMeas hM hBounds hPt⟩
  filter_upwards [ae_all_iff.2 hBounds, hPt] with g hg hLim'
  exact le_of_tendsto hLim'.norm (Eventually.of_forall hg)


/-- Paper: (12.4.1.22)–(12.4.1.28), pp. 518–519.
A common integrable half-density bound for the inverse Fourier cutoffs gives
the two-Tate-factor identity for the uncut primal zeta integral. -/
theorem sLocalTraceFourierCutoff_primalZeta_eq_twoTate_of_dominated
    (η : Bₛ) (χ : PontryaginDual Jₛ) (w s : ℂ) (hw : w.re = 1 / 2) (hs : s.re = 0)
    (ρ : ℕ → Aₛ → ℂ) (q : ℕ → Iₛ → ℂ)
    (hρ : ∀ n g, ρ n g.val = q n g * (normS(g) : ℂ) ^ s)
    (hBound : ∀ n g, ‖q n g‖ ≤ 1) (hLim : ∀ g, Tendsto (fun n ↦ q n g) atTop (𝓝 1))
    (hRealize : ∀ n, ∃ h : Bₛ, ∀ u : Aₛ,
      h (Multiplicative.ofAdd u) = ρ n u * sAdeleSchwartzFourier η (Multiplicative.ofAdd u))
    (M : Iₛ → ℝ) (hM : Integrable M μₛ)
    (hDom : ∀ n, ∀ᵐ g ∂μₛ, Real.sqrt normS(g) *
      ‖sLocalTraceFourierCutoff (ρ n) η g.val‖ ≤ M g) :
    let G (g : Iₛ) := sLocalTraceFourierCutoff (fun u ↦ weight(s,u)) η g.val *
      chart(χ) w (QuotientGroup.mk g)
    Integrable G μₛ ∧
      (∫ g, G g ∂μₛ) = sLocalRhoFactor (chart(χ) w) *
        sLocalRhoFactor (chart(χ⁻¹) (1 + s - w)) *
        sLocalIdelicZetaIntegral η (chart(χ) (w - s)) := by
  obtain ⟨hInt, hPrimal⟩ := tendsto_sLocalTraceFourierCutoff_primalZeta_of_dominated
    η χ w s hw hs ρ q hρ hBound hLim hRealize M hM hDom
  have hTate := tendsto_sLocalZetaIntegral_twoTate_weightedFourierCutoff
    η χ w s hw hs ρ q hρ hBound hLim hRealize
  exact ⟨hInt, tendsto_nhds_unique hPrimal hTate⟩

end RiemannMasullo
