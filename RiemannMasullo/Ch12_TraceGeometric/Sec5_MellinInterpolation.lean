module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5
public import RiemannMasullo.Ch11_ShellStructure.Sec3
public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec4
import RiemannMasullo.Ch10_TraceSpectral.Sec1

/-! # Mellin data in a prescribed open norm interval

The two polar terms on p. 520 and, more generally, finitely many complex Mellin
evaluations can be separated without leaving any prescribed open log-norm interval.
-/

public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology ContDiff

namespace RiemannMasullo

set_option quotPrecheck false

local notation "E(" z ", " x ")" => Complex.exp ((z : ℂ) * (x : ℝ))
local notation "Lap(" g ", " z ")" => (∫ x : ℝ, (g : ℝ → ℂ) x * E(z, x))

private theorem exp_hasDeriv (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ E(z, t)) (z * E(z, x)) x := by
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_comm] using ((Complex.ofRealCLM.hasDerivAt.const_mul z).cexp :
    HasDerivAt (fun t : ℝ ↦ E(z, t)) _ x)

/-- A first-order differential operator multiplies the bilateral Laplace transform
by a linear polynomial without enlarging the support of the input. -/
private theorem laplace_deriv_add (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g) (hc : HasCompactSupport g)
    (w z : ℂ) : Lap((fun x ↦ deriv g x + w * g x), z) = (w - z) * Lap(g, z) := by
  let e (x : ℝ) := E(z, x)
  have he : Continuous e := by fun_prop
  have hg' := hg.continuous_deriv (by simp)
  have hi : Integrable (fun x ↦ g x * e x) := (hg.continuous.mul he).integrable_of_hasCompactSupport hc.mul_right
  have hi' : Integrable (fun x ↦ deriv g x * e x) := (hg'.mul he).integrable_of_hasCompactSupport hc.deriv.mul_right
  have prod (x : ℝ) : HasDerivAt (fun t ↦ g t * e t) (deriv g x * e x + z * (g x * e x)) x := by
    convert ((hg.differentiable (by simp)).differentiableAt.hasDerivAt.mul (exp_hasDeriv z x)) using 1
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable prod (hi'.add (hi.const_mul z)) hi
  rw [integral_add hi' (hi.const_mul z), integral_const_mul] at h
  change (∫ x, (deriv g x + w * g x) * e x) = _
  calc
    _ = ∫ x, deriv g x * e x + w * (g x * e x) := by congr 1; funext x; ring
    _ = _ := by
      rw [integral_add hi' (hi.const_mul w), integral_const_mul]
      change _ = (w - z) * ∫ x, g x * e x
      linear_combination h

private theorem exists_laplace_selector {l r : ℝ} (hlr : l < r) (s : ℂ) (Z : Finset ℂ) (hs : s ∉ Z) :
    ∃ g : ℝ → ℂ, ContDiff ℝ (∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo l r ∧
      Lap(g, s) ≠ 0 ∧ ∀ z ∈ Z, Lap(g, z) = 0 := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    let c := (l + r) / 2
    let B : ContDiffBump c := ⟨(r - l) / 8, (r - l) / 4, by linarith, by linarith⟩
    let g (x : ℝ) : ℂ := (B x : ℂ) * E((-s), x)
    have hB : 0 < ∫ x : ℝ, B x := integral_pos_of_integrable_nonneg_ne_zero
      B.continuous (B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport)
      (fun _ ↦ B.nonneg) (x := c) (by rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le)]; exact one_ne_zero)
    have hg : ContDiff ℝ (∞) g := (Complex.ofRealCLM.contDiff.comp B.contDiff).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
    have hband : tsupport g ⊆ Ioo l r := by
      apply (tsupport_mul_subset_left (f := fun x : ℝ ↦ (B x : ℂ)) (g := fun x ↦ E((-s), x))).trans
      have hh : tsupport (fun x : ℝ ↦ (B x : ℂ)) ⊆ tsupport B :=
        closure_mono fun x hx hzero ↦ hx (by simp [hzero])
      apply hh.trans
      rw [B.tsupport_eq]
      intro x hx
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      change -( (r - l) / 4) ≤ x - (l + r) / 2 ∧ x - (l + r) / 2 ≤ (r - l) / 4 at hx
      constructor <;> linarith [hx.1, hx.2]
    have hcomp : HasCompactSupport g := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (hband.trans Ioo_subset_Icc_self)
    refine ⟨g, hg, hcomp, hband, ?_, by simp⟩
    have he (x : ℝ) : g x * E(s, x) = (B x : ℂ) := by
      simp only [g, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
    simp_rw [he]
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hB.ne'
  | insert w Z hw ih =>
    obtain ⟨g, hg, hc, hb, hv, hzero⟩ := ih (fun h ↦ hs (Finset.mem_insert_of_mem h))
    let f (x : ℝ) := deriv g x + w * g x
    have hf : ContDiff ℝ (∞) f := (contDiff_infty_iff_deriv.mp hg).2.add (contDiff_const.mul hg)
    have hsub : tsupport f ⊆ tsupport g := (tsupport_binop_subset (· + ·) (zero_add (0 : ℂ)) _ _).trans
      (union_subset tsupport_deriv_subset (tsupport_mul_subset_right (f := fun _ ↦ w) (g := g)))
    refine ⟨f, hf, hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hb, ?_, ?_⟩
    · rw [laplace_deriv_add g hg hc]
      apply mul_ne_zero _ hv
      exact sub_ne_zero.mpr (fun he ↦ hs (he ▸ Finset.mem_insert_self _ _))
    · intro z hz
      rw [laplace_deriv_add g hg hc]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp
      · rw [hzero z hz, mul_zero]

attribute [local instance] instIdeleClassMeasurableSpaceSec1
  instIdeleClassBorelSpaceSec1 instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "nrm(" x ")" => (((ideleClassNorm F x).val : ℝ≥0) : ℝ)
local notation "radial(" φ ")" => (∀ x y : C𝔽, ideleClassNorm F x = ideleClassNorm F y →
  (φ : 𝒟).val x = (φ : 𝒟).val y)
local notation "band(" φ ", " l ", " r ")" => (tsupport (φ : 𝒟).val ⊆ {x | Real.log (nrm(x)) ∈ Ioo l r})
local notation "μ₁" => normOneIdeleClassTamagawaMeasure F

private def intervalRadialTests (l r : ℝ) : Submodule ℂ 𝒟 where
  carrier := {φ | band(φ, l, r) ∧ radial(φ)}
  zero_mem' := by
    have hz : (0 : 𝒟).val = (fun _ ↦ 0) := rfl
    simp [hz, tsupport]
  add_mem' {φ ψ} hf hg := by
    have hv (x : C𝔽) : (φ + ψ).val x = φ.val x + ψ.val x := rfl
    exact ⟨(tsupport_binop_subset (· + ·) (zero_add (0 : ℂ)) _ _).trans (union_subset hf.1 hg.1),
      fun x y h ↦ by rw [hv, hv, hf.2 x y h, hg.2 x y h]⟩
  smul_mem' c φ h := by
    have hv (x : C𝔽) : (c • φ).val x = c * φ.val x := rfl
    exact ⟨(tsupport_smul_subset_right (fun _ : C𝔽 ↦ c) _).trans h.1,
      fun x y he ↦ by rw [hv, hv, h.2 x y he]⟩

/-- Paper: (7.4.1.1), p. 366. Evaluation at a fixed parameter of the Mellin transform
in the trivial character component, as a complex-linear functional on compact tests. -/
@[expose] def nuclearityTestMellinLinear (z : ℂ) : 𝒟 →ₗ[ℂ] ℂ where
  toFun φ := nuclearityTestMellin 1 φ z
  map_add' φ ψ := by
    have hv (x : C𝔽) : (φ + ψ).val x = φ.val x + ψ.val x := rfl
    simp only [nuclearityTestMellin, hv, add_mul, integral_add
      ((nuclearityTestMellin_integrable 1 φ).1 z) ((nuclearityTestMellin_integrable 1 ψ).1 z)]
  map_smul' c φ := by
    have hv (x : C𝔽) : (c • φ).val x = c * φ.val x := rfl
    simp only [nuclearityTestMellin, hv, mul_assoc, integral_const_mul, RingHom.id_apply, smul_eq_mul]

/-- The linear functional evaluates the idèle class Mellin integral at its parameter. -/
theorem nuclearityTestMellinLinear_apply (z : ℂ) (φ : 𝒟) :
    nuclearityTestMellinLinear z φ = nuclearityTestMellin 1 φ z := rfl

/-- Paper: (7.4.1.1), p. 366. A smooth compact log-norm profile lifts to a radial
test with the same support constraint. Its Mellin transform is its bilateral Laplace
transform multiplied by the volume of the norm-one group. -/
theorem exists_radial_norm_test_with_mellin {l r : ℝ} (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g)
    (hc : HasCompactSupport g) (hb : tsupport g ⊆ Ioo l r) :
    ∃ φ : 𝒟, (∀ x, φ.val x = g (Real.log (nrm(x)))) ∧ band(φ, l, r) ∧ radial(φ) ∧
      ∀ z, nuclearityTestMellin 1 φ z = ((μ₁).real univ : ℂ) * Lap(g, z) := by
  obtain ⟨φ, hφ⟩ := exists_normTest (F := F) g hg hc
  have hlog : Continuous fun x : C𝔽 ↦ Real.log (nrm(x)) :=
    (NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
      (fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne')
  have hband : band(φ, l, r) := by
    rw [show φ.val = (g ∘ fun x : C𝔽 ↦ Real.log (nrm(x))) from funext hφ]
    exact (tsupport_comp_subset_preimage g hlog).trans (preimage_mono hb)
  have he (z : ℂ) : nuclearityTestMellinLinear z φ = ((μ₁).real univ : ℂ) * Lap(g, z) := by
    have h := normTest_mellin (F := F) g hg.continuous φ hφ 1 z
    have ht := grh_shift_integral g hg.continuous (fun _ ↦ 1) (fun _ ↦ rfl) 0 z
    simp only [sub_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_zero] at ht
    simpa only [nuclearityTestMellinLinear, LinearMap.coe_mk, AddHom.coe_mk, nuclearityTestMellin,
      modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ,
      PontryaginDual.one_apply, Circle.coe_one, forall_const, ite_true, ht, Measure.real] using h
  exact ⟨φ, hφ, hband, fun x y h ↦ by rw [hφ, hφ, h], he⟩

private theorem exists_mellin_of_band_profile {l r : ℝ} (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g)
    (hc : HasCompactSupport g) (hb : tsupport g ⊆ Ioo l r) :
    ∃ φ : intervalRadialTests (F := F) l r, ∀ z, nuclearityTestMellin 1 φ.val z =
      ((μ₁).real univ : ℂ) * Lap(g, z) := by
  obtain ⟨φ, _, hband, hrad, he⟩ := exists_radial_norm_test_with_mellin (F := F) g hg hc hb
  exact ⟨⟨φ, hband, hrad⟩, he⟩

private theorem normOneVolume_ne_zero : ((μ₁).real univ : ℂ) ≠ 0 := by
  let : CompactSpace (ideleClassNorm F).ker := (ideleClassGroup_finiteness F).2.1
  let : (μ₁).IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  exact Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'

private theorem adelic_laplace_selector {l r : ℝ} (hlr : l < r) (Z : Finset ℂ) (s : Z) :
    ∃ φ : intervalRadialTests (F := F) l r, nuclearityTestMellinLinear s.val φ.val ≠ 0 ∧
      ∀ z : Z, z ≠ s → nuclearityTestMellinLinear z.val φ.val = 0 := by
  classical
  obtain ⟨g, hg, hc, hb, hnon, hzero⟩ := exists_laplace_selector hlr s.val (Z.erase s.val) (by simp)
  obtain ⟨φ, he⟩ := exists_mellin_of_band_profile (F := F) g hg hc hb
  refine ⟨φ, (he _).trans_ne (mul_ne_zero normOneVolume_ne_zero hnon), ?_⟩
  intro z hz
  rw [nuclearityTestMellinLinear_apply, he, hzero _ (Finset.mem_erase.mpr ⟨fun h ↦ hz (Subtype.ext h), z.property⟩), mul_zero]

/-- Paper: Theorem 12.5.1.1, p. 520. Finitely many distinct complex Mellin evaluations,
including both polar terms, can be prescribed by one compact radial test supported
inside any specified open log-norm interval. The test depends complex-linearly on
the data. Reconstruction: apply support-preserving differential operators to local
bumps to separate the evaluation parameters in the trivial character component. -/
theorem exists_linear_mellin_interpolator_in_norm_band (l r : ℝ) (hlr : l < r) (Z : Finset ℂ) :
    ∃ L : (Z → ℂ) →ₗ[ℂ] 𝒟, ∀ a, band(L a, l, r) ∧ radial(L a) ∧
      ∀ z : Z, nuclearityTestMellin 1 (L a) z.val = a z := by
  classical
  choose φ hval hoff using adelic_laplace_selector (F := F) hlr Z
  let T := intervalRadialTests (F := F) l r
  let b (z : Z) := (nuclearityTestMellinLinear z.val (φ z).val)⁻¹ • φ z
  let A : (Z → ℂ) →ₗ[ℂ] T := ∑ z : Z, (LinearMap.proj z).smulRight (b z)
  refine ⟨T.subtype.comp A, fun a ↦ ⟨(A a).property.1, (A a).property.2, fun z ↦ ?_⟩⟩
  change (nuclearityTestMellinLinear z.val).comp T.subtype (A a) = _
  simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum,
    map_smul, LinearMap.comp_apply, Submodule.subtype_apply, b, smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · simp [hval z]
  · intro j _ hj
    rw [hoff j z hj.symm, mul_zero, mul_zero]
  · simp

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "packet(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "pt(" v ", " u ", " n ")" => (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u ^ (n : ℤ))

private theorem uniformizer_misses_first_norm_band (φ : 𝒟) (hb : ∀ x ∈ tsupport φ.val, nrm(x) ∈ Ioo 1 2)
    (v : V) (u : (v.adicCompletion F)ˣ) (hu : Valued.v.IsUniformizer (u : v.adicCompletion F)) (n : ℤ) :
    φ.val (pt(v, u, n)) = 0 := by
  by_contra hn
  have hh := hb _ (subset_tsupport _ hn)
  have he : nrm(pt(v, u, n)) = (v.asIdeal.absNorm : ℝ) ^ (-n) := by
    rw [map_zpow, ideleClassNorm_ofAdicCompletion, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, Units.coe_map]
    change ‖u.val‖ ^ n = _
    rw [norm_uniformizer_adicCompletion v _ hu, inv_zpow', zpow_neg]
  rw [he] at hh
  have hq : (2 : ℝ) ≤ v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hq₁ : (1 : ℝ) ≤ v.asIdeal.absNorm := by linarith
  by_cases h : 0 ≤ n
  · exact hh.1.not_ge (zpow_le_one_of_nonpos₀ hq₁ (by omega))
  · have hle : (v.asIdeal.absNorm : ℝ) ^ (1 : ℤ) ≤ (v.asIdeal.absNorm : ℝ) ^ (-n) :=
      zpow_le_zpow_right₀ hq₁ (by omega)
    rw [zpow_one] at hle
    exact hh.2.not_ge (hq.trans hle)

/-- Paper: pp. 494 and 520. Every compact test supported strictly between norms 1
and 2 vanishes on all finite uniformizer powers, and every half-shifted unramified
Euler packet has sum zero for this test. -/
theorem finite_euler_packets_vanish_on_first_norm_band (φ : 𝒟) (hb : band(φ, 0, Real.log 2)) :
    (∀ x ∈ tsupport φ.val, nrm(x) ∈ Ioo 1 2) ∧
    (∀ (v : V) (u : (v.adicCompletion F)ˣ), Valued.v.IsUniformizer (u : v.adicCompletion F) →
      ∀ n : ℤ, φ.val (pt(v, u, n)) = 0) ∧
    ∀ (χ : PontryaginDual C𝔽) (p : HeightOneSpectrum (𝓞 ℚ)),
      (∀ v ∈ packet(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v) →
      let zeros := {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(p) z = 0}
      HasSum (fun z : zeros ↦ (orbitalEulerMultiplicity χ packet(p) z.val : ℂ) *
        nuclearityTestMellin χ φ (z.val - 1 / 2)) 0 := by
  have hband (x : C𝔽) (hx : x ∈ tsupport φ.val) : nrm(x) ∈ Ioo 1 2 := by
    have hh := hb hx
    have hp : 0 < nrm(x) := NNReal.coe_pos.mpr (Units.zero_lt _)
    exact ⟨(Real.log_pos_iff hp.le).mp hh.1, (Real.log_lt_log_iff hp (by norm_num)).mp hh.2⟩
  refine ⟨hband, uniformizer_misses_first_norm_band _ hband, fun χ p hχ ↦ ?_⟩
  have pick (v : V) : ∃ u : (v.adicCompletion F)ˣ, Valued.v.IsUniformizer (u : v.adicCompletion F) := by
    let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    obtain ⟨z, hz⟩ : ∃ z : v.adicCompletionIntegers F, val.IsUniformizer (z : v.adicCompletion F) :=
      val.exists_isUniformizer_of_isCyclic_of_nontrivial
    exact ⟨Units.mk0 z.val hz.ne_zero, hz⟩
  choose u hu using pick
  have zero (v : V) (n : ℤ) : orbitalPlacePoissonTerm χ φ v (u v) n = 0 := by
    apply orbitalPlacePoissonTerm_eq_zero χ _ v _ (hu v) _ n
    intro x hx
    have hq : (2 : ℝ) ≤ v.asIdeal.absNorm := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    exact ⟨(hband x hx).1, (hband x hx).2.trans_le hq⟩
  have hsum := orbitalEulerSum_eq_poisson (F := F) χ φ p hχ u (fun v _ ↦ hu v)
  simpa only [zero, tsum_zero, Finset.sum_const_zero] using hsum

/-- Paper: pp. 494 and 520. Finitely many global Mellin values can be prescribed in
the norm band (1,2), while every finite-place uniformizer sample vanishes and every
unramified packet of local Euler zeros has half-shifted Mellin sum zero. In particular
the two polar Mellin terms can vary independently even when all finite packets vanish.
Reconstruction: use the same test for all places and all unramified packet characters. -/
theorem exists_linear_mellin_interpolator_with_zero_eulerPackets (Z : Finset ℂ) :
    ∃ L : (Z → ℂ) →ₗ[ℂ] 𝒟, ∀ a, (∀ x ∈ tsupport (L a).val, nrm(x) ∈ Ioo 1 2) ∧ radial(L a) ∧
      (∀ z : Z, nuclearityTestMellin 1 (L a) z.val = a z) ∧
      (∀ (v : V) (u : (v.adicCompletion F)ˣ), Valued.v.IsUniformizer (u : v.adicCompletion F) →
        ∀ n : ℤ, (L a).val (pt(v, u, n)) = 0) ∧
      ∀ (χ : PontryaginDual C𝔽) (p : HeightOneSpectrum (𝓞 ℚ)),
        (∀ v ∈ packet(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v) →
        let zeros := {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(p) z = 0}
        HasSum (fun z : zeros ↦ (orbitalEulerMultiplicity χ packet(p) z.val : ℂ) *
          nuclearityTestMellin χ (L a) (z.val - 1 / 2)) 0 := by
  obtain ⟨L, h⟩ := exists_linear_mellin_interpolator_in_norm_band (F := F) 0 (Real.log 2)
    (Real.log_pos (by norm_num)) Z
  refine ⟨L, fun a ↦ ?_⟩
  obtain ⟨hb, hr, hm⟩ := h a
  obtain ⟨hs, hu, hp⟩ := finite_euler_packets_vanish_on_first_norm_band (L a) hb
  exact ⟨hs, hr, hm, hu, hp⟩

end RiemannMasullo
