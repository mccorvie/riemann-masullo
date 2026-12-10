module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5
public import RiemannMasullo.Ch11_ShellStructure.Sec3
public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec4
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.ForMathlib.Analysis.MellinTransform.Holomorphic

/-! # Mellin data in a prescribed open norm interval

The two polar terms on p. 520 and, more generally, arbitrary finite jets of the
complex Mellin transform can be prescribed without leaving any prescribed open log-norm interval.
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

private theorem exists_laplace_linear_factor (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g)
    (hc : HasCompactSupport g) (w : ℂ) :
    ∃ f : ℝ → ℂ, ContDiff ℝ (∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ tsupport g ∧
      ∀ z, Lap(f, z) = (w - z) * Lap(g, z) := by
  let f (x : ℝ) := deriv g x + w * g x
  have hf : ContDiff ℝ (∞) f := (contDiff_infty_iff_deriv.mp hg).2.add (contDiff_const.mul hg)
  have hsub : tsupport f ⊆ tsupport g := (tsupport_binop_subset (· + ·) (zero_add (0 : ℂ)) _ _).trans
    (union_subset tsupport_deriv_subset (tsupport_mul_subset_right (f := fun _ ↦ w) (g := g)))
  exact ⟨f, hf, hc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub, laplace_deriv_add g hg hc w⟩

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
    obtain ⟨f, hf, hcf, hsub, he⟩ := exists_laplace_linear_factor g hg hc w
    refine ⟨f, hf, hcf, hsub.trans hb, ?_, ?_⟩
    · rw [he]
      apply mul_ne_zero _ hv
      exact sub_ne_zero.mpr (fun he ↦ hs (he ▸ Finset.mem_insert_self _ _))
    · intro z hz
      rw [he]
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

private theorem analyticAt_testMellin (φ : 𝒟) (z : ℂ) : AnalyticAt ℂ (nuclearityTestMellin 1 φ) z := by
  let : BorelSpace C𝔽 := ⟨rfl⟩
  let n (g : C𝔽) := nrm(g)
  have hn : Continuous n :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)
  have he (s : ℂ) (g : C𝔽) : φ.val g * (n g : ℂ) ^ s = φ.val g * ideleClassNormTwist 1 s g := by
    change _ = φ.val g * ((1 : ℂ) * (n g : ℂ) ^ s)
    rw [one_mul]
  have h := analyticOnNhd_integral_mul_cpow_of_integrable (ideleClassTamagawaMeasure F) φ.val n
    hn.measurable (fun g ↦ NNReal.coe_pos.mpr (Units.zero_lt _)) isOpen_univ
    (fun s _ ↦ by simpa only [he] using (nuclearityTestMellin_integrable 1 φ).1 s)
  have hm : nuclearityTestMellin 1 φ = fun s ↦ ∫ g, φ.val g * (n g : ℂ) ^ s ∂(ideleClassTamagawaMeasure F) := by
    funext s
    simp only [he, nuclearityTestMellin]
  rw [hm]
  exact h z (mem_univ _)

private def mellinJet (k : ℕ) (z : ℂ) : 𝒟 →ₗ[ℂ] ℂ where
  toFun φ := iteratedDeriv k (nuclearityTestMellin 1 φ) z
  map_add' φ ψ := by
    have h : nuclearityTestMellin 1 (φ + ψ) = nuclearityTestMellin 1 φ + nuclearityTestMellin 1 ψ :=
      funext fun s ↦ (nuclearityTestMellinLinear s).map_add φ ψ
    rw [h]
    exact iteratedDeriv_add (analyticAt_testMellin φ z).contDiffAt (analyticAt_testMellin ψ z).contDiffAt
  map_smul' c φ := by
    have h : nuclearityTestMellin 1 (c • φ) = fun s ↦ c * nuclearityTestMellin 1 φ s :=
      funext fun s ↦ (nuclearityTestMellinLinear s).map_smul c φ
    rw [h]
    exact iteratedDeriv_const_mul_field _ _

/-- Each occurrence of a point in the list imposes one further vanishing derivative.
At a distinguished point the constructed test has exactly the prescribed order. -/
private theorem exists_mellin_order_selector {l r : ℝ} (hlr : l < r) (s : ℂ) (W : List ℂ) :
    ∃ φ : intervalRadialTests (F := F) l r,
      (∀ z, (W.count z : ℕ∞) ≤ analyticOrderAt (nuclearityTestMellin 1 φ.val) z) ∧
      analyticOrderAt (nuclearityTestMellin 1 φ.val) s = W.count s := by
  classical
  obtain ⟨g, hg, hc, hb, hs, _⟩ := exists_laplace_selector hlr s ∅ (by simp)
  suffices ∃ (f : ℝ → ℂ) (φ : intervalRadialTests (F := F) l r),
      ContDiff ℝ (∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo l r ∧
      (∀ z, nuclearityTestMellin 1 φ.val z = ((μ₁).real univ : ℂ) * Lap(f, z)) ∧
      (∀ z, (W.count z : ℕ∞) ≤ analyticOrderAt (nuclearityTestMellin 1 φ.val) z) ∧
      analyticOrderAt (nuclearityTestMellin 1 φ.val) s = W.count s by
    obtain ⟨_, φ, _, _, _, _, h⟩ := this
    exact ⟨φ, h⟩
  induction W with
  | nil =>
    obtain ⟨φ, hp⟩ := exists_mellin_of_band_profile (F := F) g hg hc hb
    refine ⟨g, φ, hg, hc, hb, hp, by simp, ?_⟩
    simpa using (analyticAt_testMellin φ.val s).analyticOrderAt_eq_zero.mpr
      ((hp _).trans_ne (mul_ne_zero normOneVolume_ne_zero hs))
  | cons w W ih =>
    obtain ⟨f, φ, hf, hc, hb, hφ, hlo, heq⟩ := ih
    obtain ⟨d, hd, hcd, hsub, hfactor⟩ := exists_laplace_linear_factor f hf hc w
    obtain ⟨ψ, hψ⟩ := exists_mellin_of_band_profile (F := F) d hd hcd (hsub.trans hb)
    have hmul : nuclearityTestMellin 1 ψ.val = fun z ↦ (w - z) * nuclearityTestMellin 1 φ.val z := by
      funext z
      rw [hψ, hφ, hfactor]
      ring
    have ho (z : ℂ) : analyticOrderAt (nuclearityTestMellin 1 ψ.val) z =
        analyticOrderAt (nuclearityTestMellin 1 φ.val) z + (if w = z then 1 else 0) := by
      have ha : AnalyticAt ℂ (fun t : ℂ ↦ w - t) z := analyticAt_const.sub analyticAt_id
      rw [hmul, analyticOrderAt_fun_mul ha (analyticAt_testMellin φ.val z),
        add_comm]
      congr 1
      rw [show (fun t : ℂ ↦ w - t) = -(· - w) from funext fun t ↦ (neg_sub t w).symm, analyticOrderAt_neg]
      split_ifs with h
      · subst z; exact analyticOrderAt_id_sub_const_self
      · exact analyticOrderAt_id_sub_const_of_ne (Ne.symm h)
    refine ⟨d, ψ, hd, hcd, hsub.trans hb, hψ, fun z ↦ ?_, ?_⟩
    · rw [ho, List.count_cons]
      by_cases h : w = z <;> simp [h, hlo]
    · rw [ho, List.count_cons, heq]
      by_cases h : w = s <;> simp [h]

private theorem exists_mellin_jets_list {l r : ℝ} (hlr : l < r) (b : ℂ → ℕ → ℂ) (W : List ℂ) :
    ∃ φ : intervalRadialTests (F := F) l r, ∀ z k, k < W.count z → mellinJet k z φ.val = b z k := by
  classical
  induction W with
  | nil => exact ⟨0, by simp⟩
  | cons w W ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨ψ, hlow, htop⟩ := exists_mellin_order_selector (F := F) hlr w W
    have hz (z : ℂ) (k : ℕ) (hk : k < W.count z) : mellinJet k z ψ.val = 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_testMellin _ _)).mp (hlow z) k hk
    have hn : mellinJet (W.count w) w ψ.val ≠ 0 :=
      ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_testMellin _ _)).mp htop).2
    let c := (b w (W.count w) - mellinJet (W.count w) w φ.val) / mellinJet (W.count w) w ψ.val
    refine ⟨φ + c • ψ, fun z k hk ↦ ?_⟩
    rw [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul]
    by_cases h : k < W.count z
    · rw [hz z k h, mul_zero, add_zero, hφ z k h]
    · have hzw : w = z := by
        by_contra he
        simp [he, h] at hk
      subst z
      have hk' : k = W.count w := by
        simp at hk
        omega
      subst k
      dsimp [c]
      field_simp
      ring

private theorem exists_list_covering_orders (Z : Finset ℂ) (m : ℂ → ℕ) :
    ∃ W : List ℂ, ∀ z ∈ Z, m z ≤ W.count z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert s Z _ ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨List.replicate (m s) s ++ W, fun z hz ↦ ?_⟩
    rw [List.count_append]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    · exact (hW z hz).trans (Nat.le_add_left _ _)

/-- Paper: Theorem 12.5.1.1, p. 520. At finitely many complex parameters, all Mellin
derivatives of orders below the prescribed multiplicities can be assigned independently
by compact radial tests in any open log-norm interval. The tests depend linearly on the data.
Reconstruction: repeated support-preserving differentiation of a bump creates zeros of
the required orders in its Mellin transform. -/
theorem exists_linear_mellin_jet_interpolator_in_norm_band (l r : ℝ) (hlr : l < r)
    (Z : Finset ℂ) (m : Z → ℕ) :
    ∃ L : ((z : Z) → Fin (m z) → ℂ) →ₗ[ℂ] 𝒟, ∀ a, band(L a, l, r) ∧ radial(L a) ∧
      ∀ (z : Z) (k : Fin (m z)), iteratedDeriv k.val (nuclearityTestMellin 1 (L a)) z.val = a z k := by
  classical
  let T := intervalRadialTests (F := F) l r
  let A : T →ₗ[ℂ] ((z : Z) → Fin (m z) → ℂ) :=
    LinearMap.pi fun z ↦ LinearMap.pi fun k ↦ (mellinJet k.val z.val).comp T.subtype
  have hA : Function.Surjective A := by
    intro a
    let ord (z : ℂ) := if h : z ∈ Z then m ⟨z, h⟩ else 0
    let b (z : ℂ) (k : ℕ) : ℂ := if h : z ∈ Z then
      if hk : k < m ⟨z, h⟩ then a ⟨z, h⟩ ⟨k, hk⟩ else 0 else 0
    obtain ⟨W, hW⟩ := exists_list_covering_orders Z ord
    obtain ⟨φ, hφ⟩ := exists_mellin_jets_list (F := F) hlr b W
    refine ⟨φ, funext fun z ↦ funext fun k ↦ ?_⟩
    have hle : m z ≤ W.count z.val := by simpa [ord, z.property] using hW z.val z.property
    simpa [A, b, z.property, k.isLt] using hφ z.val k.val (k.isLt.trans_le hle)
  obtain ⟨L, hL⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  exact ⟨T.subtype.comp L, fun a ↦ ⟨(L a).property.1, (L a).property.2,
    fun z k ↦ congrFun (congrFun (LinearMap.congr_fun hL a) z) k⟩⟩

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

/-- Paper: pp. 494 and 520. In the norm interval (1,2) one compact radial test prescribes
arbitrary derivatives at finitely many global Mellin parameters. Every finite uniformizer
sample and every unramified Euler packet sum for this test vanishes.
Reconstruction: local Euler observations cannot determine even the finite Taylor expansions
of the global Mellin transform at the polar parameters. -/
theorem exists_linear_mellin_jet_interpolator_with_zero_eulerPackets (Z : Finset ℂ) (m : Z → ℕ) :
    ∃ L : ((z : Z) → Fin (m z) → ℂ) →ₗ[ℂ] 𝒟, ∀ a, (∀ x ∈ tsupport (L a).val, nrm(x) ∈ Ioo 1 2) ∧ radial(L a) ∧
      (∀ (z : Z) (k : Fin (m z)), iteratedDeriv k.val (nuclearityTestMellin 1 (L a)) z.val = a z k) ∧
      (∀ (v : V) (u : (v.adicCompletion F)ˣ), Valued.v.IsUniformizer (u : v.adicCompletion F) →
        ∀ n : ℤ, (L a).val (pt(v, u, n)) = 0) ∧
      ∀ (χ : PontryaginDual C𝔽) (p : HeightOneSpectrum (𝓞 ℚ)),
        (∀ v ∈ packet(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v) →
        let zeros := {z : ℂ // reciprocalPartialHeckeEulerProduct χ packet(p) z = 0}
        HasSum (fun z : zeros ↦ (orbitalEulerMultiplicity χ packet(p) z.val : ℂ) *
          nuclearityTestMellin χ (L a) (z.val - 1 / 2)) 0 := by
  obtain ⟨L, h⟩ := exists_linear_mellin_jet_interpolator_in_norm_band (F := F) 0 (Real.log 2)
    (Real.log_pos (by norm_num)) Z m
  refine ⟨L, fun a ↦ ?_⟩
  obtain ⟨hb, hr, hm⟩ := h a
  obtain ⟨hs, hu, hp⟩ := finite_euler_packets_vanish_on_first_norm_band (L a) hb
  exact ⟨hs, hr, hm, hu, hp⟩

end RiemannMasullo
