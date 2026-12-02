module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5

/-! # Norm-one translations of the strip kernel

The strip weight only depends on the norm. This makes norm-one translations unitary,
so the orthogonal spectral projection commutes with them. Uniqueness of the mixed-weight
kernel transfers this symmetry to simultaneous translations, and product averaging gives it
at every pair of centers. The resulting radial diagonal pairs with a dilation-invariant
profile through its mean over the norm-one group.
-/

public noncomputable section

open Filter Function MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s
local notation "τ(" hα ", " hs ")" =>
  hardySobolevTranslation μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs

section Operators

variable (a : ℝ) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)

/-- Norm-one translations are isometries because both a translation and its inverse
satisfy the strip estimate with constant one. -/
private theorem norm_stripTranslation (g : C𝔽) (hg : m𝔽 g = 1) (u : W(α, s)) :
    ‖τ(hα, hs) g u‖ = ‖u‖ := by
  let T := τ(hα, hs)
  have hc (z : C𝔽) (hz : m𝔽 z = 1) (v : W(α, s)) : ‖T z v‖ ≤ ‖v‖ := by
    have h := norm_hardySobolevTranslation_le μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs z
    simp [hz] at h
    simpa only [one_mul] using (T z).le_of_opNorm_le h v
  apply le_antisymm (hc g hg u)
  have h := hc g⁻¹ (by simp [hg]) (T g u)
  have hid : T g⁻¹ (T g u) = u := by
    change (T g⁻¹ * T g) u = u
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rwa [hid] at h

/-- Paper: Definition 10.4.1.1(2), p. 456. Norm-one translations commute with the
orthogonal spectral projection on the global strip. -/
theorem spectralProjection_commutes_normOneTranslation (g : C𝔽) (hg : m𝔽 g = 1) (u : W(α, s)) :
    τ(hα, hs) g (spectralProjection (F := F) a hα hs u) =
      spectralProjection (F := F) a hα hs (τ(hα, hs) g u) := by
  let T := τ(hα, hs)
  let θ := globalThetaSobolev F a (hStrip(hα)) hs
  let U : W(α, s) →ₗᵢ[ℂ] W(α, s) :=
    ⟨(T g).toLinearMap, norm_stripTranslation hα hs g hg⟩
  obtain ⟨ρ, hρ, _, _⟩ := exists_globalThetaSobolevAction (F := F) a (hStrip(hα)) hs
  have stable (z : C𝔽) {v : W(α, s)} (hv : v ∈ θ) : T z v ∈ θ := by
    rw [← hρ z ⟨v, hv⟩]
    exact (ρ z ⟨v, hv⟩).property
  have himg : θ.map U.toLinearMap = θ := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact stable g hv
    · intro v hv
      refine ⟨T g⁻¹ v, stable g⁻¹ hv, ?_⟩
      change (T g * T g⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
  let : (θ.map U.toLinearMap).HasOrthogonalProjection := by rw [himg]; infer_instance
  have hgeom := U.map_starProjection θ u
  simp only [himg] at hgeom
  change T g (θ.orthogonal.starProjection u) = θ.orthogonal.starProjection (T g u)
  rw [Submodule.starProjection_orthogonal]
  change T g (u - θ.starProjection u) = T g u - θ.starProjection (T g u)
  exact (map_sub _ _ _).trans (congrArg (T g u - ·) hgeom)

/-- Haar convolution by a compact Bruhat test commutes with translation in the
abelian idele class group. -/
private theorem stripTestAction_commutes_translation (φ : BruhatCompactSupport C𝔽)
    (g : C𝔽) (u : W(α, s)) :
    let A := hardySobolevTestAction μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs φ
    τ(hα, hs) g (A u) = A (τ(hα, hs) g u) := by
  intro A
  let T := τ(hα, hs)
  have hT := (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs).choose_spec.2
  have ev (v : W(α, s)) (δ : StrongDual ℂ W(α, s)) :
      δ (A v) = ∫ x, δ (φ.val x • T x v) ∂μ𝔽 :=
    LinearMap.congr_fun (bruhatRegularizedAction_apply μ𝔽 T hT φ v).2 δ
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro δ
  change (δ.comp (T g)) (A u) = δ (A (T g u))
  rw [ev, ev]
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, map_smul]
  have hc := congrArg (fun z : C𝔽 ↦ T z) (mul_comm g x)
  simp only [map_mul] at hc
  exact congrArg (fun z : W(α, s) →L[ℂ] W(α, s) ↦ φ.val x • δ (z u)) hc

end Operators

section Kernels

local notation "hs₀(" hs ")" => (le_of_lt (zero_lt_one.trans hs))
local notation "B(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs φ
local notation "stripKernel(" a ", " hα ", " hs ", " φ ")" =>
  (∃ K, sobolevProjectiveKernelOperator (F := F) hα hs₀(hs) K =
    (B(hα, hs₀(hs), φ)).comp (spectralProjection (F := F) a hα hs₀(hs)))

/-- An invariant density preserves the translation symmetry of Haar measure. -/
private theorem measurePreserving_mulLeft_density (g : C𝔽) (d : C𝔽 → ℝ≥0∞)
    (hd : ∀ x, d (g * x) = d x) :
    MeasurePreserving (g * ·) ((μ𝔽).withDensity d) ((μ𝔽).withDensity d) := by
  let e := MeasurableEquiv.mulLeft g
  have hp := measurePreserving_mul_left μ𝔽 g
  refine ⟨hp.measurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hp.measurable hA, withDensity_apply _ (hp.measurable hA),
    withDensity_apply _ hA]
  simpa only [hd] using hp.setLIntegral_comp_preimage_emb e.measurableEmbedding d A

/-- Paper: Definition 10.4.3.7, pp. 473–474. The actual strip spectral kernel is invariant
almost everywhere under simultaneous translation of both variables by a norm-one class.
The mixed-weight kernel is unique for the translated operator. -/
theorem globalStripSpectralKernel_normOneTranslation_ae (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hK : stripKernel(a, hα, hs, φ))
    (g : C𝔽) (hg : m𝔽 g = 1) :
    let k := globalStripSpectralKernel (F := F) a hα hs φ hK
    ∀ᵐ p ∂((μ𝔽).prod μ𝔽), k (g * p.1, g * p.2) = k p := by
  intro k
  let w (x : C𝔽) := intervalSobolevDensity (-α) α s (logIdeleClassNorm F x)
  let ν := (μ𝔽).withDensity fun x ↦ ENNReal.ofReal (w x)
  let ν' := (μ𝔽).withDensity fun x ↦ ENNReal.ofReal (w x)⁻¹
  let T := τ(hα, hs₀(hs))
  let A := B(hα, hs₀(hs), φ)
  let P := spectralProjection (F := F) a hα hs₀(hs)
  let op := A.comp P
  have hcomm (u : W(α, s)) : T g (op u) = op (T g u) :=
    (stripTestAction_commutes_translation hα hs₀(hs) φ g (P u)).trans
      (congrArg A (spectralProjection_commutes_normOneTranslation a hα hs₀(hs) g hg u))
  have hw (x : C𝔽) : w (g * x) = w x := by
    change intervalSobolevDensity _ _ _ (Real.log ((m𝔽 (g * x)).val : ℝ)) = _
    rw [map_mul, hg, one_mul]
    rfl
  have hwpos (x : C𝔽) : 0 < w x := mul_pos
    (lt_max_of_lt_left (Real.exp_pos _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hwm : Measurable w := by
    have hm : Measurable (logIdeleClassNorm F) := Real.measurable_log.comp
      (NNReal.continuous_coe.comp (Units.continuous_val.comp (m𝔽).continuous)).measurable
    have hD : Measurable (intervalSobolevDensity (-α) α s) := by
      unfold intervalSobolevDensity
      fun_prop
    exact hD.comp hm
  have hμ : μ𝔽 ≪ ν := withDensity_absolutelyContinuous' hwm.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hwpos x)).ne')
  have hμ' : μ𝔽 ≪ ν' := withDensity_absolutelyContinuous' hwm.inv.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hwpos x))).ne')
  have : SigmaFinite ν := MeasureTheory.SigmaFinite.withDensity_ofReal _
  have : SigmaFinite ν' := MeasureTheory.SigmaFinite.withDensity_ofReal _
  have hp := measurePreserving_mul_left μ𝔽 g
  have hw₁ : MeasurePreserving (g * ·) ν ν :=
    measurePreserving_mulLeft_density g _ (fun x ↦ congrArg ENNReal.ofReal (hw x))
  have hw₂ : MeasurePreserving (g * ·) ν' ν' :=
    measurePreserving_mulLeft_density g _ (fun x ↦ congrArg (fun t : ℝ ↦ ENNReal.ofReal t⁻¹) (hw x))
  let shift (p : C𝔽 × C𝔽) := (g * p.1, g * p.2)
  have hp₂ : MeasurePreserving shift (ν.prod ν') (ν.prod ν') := hw₁.prod hw₂
  let k' := Lp.compMeasurePreserving shift hp₂ k
  have hrep := (hμ.prod hμ').ae_eq (Lp.coeFn_compMeasurePreserving k hp₂)
  have hrow := spectralStripKernel_apply (F := F) a hα hs φ hK
  have ht (u : W(α, s)) : ∀ᵐ y ∂μ𝔽, T g u (g * y) = u y := by
    filter_upwards [hp.quasiMeasurePreserving.ae
      (hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs₀(hs) g u)] with y hy
    simpa only [inv_mul_cancel_left] using hy
  have huniq := sobolevProjectiveKernel_existsUnique_l2 (F := F) hα hs₀(hs) hK.choose
  rw [hK.choose_spec] at huniq
  have heq : k' = k := by
    refine huniq.unique (fun u ↦ ?_) hrow
    filter_upwards [Measure.ae_ae_of_ae_prod hrep,
      hp.quasiMeasurePreserving.ae (hrow (T g u)), ht (op u)] with x hx hrowx hout
    let row (y : C𝔽) := k (g * x, y) * T g u y
    have hr : (fun y ↦ row (g * y)) =ᵐ[μ𝔽] fun y ↦ k' (x, y) * u y := by
      filter_upwards [hx, ht u] with y hk hy
      change k' (x, y) = k (g * x, g * y) at hk
      simp only [row, hk, hy]
    refine ⟨((hp.integrable_comp_emb (MeasurableEquiv.mulLeft g).measurableEmbedding).mpr
      hrowx.1).congr hr, ?_⟩
    change T g (op u) (g * x) = op u x at hout
    rw [hcomm] at hout
    exact hout.symm.trans (hrowx.2.trans ((integral_mul_left_eq_self row g).symm.trans
      (integral_congr_ae hr)))
  exact hrep.symm.trans (by change (k' : C𝔽 × C𝔽 → ℂ) =ᵐ[(μ𝔽).prod μ𝔽] k; rw [heq])

open scoped Pointwise in
/-- Translating the center of the averages amounts to translating the integrand.
An almost-everywhere symmetry therefore survives smoothening at every center,
including those where the sequence fails to converge. -/
private theorem dSequenceSmoothening_translation {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (U : ℕ → Set G) (f : G → ℂ) (g x : G)
    (hf : ∀ᵐ y ∂μ, f (g * y) = f y) :
    dSequenceSmootheningOrZero μ U f (g * x) = dSequenceSmootheningOrZero μ U f x := by
  have havg (n : ℕ) : dSequenceAverage μ (U n) f (g * x) = dSequenceAverage μ (U n) f x := by
    let V := x • U n
    rw [dSequenceAverage, dSequenceAverage, mul_smul, setAverage_eq, setAverage_eq]
    change (μ.real (g • V))⁻¹ • (∫ y in g • V, f y ∂μ) = (μ.real V)⁻¹ • _
    rw [measureReal_def, measureReal_def, measure_smul]
    apply congrArg (_ • ·)
    exact ((measurePreserving_mul_left μ g).setIntegral_image_emb
      (MeasurableEquiv.mulLeft g).measurableEmbedding f V).trans
      (integral_congr_ae (ae_restrict_of_ae hf))
  have reg : g * x ∈ dSequenceRegularSet μ U f ↔ x ∈ dSequenceRegularSet μ U f := by
    change (∃ l : ℂ, Tendsto _ atTop (𝓝 l)) ↔ ∃ l : ℂ, Tendsto _ atTop (𝓝 l)
    simp only [havg]
  by_cases hx : x ∈ dSequenceRegularSet μ U f
  · simp only [dSequenceSmootheningOrZero, dite_eq_left hx, dite_eq_left (reg.mpr hx),
      dSequenceSmoothening, havg]
  · simp only [dSequenceSmootheningOrZero, dite_eq_right hx, dite_eq_right (reg.not.mpr hx)]

/-- Paper: (12.5.1.4), p. 520. The smoothened global geometric kernel is invariant at
every pair of centers under simultaneous translation by a norm-one idele class. -/
theorem smoothenedStripGeometricKernel_normOneTranslation (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hK : stripKernel(a, hα, hs, φ))
    (U : ℕ → Set C𝔽) (g : C𝔽) (hg : m𝔽 g = 1) (x y : C𝔽) :
    let k := dSequenceKernelSmoothening μ𝔽 U (globalStripGeometricKernel (F := F) a hα hs φ hK)
    k (g * x, g * y) = k (x, y) := by
  intro k
  apply dSequenceSmoothening_translation ((μ𝔽).prod μ𝔽) _ _ (g, g) (x, y)
  filter_upwards [globalStripSpectralKernel_normOneTranslation_ae a hα hs φ hK g hg] with p hp
  let spectral := globalStripSpectralKernel (F := F) a hα hs φ hK
  change φ.val ((g * p.1) * (g * p.2)⁻¹) - spectral (g * p.1, g * p.2) =
    φ.val (p.1 * p.2⁻¹) - spectral p
  change spectral (g * p.1, g * p.2) = spectral p at hp
  rw [hp, show (g * p.1) * (g * p.2)⁻¹ = p.1 * p.2⁻¹ by
    simpa only [div_eq_mul_inv] using mul_div_mul_left_eq_div p.1 p.2 g]

/-- Paper: (12.5.1.4), p. 520. The value on the smoothened geometric diagonal depends
only on the idele class norm. This is pointwise on the diagonal even though the
spectral kernel before smoothening is a mixed-weight square-integrable class. -/
theorem smoothenedStripGeometricDiagonal_eq_of_norm_eq (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hK : stripKernel(a, hα, hs, φ))
    (U : ℕ → Set C𝔽) (x y : C𝔽) (hxy : m𝔽 x = m𝔽 y) :
    let k := dSequenceKernelSmoothening μ𝔽 U (globalStripGeometricKernel (F := F) a hα hs φ hK)
    k (x, x) = k (y, y) := by
  simpa only [div_mul_cancel] using smoothenedStripGeometricKernel_normOneTranslation a hα hs φ hK U
    (x / y) (by rw [map_div, hxy, div_self']) y y

local notation "C₁" => (ideleClassNorm F).ker
local notation "μ₁" => normOneIdeleClassTamagawaMeasure F

/-- Paper: (12.5.1.4), p. 520. Multiplying an integrable smoothened strip diagonal
by a bounded measurable profile invariant under norm dilations multiplies its integral
by the mean of that profile over the compact norm-one group. In particular every such
weight preserves a zero total for this kernel.
Reconstruction: the profile can model the retained skew-diagonal mass at a fixed stage. -/
theorem integral_profile_mul_smoothenedStripGeometricDiagonal (a : ℝ) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 1 < s) (φ : BruhatCompactSupport C𝔽) (hK : stripKernel(a, hα, hs, φ))
    (U : ℕ → Set C𝔽) (σ : ℝ≥0ˣ → C𝔽) (hσ : Continuous σ) (hr : RightInverse σ (ideleClassNorm F))
    (f : C𝔽 → ℂ) (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M)
    (hinv : ∀ x t, f (x * σ t) = f x) :
    let D (x : C𝔽) := dSequenceKernelSmoothening μ𝔽 U
      (globalStripGeometricKernel (F := F) a hα hs φ hK) (x, x)
    Integrable D μ𝔽 → Integrable (fun x ↦ f x * D x) μ𝔽 ∧
      (∫ x, f x * D x ∂μ𝔽) = (⨍ u : C₁, f u.val ∂μ₁) * ∫ x, D x ∂μ𝔽 := by
  intro D hD
  have hI := hD.bdd_mul hf.aestronglyMeasurable (.of_forall hb)
  refine ⟨hI, ?_⟩
  let : BorelSpace ℝ≥0ˣ := borelSpace_units_of_continuousInv₀ _
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SFinite positiveRealHaar := by unfold positiveRealHaar; infer_instance
  let : CompactSpace C₁ := (ideleClassGroup_finiteness F).2.1
  let : (μ₁).IsHaarMeasure := (multiplicativeTamagawaMeasures_existsUnique F).exists.choose_spec.2.2.2.1
  let split (p : ℝ≥0ˣ × C₁) := σ p.1 * p.2.val
  have hsplit : Continuous split := (hσ.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have changeVars (v : C𝔽 → ℂ) (hv : Integrable v μ𝔽) :
      (∫ x, v x ∂μ𝔽) = ∫ p, v (split p) ∂positiveRealHaar.prod μ₁ := by
    have hm := classTamagawa_normProduct σ hσ hr
    rw [← hm] at hv ⊢
    exact integral_map hsplit.measurable.aemeasurable hv.aestronglyMeasurable
  have hrad (p : ℝ≥0ˣ × C₁) : D (split p) = D (σ p.1) :=
    smoothenedStripGeometricDiagonal_eq_of_norm_eq a hα hs φ hK U _ _ (by
      change ideleClassNorm F (σ p.1 * p.2.val) = ideleClassNorm F (σ p.1)
      rw [map_mul, MonoidHom.mem_ker.mp p.2.property, mul_one])
  have hprod (v : C₁ → ℂ) :
      (∫ p : ℝ≥0ˣ × C₁, D (σ p.1) * v p.2 ∂positiveRealHaar.prod μ₁) =
        (∫ t, D (σ t) ∂positiveRealHaar) * ∫ u, v u ∂μ₁ :=
    integral_prod_mul (μ := positiveRealHaar) (ν := μ₁) (fun t ↦ D (σ t)) v
  have hsum : (∫ x, D x ∂μ𝔽) =
      (∫ t, D (σ t) ∂positiveRealHaar) * ((μ₁).real univ : ℂ) := by
    rw [changeVars D hD]
    simpa only [hrad, mul_one, integral_const, smul_eq_mul, Complex.real_smul] using
      hprod (fun _ ↦ 1)
  have hweight (p : ℝ≥0ˣ × C₁) : f (split p) * D (split p) = D (σ p.1) * f p.2.val := by
    rw [hrad, show split p = p.2.val * σ p.1 from mul_comm .., hinv, mul_comm]
  rw [changeVars _ hI]
  simp_rw [hweight]
  rw [hprod (fun u ↦ f u.val), hsum, average_eq, Complex.real_smul, Complex.ofReal_inv]
  have hvol : ((μ₁).real univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (measureReal_univ_pos.ne')
  field_simp

end Kernels

end RiemannMasullo
