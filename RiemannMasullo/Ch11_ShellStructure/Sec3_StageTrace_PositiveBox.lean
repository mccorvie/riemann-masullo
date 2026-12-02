module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Trace
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-! # The Poisson trace on every positive Fourier box

Translation by an inserted S-idele transports the smooth representatives of two
Fourier boxes. After multiplication by the half-norm factor it acts on their
strip images by the bounded regular translation. Conjugation therefore preserves
the trace of the stage operator and its trace-norm approximation.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped NNReal TensorProduct

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "I𝔽" => IdeleGroup (𝓞 F) F
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "B(" S ")" => SchwartzBruhat (Multiplicative (SAdeleRing F S))
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
local notation "conv(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs φ
local notation "Tr(" hα ", " hs ")" =>
  hardySobolevTranslation μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs
local notation "classOf(" g ")" => (QuotientGroup.mk (g : I𝔽) : C𝔽)
local notation "nrm(" x ")" => (((ideleClassNorm F x).val : ℝ≥0) : ℝ)
local notation "PW(" S ", " X ")" => primaryDivisorialAbsolutePWTests (F := F) S X
local notation "pv(" T ")" => adelePolarPrincipalValue (F := F) T
local notation "den(" ω ", " T ", " U ")" =>
  (divisorialThetaStage ω U).comap (divisorialThetaRepresentative ω T)

private def polarShift (g : I𝔽) : P₀ →ₗ[ℂ] P₀ :=
  ((unitTranslateEnd (R := AdeleRing (𝓞 F) F) g).comp (adelePolarSubspace F).subtype).codRestrict P₀ fun f ↦ by
    obtain ⟨h0, h1⟩ := (mem_adelePolarSubspace f.val).mp f.property
    refine (mem_adelePolarSubspace _).mpr ⟨?_, ?_⟩
    · change f.val (Multiplicative.ofAdd ((↑g⁻¹ : AdeleRing (𝓞 F) F) * 0)) = 0
      rw [mul_zero]
      exact h0
    · change adeleSchwartzFourier (schwartzBruhatUnitTranslate g f.val) (Multiplicative.ofAdd 0) = 0
      rw [adeleSchwartzFourier_zero_unitTranslate, h1, mul_zero]

private theorem global_insert_translate (S : Finset V) (a : (SAdeleRing F S)ˣ) (f : B(S)) :
    sAdeleSchwartzToGlobal F S (schwartzBruhatUnitTranslate a f) =
      schwartzBruhatUnitTranslate (sIdeleInsertion F S a) (sAdeleSchwartzToGlobal F S f) := by
  let j := sIdeleInsertion F S
  have hu : j a ∈ Set.range (integralIdeleInsertion F S) :=
    (mem_range_integralIdeleInsertion F S (j a)).mpr fun v hv ↦ by
      refine ⟨(sIdeleInsertion_apply F S a).2.2 v hv ▸ (v.adicCompletionIntegers F).one_mem, ?_⟩
      have h' : (j a).inv.2 v = 1 := (congrArg (fun x : I𝔽 ↦ x.val.2 v)
        (map_inv j a).symm).trans ((sIdeleInsertion_apply F S a⁻¹).2.2 v hv)
      exact h' ▸ (v.adicCompletionIntegers F).one_mem
  have hp : Units.map (adeleProjection F S).toMonoidHom (j a) = a := Units.ext
    (Prod.ext (sIdeleInsertion_apply F S a).1 (funext (sIdeleInsertion_apply F S a).2.1))
  simpa only [hp] using sAdeleSchwartzToGlobal_unitTranslate (F := F) (T := S) (g := j a) hu f

private theorem polarShift_mem_box (S : Finset V) {X Y : ℝ} (a : (SAdeleRing F S)ˣ)
    (ha : ∀ z : SAdeleRing F S, a.val * z ∈ sLocalPWBox S Y ↔ z ∈ sLocalPWBox S X)
    {f : P₀} (hf : f ∈ PW(S, Y)) : polarShift (sIdeleInsertion F S a) f ∈ PW(S, X) := by
  obtain ⟨f₀, hf₀, he⟩ := hf
  refine ⟨schwartzBruhatUnitTranslate a f₀, (sLocalPWTests_unitTranslate_mem_iff_of_box a ha f₀).mpr hf₀, ?_⟩
  rw [global_insert_translate, he]
  rfl

private theorem inverse_box_relation (S : Finset V) {X Y : ℝ} (a : (SAdeleRing F S)ˣ)
    (ha : ∀ z : SAdeleRing F S, a.val * z ∈ sLocalPWBox S Y ↔ z ∈ sLocalPWBox S X) :
    ∀ z : SAdeleRing F S, (a⁻¹).val * z ∈ sLocalPWBox S X ↔ z ∈ sLocalPWBox S Y := by
  intro z
  simpa [← mul_assoc] using (ha ((a⁻¹).val * z)).symm

private theorem theta_pv_shift (χ : PontryaginDual C𝔽) (T : Finset V) (g : I𝔽) (f : P₀) (x : C𝔽) :
    homogeneousAdelicTheta (χ.comp res) (pv(T) (polarShift g f)).val x =
      homogeneousAdelicTheta (χ.comp res) (pv(T) f).val (classOf(g)⁻¹ * x) := by
  have hPV : adelicTheta (adelePrincipalValue F T (schwartzBruhatUnitTranslate g f.val)) =
      adelicTheta (schwartzBruhatUnitTranslate g (adelePrincipalValue F T f.val)) := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [sLocalUncutCarving_empty_PV]; rfl
    · exact (globalAdelicThetaSpace_mk_eq_iff _ _).mp (globalThetaPrincipalValue_equivariant hT g f.val)
  change (∫ k : C₁, adelicTheta (adelePrincipalValue F T (schwartzBruhatUnitTranslate g f.val)) (k.val * x) *
    ((χ.comp res) k : ℂ) ∂normOneIdeleClassTamagawaMeasure F) =
    ∫ k : C₁, adelicTheta (adelePrincipalValue F T f.val) (k.val * (classOf(g)⁻¹ * x)) *
      ((χ.comp res) k : ℂ) ∂normOneIdeleClassTamagawaMeasure F
  rw [hPV]
  exact integral_congr_ae (.of_forall fun k ↦ by simp only [adelicTheta_unitTranslate, mul_left_comm])

private theorem mem_den_iff (ω : PontryaginDual C₁) (T U : Finset V) (f : P₀) :
    f ∈ den(ω, T, U) ↔ ∃ z : P₀,
      homogeneousAdelicTheta ω (pv(T) f).val = homogeneousAdelicTheta ω (pv(U) z).val := by
  change divisorialThetaRepresentative ω T f ∈ Submodule.span ℂ (Set.range (divisorialThetaRepresentative ω U)) ↔ _
  rw [← LinearMap.coe_range, Submodule.span_eq]
  change (∃ z, divisorialThetaRepresentative ω U z = divisorialThetaRepresentative ω T f) ↔ _
  apply exists_congr
  intro z
  change ((LinearMap.ker ((homogeneousAdelicThetaLinearMap F ω).domRestrict P₀)).mkQ (pv(U) z) =
    (LinearMap.ker ((homogeneousAdelicThetaLinearMap F ω).domRestrict P₀)).mkQ (pv(T) f)) ↔ _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact eq_comm

private theorem polarShift_mem_den (χ : PontryaginDual C𝔽) (T U : Finset V) (g : I𝔽)
    {f : P₀} (hf : f ∈ den(χ.comp res, T, U)) : polarShift g f ∈ den(χ.comp res, T, U) := by
  obtain ⟨z, hz⟩ := (mem_den_iff _ T U f).mp hf
  refine (mem_den_iff _ T U _).mpr ⟨polarShift g z, ?_⟩
  ext x
  rw [theta_pv_shift, theta_pv_shift, hz]

private theorem strip_shift_stage (χ : PontryaginDual C𝔽) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s)) (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (T : Finset V) (g : I𝔽) (f : P₀) :
    Tr(hα, hs) classOf(g) (u (pv(T) f)) =
      ((nrm(classOf(g)⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • u (pv(T) (polarShift g f)) := by
  let c : ℂ := (nrm(classOf(g)⁻¹) ^ (1 / 2 : ℝ) : ℝ)
  have hν : intervalSobolevMeasure μ𝔽 L (-α) α s ≪ μ𝔽 := withDensity_absolutelyContinuous _ _
  apply Lp.ext
  have h₁ := hν.ae_eq (hardySobolevTranslation_apply μ𝔽 m𝔽 (-α) α s
    (neg_nonpos.mpr hα |>.trans hα) hs classOf(g) (u (pv(T) f)))
  have h₂ := hν.ae_eq ((measurePreserving_mul_left μ𝔽 classOf(g)⁻¹).quasiMeasurePreserving.ae_eq_comp
    (hu (pv(T) f)))
  have h₃ := Lp.coeFn_smul c (u (pv(T) (polarShift g f)))
  have h₄ := hν.ae_eq (hu (pv(T) (polarShift g f)))
  change _ =ᵐ[_] ⇑(c • u (pv(T) (polarShift g f)))
  filter_upwards [h₁, h₂, h₃, h₄] with x e₁ e₂ e₃ e₄
  rw [e₁, e₃, Pi.smul_apply, e₄]
  rw [show (u (pv(T) f) : C𝔽 → ℂ) (classOf(g)⁻¹ * x) = modulationWeight m𝔽 (1 / 2)
    (homogeneousAdelicTheta (χ.comp res) (pv(T) f).val) (classOf(g)⁻¹ * x) from e₂]
  change ((nrm(classOf(g)⁻¹ * x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    homogeneousAdelicTheta (χ.comp res) (pv(T) f).val (classOf(g)⁻¹ * x) =
    c * (((nrm(x) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      homogeneousAdelicTheta (χ.comp res) (pv(T) (polarShift g f)).val x)
  rw [theta_pv_shift]
  simp only [map_mul, Units.val_mul, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    Complex.ofReal_mul, c, mul_assoc]

private theorem shift_image_closure (χ : PontryaginDual C𝔽) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s)) (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (T : Finset V) (g : I𝔽) (W W' : Submodule ℂ P₀) (hmove : ∀ f ∈ W, polarShift g f ∈ W') :
    ∀ x ∈ (W.map (u.comp (pv(T)))).topologicalClosure,
      Tr(hα, hs) classOf(g) x ∈ (W'.map (u.comp (pv(T)))).topologicalClosure := by
  let uk := u.comp (pv(T))
  let tr := Tr(hα, hs) classOf(g)
  have h : (W.map uk).map tr.toLinearMap ≤ W'.map uk := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    change Tr(hα, hs) classOf(g) (u (pv(T) f)) ∈ W'.map uk
    rw [strip_shift_stage χ hα hs u hu]
    exact (W'.map uk).smul_mem _ ⟨_, hmove f hf, rfl⟩
  intro x hx
  exact ((W.map uk).topologicalClosure_map tr |>.trans (Submodule.topologicalClosure_mono h)) ⟨x, hx, rfl⟩

private theorem shift_box_closures (χ : PontryaginDual C𝔽) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s)) (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (S T U : Finset V) {X Y : ℝ} (a : (SAdeleRing F S)ˣ)
    (ha : ∀ z : SAdeleRing F S, a.val * z ∈ sLocalPWBox S Y ↔ z ∈ sLocalPWBox S X) :
    let uk := u.comp (pv(T))
    let δ := den(χ.comp res, T, U)
    let tr := Tr(hα, hs) classOf(sIdeleInsertion F S a)
    (∀ x ∈ (PW(S, Y).map uk).topologicalClosure, tr x ∈ (PW(S, X).map uk).topologicalClosure) ∧
    ∀ x ∈ ((PW(S, Y) ⊓ δ).map uk).topologicalClosure, tr x ∈ ((PW(S, X) ⊓ δ).map uk).topologicalClosure := by
  exact ⟨shift_image_closure χ hα hs u hu T _ _ _ (fun _ hf ↦ polarShift_mem_box S a ha hf),
    shift_image_closure χ hα hs u hu T _ _ _ (fun _ hf ↦
      ⟨polarShift_mem_box S a ha hf.1, polarShift_mem_den χ _ _ _ hf.2⟩)⟩

private def stripTranslateEquiv {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (g : C𝔽) :
    Strip(α, s) ≃L[ℂ] Strip(α, s) :=
  ContinuousLinearEquiv.equivOfInverse (Tr(hα, hs) g) (Tr(hα, hs) g⁻¹)
    (fun x ↦ by
      change ((Tr(hα, hs) g⁻¹) * (Tr(hα, hs) g)) x = x
      rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])
    (fun x ↦ by
      change ((Tr(hα, hs) g) * (Tr(hα, hs) g⁻¹)) x = x
      rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])

private theorem stripTranslate_commutes_convolution {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (g : C𝔽) (φ : 𝒟) (x : Strip(α, s)) :
    Tr(hα, hs) g (conv(hα, hs, φ) x) = conv(hα, hs, φ) (Tr(hα, hs) g x) := by
  let ρ := Tr(hα, hs)
  have hφ : Continuous φ.val := continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)
  have hc : HasCompactSupport φ.val := φ.property.2
  have hi := hφ.integrable_of_hasCompactSupport (μ := μ𝔽) hc
  have h𝒞 (y : Strip(α, s)) : conv(hα, hs, φ) y = ∫ h, φ.val h • ρ h y ∂μ𝔽 :=
    hardySobolev_eq_integral_translation_of_convolution μ𝔽 m𝔽 (-α) α s (neg_nonpos.mpr hα |>.trans hα) hs
      hi hc _ (hardySobolevTestAction_apply μ𝔽 m𝔽 _ _ _ _ hs φ) y
  have horb : Continuous fun h : C𝔽 ↦ ρ h x := (exists_hardySobolevTranslation μ𝔽 m𝔽 (-α) α s
    (neg_nonpos.mpr hα |>.trans hα) hs).choose_spec.2.comp (Continuous.prodMk_left x)
  have hconvI : Integrable (fun h ↦ φ.val h • ρ h x) μ𝔽 :=
    (hφ.smul horb).integrable_of_hasCompactSupport hc.smul_right
  rw [h𝒞, h𝒞, ← (ρ g).integral_comp_comm hconvI]
  congr 1
  funext h
  rw [map_smul]
  congr 1
  change (ρ g * ρ h) x = (ρ h * ρ g) x
  rw [← map_mul, ← map_mul, mul_comm g]

section Quotient

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

private def quotientMapOfPair (e : E →L[ℂ] E') (D : Submodule ℂ E) (D' : Submodule ℂ E')
    (h : ∀ x ∈ D, e x ∈ D') : (E ⧸ D) →L[ℂ] (E' ⧸ D') :=
  D.liftQL (D'.mkQL.comp e) (fun x hx ↦ (Submodule.Quotient.mk_eq_zero D').mpr (h x hx))

private theorem exists_quotient_equiv_of_pair (e : E ≃L[ℂ] E') (D : Submodule ℂ E)
    (D' : Submodule ℂ E') (h : ∀ x, x ∈ D ↔ e x ∈ D') :
    ∃ q : (E ⧸ D) ≃L[ℂ] (E' ⧸ D'), ∀ x, q (D.mkQ x) = D'.mkQ (e x) := by
  let f := quotientMapOfPair e.toContinuousLinearMap D D' (fun x ↦ (h x).mp)
  let g := quotientMapOfPair e.symm.toContinuousLinearMap D' D (fun x hx ↦
    (h (e.symm x)).mpr (by simpa only [e.apply_symm_apply] using hx))
  refine ⟨ContinuousLinearEquiv.equivOfInverse f g ?_ ?_, fun _ ↦ rfl⟩
  · intro x
    obtain ⟨y, rfl⟩ := D.mkQ_surjective x
    change D.mkQ (e.symm (e y)) = D.mkQ y
    rw [e.symm_apply_apply]
  · intro x
    obtain ⟨y, rfl⟩ := D'.mkQ_surjective x
    change D'.mkQ (e (e.symm y)) = D'.mkQ y
    rw [e.apply_symm_apply]

private theorem exists_stage_quotient_equiv (e : E ≃L[ℂ] E') (H D : Submodule ℂ E)
    (H' D' : Submodule ℂ E') (heH : ∀ x, x ∈ H ↔ e x ∈ H') (heD : ∀ x, x ∈ D ↔ e x ∈ D') :
    ∃ q : (H ⧸ D.comap H.subtype) ≃L[ℂ] (H' ⧸ D'.comap H'.subtype),
      ∀ x : H, q ((D.comap H.subtype).mkQ x) =
        (D'.comap H'.subtype).mkQ ⟨e x.val, (heH _).mp x.property⟩ := by
  have heq : H.map e.toLinearMap = H' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (heH y).mp hy
    · intro hx
      exact ⟨e.symm x, (heH _).mpr (by simpa using hx), e.apply_symm_apply x⟩
  let f := ContinuousLinearEquiv.ofSubmodules e H H' heq
  have hf (x : H) : x ∈ D.comap H.subtype ↔ f x ∈ D'.comap H'.subtype := heD x.val
  have hq := exists_quotient_equiv_of_pair (E := H) (E' := H') f
    (D.comap H.subtype) (D'.comap H'.subtype) hf
  obtain ⟨q, hq⟩ := hq
  exact ⟨q, hq⟩

end Quotient

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def conjugateNuclear (e : E ≃L[ℂ] E) (R : nuclearEndomorphisms E) : nuclearEndomorphisms E :=
  ⟨e.toContinuousLinearMap.comp (R.val.comp e.symm.toContinuousLinearMap), isNuclearOperator_conj R.val R.property e.symm⟩

private theorem conjugateNuclear_finite (e : E ≃L[ℂ] E) (R : nuclearEndomorphisms E)
    (hR : FiniteDimensional ℂ R.val.toLinearMap.range) :
    FiniteDimensional ℂ (conjugateNuclear e R).val.toLinearMap.range := by
  let := hR
  have he : (conjugateNuclear e R).val.toLinearMap.range = R.val.toLinearMap.range.map e.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨e.symm y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨e y, ?_⟩
      change e (R.val (e.symm (e y))) = e (R.val y)
      rw [e.symm_apply_apply]
  rw [he]
  infer_instance

private theorem conjugateNuclear_limit (e : E ≃L[ℂ] E) (R : nuclearEndomorphisms E)
    (K : ℕ → nuclearEndomorphisms E) (hK : Tendsto (fun n ↦ traceNorm (R - K n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ traceNorm (conjugateNuclear e R - conjugateNuclear e (K n))) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (norm_nonneg _).trans (norm_hilbertTrace_le _)) (fun n ↦ ?_)
    (by simpa using hK.const_mul (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖))
  obtain ⟨hn, hle⟩ := traceNorm_sandwich_le (R - K n).val (R - K n).property
    e.symm.toContinuousLinearMap e.toContinuousLinearMap
  convert hle using 1
  congr 1
  apply Subtype.ext
  ext x
  change e (R.val (e.symm x)) - e ((K n).val (e.symm x)) = e (R.val (e.symm x) - (K n).val (e.symm x))
  rw [map_sub]

private theorem conjugateNuclear_trace (e : E ≃L[ℂ] E) (R : nuclearEndomorphisms E) :
    hilbertTrace (conjugateNuclear e R) = hilbertTrace R := by
  rw [hilbertTrace_eq_nuclearTrace, hilbertTrace_eq_nuclearTrace]
  exact (nuclearTrace_conj hilbert_approximationProperty R.val R.property e.symm).symm

end Conjugation

set_option maxHeartbeats 1200000 in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494. An ambient strip-space automorphism
carries the completed stage image and its closed denominator from any positive
Fourier box onto those of any other positive box. It intertwines the convolution
on the two quotients for every test. The induced quotient equivalence sends each
class to the class of its translated representative.
Reconstruction: an S-idele identifies the actual Fourier boxes. Its regular
translation on the strip carries the polarized principal-value images onto one another. -/
theorem primaryDivisorialAbsolutePW_positive_box_transport (S : Finset V) (χ : PontryaginDual C𝔽)
    (T U : Finset V) {X Y α s : ℝ} (hX : 0 < X) (hY : 0 < Y) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (u : P₀ →ₗ[ℂ] Strip(α, s)) (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    let uk := u.comp (pv(T))
    let δ := den(χ.comp res, T, U)
    let H (Z : ℝ) := (PW(S, Z).map uk).topologicalClosure
    let D (Z : ℝ) := ((PW(S, Z) ⊓ δ).map uk).topologicalClosure
    ∃ e : Strip(α, s) ≃L[ℂ] Strip(α, s),
      (∀ x, x ∈ H Y ↔ e x ∈ H X) ∧ (∀ x, x ∈ D Y ↔ e x ∈ D X) ∧
      (∀ (φ : 𝒟) x, e (conv(hα, hs, φ) x) = conv(hα, hs, φ) (e x)) ∧
      ∃ q : (H Y ⧸ (D Y).comap (H Y).subtype) ≃L[ℂ] (H X ⧸ (D X).comap (H X).subtype),
        ∀ (x : H Y) (hx : e x.val ∈ H X), q (((D Y).comap (H Y).subtype).mkQ x) =
          ((D X).comap (H X).subtype).mkQ ⟨e x.val, hx⟩ := by
  obtain ⟨a, ha⟩ := exists_sLocalPWBox_dilation (F := F) (S := S) hX hY
  let g := classOf(sIdeleInsertion F S a)
  let e := stripTranslateEquiv hα hs g
  obtain ⟨hH, hD⟩ := shift_box_closures χ hα hs u hu S T U a ha
  obtain ⟨hH', hD'⟩ := shift_box_closures χ hα hs u hu S T U a⁻¹ (inverse_box_relation S a ha)
  have he : classOf(sIdeleInsertion F S a⁻¹) = g⁻¹ := by
    change (QuotientGroup.mk' _) (sIdeleInsertion F S a⁻¹) = ((QuotientGroup.mk' _) (sIdeleInsertion F S a))⁻¹
    rw [map_inv, map_inv]
  rw [he] at hH' hD'
  intro uk δ H D
  have heH (x) : x ∈ H Y ↔ e x ∈ H X := by
    refine ⟨hH x, fun hx ↦ ?_⟩
    exact e.symm_apply_apply x ▸ hH' (e x) hx
  have heD (x) : x ∈ D Y ↔ e x ∈ D X := by
    refine ⟨hD x, fun hx ↦ ?_⟩
    exact e.symm_apply_apply x ▸ hD' (e x) hx
  obtain ⟨q, hq⟩ := exists_stage_quotient_equiv e (H Y) (D Y) (H X) (D X) heH heD
  exact ⟨e, heH, heD, fun φ x ↦ stripTranslate_commutes_convolution hα hs g φ x,
    q, fun x _ ↦ hq x⟩

set_option maxHeartbeats 1200000 in
/-- Paper: Theorem 11.3.2.1 and (11.3.2.4)–(11.3.2.5), pp. 495–496. In every
positive Fourier box, the convolution on the completed successive stage quotient
is induced by a nuclear strip operator. Its finite-rank approximants converge in
trace norm and its trace is the packet's Poisson sum.
Reconstruction: transfer the large-box finite-rank kernels and their limit by the
same strip-space automorphism. The trace is invariant under conjugation. -/
theorem primaryDivisorialAbsolutePW_stageTrace_eq_poisson_of_pos (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ)
    (π : ∀ v : V, (v.adicCompletion F)ˣ)
    (hπ : ∀ v ∈ above(primaryDivisorialPrime (F := F) S k), Valued.v.IsUniformizer (π v : v.adicCompletion F))
    {X α s : ℝ} (hX : 0 < X) (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽] modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    let T := primaryDivisorialPlaces F S k
    let U := primaryDivisorialPlaces F S (k + 1)
    let uk := u.comp (pv(T))
    let H := (PW(S, X).map uk).topologicalClosure
    let D := ((PW(S, X) ⊓ den(χ.comp res, T, U)).map uk).topologicalClosure
    ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ nrm(g)} →
      ∃ (K : ℕ → nuclearEndomorphisms Strip(α, s)) (R : nuclearEndomorphisms Strip(α, s)),
        (∀ n, FiniteDimensional ℂ (K n).val.toLinearMap.range) ∧
        Tendsto (fun n ↦ traceNorm (R - K n)) atTop (𝓝 0) ∧
        (∀ x, R.val x ∈ H) ∧ (∀ x ∈ D, R.val x = 0) ∧
        (∀ x ∈ H, R.val x - conv(hα, hs, φ) x ∈ D) ∧
        hilbertTrace R = ∑ v ∈ above(primaryDivisorialPrime (F := F) S k), ∑' n : ℤ,
          orbitalPlacePoissonTerm χ φ v (π v) n := by
  have htrace := primaryDivisorialAbsolutePW_stageTrace_eq_poisson S hPic χ hω k π hπ
  obtain ⟨Y, hY, hlarge⟩ := htrace
  have he := primaryDivisorialAbsolutePW_positive_box_transport S χ
    (primaryDivisorialPlaces F S k) (primaryDivisorialPlaces F S (k + 1)) hX hY hα hs u hu
  obtain ⟨e, eH, eD, eA, -⟩ := he
  intro T U uk H D φ hφ
  have hwide := hlarge (X := Y) le_rfl hα hs u hu φ hφ
  obtain ⟨K, R, hK, hlim, hRH, hRD, hRA, htr⟩ := hwide
  refine ⟨fun n ↦ conjugateNuclear e (K n), conjugateNuclear e R,
    fun n ↦ conjugateNuclear_finite e _ (hK n),
    conjugateNuclear_limit e R K hlim, ?_, ?_, ?_, (conjugateNuclear_trace e R).trans htr⟩
  · intro x
    dsimp only [H, uk, T]
    exact (eH _).mp (hRH (e.symm x))
  · intro x hx
    dsimp only [D, uk, T, U] at hx
    have hm := (eD (e.symm x)).mpr (by simpa only [e.apply_symm_apply] using hx)
    change e (R.val (e.symm x)) = 0
    rw [hRD _ hm, map_zero]
  · intro x hx
    dsimp only [H, uk, T] at hx
    dsimp only [D, uk, T, U]
    have hm := (eH (e.symm x)).mpr (by simpa only [e.apply_symm_apply] using hx)
    have ht := (eD _).mp (hRA _ hm)
    change e (R.val (e.symm x)) - conv(hα, hs, φ) x ∈ _
    simpa only [map_sub, eA, e.apply_symm_apply] using ht

/-- Translation of an adelic polar test by an idèle. Both polar moments stay zero. -/
def adelePolarUnitTranslate (g : I𝔽) : P₀ →ₗ[ℂ] P₀ := polarShift g

/-- The underlying Schwartz–Bruhat test is the usual multiplicative translate. -/
theorem adelePolarUnitTranslate_val (g : I𝔽) (f : P₀) :
    (adelePolarUnitTranslate g f).val = schwartzBruhatUnitTranslate g f.val := by
  change schwartzBruhatUnitTranslate g f.val = _
  rfl

/-- An S-idèle identifying two Fourier boxes carries their polar tests into one another. -/
theorem adelePolarUnitTranslate_mem_absolutePWTests (S : Finset V) {X Y : ℝ} (a : (SAdeleRing F S)ˣ)
    (ha : ∀ z : SAdeleRing F S, a.val * z ∈ sLocalPWBox S Y ↔ z ∈ sLocalPWBox S X)
    {f : P₀} (hf : f ∈ PW(S, Y)) : adelePolarUnitTranslate (sIdeleInsertion F S a) f ∈ PW(S, X) :=
  polarShift_mem_box S a ha hf

/-- The regular strip translation of a polarized stage image is the stage image of
the translated test times the inverse half-norm of the idèle. -/
theorem stripTranslation_adelePolarPrincipalValue (χ : PontryaginDual C𝔽) {α s : ℝ}
    (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (T : Finset V) (g : I𝔽) (f : P₀) :
    Tr(hα, hs) classOf(g) (u (pv(T) f)) =
      ((nrm(classOf(g)⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • u (pv(T) (adelePolarUnitTranslate g f)) :=
  strip_shift_stage χ hα hs u hu T g f

/-- For a specified S-idèle relating the two Fourier boxes, normalize the strip translation
so that it acts on each stage image exactly as the idèle acts on its smooth representative.
It carries both closed stage spaces and denominators onto one another and descends to
the quotient of the ambient strip by the denominator. -/
theorem primaryDivisorialAbsolutePW_stageTranslate_of_idele (S T U : Finset V) (χ : PontryaginDual C𝔽)
    {X Y α s : ℝ} (a : (SAdeleRing F S)ˣ)
    (ha : ∀ z : SAdeleRing F S, a.val * z ∈ sLocalPWBox S Y ↔ z ∈ sLocalPWBox S X)
    (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1 / 2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    let g := sIdeleInsertion F S a
    let uk := u.comp (pv(T))
    let δ := den(χ.comp res, T, U)
    let H (Z : ℝ) := (PW(S, Z).map uk).topologicalClosure
    let D (Z : ℝ) := ((PW(S, Z) ⊓ δ).map uk).topologicalClosure
    ∃ e : Strip(α, s) ≃L[ℂ] Strip(α, s),
      (∀ f, e (uk f) = uk (adelePolarUnitTranslate g f)) ∧
      (∀ x, x ∈ H Y ↔ e x ∈ H X) ∧ (∀ x, x ∈ D Y ↔ e x ∈ D X) ∧
      ∃ q : (Strip(α, s) ⧸ D Y) ≃L[ℂ] (Strip(α, s) ⧸ D X),
        ∀ x, q ((D Y).mkQ x) = (D X).mkQ (e x) := by
  intro g uk δ H D
  let c : ℂ := (nrm(classOf(g)⁻¹) ^ (1 / 2 : ℝ) : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
    (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F classOf(g)⁻¹))) _).ne'
  let r := stripTranslateEquiv hα hs classOf(g)
  let e := r.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc)))
  have he (x) : e x = c⁻¹ • r x := rfl
  have heq : classOf(sIdeleInsertion F S a⁻¹) = classOf(g)⁻¹ := by
    change (QuotientGroup.mk' _) (sIdeleInsertion F S a⁻¹) = ((QuotientGroup.mk' _) (sIdeleInsertion F S a))⁻¹
    rw [map_inv, map_inv]
  obtain ⟨hH, hD⟩ := shift_box_closures χ hα hs u hu S T U a ha
  obtain ⟨hH', hD'⟩ := shift_box_closures χ hα hs u hu S T U a⁻¹ (inverse_box_relation S a ha)
  rw [heq] at hH' hD'
  have rH (x) : x ∈ H Y ↔ r x ∈ H X :=
    ⟨hH x, fun hx ↦ r.symm_apply_apply x ▸ hH' (r x) hx⟩
  have rD (x) : x ∈ D Y ↔ r x ∈ D X :=
    ⟨hD x, fun hx ↦ r.symm_apply_apply x ▸ hD' (r x) hx⟩
  have eH (x) : x ∈ H Y ↔ e x ∈ H X := by
    rw [he, (H X).smul_mem_iff (inv_ne_zero hc)]
    exact rH x
  have eD (x) : x ∈ D Y ↔ e x ∈ D X := by
    rw [he, (D X).smul_mem_iff (inv_ne_zero hc)]
    exact rD x
  refine ⟨e, fun f ↦ ?_, eH, eD, exists_quotient_equiv_of_pair e (D Y) (D X) eD⟩
  rw [he]
  change c⁻¹ • Tr(hα, hs) classOf(g) (u (pv(T) f)) = _
  rw [stripTranslation_adelePolarPrincipalValue χ hα hs u hu]
  change c⁻¹ • c • _ = _
  rw [← mul_smul, inv_mul_cancel₀ hc, one_smul]
  rfl

end RiemannMasullo
