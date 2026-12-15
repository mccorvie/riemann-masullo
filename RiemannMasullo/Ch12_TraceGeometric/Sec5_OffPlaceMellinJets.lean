module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5_OffPlaceTrace
public import RiemannMasullo.Ch12_TraceGeometric.Sec5_MellinInterpolation
import RiemannMasullo.Ch10_TraceSpectral.Sec3

/-! # Mellin jets of tests supported in an open subset of the idèle class group

A linear relation among a finite collection of Mellin jets is integration against
a continuous function of the log norm. Testing in a given open set makes this
function zero on the set's log-norm image, which contains an open real interval.
Radial interpolation in that interval then shows that the relation itself is zero.
-/

public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ENNReal NNReal NumberField.AdeleRing Topology ContDiff

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "nrm(" x ")" => (((ideleClassNorm F x).val : ℝ≥0) : ℝ)
local notation "ℓ(" x ")" => Real.log (nrm(x))
local notation "J(" Z ", " m ")" => ((z : Z) → Fin (m z) → ℂ)

private theorem test_continuous (φ : 𝒟) : Continuous φ.val :=
  continuous_of_bruhatSmooth ((mem_bruhatSmoothSubmodule_iff _).1 φ.property.1)

private theorem logNorm_continuous : Continuous fun x : C𝔽 ↦ ℓ(x) :=
  (NNReal.continuous_coe.comp (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).log
    (fun x ↦ (NNReal.coe_pos.mpr (Units.zero_lt (ideleClassNorm F x))).ne')

private theorem logNorm_isOpenMap : IsOpenMap fun x : C𝔽 ↦ ℓ(x) := by
  let c : ℝ≥0ˣ → C𝔽 := fun u ↦ QuotientGroup.mk (canonicalIdeleNormSection F u)
  have hc : Continuous c := QuotientGroup.continuous_mk.comp (canonicalIdeleNormSection_continuous F)
  let e := (normQuotientEquiv (ideleClassNorm F) (isProperMap_ideleClassNorm F).continuous c hc
    (canonicalIdeleNormSection_rightInverse F)).trans positiveRealLogEquiv
  have he (x : C𝔽) : (e (QuotientGroup.mk x)).toAdd = ℓ(x) := by
    change (positiveRealLogEquiv (ideleClassNorm F x)).toAdd = _
    exact positiveRealLogEquiv_apply _
  simp_rw [← he]
  exact (show IsOpenMap (Multiplicative.toAdd : Multiplicative ℝ → ℝ) from IsOpenMap.id).comp
    (e.toHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe)

private def supportedTests (U : Set C𝔽) : Submodule ℂ 𝒟 where
  carrier := {φ | tsupport φ.val ⊆ U}
  zero_mem' := by
    change tsupport (fun _ : C𝔽 ↦ (0 : ℂ)) ⊆ U
    simp [tsupport]
  add_mem' {φ ψ} hφ hψ := (tsupport_binop_subset (· + ·) (zero_add (0 : ℂ)) _ _).trans (union_subset hφ hψ)
  smul_mem' c φ h := (tsupport_smul_subset_right (fun _ : C𝔽 ↦ c) _).trans h

private def jetKernel (Z : Finset ℂ) (m : Z → ℕ) (u : ℝ) : J(Z, m) :=
  fun z k ↦ Complex.exp (z.val * (u : ℂ)) * (u : ℂ) ^ k.val

private theorem jetKernel_continuous (Z : Finset ℂ) (m : Z → ℕ) : Continuous (jetKernel Z m) :=
  continuous_pi fun _z ↦ continuous_pi fun k ↦
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.pow k.val)

private theorem jet_integrable (φ : 𝒟) (Z : Finset ℂ) (m : Z → ℕ) :
    Integrable (fun x : C𝔽 ↦ φ.val x • jetKernel Z m ℓ(x)) μ𝔽 :=
  ((test_continuous φ).smul ((jetKernel_continuous Z m).comp logNorm_continuous)).integrable_of_hasCompactSupport
    (show HasCompactSupport φ.val from φ.property.2).smul_right

private def jetMap (Z : Finset ℂ) (m : Z → ℕ) : 𝒟 →ₗ[ℂ] J(Z, m) where
  toFun φ := ∫ x : C𝔽, φ.val x • jetKernel Z m ℓ(x) ∂μ𝔽
  map_add' φ ψ := by
    have he (x : C𝔽) : (φ + ψ).val x = φ.val x + ψ.val x := rfl
    simp only [he, add_smul, integral_add (jet_integrable φ Z m) (jet_integrable ψ Z m)]
  map_smul' c φ := by
    have he (x : C𝔽) : (c • φ).val x = c * φ.val x := rfl
    simp only [he, mul_smul, integral_smul, RingHom.id_apply]

private theorem jetMap_apply (Z : Finset ℂ) (m : Z → ℕ) (φ : 𝒟) (z : Z) (k : Fin (m z)) :
    jetMap Z m φ z k = iteratedDeriv k.val (nuclearityTestMellin 1 φ) z.val := by
  let E : J(Z, m) →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m z) ↦ ℂ) k).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun z : Z ↦ Fin (m z) → ℂ) z)
  have he (x : C𝔽) : ideleClassNormTwist 1 z.val x = Complex.exp (z.val * (ℓ(x) : ℂ)) := by
    change (1 : ℂ) * (nrm(x) : ℂ) ^ z.val = _
    have hp : 0 < nrm(x) := NNReal.coe_pos.mpr (Units.zero_lt _)
    rw [one_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le, mul_comm]
  have hm : nuclearityTestMellin 1 φ = fun s ↦ ∫ x : C𝔽, φ.val x * ideleClassNormTwist 1 s x ∂μ𝔽 := by
    funext s
    rw [nuclearityTestMellin]
  change E (∫ x : C𝔽, φ.val x • jetKernel Z m ℓ(x) ∂μ𝔽) = _
  rw [← E.integral_comp_comm (jet_integrable φ Z m), hm, (spectralStripTest_mellin_iteratedDeriv 1 φ).2]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change φ.val x * (Complex.exp (z.val * (ℓ(x) : ℂ)) * (ℓ(x) : ℂ) ^ k.val) = _
  rw [he, mul_assoc]

/-- A continuous density annihilating the compact tests of an open set vanishes pointwise there.
The test for a point where the density is nonzero has positive real pairing after a constant rotation. -/
private theorem eq_zero_on_open_of_test_integrals {U : Set C𝔽} (hU : IsOpen U) {g : C𝔽 → ℂ}
    (hg : Continuous g) (hall : ∀ φ : supportedTests U, (∫ x, φ.val.val x * g x ∂μ𝔽) = 0)
    {p : C𝔽} (hp : p ∈ U) : g p = 0 := by
  by_contra hn
  let c := (g p)⁻¹
  let V := U ∩ {y : C𝔽 | 0 < (c * g y).re}
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_const.mul hg)))
  have hcp : c * g p = 1 := inv_mul_cancel₀ hn
  have hpV : p ∈ V := ⟨hp, by change 0 < (c * g p).re; rw [hcp]; exact zero_lt_one⟩
  obtain ⟨f, hf, hsu, h1⟩ := schwartzBruhat_exists_local_unit hV hpV
  let k (z : ℂ) : ℝ := z.re ^ 2
  have hk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ ↦ (k z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.pow 2)
  have hk0 : (k 0 : ℂ) = 0 := by simp [k]
  obtain ⟨b, hb⟩ := compact_schwartzBruhat_comp hf hk hk0
  have hsub : tsupport b.val ⊆ tsupport f.val := by rw [hb]; apply tsupport_comp_subset; exact hk0
  let β : 𝒟 := ⟨b.val, (mem_bruhatSmoothSubmodule_iff _).mpr (schwartzBruhat_isBruhatSmooth b),
    hf.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  have hβ (x : C𝔽) : β.val x = (k (f x) : ℂ) := congrFun hb x
  have hβV : tsupport β.val ⊆ V := hsub.trans hsu
  let φ : supportedTests U := c • (⟨β, hβV.trans inter_subset_left⟩ : supportedTests U)
  have hφ (x : C𝔽) : φ.val.val x = c * β.val x := rfl
  let G (x : C𝔽) := φ.val.val x * g x
  have hG : Continuous G := (test_continuous φ.val).mul hg
  have hc : HasCompactSupport G := (show HasCompactSupport φ.val.val from φ.val.property.2).mul_right
  have hre (x : C𝔽) : (G x).re = k (f x) * (c * g x).re := by
    change (φ.val.val x * g x).re = _
    rw [hφ, mul_comm c, mul_assoc, hβ, Complex.re_ofReal_mul]
  have hnon (x : C𝔽) : 0 ≤ (G x).re := by
    by_cases h : x ∈ tsupport β.val
    · rw [hre]
      exact mul_nonneg (sq_nonneg _) (hβV h).2.le
    · simp [G, hφ, image_eq_zero_of_notMem_tsupport h]
  have hfp : f p = 1 := h1.eq_of_nhds
  have hpos : (G p).re ≠ 0 := by rw [hre, hcp, hfp]; norm_num [k]
  let : (μ𝔽).IsHaarMeasure := (ideleClassTamagawaMeasure_isWeil F).1
  have h := (Complex.continuous_re.comp hG).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := μ𝔽) (hc.comp_left Complex.zero_re) hnon hpos
  have he : (∫ x, (G x).re ∂μ𝔽) = (∫ x, G x ∂μ𝔽).re :=
    integral_re (hG.integrable_of_hasCompactSupport hc)
  change 0 < ∫ x, (G x).re ∂μ𝔽 at h
  rw [he, show (∫ x, G x ∂μ𝔽) = 0 from hall φ] at h
  exact lt_irrefl _ h

private theorem jetMap_pairing (φ : 𝒟) (Z : Finset ℂ) (m : Z → ℕ) (f : J(Z, m) →ₗ[ℂ] ℂ) :
    f (jetMap Z m φ) = ∫ x : C𝔽, φ.val x * f (jetKernel Z m ℓ(x)) ∂μ𝔽 := by
  let L := f.toContinuousLinearMap
  change L (∫ x : C𝔽, φ.val x • jetKernel Z m ℓ(x) ∂μ𝔽) = _
  rw [← L.integral_comp_comm (jet_integrable φ Z m)]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- Paper: Theorem 12.5.1.1, p. 520. Arbitrary finite jets of the global Mellin transform
can be prescribed with tests supported in any given nonempty open subset of the idèle class group.
The tests depend complex-linearly on all the prescribed values.
Reconstruction: a relation annihilating such tests annihilates the jet kernel at every log
norm attained by the open set and therefore annihilates all radial interpolants in an interval. -/
theorem exists_linear_mellin_jet_interpolator_in_open_set (U : Set C𝔽) (hU : IsOpen U)
    (hne : U.Nonempty) (Z : Finset ℂ) (m : Z → ℕ) :
    ∃ L : J(Z, m) →ₗ[ℂ] 𝒟, ∀ a, tsupport (L a).val ⊆ U ∧
      ∀ (z : Z) (k : Fin (m z)), iteratedDeriv k.val (nuclearityTestMellin 1 (L a)) z.val = a z k := by
  classical
  let A := (jetMap Z m).comp (supportedTests U).subtype
  have hA : LinearMap.range A = ⊤ := by
    by_contra hn
    obtain ⟨f, hf, hker⟩ := (LinearMap.range A).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
    let g (x : C𝔽) := f (jetKernel Z m ℓ(x))
    have hg : Continuous g := f.continuous_of_finiteDimensional.comp ((jetKernel_continuous Z m).comp logNorm_continuous)
    have hzero (x : C𝔽) (hx : x ∈ U) : g x = 0 := by
      apply eq_zero_on_open_of_test_integrals hU hg _ hx
      intro φ
      rw [← jetMap_pairing]
      exact hker ⟨φ, rfl⟩
    obtain ⟨p, hp⟩ := hne
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((logNorm_isOpenMap U hU).mem_nhds (mem_image_of_mem (fun x : C𝔽 ↦ ℓ(x)) hp))
    obtain ⟨B, hB⟩ := exists_linear_mellin_jet_interpolator_in_norm_band (F := F) l r (hl.trans hr) Z m
    apply hf
    apply LinearMap.ext
    intro a
    have hdata : jetMap Z m (B a) = a := funext fun z ↦ funext fun k ↦
      (jetMap_apply Z m (B a) z k).trans ((hB a).2.2 z k)
    change f a = 0
    rw [← hdata, jetMap_pairing]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    change (B a).val x * f (jetKernel Z m ℓ(x)) = 0
    by_cases h : x ∈ tsupport (B a).val
    · obtain ⟨y, hy, he⟩ := hsub ((hB a).1 h)
      have hh := hzero y hy
      change f (jetKernel Z m ℓ(y)) = 0 at hh
      rw [← he, hh, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  obtain ⟨B, hB⟩ := A.exists_rightInverse_of_surjective hA
  refine ⟨(supportedTests U).subtype.comp B, fun a ↦ ⟨(B a).property, fun z k ↦ ?_⟩⟩
  exact (jetMap_apply Z m (B a).val z k).symm.trans (congrFun (congrFun (LinearMap.congr_fun hB a) z) k)

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "atInf(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w
local notation "atFin(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "offBand(" φ ", " u ", " v ")" =>
  ((∀ x ∈ tsupport (φ : 𝒟).val, nrm(x) ∈ Ioo u v) ∧
    (∀ (w : InfinitePlace F) (z : w.Completionˣ), (φ : 𝒟).val (atInf(w) z) = 0) ∧
    ∀ (w : V) (z : (w.adicCompletion F)ˣ), (φ : 𝒟).val (atFin(w) z) = 0)

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Arbitrary complex Mellin jets can be realized
in each nonempty norm interval inside (1,2), while all local restrictions, including
the archimedean ones, vanish identically. A single linear family realizes all the jet data.
Reconstruction: interpolate inside the open nonzero set of a compact test vanishing on
every local insertion. -/
theorem exists_linear_offPlaceTest_with_mellin_jets {u v : ℝ} (hu : 1 ≤ u) (huv : u < v) (hv : v ≤ 2)
    (Z : Finset ℂ) (m : Z → ℕ) :
    ∃ L : J(Z, m) →ₗ[ℂ] 𝒟, ∀ a, offBand(L a, u, v) ∧
      ∀ (z : Z) (k : Fin (m z)), iteratedDeriv k.val (nuclearityTestMellin 1 (L a)) z.val = a z k := by
  obtain ⟨ψ, hband, _, hinf, hfin, hpos⟩ := exists_offPlaceTest_positive_mellin (F := F) hu huv hv
  have hopen : IsOpen (support ψ.val) := (test_continuous ψ).isOpen_support
  have hne : (support ψ.val).Nonempty := by
    by_contra hn
    have hz : ψ.val = 0 := support_eq_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hn)
    have h := hpos 0
    simp [modulatedFourierMellin, hz] at h
  obtain ⟨L, hL⟩ := exists_linear_mellin_jet_interpolator_in_open_set (support ψ.val) hopen hne Z m
  refine ⟨L, fun a ↦ ⟨?_, (hL a).2⟩⟩
  have hs := (hL a).1
  refine ⟨fun x hx ↦ hband x (subset_tsupport _ (hs hx)), fun w z ↦ ?_, fun w z ↦ ?_⟩
  · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hs h (hinf w z))
  · exact image_eq_zero_of_notMem_tsupport (fun h ↦ hs h (hfin w z))

local notation "ord(" χ ", " s ")" => MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "zeroIndex(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ |z.2.re - 1 / 2| < α}
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * modulatedFourierMellin
    (continuousIdeleClassNorm F) univ ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one⟩
      μ𝔽 (φ : 𝒟).val (ideleClassNormTwist (z).val.1.val ((z).val.2 - 1 / 2))

/-- Paper: Theorem 12.5.1.1, pp. 519–520. On these tests the wide-strip zero sum is fixed
by exactly two entries of the prescribed jet array, its values at the two polar parameters.
In particular those entries may be chosen to cancel while all remaining jets vary freely.
Reconstruction: combine the open-set interpolation with the wide-strip explicit formula. -/
theorem exists_offPlaceTest_with_prescribed_jets_and_strip_sum {u v : ℝ} (hu : 1 ≤ u) (huv : u < v)
    (hv : v ≤ 2) (Z : Finset ℂ) (m : Z → ℕ) (zm zp : Z)
    (hm : zm.val = -1 / 2) (hp : zp.val = 1 / 2) (km : 0 < m zm) (kp : 0 < m zp) :
    ∃ L : J(Z, m) →ₗ[ℂ] 𝒟, ∀ a, offBand(L a, u, v) ∧
      (∀ (z : Z) (k : Fin (m z)), iteratedDeriv k.val (nuclearityTestMellin 1 (L a)) z.val = a z k) ∧
      ∀ (τ : ℝ≥0ˣ →ₜ* C𝔽) (_ : RightInverse τ (ideleClassNorm F)) {α : ℝ}, 1 / 2 ≤ α →
        HasSum (fun z : zeroIndex(τ, α) ↦ zeroTerm(L a, z)) (a zp ⟨0, kp⟩ + a zm ⟨0, km⟩) := by
  obtain ⟨L, hL⟩ := exists_linear_offPlaceTest_with_mellin_jets (F := F) hu huv hv Z m
  refine ⟨L, fun a ↦ ⟨(hL a).1, (hL a).2, fun τ hτ _ hα ↦ ?_⟩⟩
  have he (r : ℝ) : modulatedFourierMellin (continuousIdeleClassNorm F) univ
      ⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ μ𝔽 (L a).val
      (ideleClassNormTwist 1 (r : ℂ)) = nuclearityTestMellin 1 (L a) (r : ℂ) := by
    simp only [nuclearityTestMellin, modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ]
  have hplus := (hL a).2 zp ⟨0, kp⟩
  have hminus := (hL a).2 zm ⟨0, km⟩
  simp only [iteratedDeriv_zero, hp, hm] at hplus hminus
  have hs := offPlaceTest_hasSum_stripZeros (L a) (hL a).1.2.1 (hL a).1.2.2 τ hτ hα
  rw [he (1 / 2), he (-1 / 2)] at hs
  simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, hplus, hminus] using hs

end RiemannMasullo
