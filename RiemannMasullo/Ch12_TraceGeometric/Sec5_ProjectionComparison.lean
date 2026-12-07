module

public import RiemannMasullo.Ch11_ShellStructure.Sec2b
public import RiemannMasullo.Ch07_SchauderBasesZeta.Sec3b

/-! # Paley–Wiener bands and the global strip projection

The globalized absolute bands approximate the geometric projector on the zero
line. Taking their complements in the ambient isotype gives an approximation to
the corresponding spectral projector. At positive width, integer-indicator
insertion of polar-free generators still places their weighted global theta
images in the geometric subspace.
-/

public section

open Filter IsDedekindDomain MeasureTheory NumberField
open scoped NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo.Chapter12

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1
  instIdeleClassSecondCountableSec1 instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => continuousIdeleClassNorm F
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "h₀" => (le_rfl (a := (0 : ℝ)))
local notation "W(" α ", " s ")" => CompactIntervalSobolev μ𝔽 (logIdeleClassNorm F) (-α) α s
local notation "I(" hs ", " ω ")" =>
  actionIsotype ((hardySobolevTranslation μ𝔽 m𝔽 (-(0 : ℝ)) 0 _ (hStrip(h₀)) hs).comp
    (ideleClassNorm F).ker.subtype) ω

/-- Paper: Theorem 11.2.1.2(1), p. 488, and Definition 10.4.1.1(2), p. 456.
The complement of the globalized absolute Paley–Wiener band converges on each
vector in the zero-line isotype to the spectral projection. -/
theorem absolutePWProjection_complement_tendsto_spectralProjection
    {S : Finset (HeightOneSpectrum (𝓞 F))} {s : ℝ} (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hω : NormOneCharacterUnramifiedOutside ω S)
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (u : I(hs, ω)) :
    Tendsto (fun Λ : ℝ ↦ u.val -
      (absolutePWProjection (F := F) (S := S) hs a ω Λ u).val) atTop
      (𝓝 (spectralProjection (F := F) a h₀ hs u.val)) := by
  have h := absolutePWProjection_tendsto (F := F) (S := S) hs a ω hω hPic u
  have hval := continuous_subtype_val.continuousAt.tendsto.comp h
  have hgeom : geometricProjection (F := F) a h₀ hs u.val ∈ I(hs, ω) :=
    geometricProjection_preserves_normOneIsotype (F := F) hs a ω u
  have hlimit : (I(hs, ω)).orthogonalProjectionOnto
      (geometricProjection (F := F) a h₀ hs u.val) =
      (⟨_, hgeom⟩ : I(hs, ω)) :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hgeom⟩
  have hcompl : u.val - geometricProjection (F := F) a h₀ hs u.val =
      spectralProjection (F := F) a h₀ hs u.val :=
    ((globalThetaSobolev F a (hStrip(h₀)) hs).starProjection_orthogonal_val u.val).symm
  change Tendsto (fun Λ ↦ (absolutePWProjection (F := F) (S := S) hs a ω Λ u).val)
    atTop (𝓝 ((I(hs, ω)).orthogonalProjectionOnto
      (geometricProjection (F := F) a h₀ hs u.val)).val) at hval
  rw [hlimit] at hval
  simpa only [hcompl] using hval.const_sub u.val

/-- For any strip width, globalizing a polar-free local generator by the standard
insertion gives a weighted global homogeneous theta class killed by the global
spectral projection. This is a statement about generators and their actual
global representatives. -/
theorem exists_globalized_polar_generator_spectralProjection_eq_zero
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) (f : sAdelePolarSubspace F S) :
    ∃ v : W(α, s),
      (v : C𝔽 → ℂ) =ᵐ[μ𝔽]
        modulationWeight m𝔽 a (homogeneousAdelicTheta ω (sAdeleSchwartzToGlobal F S f.val)) ∧
      spectralProjection (F := F) a hα hs v = 0 := by
  let fg : adelePolarSubspace F := ⟨sAdeleSchwartzToGlobal F S f.val,
    sAdeleSchwartzToGlobal_mem_polarSubspace f⟩
  let x : globalPolarFreeThetaSubmodule (F := F) ω :=
    ⟨Submodule.Quotient.mk fg.val, ⟨fg.val, fg.property, rfl⟩⟩
  obtain ⟨j, -, -, hj⟩ :=
    exists_globalHomogeneousThetaSobolevInclusion (F := F) (a := a) (hStrip(hα)) hs ω
  exact ⟨(j x).val.val, (hj fg x rfl).2,
    Submodule.starProjection_orthogonal_apply_eq_zero (j x).val.property⟩


private noncomputable def stripPolarPWLevel
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) (region : Set (SAdeleRing F S)) :
    Submodule ℂ W(α, s) :=
  let j := (exists_globalHomogeneousThetaSobolevInclusion (F := F)
    (a := a) (hStrip(hα)) hs ω).choose
  let tests := {f : sAdelePolarSubspace F S |
    f.val ∈ sLocalPWTests (S := S) (T := S) le_rfl region}
  (Submodule.span ℂ (Set.range fun f : tests ↦
    let g : adelePolarSubspace F := ⟨sAdeleSchwartzToGlobal F S f.val.val,
      sAdeleSchwartzToGlobal_mem_polarSubspace f.val⟩
    let x : globalPolarFreeThetaSubmodule (F := F) ω :=
      ⟨Submodule.Quotient.mk g.val, ⟨g.val, g.property, rfl⟩⟩
    (j x).val.val)).topologicalClosure

/-- The global strip realization of the polar-free tests in one absolute
Paley–Wiener box, closed in the strip Sobolev norm. -/
noncomputable def stripAbsolutePWLevel
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) (Λ : ℝ) : Submodule ℂ W(α, s) :=
  stripPolarPWLevel S hα hs a ω (sLocalPWBox S Λ)

/-- The global strip realization of the polar-free product-region tests
used by the reflected band witnesses. -/
noncomputable def stripProductPWLevel
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) (Y : ℝ) : Submodule ℂ W(α, s) :=
  stripPolarPWLevel S hα hs a ω (sLocalPWProductRegion S Y)

private theorem stripPolarPWLevel_mono
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker)
    {A B : Set (SAdeleRing F S)} (hab : A ⊆ B) :
    stripPolarPWLevel S hα hs a ω A ≤ stripPolarPWLevel S hα hs a ω B := by
  have htests : sLocalPWTests (S := S) (T := S) le_rfl A ≤
      sLocalPWTests (S := S) (T := S) le_rfl B :=
    Submodule.map_mono
      (Submodule.span_mono fun _ hf ↦ ⟨hf.1, hf.2.trans (Set.preimage_mono hab)⟩)
  apply Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨f.val, htests f.property⟩, rfl⟩

/-- A globalized rectangular strip box of size `X` lies in the globalized
product band of size `X` to the number of places. -/
theorem stripAbsolutePWLevel_le_stripProductPWLevel
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : X ^ (Fintype.card (InfinitePlace F) + S.card) ≤ Y) :
    stripAbsolutePWLevel S hα hs a ω X ≤ stripProductPWLevel S hα hs a ω Y := by
  apply stripPolarPWLevel_mono S hα hs a ω
  intro x hx
  have hArch : (∏ w : InfinitePlace F, ‖x.1 w‖ ^ w.mult) ≤
      X ^ Fintype.card (InfinitePlace F) := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : InfinitePlace F ↦ X)
        (fun w _ ↦ pow_nonneg (norm_nonneg (x.1 w)) w.mult) (fun w _ ↦ hx.1 w))
  have hFin : (∏ v : S, ‖x.2 v‖) ≤ X ^ S.card := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : S ↦ X)
        (fun v _ ↦ norm_nonneg (x.2 v)) (fun v _ ↦ hx.2 v))
  change _ * _ ≤ Y
  rw [pow_add] at hY
  exact (mul_le_mul hArch hFin (Finset.prod_nonneg fun v _ ↦ norm_nonneg (x.2 v))
    (pow_nonneg hX _)).trans hY

/-- Every strip band lies inside the closed global theta space. -/
theorem stripAbsolutePWLevel_le_globalTheta
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) (Λ : ℝ) :
    stripAbsolutePWLevel S hα hs a ω Λ ≤ globalThetaSobolev F a (hStrip(hα)) hs := by
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  exact (Submodule.coe_mem _)

/-- The orthogonal projection onto the globalized absolute box in the strip norm. -/
noncomputable def stripAbsolutePWProjection
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) (Λ : ℝ) : W(α, s) →L[ℂ] W(α, s) :=
  let B := stripAbsolutePWLevel S hα hs a ω Λ
  letI : IsClosed (B : Set W(α, s)) := Submodule.isClosed_topologicalClosure _
  B.starProjection

/-- The complement of a globalized strip band is the spectral component plus
the part of global theta orthogonal to the box. The two terms are orthogonal
in the actual strip Sobolev norm. -/
theorem stripAbsolutePW_complement_decomposition
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) (Λ : ℝ) (u : W(α, s)) :
    let G := geometricProjection (F := F) a hα hs
    let Q := spectralProjection (F := F) a hα hs
    let P := stripAbsolutePWProjection S hα hs a ω Λ
    let r := G u - P u
    u - P u = Q u + r ∧
    r ∈ globalThetaSobolev F a (hStrip(hα)) hs ⊓ (stripAbsolutePWLevel S hα hs a ω Λ)ᗮ ∧
    inner ℂ (Q u) r = 0 := by
  let B := stripAbsolutePWLevel S hα hs a ω Λ
  let K := globalThetaSobolev F a (hStrip(hα)) hs
  let hClosed : IsClosed (B : Set W(α, s)) := Submodule.isClosed_topologicalClosure _
  have hBK : B ≤ K := stripAbsolutePWLevel_le_globalTheta S hα hs a ω Λ
  change u - B.starProjection u = Kᗮ.starProjection u + (K.starProjection u - B.starProjection u) ∧
    K.starProjection u - B.starProjection u ∈ K ⊓ Bᗮ ∧
    inner ℂ (Kᗮ.starProjection u) (K.starProjection u - B.starProjection u) = 0
  have hK : K.starProjection u - B.starProjection u ∈ K :=
    K.sub_mem (K.starProjection_apply_mem u) (hBK (B.starProjection_apply_mem u))
  have hB : K.starProjection u - B.starProjection u ∈ Bᗮ := by
    have h := Bᗮ.sub_mem (B.sub_starProjection_mem_orthogonal u)
      ((Submodule.orthogonal_le hBK) (K.sub_starProjection_mem_orthogonal u))
    convert h using 1
    abel
  refine ⟨?_, ⟨hK, hB⟩, Submodule.inner_left_of_mem_orthogonal hK
    (Kᗮ.starProjection_apply_mem u)⟩
  rw [K.starProjection_orthogonal_val]
  abel


/-- Increasing the Fourier box increases the corresponding strip band. -/
theorem stripAbsolutePWLevel_mono
    (S : Finset (HeightOneSpectrum (𝓞 F))) {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker) :
    Monotone (stripAbsolutePWLevel S hα hs a ω) := by
  intro Λ Λ' h
  have hbox : sLocalPWBox S Λ ⊆ sLocalPWBox S Λ' :=
    fun _ hx ↦ ⟨fun w ↦ (hx.1 w).trans h, fun v ↦ (hx.2 v).trans h⟩
  have htests : sLocalPWTests (S := S) (T := S) le_rfl (sLocalPWBox S Λ) ≤
      sLocalPWTests (S := S) (T := S) le_rfl (sLocalPWBox S Λ') :=
    Submodule.map_mono
      (Submodule.span_mono fun _ hf ↦ ⟨hf.1, hf.2.trans (Set.preimage_mono hbox)⟩)
  apply Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨f, rfl⟩
  exact ⟨⟨f.val, htests f.property⟩, rfl⟩

/-- The global homogeneous theta inclusion has image in the closed union of
the strip bands. The density used here is in the homogeneous quotient before
applying the continuous inclusion for the chosen strip. -/
theorem globalHomogeneousTheta_image_mem_stripAbsolutePWClosure
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hω : NormOneCharacterUnramifiedOutside ω S)
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (x : globalPolarFreeThetaSubmodule (F := F) ω) :
    let j := (exists_globalHomogeneousThetaSobolevInclusion (F := F)
      (a := a) (hStrip(hα)) hs ω).choose
    (j x).val.val ∈ (⨆ Λ : ℝ, stripAbsolutePWLevel S hα hs a ω Λ).topologicalClosure := by
  let j := (exists_globalHomogeneousThetaSobolevInclusion (F := F)
    (a := a) (hStrip(hα)) hs ω).choose
  let J : globalPolarFreeThetaSubmodule (F := F) ω → W(α, s) := fun x ↦ (j x).val.val
  let B := (⨆ Λ : ℝ, stripAbsolutePWLevel S hα hs a ω Λ).topologicalClosure
  have hJ : Continuous J :=
    continuous_subtype_val.comp (continuous_subtype_val.comp j.continuous)
  change J x ∈ B
  refine sLocalAbsolutePW_dense_polar_image ω hω hPic J hJ (B : Set W(α, s))
    (Submodule.isClosed_topologicalClosure _) ?_ x
  intro f Λ hf
  apply Submodule.le_topologicalClosure _
  apply le_iSup (stripAbsolutePWLevel S hα hs a ω) Λ
  apply Submodule.le_topologicalClosure _
  exact Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩

local notation "stripIsotype(" hα ", " hs ", " ω ")" =>
  actionIsotype ((hardySobolevTranslation μ𝔽 m𝔽 _ _ _ (hStrip(hα)) hs).comp
    (ideleClassNorm F).ker.subtype) ω

/-- The complements of the globalized polar-free strip bands converge
strongly to the global spectral projection on the given unramified isotype,
using the Sobolev norm of the same strip throughout. -/
theorem stripAbsolutePW_complement_tendsto_spectralProjection
    {S : Finset (HeightOneSpectrum (𝓞 F))} {α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s)
    (a : ℝ) (ω : PontryaginDual (ideleClassNorm F).ker)
    (hω : NormOneCharacterUnramifiedOutside ω S)
    (hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (u : stripIsotype(hα, hs, ω)) :
    Tendsto (fun Λ : ℝ ↦ u.val - stripAbsolutePWProjection S hα hs a ω Λ u.val) atTop
      (𝓝 (spectralProjection (F := F) a hα hs u.val)) := by
  let K := globalThetaSobolev F a (hStrip(hα)) hs
  let B := stripAbsolutePWLevel S hα hs a ω
  let C := (⨆ Λ : ℝ, B Λ).topologicalClosure
  let τ := hardySobolevTranslation μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs
  let ρ := τ.comp (ideleClassNorm F).ker.subtype
  let hKclosed : IsClosed (K : Set W(α, s)) := Submodule.isClosed_topologicalClosure _
  let hCclosed : IsClosed (C : Set W(α, s)) := Submodule.isClosed_topologicalClosure _
  let hBcomplete : ∀ Λ, CompleteSpace (B Λ) := fun Λ ↦
    (show IsClosed (B Λ : Set W(α, s)) from
      Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let hCcomplete : CompleteSpace C := hCclosed.completeSpace_coe
  have hCK : C ≤ K := Submodule.topologicalClosure_minimal _
    (iSup_le (stripAbsolutePWLevel_le_globalTheta S hα hs a ω)) hKclosed
  let action := (exists_globalThetaSobolevAction (F := F) a (hStrip(hα)) hs).choose
  have haction (g : C𝔽) (x : K) : (action g x).val = τ g x.val :=
    (exists_globalThetaSobolevAction (F := F) a (hStrip(hα)) hs).choose_spec.1 g x
  have hK (g : (ideleClassNorm F).ker) (x : W(α, s)) (hx : x ∈ K) : ρ g x ∈ K := by
    rw [show ρ g x = (action g.val ⟨x, hx⟩).val from (haction g.val ⟨x, hx⟩).symm]
    exact (action g.val ⟨x, hx⟩).property
  have hU (g : (ideleClassNorm F).ker) (x : W(α, s)) : ‖ρ g x‖ ≤ ‖x‖ := by
    have hg : m𝔽 g.val = 1 := MonoidHom.mem_ker.mp g.property
    have hlog : Real.log (((m𝔽 g.val).val : ℝ)) = 0 := by rw [hg]; simp
    have hb := norm_hardySobolevTranslation_le μ𝔽 m𝔽 (-α) α s (hStrip(hα)) hs g.val
    simp only [hlog, mul_zero, Real.exp_zero, max_self, abs_zero,
      add_zero, Real.one_rpow, one_mul] at hb
    exact ((τ g.val).le_of_opNorm_le hb x).trans_eq (one_mul _)
  have hI : K.starProjection u.val ∈ actionIsotype ρ ω :=
    starProjection_mem_actionIsotype_of_invariant (W(α, s)) _ ρ K hK hU ω u
  let H := actionIsotype (action.comp (ideleClassNorm F).ker.subtype) ω
  let v : H := ⟨⟨K.starProjection u.val, K.starProjection_apply_mem u.val⟩, by
    rw [mem_actionIsotype]
    intro g
    apply Subtype.ext
    exact (haction g.val _).trans ((mem_actionIsotype ρ ω _).mp hI g)⟩
  let incl := exists_globalHomogeneousThetaSobolevInclusion (F := F) (a := a) (hStrip(hα)) hs ω
  let J : H → W(α, s) := fun v ↦ v.val.val
  have hJ : Continuous J := continuous_subtype_val.comp continuous_subtype_val
  have hJC : IsClosed (J ⁻¹' (C : Set W(α, s))) := hCclosed.preimage hJ
  have hCv : K.starProjection u.val ∈ C :=
    hJC.closure_subset_iff.mpr (Set.range_subset_iff.mpr
      (globalHomogeneousTheta_image_mem_stripAbsolutePWClosure hα hs a ω hω hPic))
      (incl.choose_spec.2.1 v)
  have hproj : C.starProjection u.val = K.starProjection u.val :=
    Submodule.eq_starProjection_of_mem_orthogonal hCv
      ((Submodule.orthogonal_le hCK) (K.sub_starProjection_mem_orthogonal u.val))
  have hlim := Submodule.starProjection_tendsto_closure_iSup B
    (stripAbsolutePWLevel_mono S hα hs a ω) u.val
  change Tendsto (fun Λ ↦ stripAbsolutePWProjection S hα hs a ω Λ u.val) atTop
    (𝓝 (C.starProjection u.val)) at hlim
  rw [hproj] at hlim
  change Tendsto _ atTop (𝓝 (Kᗮ.starProjection u.val))
  simpa only [← K.starProjection_orthogonal_val] using hlim.const_sub u.val


/-- In a symmetric strip the polynomial weight of the zero line gains the
factor `exp (2 * α * |x|)`. This is the weight encountered when the annular
rows and columns are compared in the positive-width norm. -/
theorem stripSobolevDensity_eq_exp_abs_mul_zeroLine {α : ℝ} (hα : 0 ≤ α) (s x : ℝ) :
    intervalSobolevDensity (-α) α s x =
      Real.exp (2 * α * |x|) * intervalSobolevDensity 0 0 s x := by
  unfold intervalSobolevDensity
  simp only [mul_zero, zero_mul, Real.exp_zero, max_self, one_mul]
  have h2α : 0 ≤ 2 * α := by positivity
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_right]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hα hx])
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hx', max_eq_left]
    · congr 2
      ring
    · exact Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hα hx'])

end RiemannMasullo.Chapter12
