module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_ActualFlatFactorization
public import RiemannMasullo.Ch10_TraceSpectral.Sec3_AngularTrace
import RiemannMasullo.Ch12_TraceGeometric.Sec4_RadialTestProfile
import RiemannMasullo.ForMathlib.Analysis.Distribution.DixmierMalliavin.ElementaryLieGroup
import RiemannMasullo.ForMathlib.Analysis.Fourier.L2ConvolutionSum

/-!
# A radial Dixmier–Malliavin split of the flat factorization, uniform in the angular type

Row B2 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354). The flat factorization L11
(`exists_sLocalFullReflected_flatFactorization_orderZero`) splits the norm-one log test `k` of a
test by a Dixmier–Malliavin factorization `k = u₁ ⋆ v₁ + u₂ ⋆ k` chosen for that `k`. Applied to
each angular piece `Q(ω, Φ)` of a general test, its kernels `uᵢ` would depend on the type `ω`.
Here the factorization is done once, on the test itself, along the radial direction.

* `exists_bruhatCompactSupport_oneParameter_factorization`. Along a continuous one-parameter
  subgroup `γ` of a locally compact abelian group, every compact Bruhat test is a finite sum
  `Φ x = Σᵢ ∫ φᵢ(t) Ψᵢ(x γ(t)) dt`, with smooth compactly supported `φᵢ` on the line and compact
  Bruhat tests `Ψᵢ`. The test is realized on an elementary quotient, where `γ` becomes a line
  of the cover (`exists_elementaryCover_smul_eq`), and
  `elementaryLieGroup_direction_factorization` applies.
* `bruhatCompactAngularProjection_apply_eq_sum_integral`. The angular projection commutes with
  such radial averages (Fubini on the compact norm-one group times the line).
* `sLocalLogTest_eq_sum_convolution`. The norm-one log test of a radial average is the sum of
  the convolutions `φᵢ(-·) ⋆ vᵢ` with the log tests `vᵢ` of the `Ψᵢ`.
* `exists_sLocalAngularLogTest_radialSplit`. Hence for every type `ω` the log test of `Q(ω, Φ)`
  is `Σᵢ uᵢ ⋆ vᵢ(ω)`, with compactly supported Schwartz kernels `uᵢ` that do not depend on `ω`
  and `vᵢ(ω)` the log test of `Q(ω, Ψᵢ)`.
* `exists_sLocalFullReflected_flatFactorization_orderZero_sum`. L11 for any finite convolution
  split of the log test (`l2ConvolutionCLM_eq_sum_comp`).
* `exists_sLocalFullReflected_flatFactorization_angular`. Both together: the actual order-zero
  operator of every angular piece factors through the fixed kernels `M(χ_ω) uᵢ` and the log tests
  of the pieces `Q(ω, Ψᵢ)`.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped Convolution FourierTransform NNReal NumberField.AdeleRing SchwartzMap

namespace RiemannMasullo

local notation "cmul" => ContinuousLinearMap.mul ℂ ℂ

section OneParameter

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

/-- A continuous one-parameter subgroup lies in every open subgroup: the preimage of the
subgroup is clopen in the connected line. -/
private theorem mem_of_isOpen_of_oneParameter {H : Subgroup G} (hH : IsOpen (H : Set G))
    {γ : ℝ → G} (hγ : Continuous γ) (h0 : γ 0 = 1) (t : ℝ) : γ t ∈ H := by
  have hc : IsClopen (γ ⁻¹' (H : Set G)) :=
    ⟨(H.isClosed_of_isOpen hH).preimage hγ, hH.preimage hγ⟩
  have h := hc.eq_univ ⟨0, show γ 0 ∈ H from h0 ▸ H.one_mem⟩
  exact Set.eq_univ_iff_forall.mp h t

/-- Compact support of a stage realization descends to the elementary Schwartz function. -/
private theorem hasCompactSupport_stage_of_realization (a : BruhatStructuralPair G)
    (e : ElementaryLCAPresentation a.quotient) (f : SchwartzBruhatStage e)
    (h : HasCompactSupport (schwartzBruhatStageRealization a e f)) :
    HasCompactSupport
      (f : ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor → ℂ) := by
  let R := schwartzBruhatStageRealization a e f
  let ξ (x : a.val.1) := Multiplicative.toAdd (e.equiv (QuotientGroup.mk x))
  have hξ : Continuous ξ :=
    continuous_toAdd.comp (e.equiv.continuous.comp QuotientGroup.continuous_mk)
  have hc : IsCompact (Subtype.val ⁻¹' tsupport R : Set a.val.1) :=
    (a.val.1.isClosed_of_isOpen a.property.1).isClosedEmbedding_subtypeVal.isCompact_preimage h
  refine HasCompactSupport.intro (hc.image hξ) fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e.equiv.symm (Multiplicative.ofAdd y))
  have hxy : ξ x = y := by
    change Multiplicative.toAdd (e.equiv (QuotientGroup.mk x)) = y
    rw [hx, e.equiv.apply_symm_apply]
    rfl
  have hx' : x.val ∉ tsupport R := fun hh ↦ hy ⟨x, hh, hxy⟩
  have he : schwartzBruhatStageRealization a e f x.val = 0 :=
    image_eq_zero_of_notMem_tsupport hx'
  rw [schwartzBruhatStageRealization_apply, dite_eq_left x.property] at he
  rw [← hxy]
  exact he

/-- A compactly supported elementary Schwartz function realizes to a compact Bruhat test: the
quotient map of a structural pair has compact kernel, so it is proper. -/
private theorem exists_bruhatCompactSupport_realization (a : BruhatStructuralPair G)
    (e : ElementaryLCAPresentation a.quotient) (f : SchwartzBruhatStage e)
    (hf : HasCompactSupport
      (f : ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor → ℂ)) :
    ∃ Ψ : BruhatCompactSupport G, Ψ.val = schwartzBruhatStageRealization a e f := by
  classical
  let k := (OrderDual.ofDual a.val.2).comap a.val.1.subtype
  have hk : IsCompact (k : Set a.val.1) :=
    (a.val.1.isClosed_of_isOpen a.property.1).isClosedEmbedding_subtypeVal.isCompact_preimage
      (compact_bruhat_kernel a)
  have hq : IsProperMap (QuotientGroup.mk : a.val.1 → a.quotient) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hk, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← image_singleton, QuotientGroup.preimage_image_mk_eq_mul]
    exact isCompact_singleton.mul hk
  let K : Set a.quotient := e.equiv.symm '' (Multiplicative.ofAdd '' tsupport f)
  have hK : IsCompact K := (hf.isCompact.image continuous_ofAdd).image e.equiv.symm.continuous
  have hc : HasCompactSupport (schwartzBruhatStageRealization a e f) := by
    refine HasCompactSupport.intro ((hq.isCompact_preimage hK).image continuous_subtype_val)
      fun x hx ↦ ?_
    rw [schwartzBruhatStageRealization_apply]
    split_ifs with h
    · refine image_eq_zero_of_notMem_tsupport fun hs ↦ hx ⟨⟨x, h⟩, ?_, rfl⟩
      exact ⟨e.equiv (QuotientGroup.mk ⟨x, h⟩), ⟨_, hs, rfl⟩, e.equiv.symm_apply_apply _⟩
    · rfl
  let C : TopologicalSpace.Compacts G := ⟨_, hc⟩
  have hm := (mem_bruhatCompactSupportStage_iff a e C f).mpr Subset.rfl
  exact ⟨bruhatCompactSupportStageInclusion a e C ⟨f, hm⟩, rfl⟩

/-- Paper: Theorem 12.4.1.1, Step I, pp. 515–516.
Dixmier–Malliavin along a one-parameter subgroup. Let `γ` be a continuous one-parameter subgroup
of a locally compact abelian group `G`. Every compact Bruhat test `Φ` on `G` is a finite sum
`Φ x = Σᵢ ∫ φᵢ(t) Ψᵢ(x γ(t)) dt` with smooth compactly supported functions `φᵢ` on the line and
compact Bruhat tests `Ψᵢ` (J. Dixmier, P. Malliavin, Bull. Sci. Math. (2) 102 (1978), 307–330,
Théorème 3.1, for the one-parameter group `γ` acting by translation).
Reconstruction: the paper averages a homogeneous test along the radial direction (Step I) and
does not factor it. A factorization fixed before the angular decomposition is what makes the
convolution kernels of the flat factorization independent of the angular type. The proof realizes
`Φ` on one elementary quotient, where `γ` runs along a line of the cover
(`exists_elementaryCover_smul_eq`), and applies `elementaryLieGroup_direction_factorization`. -/
theorem exists_bruhatCompactSupport_oneParameter_factorization (γ : ℝ → G)
    (hγ : Continuous γ) (hγadd : ∀ s t, γ (s + t) = γ s * γ t) (Φ : BruhatCompactSupport G) :
    ∃ (n : ℕ) (φ : Fin n → ℝ → ℂ) (Ψ : Fin n → BruhatCompactSupport G),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i) ∧ HasCompactSupport (φ i)) ∧
      ∀ x, Φ.val x = ∑ i, ∫ t, φ i t * (Ψ i).val (x * γ t) := by
  classical
  let T : Set (G → ℂ) := {θ | ∃ (φ : ℝ → ℂ) (Ψ : BruhatCompactSupport G),
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ θ = fun x ↦ ∫ t, φ t * Ψ.val (x * γ t)}
  suffices hT : Φ.val ∈ AddSubmonoid.closure T by
    have key : ∀ θ ∈ AddSubmonoid.closure T, ∃ (n : ℕ) (φ : Fin n → ℝ → ℂ)
        (Ψ : Fin n → BruhatCompactSupport G),
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i) ∧ HasCompactSupport (φ i)) ∧
        θ = fun x ↦ ∑ i, ∫ t, φ i t * (Ψ i).val (x * γ t) := by
      intro θ hθ
      induction hθ using AddSubmonoid.closure_induction with
      | mem θ h =>
        obtain ⟨φ, Ψ, hφ, hφc, rfl⟩ := h
        exact ⟨1, fun _ ↦ φ, fun _ ↦ Ψ, fun _ ↦ ⟨hφ, hφc⟩, by simp⟩
      | zero => exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp; rfl⟩
      | add θ θ' _ _ ih ih' =>
        obtain ⟨n, φ, Ψ, hφ, rfl⟩ := ih
        obtain ⟨n', φ', Ψ', hφ', rfl⟩ := ih'
        refine ⟨n + n', Fin.append φ φ', Fin.append Ψ Ψ', fun i ↦ ?_, ?_⟩
        · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
          · simpa only [Fin.append_left] using hφ j
          · simpa only [Fin.append_right] using hφ' j
        · funext x
          simp only [Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    obtain ⟨n, φ, Ψ, hφ, h⟩ := key _ hT
    exact ⟨n, φ, Ψ, hφ, fun x ↦ congrFun h x⟩
  obtain ⟨a, e, f, hf⟩ := (mem_schwartzBruhatSubmodule_iff Φ.val).mp Φ.mem_schwartz
  let H := a.val.1
  have h0 : γ 0 = 1 := by
    have h := hγadd 0 0
    rw [add_zero] at h
    exact mul_eq_left.mp h.symm
  have hH (t : ℝ) : γ t ∈ H := mem_of_isOpen_of_oneParameter a.property.1 hγ h0 t
  let ξ (x : H) := Multiplicative.toAdd (e.equiv (QuotientGroup.mk x))
  have hξmul (x y : H) : ξ (x * y) = ξ x + ξ y := by
    simp only [ξ, QuotientGroup.mk_mul, map_mul, toAdd_mul]
  let ρ := AddMonoidHom.mk' (fun t ↦ ξ ⟨γ t, hH t⟩) fun s t ↦ by
    rw [← hξmul]
    exact congrArg ξ (Subtype.ext (hγadd s t))
  have hρ : Continuous ρ := continuous_toAdd.comp (e.equiv.continuous.comp
    (QuotientGroup.continuous_mk.comp (hγ.subtype_mk hH)))
  obtain ⟨v, hv⟩ := exists_elementaryCover_smul_eq ρ hρ
  have hfc := hasCompactSupport_stage_of_realization a e f (hf ▸ Φ.property.2)
  have hcl := elementaryLieGroup_direction_factorization f hfc v
  let Λ : (ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor → ℂ) →+
      (G → ℂ) :=
    { toFun := fun θ x ↦ if hx : x ∈ H then θ (ξ ⟨x, hx⟩) else 0
      map_zero' := by
        funext x
        by_cases hx : x ∈ H <;> simp [hx]
      map_add' := fun θ θ' ↦ by
        funext x
        by_cases hx : x ∈ H <;> simp [hx] }
  have hΛ (θ : ElementaryLieGroup e.realDim e.torusDim e.latticeRank e.finiteFactor → ℂ)
      (x : G) : Λ θ x = if hx : x ∈ H then θ (ξ ⟨x, hx⟩) else 0 := rfl
  have hΛf : Λ f = Φ.val := by
    rw [← hf]
    funext x
    rw [hΛ, schwartzBruhatStageRealization_apply]
  have hmem := AddSubmonoid.mem_map_of_mem Λ hcl
  rw [AddMonoidHom.map_mclosure, hΛf] at hmem
  refine AddSubmonoid.closure_mono ?_ hmem
  rintro _ ⟨_, ⟨φ, h₁, hφ, hφc, hh₁, rfl⟩, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := exists_bruhatCompactSupport_realization a e h₁ hh₁
  refine ⟨φ, Ψ, hφ, hφc, funext fun x ↦ ?_⟩
  rw [hΛ]
  by_cases hx : x ∈ H
  · have hxt (t : ℝ) : x * γ t ∈ H := H.mul_mem hx (hH t)
    rw [dite_eq_left hx]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    show φ t * _ = φ t * _
    congr 1
    rw [hΨ, schwartzBruhatStageRealization_apply, dite_eq_left (hxt t)]
    have hs : ξ ⟨x, hx⟩ + elementaryCover (t • v) 0 0 = ξ ⟨x * γ t, hxt t⟩ := by
      rw [← hv t]
      exact (hξmul ⟨x, hx⟩ ⟨γ t, hH t⟩).symm
    exact congrArg (fun z ↦ (h₁ : ElementaryLieGroup _ _ _ _ → ℂ) z) hs
  · rw [dite_eq_right hx]
    have hxt (t : ℝ) : x * γ t ∉ a.val.1 := fun h ↦
      hx (by simpa using H.mul_mem h (H.inv_mem (hH t)))
    simp [hΨ, schwartzBruhatStageRealization_apply, hxt]

end OneParameter

section Fubini

/-- Fubini for a finite sum of continuous integrands on `X × ℝ`, `X` compact, each vanishing
outside `X × C` for a compact `C ⊆ ℝ`. -/
private theorem integral_sum_integral_comm {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {_ : MeasurableSpace X} [hX : OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {n : ℕ} (f : Fin n → X → ℝ → ℂ) (hf : ∀ i, Continuous (uncurry (f i)))
    (C : Fin n → Set ℝ) (hC : ∀ i, IsCompact (C i)) (hfC : ∀ i x t, t ∉ C i → f i x t = 0) :
    ∫ x, (∑ i, ∫ t, f i x t) ∂μ = ∑ i, ∫ t, ∫ x, f i x t ∂μ := by
  have hint (i : Fin n) : Integrable (uncurry (f i)) (μ.prod volume) := by
    refine (hf i).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_univ.prod (hC i)) fun p hp ↦ ?_)
    exact hfC i p.1 p.2 fun h ↦ hp ⟨mem_univ _, h⟩
  rw [integral_finsetSum Finset.univ (f := fun i x ↦ ∫ t, f i x t)
    fun i _ ↦ (hint i).integral_prod_left]
  exact Finset.sum_congr rfl fun i _ ↦ integral_integral_swap (hint i)

/-- A finite sum of compositions `(L P Kᵢ) (Vᵢ X)` of continuous linear maps factors as
`L P (Σᵢ Kᵢ Vᵢ) X`. -/
private theorem sum_comp_comp_eq_comp {ι : Type*} (s : Finset ι) {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C] (L : B →L[ℂ] C) (P : B →L[ℂ] B)
    (K V : ι → B →L[ℂ] B) (X : A →L[ℂ] B) :
    ∑ i ∈ s, (L.comp (P.comp (K i))).comp ((V i).comp X) =
      L.comp (P.comp ((∑ i ∈ s, (K i).comp (V i)).comp X)) := by
  ext1 w
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, map_sum]

end Fubini

section Angular

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (m : G →ₜ* ℝ≥0ˣ) (hm : IsModulation m)
  (ν : Measure m.toMonoidHom.ker) [ν.IsHaarMeasure]

/-- Paper: Theorem 12.4.1.1, Step II, p. 515.
The angular projection commutes with radial averages: if `Φ x = Σᵢ ∫ φᵢ(t) Ψᵢ(x γ(t)) dt` with
continuous compactly supported `φᵢ`, then
`Q(ω, Φ) x = Σᵢ ∫ φᵢ(t) Q(ω, Ψᵢ)(x γ(t)) dt` for every type `ω`.
Reconstruction: Fubini on the compact norm-one group times the line; the paper uses this
commutation implicitly when it treats homogeneous tests "without loss of generality". -/
theorem bruhatCompactAngularProjection_apply_eq_sum_integral
    (ω : PontryaginDual m.toMonoidHom.ker) (γ : ℝ → G) (hγ : Continuous γ) {n : ℕ}
    (φ : Fin n → ℝ → ℂ) (hφ : ∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i))
    (Ψ : Fin n → BruhatCompactSupport G) (Φ : BruhatCompactSupport G)
    (hΦ : ∀ x, Φ.val x = ∑ i, ∫ t, φ i t * (Ψ i).val (x * γ t)) (x : G) :
    (bruhatCompactAngularProjection m hm ν ω Φ).val x =
      ∑ i, ∫ t, φ i t * (bruhatCompactAngularProjection m hm ν ω (Ψ i)).val (x * γ t) := by
  let : CompactSpace m.toMonoidHom.ker := isCompact_iff_compactSpace.mp hm.isCompact_ker
  let : IsFiniteMeasure ν := CompactSpace.isFiniteMeasure
  have hΨc (i : Fin n) : Continuous (Ψ i).val :=
    schwartzBruhat_continuous ⟨(Ψ i).val, (Ψ i).mem_schwartz⟩
  let f (i : Fin n) (k : m.toMonoidHom.ker) (t : ℝ) : ℂ :=
    star (ω k : ℂ) * (φ i t * (Ψ i).val (k.val⁻¹ * x * γ t))
  have hf (i : Fin n) : Continuous (uncurry (f i)) := by
    refine ((continuous_subtype_val.comp (ω.continuous.comp continuous_fst)).star).mul
      (((hφ i).1.comp continuous_snd).mul ((hΨc i).comp ?_))
    exact ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul
      (hγ.comp continuous_snd)
  have hfC (i : Fin n) (k : m.toMonoidHom.ker) (t : ℝ) (ht : t ∉ tsupport (φ i)) :
      f i k t = 0 := by
    simp [f, image_eq_zero_of_notMem_tsupport ht]
  have hswap := integral_sum_integral_comm ν f hf (fun i ↦ tsupport (φ i))
    (fun i ↦ (hφ i).2.isCompact) hfC
  simp only [bruhatCompactAngularProjection_apply]
  calc (ν.real univ)⁻¹ • ∫ k, star (ω k : ℂ) * Φ.val (k.val⁻¹ * x) ∂ν
      = (ν.real univ)⁻¹ • ∫ k, (∑ i, ∫ t, f i k t) ∂ν := by
        congr 1
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        dsimp only
        rw [hΦ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_const_mul]
    _ = ∑ i, ∫ t, φ i t * ((ν.real univ)⁻¹ •
          ∫ k, star (ω k : ℂ) * (Ψ i).val (k.val⁻¹ * (x * γ t)) ∂ν) := by
        rw [hswap, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [mul_smul_comm, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun k ↦ ?_)
        dsimp only
        simp only [f, mul_assoc]
        ring

end Angular

section Radial

variable {F : Type*} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

attribute [local instance] instSIdeleQuotientMeasurableSpaceSec1
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

set_option quotPrecheck false

local notation "Iₛ" => (SAdeleRing F S)ˣ
local notation "Jₛ" => SIdeleQuotient F S
local notation "J₁" => MonoidHom.ker (sIdeleQuotientNorm F S)
local notation "modulus" => continuousSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "η" => sLocalNormOneQuotientMeasure F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => Lp ℂ 2 ν(s)
local notation "FlatL2" => Lp ℂ 2 (volume : Measure ℝ)
local notation "d" => (Real.sqrt (Measure.real η univ) : ℂ)
local notation "include₁" =>
  (ContinuousMonoidHom.mk (Subgroup.subtype (MonoidHom.ker (sIdeleQuotientNorm F S)))
    continuous_subtype_val : J₁ →ₜ* Jₛ)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "circleToComplex" => (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ)
local notation "chartₛ(" χ ")" =>
  quasiCharacterNormTwist (G := Jₛ) (sIdeleQuotientNorm F S)
    (isProperMap_sIdeleQuotientNorm F S).continuous ((circleToComplex).comp χ)
local notation "phase(" χ ")" => fun ξ : ℝ ↦
  sLocalRhoFactor (chartₛ(χ) ((1 / 2 : ℂ) - ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
local notation "M(" χ ")" => SchwartzMap.fourierMultiplierCLM ℂ (phase(χ))

local instance instRadialFlatNormOneLocallyCompact :
    LocallyCompactSpace (continuousSIdeleQuotientNorm F S).toMonoidHom.ker :=
  (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S)).isCompact_ker.isClosed
    |>.locallyCompactSpace

local notation "Q(" ω "," Φ ")" =>
  bruhatCompactAngularProjection (continuousSIdeleQuotientNorm F S)
    (isModulation_continuousSIdeleQuotientNorm (F := F) (S := S))
    (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) ω Φ

/-- The radial one-parameter subgroup `t ↦ τ(eᵗ)` of `Jₛ` is a homomorphism. -/
private theorem radial_add (τ : ℝ≥0ˣ →ₜ* Iₛ) (s t : ℝ) :
    (QuotientGroup.mk (τ (expLog (s + t))) : Jₛ) =
      QuotientGroup.mk (τ (expLog s)) * QuotientGroup.mk (τ (expLog t)) := by
  simp only [ofAdd_add, map_mul, QuotientGroup.mk_mul]

/-- The radial one-parameter subgroup `t ↦ τ(eᵗ)` of `Jₛ` is continuous. -/
private theorem continuous_radial (τ : ℝ≥0ˣ →ₜ* Iₛ) :
    Continuous fun t : ℝ ↦ (QuotientGroup.mk (τ (expLog t)) : Jₛ) :=
  QuotientGroup.continuous_mk.comp
    (τ.continuous.comp (positiveRealLogEquiv.symm.continuous.comp continuous_ofAdd))

/-- The logarithm of the norm of `τ (exp x)` is `x`. -/
private theorem logNorm_mk_expLog' (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S))
    (x : ℝ) : ℓ (QuotientGroup.mk (τ (expLog x)) : Jₛ) = x := by
  have hn := (sIdeleQuotientNorm_mk F S (τ (expLog x))).trans (hτ (expLog x))
  change Real.log ((sIdeleQuotientNorm F S (QuotientGroup.mk (τ (expLog x)))).val : ℝ) = x
  rw [hn]
  have h := congrArg Multiplicative.toAdd
    (positiveRealLogEquiv.apply_symm_apply (Multiplicative.ofAdd x))
  exact (positiveRealLogEquiv_apply _).symm.trans h

/-- Paper: Theorem 12.4.1.1, Step II, pp. 515–516.
The norm-one log test of a radial average is a sum of convolutions. If
`Φ y = Σᵢ ∫ φᵢ(t) Θᵢ(y τ(eᵗ)) dt` with continuous compactly supported `φᵢ`, and `k`, `vᵢ` are the
norm-one log tests of `Φ`, `Θᵢ` for a type `ω`, then `k = Σᵢ φᵢ(-·) ⋆ vᵢ`.
Reconstruction: Fubini on the compact norm-one group times the line. -/
theorem sLocalLogTest_eq_sum_convolution (τ : ℝ≥0ˣ →ₜ* Iₛ) (ω : PontryaginDual J₁) {n : ℕ}
    (φ : Fin n → ℝ → ℂ) (hφ : ∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i))
    (Θ : Fin n → BruhatCompactSupport Jₛ) (Φ : BruhatCompactSupport Jₛ)
    (hΦ : ∀ y, Φ.val y = ∑ i, ∫ t, φ i t * (Θ i).val (y * QuotientGroup.mk (τ (expLog t))))
    (k : ℝ → ℂ) (v : Fin n → ℝ → ℂ)
    (hk : ∀ x, k x =
      ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η)
    (hv : ∀ i x, v i x =
      ∫ h : J₁, (Θ i).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) :
    k = ∑ i, (fun t ↦ φ i (-t)) ⋆[cmul] v i := by
  let : CompactSpace J₁ := isCompact_iff_compactSpace.mp
    ((isProperMap_sIdeleQuotientNorm F S).isCompact_preimage (isCompact_singleton (x := 1)))
  have hη := (sLocalNormOneQuotientMeasure_normProduct (F := F) (S := S)).1
  let : IsFiniteMeasureOnCompacts η :=
    @Measure.IsHaarMeasure.toIsFiniteMeasureOnCompacts _ _ _ (borel J₁) η hη
  let : IsFiniteMeasure η := CompactSpace.isFiniteMeasure
  have hO : @OpensMeasurableSpace J₁ _ (borel J₁) :=
    @OpensMeasurableSpace.mk J₁ _ (borel J₁) le_rfl
  have hΘc (i : Fin n) : Continuous (Θ i).val :=
    schwartzBruhat_continuous ⟨(Θ i).val, (Θ i).mem_schwartz⟩
  let g (x : ℝ) : Jₛ := QuotientGroup.mk (τ (expLog x))
  have hg : Continuous g := continuous_radial τ
  funext x
  let f (i : Fin n) (h : J₁) (t : ℝ) : ℂ :=
    φ i t * (Θ i).val (h.val * g x * g t) * (ω h : ℂ)
  have hf (i : Fin n) : Continuous (uncurry (f i)) := by
    refine (((hφ i).1.comp continuous_snd).mul ((hΘc i).comp ?_)).mul
      (continuous_subtype_val.comp (ω.continuous.comp continuous_fst))
    exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      (hg.comp continuous_snd)
  have hfC (i : Fin n) (h : J₁) (t : ℝ) (ht : t ∉ tsupport (φ i)) : f i h t = 0 := by
    simp [f, image_eq_zero_of_notMem_tsupport ht]
  have hswap := integral_sum_integral_comm (hX := hO) η f hf (fun i ↦ tsupport (φ i))
    (fun i ↦ (hφ i).2.isCompact) hfC
  rw [hk, Finset.sum_apply]
  calc ∫ h : J₁, Φ.val (h.val * g x) * (ω h : ℂ) ∂η
      = ∫ h : J₁, (∑ i, ∫ t, f i h t) ∂η := by
        refine integral_congr_ae (.of_forall fun h ↦ ?_)
        dsimp only
        rw [hΦ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_mul_const]
    _ = _ := by
        rw [hswap]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconv : ((fun t ↦ φ i (-t)) ⋆[cmul] v i) x = ∫ t, φ i t * v i (x + t) := by
          rw [convolution_def, ← integral_neg_eq_self]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          simp [sub_eq_add_neg]
        rw [hconv]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [hv, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun h ↦ ?_)
        dsimp only
        simp only [f, g, radial_add, mul_assoc]

/-- Paper: Theorem 12.4.1.1, Steps I–II, pp. 515–516.
The radial split of the log tests of all angular pieces (row B2 of #7354). For a compact test `Φ`
on `Jₛ` there are finitely many compactly supported Schwartz kernels `uᵢ` on the line and compact
tests `Ψᵢ` on `Jₛ` such that, for every angular type `ω`, the norm-one log test `k` of the piece
`Q(ω, Φ)` is `Σᵢ uᵢ ⋆ vᵢ`, where `vᵢ` is the norm-one log test of `Q(ω, Ψᵢ)`. The kernels `uᵢ`
and the tests `Ψᵢ` do not depend on `ω`.
Reconstruction: p. 515 treats homogeneous tests "without loss of generality" (ERRATA I394). The
split comes from one Dixmier–Malliavin factorization of `Φ` along the radial subgroup
`t ↦ τ(eᵗ)`, which commutes with the angular projections. -/
theorem exists_sLocalAngularLogTest_radialSplit (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (Φ : BruhatCompactSupport Jₛ) :
    ∃ (n : ℕ) (u : Fin n → 𝓢(ℝ, ℂ)) (Ψ : Fin n → BruhatCompactSupport Jₛ),
      (∀ i, HasCompactSupport (u i : ℝ → ℂ)) ∧
      ∀ (ω : PontryaginDual J₁) (k : ℝ → ℂ) (v : Fin n → ℝ → ℂ),
        (∀ x, k x = ∫ h : J₁,
          (Q(ω, Φ)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) →
        (∀ i x, v i x = ∫ h : J₁,
          (Q(ω, Ψ i)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) →
        k = ∑ i, (u i : ℝ → ℂ) ⋆[cmul] v i := by
  obtain ⟨n, φ, Ψ, hφ, hΦ⟩ := exists_bruhatCompactSupport_oneParameter_factorization
    (fun t ↦ (QuotientGroup.mk (τ (expLog t)) : Jₛ)) (continuous_radial τ) (radial_add τ) Φ
  have hsm (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ φ i (-t)) := (hφ i).1.comp contDiff_neg
  have hcs (i : Fin n) : HasCompactSupport (fun t ↦ φ i (-t)) :=
    (hφ i).2.comp_homeomorph (Homeomorph.neg ℝ)
  have hφ' (i : Fin n) : Continuous (φ i) ∧ HasCompactSupport (φ i) :=
    ⟨(hφ i).1.continuous, (hφ i).2⟩
  refine ⟨n, fun i ↦ (hcs i).toSchwartzMap (hsm i), Ψ, hcs, fun ω k v hk hv ↦ ?_⟩
  have hQ := bruhatCompactAngularProjection_apply_eq_sum_integral
    (continuousSIdeleQuotientNorm F S) isModulation_continuousSIdeleQuotientNorm
    (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) ω
    (fun t ↦ (QuotientGroup.mk (τ (expLog t)) : Jₛ)) (continuous_radial τ) φ hφ' Ψ Φ hΦ
  exact sLocalLogTest_eq_sum_convolution τ ω φ hφ' (fun i ↦ Q(ω, Ψ i)) (Q(ω, Φ)) hQ k v hk hv

/-- Paper: Theorem 12.4.1.1, Steps II–III, pp. 515–519. The actual order-zero operators.
Lemma L11 (`exists_sLocalFullReflected_flatFactorization_orderZero`) for any finite convolution
split of the log test. With `χ₀`, `Lf`, `U` and the norm-one log test `k` of `Φ` as in L11: for
every split `k = Σᵢ uᵢ ⋆ vᵢ` into Schwartz functions and all `L²(ℝ)` convolution operators
`C_{Hᵢ}`, `C_{ψᵢ}` with kernels `Hᵢ = M(χ₀) uᵢ` and `ψᵢ = vᵢ`, every actual operator factors as
`R CΦ T* M T = Σᵢ (Lf Mρ C_{Hᵢ}) (C_{ψᵢ} M T)`.
Deviation: the hypotheses are those of L11; the split is an input instead of the
Dixmier–Malliavin split of `k` chosen inside L11. -/
theorem exists_sLocalFullReflected_flatFactorization_orderZero_sum
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (ω : PontryaginDual J₁)
    (Φ : BruhatCompactSupport Jₛ) :
    ∃ (χ₀ : PontryaginDual Jₛ) (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
      (k : 𝓢(ℝ, ℂ)),
      χ₀.comp include₁ = ω ∧ (∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1) ∧
      (∀ v, (Lf v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ₀ q : ℂ)⁻¹ * v (ℓ q)) ∧
      (∀ v, ((𝓕 (U v) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ star (phase(χ₀) ξ) * ((𝓕 v : FlatL2) : ℝ → ℂ) ξ) ∧
      (∀ x : ℝ, k x =
        ∫ h : J₁, Φ.val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) ∧
      HasCompactSupport k ∧
      ∀ (n : ℕ) (u v : Fin n → 𝓢(ℝ, ℂ)),
        (k : ℝ → ℂ) = ∑ i, (u i : ℝ → ℂ) ⋆[cmul] (v i : ℝ → ℂ) →
      ∀ CH Cψ : Fin n → FlatL2 →L[ℂ] FlatL2,
        (∀ i w, (CH i w : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, M(χ₀) (u i) (x - y) * w y) →
        (∀ i w, (Cψ i w : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, v i (x - y) * w y) →
      ∀ B : ℝ, 0 < B → ∀ χ : PontryaginDual Jₛ, χ.comp include₁ = ω →
        (∀ t, χ (QuotientGroup.mk (τ t)) = 1) →
        ∀ T : W(0) →L[ℂ] FlatL2, sLocalFullReflectedGenAE τ ω χ T → ‖T‖ ≤ 1 →
        ∀ b : ℝ → ℂ, (∀ r, B < r → b r = 0) →
        ∀ M : FlatL2 →L[ℂ] FlatL2,
          (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b (Real.exp (-x)) * r x) →
        ∀ (ρ : ℝ → ℝ) (Tmax : ℝ), Measurable ρ → (∀ x, |ρ x| ≤ 1) →
          (∀ x, Tmax < x → ρ x = 0) →
        ∀ R : W(0) →L[ℂ] W(0), (∀ v, (R v : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρ (ℓ q) : ℂ) * v q) →
        ∀ Mρ : FlatL2 →L[ℂ] FlatL2, (∀ r, (Mρ r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * r x) →
          (R.comp (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl Φ)).comp
              (T.adjoint.comp (M.comp T)) =
            ∑ i, (Lf.toContinuousLinearMap.comp (Mρ.comp (CH i))).comp
              ((Cψ i).comp (M.comp T)) := by
  have h := exists_sLocalFullReflected_flatFactorization_orderZero τ hτ ω Φ
  obtain ⟨χ₀, Lf, U, k, u₁, v₁, u₂, H, ψ, CH₀, Cψ₀, h⟩ := h
  obtain ⟨hχ₀, hsec₀, hLf, hU, hk, hkc, -, -, -, h⟩ := h
  obtain ⟨hsplit, hH₀, hH₁, hψ₀, hψ₁, hCH₀, hCψ₀, hL11⟩ := h
  refine ⟨χ₀, Lf, U, k, hχ₀, hsec₀, hLf, hU, hk, hkc, fun n u v hkuv CH Cψ hCH hCψ B hB χ hχ
    hsec T hT hTn b hb M hM ρ Tmax hρm hρ1 hρT R hR Mρ hMρ ↦ ?_⟩
  rw [hL11 B hB χ hχ hsec T hT hTn b hb M hM ρ Tmax hρm hρ1 hρT R hR Mρ hMρ]
  have hg := hasTemperateGrowth_criticalPhase χ₀
  obtain ⟨Cq, hCq, -⟩ := exists_l2ConvolutionCLM_schwartz (M(χ₀) k)
  have hs2 : (k : ℝ → ℂ) = ∑ i, (![u₁, u₂] i : ℝ → ℂ) ⋆[cmul] (ψ i : ℝ → ℂ) := by
    rw [Fin.sum_univ_two, hψ₀, hψ₁]
    exact hsplit
  have h2 : Cq = ∑ i, (CH₀ i).comp (Cψ₀ i) := by
    refine l2ConvolutionCLM_eq_sum_comp Finset.univ ?_ hCq hCH₀ hCψ₀
    rw [fourierMultiplierCLM_eq_sum_convolution hg Finset.univ hs2, Fin.sum_univ_two,
      Fin.sum_univ_two, hH₀, hH₁]
    rfl
  have hn : Cq = ∑ i, (CH i).comp (Cψ i) := l2ConvolutionCLM_eq_sum_comp Finset.univ
    (fourierMultiplierCLM_eq_sum_convolution hg Finset.univ hkuv) hCq hCH hCψ
  rw [sum_comp_comp_eq_comp, sum_comp_comp_eq_comp, ← h2, ← hn]

/-- The norm-one log test `v` of an angular piece `Q(ω, Ψ)` is supported in the logarithmic norms
of the support of `Ψ`. -/
private theorem tsupport_logTest_angularProjection_subset (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (ω : PontryaginDual J₁) (Ψ : BruhatCompactSupport Jₛ)
    (v : ℝ → ℂ) (hv : ∀ x, v x = ∫ h : J₁,
      (Q(ω, Ψ)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) :
    tsupport v ⊆ ℓ '' tsupport Ψ.val := by
  have hℓ : Continuous ℓ := (NNReal.continuous_coe.comp (Units.continuous_val.comp
    (continuousSIdeleQuotientNorm F S).continuous)).log
      fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  refine closure_minimal (fun x hx ↦ ?_) (Ψ.property.2.isCompact.image hℓ).isClosed
  by_contra hnot
  apply hx
  rw [hv x]
  have hz (h : J₁) : (Q(ω, Ψ)).val (h.val * QuotientGroup.mk (τ (expLog x))) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot ?_
    obtain ⟨y, hy, hyeq⟩ := bruhatCompactAngularProjection_norm_support
      (continuousSIdeleQuotientNorm F S) isModulation_continuousSIdeleQuotientNorm
      (Measure.haar : Measure (continuousSIdeleQuotientNorm F S).toMonoidHom.ker) ω Ψ hmem
    refine ⟨y, hy, ?_⟩
    have hN : sIdeleQuotientNorm F S y =
        sIdeleQuotientNorm F S (QuotientGroup.mk (τ (expLog x))) := by
      refine hyeq.trans ?_
      change sIdeleQuotientNorm F S (h.val * _) = _
      rw [map_mul, MonoidHom.mem_ker.mp h.property, one_mul]
    have h1 : ℓ y = ℓ (QuotientGroup.mk (τ (expLog x)) : Jₛ) := by
      change Real.log ((sIdeleQuotientNorm F S y).val : ℝ) = Real.log
        ((sIdeleQuotientNorm F S (QuotientGroup.mk (τ (expLog x)))).val : ℝ)
      rw [hN]
    exact h1.trans (logNorm_mk_expLog' τ hτ x)
  simp only [hz, zero_mul, integral_zero]

/-- The norm-one log tests of the angular pieces `Q(ω, Ψᵢ)` are compactly supported Schwartz
functions, supported in the logarithmic norms of the supports of the `Ψᵢ`. -/
private theorem exists_logTest_angularProjection (τ : ℝ≥0ˣ →ₜ* Iₛ)
    (hτ : RightInverse τ (sIdeleNorm F S)) (ω : PontryaginDual J₁) {n : ℕ}
    (Ψ : Fin n → BruhatCompactSupport Jₛ) :
    ∃ v : Fin n → 𝓢(ℝ, ℂ),
      (∀ i x, v i x = ∫ h : J₁,
        (Q(ω, Ψ i)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) ∧
      (∀ i, HasCompactSupport (v i : ℝ → ℂ)) ∧
      ∀ i, tsupport (v i : ℝ → ℂ) ⊆ ℓ '' tsupport (Ψ i).val := by
  let quotient : Iₛ →ₜ* Jₛ :=
    ⟨QuotientGroup.mk' (sProjectedDiagonal F S), QuotientGroup.continuous_mk⟩
  let σ := quotient.comp τ
  have hσ : RightInverse σ (sIdeleQuotientNorm F S) := fun t ↦
    (sIdeleQuotientNorm_mk F S (τ t)).trans (hτ t)
  choose v hvc hv using fun i ↦
    SLocalRadialAction.exists_normOneCharacterLogTest F S σ hσ (Q(ω, Ψ i)) ω
  exact ⟨v, hv, hvc, fun i ↦ tsupport_logTest_angularProjection_subset τ hτ ω (Ψ i) _ (hv i)⟩

/-- Paper: Theorem 12.4.1.1, Steps I–III, pp. 515–519. The actual order-zero operators.
Row B2 of #7354: the flat factorization of every angular piece through kernels that do not
depend on the type. For a compact test `Φ` on `Jₛ` there are finitely many compactly supported
Schwartz kernels `uᵢ` on the line and compact tests `Ψᵢ` on `Jₛ` such that for every angular
type `ω` there are the data `χ₀`, `Lf`, `U` of L11 for the piece `Q(ω, Φ)` and the norm-one log
tests `vᵢ` of the pieces `Q(ω, Ψᵢ)`, compactly supported Schwartz functions supported in the
logarithmic norms of the support of `Ψᵢ`, with the following property. For all `L²(ℝ)`
convolution operators `C_{Hᵢ}` with kernels `Hᵢ = M(χ₀) uᵢ` and `C_{ψᵢ}` with kernels `vᵢ`, every
actual order-zero operator of the piece factors as
`R C_{Q(ω,Φ)} T* M T = Σᵢ (Lf Mρ C_{Hᵢ}) (C_{ψᵢ} M T)`, in the notation of L11.
Reconstruction: p. 515 treats homogeneous tests "without loss of generality" (ERRATA I394). The
kernels of L11 for a single piece come from a Dixmier–Malliavin split of its own log test; here
they come from one radial split of `Φ` (`exists_sLocalAngularLogTest_radialSplit`), so only the
Tate phase of `χ₀` and the log tests `vᵢ` depend on `ω`, and the `vᵢ` are linear in the pieces
`Q(ω, Ψᵢ)`. -/
theorem exists_sLocalFullReflected_flatFactorization_angular
    (τ : ℝ≥0ˣ →ₜ* Iₛ) (hτ : RightInverse τ (sIdeleNorm F S)) (Φ : BruhatCompactSupport Jₛ) :
    ∃ (n : ℕ) (u : Fin n → 𝓢(ℝ, ℂ)) (Ψ : Fin n → BruhatCompactSupport Jₛ),
      (∀ i, HasCompactSupport (u i : ℝ → ℂ)) ∧
      ∀ ω : PontryaginDual J₁,
      ∃ (χ₀ : PontryaginDual Jₛ) (Lf : FlatL2 →ₗᵢ[ℂ] W(0)) (U : FlatL2 ≃ₗᵢ[ℂ] FlatL2)
        (v : Fin n → 𝓢(ℝ, ℂ)),
        χ₀.comp include₁ = ω ∧ (∀ t, χ₀ (QuotientGroup.mk (τ t)) = 1) ∧
        (∀ w, (Lf w : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ d⁻¹ * (χ₀ q : ℂ)⁻¹ * w (ℓ q)) ∧
        (∀ w, ((𝓕 (U w) : FlatL2) : ℝ → ℂ) =ᵐ[volume]
          fun ξ ↦ star (phase(χ₀) ξ) * ((𝓕 w : FlatL2) : ℝ → ℂ) ξ) ∧
        (∀ i x, v i x = ∫ h : J₁,
          (Q(ω, Ψ i)).val (h.val * QuotientGroup.mk (τ (expLog x))) * (ω h : ℂ) ∂η) ∧
        (∀ i, HasCompactSupport (v i : ℝ → ℂ)) ∧
        (∀ i, tsupport (v i : ℝ → ℂ) ⊆ ℓ '' tsupport (Ψ i).val) ∧
        ∀ CH Cψ : Fin n → FlatL2 →L[ℂ] FlatL2,
          (∀ i w, (CH i w : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, M(χ₀) (u i) (x - y) * w y) →
          (∀ i w, (Cψ i w : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, v i (x - y) * w y) →
        ∀ B : ℝ, 0 < B → ∀ χ : PontryaginDual Jₛ, χ.comp include₁ = ω →
          (∀ t, χ (QuotientGroup.mk (τ t)) = 1) →
          ∀ T : W(0) →L[ℂ] FlatL2, sLocalFullReflectedGenAE τ ω χ T → ‖T‖ ≤ 1 →
          ∀ b : ℝ → ℂ, (∀ r, B < r → b r = 0) →
          ∀ M : FlatL2 →L[ℂ] FlatL2,
            (∀ r, (M r : ℝ → ℂ) =ᵐ[volume] fun x ↦ b (Real.exp (-x)) * r x) →
          ∀ (ρ : ℝ → ℝ) (Tmax : ℝ), Measurable ρ → (∀ x, |ρ x| ≤ 1) →
            (∀ x, Tmax < x → ρ x = 0) →
          ∀ R : W(0) →L[ℂ] W(0), (∀ w, (R w : Jₛ → ℂ) =ᵐ[ν(0)] fun q ↦ (ρ (ℓ q) : ℂ) * w q) →
          ∀ Mρ : FlatL2 →L[ℂ] FlatL2,
            (∀ r, (Mρ r : ℝ → ℂ) =ᵐ[volume] fun x ↦ (ρ x : ℂ) * r x) →
            (R.comp (hardySobolevTestAction μJ modulus 0 0 0 le_rfl le_rfl (Q(ω, Φ)))).comp
                (T.adjoint.comp (M.comp T)) =
              ∑ i, (Lf.toContinuousLinearMap.comp (Mρ.comp (CH i))).comp
                ((Cψ i).comp (M.comp T)) := by
  have h₀ := exists_sLocalAngularLogTest_radialSplit τ Φ
  obtain ⟨n, u, Ψ, hu, hsplit⟩ := h₀
  refine ⟨n, u, Ψ, hu, fun ω ↦ ?_⟩
  have h := exists_sLocalFullReflected_flatFactorization_orderZero_sum τ hτ ω (Q(ω, Φ))
  obtain ⟨χ₀, Lf, U, k, h⟩ := h
  obtain ⟨hχ₀, hsec₀, hLf, hU, hk, -, hfac⟩ := h
  have hv₀ := exists_logTest_angularProjection τ hτ ω Ψ
  obtain ⟨v, hv, hvc, hsupp⟩ := hv₀
  exact ⟨χ₀, Lf, U, v, hχ₀, hsec₀, hLf, hU, hv, hvc, hsupp, fun CH Cψ hCH hCψ ↦
    hfac n u v (hsplit ω k (fun i ↦ v i) hk hv) CH Cψ hCH hCψ⟩

end Radial

end RiemannMasullo
