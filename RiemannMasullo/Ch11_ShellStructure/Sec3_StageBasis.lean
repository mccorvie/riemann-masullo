module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import Mathlib.Analysis.Normed.Operator.Extend
import RiemannMasullo.Ch11_ShellStructure.Sec3_FixedBox
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Convolution
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Dilation
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Packet
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Synthesis

/-! # The stage `k` of the divisorial filtration in a fixed box

Masullo, (11.3.1.3)–(11.3.1.4), p. 494 ("we are going to omit all of this"), and (11.2.2.12),
p. 491, as used on p. 496.

* `primaryDivisorialPrime_under_ne`, `primaryDivisorialPrime_unramified`: the `k`th prime avoids
  the residue characteristics of `S`, so `χ` is unramified at the places over it (the local
  units there are norm-one classes, on which `χ` is the restriction of a character unramified
  outside `S`).
* `primaryDivisorialAbsolutePW_stageTransport`: on a box the strip norms of `u f` and of
  `u (PV_T f)` are equivalent (`primaryDivisorialAbsolutePW_principalValue_bounds`, with the
  strip norm of `u f` the homogeneous strip test norm); so `u f ↦ u (PV_T f)` extends from the
  dense images to the closures (`LinearMap.extendOfNorm`) and, after the orthogonal projections,
  to bounded operators `Φ`, `Ψ` of the strip. The stage denominator of the box is the packet
  denominator (`divisorialThetaRepresentative_mem_next_iff`). A convolution by a test supported at
  norms `≥ 1` is the integral of the dilations `T y`, `y ≥ 0`, of `adelePolar_forwardDilation`,
  which keep the box and commute with the principal values on theta classes; so it keeps the
  closed stage box and commutes with `Ψ` there.
* `primaryDivisorialAbsolutePW_stageBasis`: the coordinates are `a j ∘ Ψ` for the packet
  coordinates `a j` of `primaryDivisorialAbsolutePW_packetBasis`; the expansion by blocks is
  pushed through the map of quotients induced by `Φ`; the kernel of clause 4 is `Φ ∘ R ∘ Ψ` for
  the kernel `R` of `primaryDivisorialAbsolutePW_packetConvolution`, which has the same trace
  (the finite-rank approximants have the same traces). Clause (2′), for simple modes, follows
  from the expansion by blocks (`hasSum_jetIndex_of_hasSum_blocks`).
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators NNReal

set_option quotPrecheck false

namespace RiemannMasullo

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "L" => logIdeleClassNorm F
local notation "P₀" => adelePolarSubspace F
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
local notation "𝒟" => BruhatCompactSupport C𝔽
local notation "Strip(" α ", " s ")" => CompactIntervalSobolev μ𝔽 L (-α) α s
local notation "conv(" hα ", " hs ", " φ ")" =>
  hardySobolevTestAction μ𝔽 m𝔽 _ _ _ (neg_nonpos.mpr hα |>.trans hα) hs φ
/-- The orbital jet of a polar test (its undepleted coordinate). -/
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ g, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val g * spectralZeroJet χ 0 t k g ∂μ𝔽
/-- The homogeneous theta class of a polar test. -/
local notation "θq(" χ ")" =>
  ((homogeneousAdelicThetaLinearMap F (ContinuousMonoidHom.comp χ res)).domRestrict P₀).ker.mkQ
/-- The theta denominator of one prime packet, pulled back to the polar tests. -/
local notation "Den(" χ ", " p ")" =>
  ((divisorialThetaStage (ContinuousMonoidHom.comp χ res) above(p)).comap θq(χ) : Submodule ℂ P₀)
local notation "resChar(" v ")" => Rat.HeightOneSpectrum.natGenerator ((v).under (𝓞 ℚ))

/-! ## The stage `k` -/

/-- Paper: §11.3.1.1, p. 493, and (11.3.1.2), p. 494. The `k`th prime of the sequence is not
the residue characteristic of a place of `S`.
Reconstruction: the definition of `primaryDivisorialPrime` skips these primes. -/
theorem primaryDivisorialPrime_under_ne (S : Finset V) (k : ℕ) :
    ∀ v ∈ S, v.under (𝓞 ℚ) ≠ primaryDivisorialPrime (F := F) S k := by
  intro v hv he
  have hinf : (Set.ofPred (fun p : ℕ ↦ p.Prime ∧ p ∉ S.image (fun v ↦ resChar(v)))).Infinite := by
    have := Nat.infinite_setOfPred_prime.sdiff (S.image (fun v ↦ resChar(v))).finite_toSet
    refine this.mono ?_
    intro p hp
    exact ⟨hp.1, by simpa using hp.2⟩
  have hmem := Nat.nth_mem_of_infinite hinf k
  have h2 : resChar(v) = Nat.nth (fun p ↦ p.Prime ∧ p ∉ S.image (fun v ↦ resChar(v))) k := by
    rw [he]
    unfold primaryDivisorialPrime
    exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)
  exact hmem.2 (Finset.mem_image.2 ⟨v, hv, h2⟩)

/-- At a place outside `S` the norm twist of `χ` at `0` is unramified when `χ|C¹` extends to a
character unramified outside `S`: the local units are norm-one classes. (The pattern of the
private `bridge_ideleClassNormTwist_inv_mem_unramifiedOutside` of
`Sec3_OrbitalLifts_Bridge.lean`, for `χ` in place of `χ⁻¹` and the exponent `0`.) -/
private theorem stage_twist_isUnramifiedAt (S : Finset V) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (v : V) (hv : v ∉ S) :
    (ideleClassNormTwist χ 0).IsUnramifiedAt v := by
  obtain ⟨c, hc⟩ := hω
  rw [HeckeCharacter.isUnramifiedAt_iff]
  intro u
  let g := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
  have hn : ‖(g : v.adicCompletion F)‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr
    (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
      (show g ∈ (v.adicCompletionIntegers F).units from ⟨u.val.property, u.inv.property⟩))
  have hker : IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g ∈ (ideleClassNorm F).ker := by
    rw [MonoidHom.mem_ker, ideleClassNorm_ofAdicCompletion]
    exact Units.ext (NNReal.coe_injective (by simpa using hn))
  have hcv := HeckeCharacter.isUnramifiedAt_iff.mp (c.property v hv) u
  change c.val.restrict v g = 1 at hcv
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe] at hcv
  have hω' := hc ⟨_, hker⟩
  change c.val (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g) = 1 at hcv
  rw [hcv] at hω'
  change (ideleClassNormTwist χ 0).restrict v g = 1
  rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  change (((χ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g) : Circle) : ℂ)) *
    (((ideleClassNorm F (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v g) : ℝ≥0) : ℝ) : ℂ) ^
      (0 : ℂ) = 1
  rw [Complex.cpow_zero, mul_one]
  exact hω'.symm

/-- Paper: §11.3.1.1, p. 493, and (11.3.1.2), p. 494. A character whose norm-one restriction
is unramified outside `S` is unramified at every place over the `k`th prime of the sequence,
which avoids the residue characteristics of `S`.
Reconstruction: the local units at a place outside `S` are norm-one classes; the pattern of
the private `bridge_ideleClassNormTwist_inv_mem_unramifiedOutside`. -/
theorem primaryDivisorialPrime_unramified (S : Finset V) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ) :
    ∀ v ∈ above(primaryDivisorialPrime (F := F) S k),
      (ideleClassNormTwist χ 0).IsUnramifiedAt v := by
  intro v hv
  refine stage_twist_isUnramifiedAt S χ hω v fun hvS ↦ ?_
  exact primaryDivisorialPrime_under_ne S k v hvS
    ((finite_nuclearityPlacesAbove _).mem_toFinset.mp hv)

/-! ### Transport of a bounded map on a dense subspace -/

/-- A linear map of the strip images of a submodule of tests that is bounded by the strip norm
extends to a bounded operator of the whole Hilbert space with values in the closure of its
image: extend it to the closure of the source images (`LinearMap.extendOfNorm`) and precompose
with the orthogonal projection onto that closure. -/
private theorem transport_extend {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Submodule ℂ E) (u w : E →ₗ[ℂ] H) (C : ℝ)
    (hC : ∀ f ∈ W, ‖w f‖ ≤ C * ‖u f‖) :
    ∃ Φ : H →L[ℂ] H, (∀ f ∈ W, Φ (u f) = w f) ∧
      ∀ x, Φ x ∈ (W.map w).topologicalClosure := by
  let K := (W.map u).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e : W →ₗ[ℂ] K := (u.domRestrict W).codRestrict K
    (fun f ↦ (W.map u).le_topologicalClosure ⟨f.val, f.property, rfl⟩)
  have hd : DenseRange e := by
    rw [DenseRange, Subtype.dense_iff]
    intro x hx
    have hx' : x ∈ closure ((W.map u : Submodule ℂ H) : Set H) := by
      rwa [← Submodule.topologicalClosure_coe]
    refine closure_mono ?_ hx'
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨e ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩
  let f₀ : W →ₗ[ℂ] H := w.domRestrict W
  have hb : ∃ C, ∀ x, ‖f₀ x‖ ≤ C * ‖e x‖ := ⟨C, fun x ↦ hC x.val x.property⟩
  let Φ₀ : K →L[ℂ] H := f₀.extendOfNorm e
  have hΦ₀ (g : W) : Φ₀ (e g) = w g.val := LinearMap.extendOfNorm_eq hd hb g
  refine ⟨Φ₀.comp K.orthogonalProjectionOnto, fun g hg ↦ ?_, fun x ↦ ?_⟩
  · have hk : K.orthogonalProjectionOnto (u g) = e ⟨g, hg⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e ⟨g, hg⟩)
    rw [ContinuousLinearMap.comp_apply, hk, hΦ₀]
  · rw [ContinuousLinearMap.comp_apply]
    refine hd.induction_on (p := fun y ↦ Φ₀ y ∈ (W.map w).topologicalClosure)
      (K.orthogonalProjectionOnto x) ?_ ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage Φ₀.continuous
    · intro g
      rw [hΦ₀]
      exact (W.map w).le_topologicalClosure ⟨g.val, g.property, rfl⟩

/-- A bounded operator that maps a submodule into a closed submodule maps its closure there. -/
private theorem transport_closure_mapsTo {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A B : Submodule ℂ H) (Φ : H →L[ℂ] H)
    (h : ∀ x ∈ A, Φ x ∈ B.topologicalClosure) :
    ∀ x ∈ A.topologicalClosure, Φ x ∈ B.topologicalClosure := by
  intro x hx
  have hle : A.topologicalClosure ≤ B.topologicalClosure.comap Φ.toLinearMap :=
    A.topologicalClosure_minimal (fun y hy ↦ h y hy)
      ((Submodule.isClosed_topologicalClosure _).preimage Φ.continuous)
  exact hle hx

/-- Two bounded operators that agree on a submodule agree on its closure. -/
private theorem transport_closure_eq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (A : Submodule ℂ H) (Φ Ψ : H →L[ℂ] H)
    (h : ∀ x ∈ A, Φ x = Ψ x) :
    ∀ x ∈ A.topologicalClosure, Φ x = Ψ x := by
  intro x hx
  have hle : A.topologicalClosure ≤ LinearMap.ker (Φ - Ψ).toLinearMap :=
    A.topologicalClosure_minimal (fun y hy ↦ by simp [h y hy])
      (ContinuousLinearMap.isClosed_ker (Φ - Ψ))
  have := hle hx
  simpa [sub_eq_zero] using this

/-- A Bochner integral of a continuous compactly supported function with values in a closed
submodule of a Hilbert space lies in that submodule. -/
private theorem transport_integral_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (g : ℝ → H) (hg : Integrable g) (hK : ∀ y, g y ∈ K) : (∫ y, g y) ∈ K := by
  have h1 : (∫ y, g y) = ∫ y, K.starProjection (g y) :=
    integral_congr_ae (.of_forall fun y ↦ (Submodule.starProjection_eq_self_iff.mpr (hK y)).symm)
  rw [h1, ContinuousLinearMap.integral_comp_comm _ hg]
  exact Submodule.starProjection_apply_mem _ _


/-! ### Transport from the single packet to the stage -/

/-- The strip norm of the half-twisted image of a polar test is its homogeneous strip test
norm with the effective endpoints `1/2 ∓ α`. -/
private theorem transport_norm_eq (χ : PontryaginDual C𝔽) {α s : ℝ}
    (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val)) (g : P₀) :
    ‖u g‖ = primaryDivisorialStripNorm (1/2 + -α) (1/2 + α) s (χ.comp res) g := by
  have hz := (globalThetaSobolev_norm_aux μ𝔽 (fun g : C𝔽 ↦ ((ideleClassNorm F g).val : ℝ))
    (fun t ↦ NNReal.coe_pos.mpr (Units.zero_lt _))
    (NNReal.continuous_coe.comp
      (Units.continuous_val.comp (isProperMap_ideleClassNorm F).continuous)).measurable
    (1/2) (-α) α s (homogeneousAdelicTheta (χ.comp res) g.val) (u g) (hu g)).2
  exact hz


/-- The stage denominator of a box is the packet denominator of the same box: the earlier
packets cancel (`divisorialThetaRepresentative_mem_next_iff`). -/
private theorem transport_den_eq (S : Finset V) (χ : PontryaginDual C𝔽) (k : ℕ)
    (W : Submodule ℂ P₀) :
    W ⊓ (divisorialThetaStage (χ.comp res) (primaryDivisorialPlaces F S (k + 1))).comap
        (divisorialThetaRepresentative (χ.comp res) (primaryDivisorialPlaces F S k)) =
      W ⊓ Den(χ, primaryDivisorialPrime (F := F) S k) := by
  ext f
  simp only [Submodule.mem_inf, Submodule.mem_comap]
  refine and_congr_right fun _ ↦ ?_
  exact divisorialThetaRepresentative_mem_next_iff S (χ.comp res) k f


/-- The topological isomorphism of the closed box images induced by two equivalent strip maps
of one submodule of tests, and its action on the closed denominators. -/
private theorem transport_maps {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W Dn D' : Submodule ℂ E) (hD : D' = W ⊓ Dn) (u uk : E →ₗ[ℂ] H) (C : ℝ)
    (hpv : ∀ f ∈ W, ‖uk f‖ ≤ C * ‖u f‖ ∧ ‖u f‖ ≤ C * ‖uk f‖) :
    ∃ Φ Ψ : H →L[ℂ] H,
      (∀ f ∈ W, Φ (u f) = uk f) ∧ (∀ f ∈ W, Ψ (uk f) = u f) ∧
      (∀ x ∈ (W.map u).topologicalClosure, Ψ (Φ x) = x) ∧
      (∀ x ∈ (W.map uk).topologicalClosure, Φ (Ψ x) = x) ∧
      (∀ x, Φ x ∈ (W.map uk).topologicalClosure) ∧ (∀ x, Ψ x ∈ (W.map u).topologicalClosure) ∧
      (∀ x ∈ ((W ⊓ Dn).map u).topologicalClosure, Φ x ∈ (D'.map uk).topologicalClosure) ∧
      (∀ x ∈ (D'.map uk).topologicalClosure, Ψ x ∈ ((W ⊓ Dn).map u).topologicalClosure) := by
  obtain ⟨Φ, hΦW, hΦH⟩ := transport_extend W u uk C (fun f hf ↦ (hpv f hf).1)
  obtain ⟨Ψ, hΨW, hΨH⟩ := transport_extend W uk u C (fun f hf ↦ (hpv f hf).2)
  refine ⟨Φ, Ψ, hΦW, hΨW, ?_, ?_, hΦH, hΨH, ?_, ?_⟩
  · refine transport_closure_eq (W.map u) (Ψ.comp Φ) (ContinuousLinearMap.id ℂ _) ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hΦW f hf, hΨW f hf, ContinuousLinearMap.id_apply]
  · refine transport_closure_eq (W.map uk) (Φ.comp Ψ) (ContinuousLinearMap.id ℂ _) ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hΨW f hf, hΦW f hf, ContinuousLinearMap.id_apply]
  · refine transport_closure_mapsTo ((W ⊓ Dn).map u) (D'.map uk) Φ ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [hΦW f hf.1]
    exact (D'.map uk).le_topologicalClosure ⟨f, hD ▸ hf, rfl⟩
  · refine transport_closure_mapsTo (D'.map uk) ((W ⊓ Dn).map u) Ψ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf' : f ∈ W ⊓ Dn := hD ▸ hf
    rw [hΨW f hf'.1]
    exact ((W ⊓ Dn).map u).le_topologicalClosure ⟨f, hf', rfl⟩

/-- An operator that is the integral of a family of operators against a compactly supported
weight on `[0, ∞)`, where the family carries the stage images of the box into themselves and is
intertwined by `Ψ` with its action on the packet images, preserves the closed stage box and
commutes with `Ψ` there. -/
private theorem transport_conv {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Submodule ℂ E) (u uk : E →ₗ[ℂ] H) (Ψ : H →L[ℂ] H)
    (hΨW : ∀ f ∈ W, Ψ (uk f) = u f) (A : H →L[ℂ] H) (Dil : ℝ → E →ₗ[ℂ] E)
    (Tr : ℝ → H →L[ℂ] H) (ψ : ℝ → ℂ) (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψ0 : tsupport ψ ⊆ Set.Ici 0) (hTc : ∀ x, Continuous fun y ↦ Tr y x)
    (hTu : ∀ y f, u (Dil y f) = Tr y (u f)) (hTk : ∀ y f, Tr y (uk f) = uk (Dil y f))
    (hDilW : ∀ y, 0 ≤ y → ∀ f ∈ W, Dil y f ∈ W)
    (hAu : ∀ f, A (u f) = ∫ y, ψ y • Tr y (u f))
    (hAk : ∀ f, A (uk f) = ∫ y, ψ y • Tr y (uk f)) :
    (∀ x ∈ (W.map uk).topologicalClosure, A x ∈ (W.map uk).topologicalClosure) ∧
      ∀ x ∈ (W.map uk).topologicalClosure, Ψ (A x) = A (Ψ x) := by
  have hint (x : H) : Integrable (fun y ↦ ψ y • Tr y x) :=
    (hψc.smul (hTc x)).integrable_of_hasCompactSupport hψcs.smul_right
  have hpos (y : ℝ) (hy : ψ y ≠ 0) : 0 ≤ y := hψ0 (subset_tsupport _ hy)
  have : CompleteSpace (W.map uk).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hconvW (f : E) (hf : f ∈ W) : A (uk f) ∈ (W.map uk).topologicalClosure := by
    rw [hAk]
    refine transport_integral_mem _ _ (hint _) fun y ↦ ?_
    by_cases hy : ψ y = 0
    · rw [hy, zero_smul]
      exact Submodule.zero_mem _
    · rw [hTk]
      exact Submodule.smul_mem _ _ ((W.map uk).le_topologicalClosure
        ⟨Dil y f, hDilW y (hpos y hy) f hf, rfl⟩)
  have hcommW (f : E) (hf : f ∈ W) : Ψ (A (uk f)) = A (Ψ (uk f)) := by
    rw [hΨW f hf, hAk, hAu, ← ContinuousLinearMap.integral_comp_comm Ψ (hint _)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : ψ y = 0
    · simp only [hy, zero_smul, map_zero]
    · change Ψ (ψ y • Tr y (uk f)) = ψ y • Tr y (u f)
      rw [map_smul, hTk, hΨW _ (hDilW y (hpos y hy) f hf), hTu]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine transport_closure_mapsTo (W.map uk) (W.map uk) A ?_ x hx
    rintro _ ⟨f, hf, rfl⟩
    exact hconvW f hf
  · refine transport_closure_eq (W.map uk) (Ψ.comp A) (A.comp Ψ) ?_ x hx
    rintro _ ⟨f, hf, rfl⟩
    exact hcommW f hf


/-- `transport_maps` with a further property of the inverse map. -/
private theorem transport_full {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W Dn D' : Submodule ℂ E) (hD : D' = W ⊓ Dn) (u uk : E →ₗ[ℂ] H)
    (hpv : ∃ C : ℝ, ∀ f ∈ W, ‖uk f‖ ≤ C * ‖u f‖ ∧ ‖u f‖ ≤ C * ‖uk f‖)
    (Q : (H →L[ℂ] H) → Prop) (hQ : ∀ Ψ : H →L[ℂ] H, (∀ f ∈ W, Ψ (uk f) = u f) → Q Ψ) :
    ∃ Φ Ψ : H →L[ℂ] H,
      (∀ f ∈ W, Φ (u f) = uk f) ∧ (∀ f ∈ W, Ψ (uk f) = u f) ∧
      (∀ x ∈ (W.map u).topologicalClosure, Ψ (Φ x) = x) ∧
      (∀ x ∈ (W.map uk).topologicalClosure, Φ (Ψ x) = x) ∧
      (∀ x, Φ x ∈ (W.map uk).topologicalClosure) ∧ (∀ x, Ψ x ∈ (W.map u).topologicalClosure) ∧
      (∀ x ∈ ((W ⊓ Dn).map u).topologicalClosure, Φ x ∈ (D'.map uk).topologicalClosure) ∧
      (∀ x ∈ (D'.map uk).topologicalClosure, Ψ x ∈ ((W ⊓ Dn).map u).topologicalClosure) ∧
      Q Ψ := by
  obtain ⟨C, hC⟩ := hpv
  obtain ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := transport_maps W Dn D' hD u uk C hC
  exact ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, hQ Ψ h2⟩

/-- On a box the strip norms before and after the earlier principal values are equivalent. -/
private theorem transport_bounds (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ)
    {X α s : ℝ} (hX : 0 < X) (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    ∃ C : ℝ, ∀ f ∈ primaryDivisorialAbsolutePWTests (F := F) S X,
      ‖u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)) f‖ ≤ C * ‖u f‖ ∧
        ‖u f‖ ≤ C * ‖u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)) f‖ := by
  obtain ⟨C, -, hC⟩ := primaryDivisorialAbsolutePW_principalValue_bounds S
    (primaryDivisorialPlaces F S k) hPic (χ.comp res) hω hX hα hs
  refine ⟨C, fun f hf ↦ ?_⟩
  have h := hC f hf
  rw [LinearMap.comp_apply, transport_norm_eq χ u hu, transport_norm_eq χ u hu]
  exact ⟨h.2, h.1⟩

/-- Every convolution by a test supported at norms `≥ 1` preserves the closed stage box and
commutes there with any left inverse `Ψ` of the transport on the box. -/
private theorem transport_convAll (S : Finset V) (χ : PontryaginDual C𝔽) (k : ℕ)
    {X α s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val))
    (Ψ : Strip(α, s) →L[ℂ] Strip(α, s))
    (h2 : ∀ f ∈ primaryDivisorialAbsolutePWTests (F := F) S X,
      Ψ (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)) f) = u f) :
    ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)} →
      (∀ x ∈ ((primaryDivisorialAbsolutePWTests (F := F) S X).map
          (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))).topologicalClosure,
        conv(hα, hs, φ) x ∈ ((primaryDivisorialAbsolutePWTests (F := F) S X).map
          (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))).topologicalClosure) ∧
      ∀ x ∈ ((primaryDivisorialAbsolutePWTests (F := F) S X).map
          (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))).topologicalClosure,
        Ψ (conv(hα, hs, φ) x) = conv(hα, hs, φ) (Ψ x) := by
  intro φ hφ
  have hC4 := adelePolar_forwardDilation χ
  dsimp only at hC4
  obtain ⟨Dil, hDilPV, hDilW, -, -, -, hDilT⟩ := hC4
  obtain ⟨Tr, -, hTc, hTu, hconv⟩ := hDilT hα hs u hu
  obtain ⟨ψ, hψc, hψcs, hψ0, hψconv, -⟩ := hconv φ hφ
  let A : Strip(α, s) →L[ℂ] Strip(α, s) := conv(hα, hs, φ)
  have hTk (y : ℝ) (f : P₀) :
      Tr y (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)) f) =
        u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)) (Dil y f) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hTu]
    exact stripMap_eq_of_thetaClass_eq χ u hu _ _ (hDilPV y _ f)
  exact transport_conv (primaryDivisorialAbsolutePWTests (F := F) S X) u
    (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k))) Ψ h2 A Dil Tr ψ hψc
    hψcs hψ0 hTc hTu hTk (fun y hy f hf ↦ hDilW y hy S X f hf)
    (fun f ↦ hψconv _ ((LinearMap.range u).le_topologicalClosure ⟨f, rfl⟩))
    (fun f ↦ hψconv _ ((LinearMap.range u).le_topologicalClosure
      ⟨adelePolarPrincipalValue (primaryDivisorialPlaces F S k) f, rfl⟩))

/-- Paper: (11.3.1.3), p. 494. Transport from the single packet to the stage `k`: in a fixed
box the principal value of the earlier packets induces a topological isomorphism `Φ` (inverse
`Ψ`) of the closed box images that carries the closed packet denominator onto the closed stage
denominator, and commutes with every convolution by a test supported at norms `≥ 1`, which
preserves both closed boxes. The stage denominator in the box is the packet denominator in the
box.
Reconstruction: `divisorialThetaRepresentative_mem_next_iff`,
`primaryDivisorialAbsolutePW_principalValue_bounds` (the strip norm of `u f` is
`primaryDivisorialStripNorm (1/2 - α) (1/2 + α) s ω f`), and `adelePolar_forwardDilation`
(dilations commute with principal values, and convolutions are integrals of dilations). -/
theorem primaryDivisorialAbsolutePW_stageTransport (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ)
    {X α s : ℝ} (hX : 0 < X) (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s))
    (hu : ∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
      modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta (χ.comp res) b.val)) :
    let ω := χ.comp res
    let p := primaryDivisorialPrime (F := F) S k
    let T := primaryDivisorialPlaces F S k
    let W := primaryDivisorialAbsolutePWTests (F := F) S X
    let uk : P₀ →ₗ[ℂ] Strip(α, s) := u.comp (adelePolarPrincipalValue T)
    let D' : Submodule ℂ P₀ := W ⊓
      (divisorialThetaStage ω (primaryDivisorialPlaces F S (k + 1))).comap
        (divisorialThetaRepresentative ω T)
    let 𝓗 : Submodule ℂ Strip(α, s) := (W.map u).topologicalClosure
    let 𝓓 : Submodule ℂ Strip(α, s) := ((W ⊓ Den(χ, p)).map u).topologicalClosure
    let 𝓗k : Submodule ℂ Strip(α, s) := (W.map uk).topologicalClosure
    let 𝓓k : Submodule ℂ Strip(α, s) := (D'.map uk).topologicalClosure
    D' = W ⊓ Den(χ, p) ∧
    ∃ Φ Ψ : Strip(α, s) →L[ℂ] Strip(α, s),
      (∀ f ∈ W, Φ (u f) = uk f) ∧ (∀ f ∈ W, Ψ (uk f) = u f) ∧
      (∀ x ∈ 𝓗, Ψ (Φ x) = x) ∧ (∀ x ∈ 𝓗k, Φ (Ψ x) = x) ∧
      (∀ x, Φ x ∈ 𝓗k) ∧ (∀ x, Ψ x ∈ 𝓗) ∧
      (∀ x ∈ 𝓓, Φ x ∈ 𝓓k) ∧ (∀ x ∈ 𝓓k, Ψ x ∈ 𝓓) ∧
      ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)} →
        (∀ x ∈ 𝓗k, conv(hα, hs, φ) x ∈ 𝓗k) ∧
        ∀ x ∈ 𝓗k, Ψ (conv(hα, hs, φ) x) = conv(hα, hs, φ) (Ψ x) := by
  exact ⟨transport_den_eq S χ k _, transport_full _ _ _ (transport_den_eq S χ k _) u _
    (transport_bounds S hPic χ hω k hX hα hs u hu) _
    (fun Ψ hΨ ↦ transport_convAll S χ k hα hs u hu Ψ hΨ)⟩


/-! ### Assembly of the stage from the packet -/

/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494, the simple-mode clause (2′) of
`primaryDivisorialAbsolutePW_stageBasis`. Pure bookkeeping: when every block has at most one
jet, an unconditional sum over the ordinates of the blocks is an unconditional sum over the
jets.
Reconstruction: the map `j ↦ t_j` is injective on the jets and the other ordinates carry the
zero block. -/
theorem hasSum_jetIndex_of_hasSum_blocks {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (m : ℝ → ℕ) (r : ℕ) (hmr : ∀ t, m t ≤ r) (hm1 : ∀ t, m t ≤ 1)
    (g : {j : ℝ × ℕ // j.2 < m j.1} → M) (x : M)
    (h : HasSum (fun t : ℝ ↦ ∑ n ∈ Finset.range r,
      if hn : n < m t then g ⟨(t, n), hn⟩ else 0) x) :
    HasSum g x := by
  let ι : {j : ℝ × ℕ // j.2 < m j.1} → ℝ := fun j ↦ j.val.1
  have hι : Injective ι := by
    rintro ⟨⟨t, n⟩, hn⟩ ⟨⟨t', n'⟩, hn'⟩ (h : t = t')
    subst h
    have h1 := hm1 t
    have : n = n' := by simp only at hn hn'; omega
    subst this
    rfl
  have hb (j : {j : ℝ × ℕ // j.2 < m j.1}) :
      (∑ n ∈ Finset.range r, if hn : n < m j.val.1 then g ⟨(j.val.1, n), hn⟩ else 0) = g j := by
    obtain ⟨⟨t, n⟩, hn⟩ := j
    have h1 := hm1 t
    have hn0 : n = 0 := by simp only at hn; omega
    subst hn0
    rw [Finset.sum_eq_single 0]
    · rw [dite_eq_left hn]
    · intro b _ hb
      rw [dite_eq_right]
      intro h
      change b < m t at h
      omega
    · intro h0
      exact absurd (Finset.mem_range.2 (lt_of_lt_of_le hn (hmr t))) h0
  have hzero (t : ℝ) (ht : t ∉ Set.range ι) :
      (∑ n ∈ Finset.range r, if hn : n < m t then g ⟨(t, n), hn⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [dite_eq_right]
    intro hn
    exact ht ⟨⟨(t, n), hn⟩, rfl⟩
  have := (hι.hasSum_iff hzero).mpr h
  rwa [show ((fun t : ℝ ↦ ∑ n ∈ Finset.range r,
      if hn : n < m t then g ⟨(t, n), hn⟩ else 0) ∘ ι) = g from funext hb] at this

/-- The truncated multiplicity of a packet is at most the number of its places. -/
private theorem stage_mult_le_card (χ : PontryaginDual C𝔽) (T : Finset V) (d : ℝ) (z : ℂ) :
    spectralBoundaryMultiplicity d (orbitalEulerMultiplicity χ T z) ≤ T.card := by
  refine (min_le_left _ _).trans ?_
  rw [orbitalEulerMultiplicity_eq_card]
  exact Finset.card_filter_le _ _

/-- A bounded operator that maps one closed denominator into another induces a continuous linear
map of the quotients. -/
private theorem stage_quotientMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (𝓓 𝓓k : Submodule ℂ H) (Φ : H →L[ℂ] H) (h : ∀ x ∈ 𝓓, Φ x ∈ 𝓓k) :
    ∃ Φq : (H ⧸ 𝓓) →L[ℂ] (H ⧸ 𝓓k), ∀ x, Φq (𝓓.mkQ x) = 𝓓k.mkQ (Φ x) := by
  refine ⟨𝓓.liftQL (𝓓k.mkQL.comp Φ) fun x hx ↦ ?_, fun x ↦ rfl⟩
  change 𝓓k.mkQ (Φ x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h x hx

open Classical in
/-- Clauses 1–3 of the stage, transported from the packet through `Φ` and `Ψ`. -/
private theorem stage_coordinates {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m M : ℝ → ℕ) (r : ℕ) (hmr : ∀ t, m t ≤ r) (hmM : ∀ t, m t ≤ M t)
    (W : Submodule ℂ E) (u uk : E →ₗ[ℂ] H) (v : {j : ℝ × ℕ // j.2 < m j.1} → E)
    (hvW : ∀ j, v j ∈ W) (jet : {j : ℝ × ℕ // j.2 < m j.1} → E → ℂ)
    (𝓗 𝓓 𝓗k 𝓓k : Submodule ℂ H) (Φ Ψ : H →L[ℂ] H)
    (hΦW : ∀ f ∈ W, Φ (u f) = uk f) (hΨW : ∀ f ∈ W, Ψ (uk f) = u f)
    (hΦΨ : ∀ x ∈ 𝓗k, Φ (Ψ x) = x) (hΨH : ∀ x, Ψ x ∈ 𝓗)
    (h𝓓 : ∀ x ∈ 𝓓, Φ x ∈ 𝓓k) (h𝓓k : ∀ x ∈ 𝓓k, Ψ x ∈ 𝓓)
    (a : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H) (C : ℝ) (N : ℕ)
    (ha𝓓 : ∀ j, ∀ x ∈ 𝓓, a j x = 0) (hajet : ∀ j f, f ∈ W → a j (u f) = jet j f)
    (hbi : ∀ i j, a i (u (v j)) = if i = j then 1 else 0)
    (haC : ∀ j, ‖a j‖ ≤ C) (hvC : ∀ j, ‖u (v j)‖ ≤ C * (1 + |j.val.1|) ^ N)
    (hsum : ∀ x ∈ 𝓗, HasSum (fun t : ℝ ↦ 𝓓.mkQ (∑ n ∈ Finset.range r,
      if h : n < m t then a ⟨(t, n), h⟩ x • u (v ⟨(t, n), h⟩) else 0)) (𝓓.mkQ x)) :
    let a' := fun j ↦ (a j).comp Ψ
    (∀ j, ∀ x ∈ 𝓓k, a' j x = 0) ∧
      (∀ j f, f ∈ W → a' j (uk f) = jet j f) ∧
      (∀ i j, a' i (uk (v j)) = if i = j then 1 else 0) ∧
      (∀ j, ‖a' j‖ ≤ |C| * (‖Φ‖ + ‖Ψ‖)) ∧
      (∀ j, ‖uk (v j)‖ ≤ |C| * (‖Φ‖ + ‖Ψ‖) * (1 + |j.val.1|) ^ N) ∧
      (∀ x ∈ 𝓗k, HasSum (fun t : ℝ ↦ 𝓓k.mkQ (∑ n ∈ Finset.range r,
        if h : n < m t then a' ⟨(t, n), h⟩ x • uk (v ⟨(t, n), h⟩) else 0)) (𝓓k.mkQ x)) ∧
      ((∀ t, M t ≤ 1) → ∀ x ∈ 𝓗k,
        HasSum (fun j ↦ 𝓓k.mkQ (a' j x • uk (v j))) (𝓓k.mkQ x)) := by
  intro a'
  have hΦv (j) : Φ (u (v j)) = uk (v j) := hΦW _ (hvW j)
  have hΨv (j) : Ψ (uk (v j)) = u (v j) := hΨW _ (hvW j)
  have ha' (j) (x : H) : a' j x = a j (Ψ x) := rfl
  -- the expansion by blocks
  have hblocks : ∀ x ∈ 𝓗k, HasSum (fun t : ℝ ↦ 𝓓k.mkQ (∑ n ∈ Finset.range r,
      if h : n < m t then a' ⟨(t, n), h⟩ x • uk (v ⟨(t, n), h⟩) else 0)) (𝓓k.mkQ x) := by
    intro x hx
    obtain ⟨Φq, hΦq⟩ := stage_quotientMap 𝓓 𝓓k Φ h𝓓
    have h := Φq.hasSum (hsum (Ψ x) (hΨH x))
    rw [hΦq, hΦΨ x hx] at h
    refine h.congr_fun fun t ↦ ?_
    rw [hΦq]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n < m t
    · simp only [hn, ↓reduceDIte, map_smul, hΦv, ha']
    · simp only [hn, ↓reduceDIte, map_zero]
  refine ⟨fun j x hx ↦ ha𝓓 j _ (h𝓓k x hx), fun j f hf ↦ ?_, fun i j ↦ ?_, fun j ↦ ?_,
    fun j ↦ ?_, hblocks, fun h1 x hx ↦ ?_⟩
  · rw [ha', hΨW f hf, hajet j f hf]
  · rw [ha', hΨv, hbi]
  · calc ‖a' j‖ ≤ ‖a j‖ * ‖Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ |C| * ‖Ψ‖ := mul_le_mul_of_nonneg_right ((haC j).trans (le_abs_self C)) (norm_nonneg _)
      _ ≤ |C| * (‖Φ‖ + ‖Ψ‖) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
          (abs_nonneg C)
  · have hw : 0 ≤ (1 + |j.val.1|) ^ N := by positivity
    calc ‖uk (v j)‖ = ‖Φ (u (v j))‖ := by rw [hΦv]
      _ ≤ ‖Φ‖ * ‖u (v j)‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * (|C| * (1 + |j.val.1|) ^ N) := mul_le_mul_of_nonneg_left
          ((hvC j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hw)) (norm_nonneg _)
      _ = |C| * ‖Φ‖ * (1 + |j.val.1|) ^ N := by ring
      _ ≤ |C| * (‖Φ‖ + ‖Ψ‖) * (1 + |j.val.1|) ^ N := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg C)) hw
  · refine hasSum_jetIndex_of_hasSum_blocks m r hmr (fun t ↦ (hmM t).trans (h1 t))
      (fun j ↦ 𝓓k.mkQ (a' j x • uk (v j))) _ ?_
    refine (hblocks x hx).congr_fun fun t ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n < m t
    · simp only [hn, ↓reduceDIte]
    · simp only [hn, ↓reduceDIte, map_zero]

/-- The trace norm is nonnegative (it bounds the modulus of the trace). -/
private theorem stage_traceNorm_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : nuclearEndomorphisms H) :
    0 ≤ traceNorm T :=
  (norm_nonneg _).trans (norm_hilbertTrace_le T)

/-- Trace-norm convergence of nuclear operators gives convergence of their traces. -/
private theorem stage_tendsto_trace {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter ι}
    (R : nuclearEndomorphisms H) (K : ι → nuclearEndomorphisms H)
    (h : Tendsto (fun i ↦ traceNorm (R - K i)) l (𝓝 0)) :
    Tendsto (fun i ↦ hilbertTrace (K i)) l (𝓝 (hilbertTrace R)) := by
  obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h
  rw [← htr, ← htr, norm_sub_rev, ← map_sub, htr]
  exact norm_hilbertTrace_le _

/-- Clause 4 of the stage, transported from the packet: the kernel `Φ ∘ R ∘ Ψ`. -/
private theorem stage_convolution {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (w wk : ι → H) (𝓗 𝓓 𝓗k 𝓓k : Submodule ℂ H) (Φ Ψ : H →L[ℂ] H)
    (hΦw : ∀ j, Φ (w j) = wk j) (hΨw : ∀ j, Ψ (wk j) = w j)
    (hΦΨ : ∀ x ∈ 𝓗k, Φ (Ψ x) = x) (hΦH : ∀ x, Φ x ∈ 𝓗k) (hΨH : ∀ x, Ψ x ∈ 𝓗)
    (h𝓓 : ∀ x ∈ 𝓓, Φ x ∈ 𝓓k) (h𝓓k : ∀ x ∈ 𝓓k, Ψ x ∈ 𝓓)
    (A : H →L[ℂ] H) (hAk : ∀ x ∈ 𝓗k, A x ∈ 𝓗k) (hΨA : ∀ x ∈ 𝓗k, Ψ (A x) = A (Ψ x))
    (a : ι → StrongDual ℂ H) (Mφ : ι → ℂ)
    (B : ι → StrongDual ℂ H) (R : nuclearEndomorphisms H)
    (hB : ∀ j, ∀ x ∈ 𝓗, B j x = a j (A x))
    (hR : Tendsto (fun I : Finset ι ↦ traceNorm (R - ∑ j ∈ I,
      (⟨(B j).smulRight (w j), smulRight_mem_nuclearEndomorphisms _ _⟩ :
        nuclearEndomorphisms H))) atTop (𝓝 0))
    (hR𝓓 : ∀ x ∈ 𝓓, R.val x = 0)
    (hRA : ∀ x ∈ 𝓗, R.val x - A x ∈ 𝓓) (htr : HasSum Mφ (hilbertTrace R)) :
    ∃ (B' : ι → StrongDual ℂ H) (R' : nuclearEndomorphisms H),
      (∀ j, ∀ x ∈ 𝓗k, B' j x = ((a j).comp Ψ) (A x)) ∧
      Tendsto (fun I : Finset ι ↦ traceNorm (R' - ∑ j ∈ I,
        (⟨(B' j).smulRight (wk j), smulRight_mem_nuclearEndomorphisms _ _⟩ :
          nuclearEndomorphisms H))) atTop (𝓝 0) ∧
      (∀ x, R'.val x ∈ 𝓗k) ∧ (∀ x ∈ 𝓓k, R'.val x = 0) ∧
      (∀ x ∈ 𝓗k, R'.val x - A x ∈ 𝓓k) ∧
      HasSum Mφ (hilbertTrace R') := by
  let RΨ : nuclearEndomorphisms H := ⟨R.val * Ψ, mul_mem_nuclearEndomorphisms_right Ψ R⟩
  let R' : nuclearEndomorphisms H := ⟨Φ * RΨ.val, mul_mem_nuclearEndomorphisms_left Φ RΨ⟩
  have hR' (x : H) : R'.val x = Φ (R.val (Ψ x)) := rfl
  let B' : ι → StrongDual ℂ H := fun j ↦ (B j).comp Ψ
  let K : Finset ι → nuclearEndomorphisms H := fun I ↦ ∑ j ∈ I,
    (⟨(B j).smulRight (w j), smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms H)
  let K' : Finset ι → nuclearEndomorphisms H := fun I ↦ ∑ j ∈ I,
    (⟨(B' j).smulRight (wk j), smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms H)
  -- the stage kernels are the packet kernels conjugated by `Φ` and `Ψ`
  have hconj (I : Finset ι) : R' - K' I = ⟨Φ * (⟨(R - K I).val * Ψ,
      mul_mem_nuclearEndomorphisms_right Ψ (R - K I)⟩ : nuclearEndomorphisms H).val,
      mul_mem_nuclearEndomorphisms_left Φ _⟩ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    simp only [hR', K, K', B', Submodule.coe_sub, Submodule.coe_sum, sub_apply,
      mul_apply_eq_comp, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, map_sub, map_sum, map_smul, hΦw]
  have hnorm (I : Finset ι) :
      traceNorm (R' - K' I) ≤ ‖Φ‖ * (‖Ψ‖ * traceNorm (R - K I)) := by
    rw [hconj]
    exact (traceNorm_mul_left_le Φ _).trans (mul_le_mul_of_nonneg_left
      (traceNorm_mul_right_le Ψ (R - K I)) (norm_nonneg _))
  have hR'lim : Tendsto (fun I ↦ traceNorm (R' - K' I)) atTop (𝓝 0) := by
    refine squeeze_zero (fun I ↦ stage_traceNorm_nonneg _) hnorm ?_
    simpa only [mul_zero] using (hR.const_mul ‖Ψ‖).const_mul ‖Φ‖
  -- equal traces
  have htrK (I : Finset ι) : hilbertTrace (K' I) = hilbertTrace (K I) := by
    obtain ⟨tr, htr⟩ := hilbertTrace_linear (H := H)
    simp only [K, K', ← htr, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [htr, htr, hilbertTrace_smulRight, hilbertTrace_smulRight, ContinuousLinearMap.comp_apply,
      hΨw]
  have htrace : hilbertTrace R' = hilbertTrace R := by
    have h1 := stage_tendsto_trace R' K' hR'lim
    have h2 := stage_tendsto_trace R K hR
    simp only [htrK] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨B', R', fun j x hx ↦ ?_, hR'lim, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · change B j (Ψ x) = a j (Ψ (A x))
    rw [hB j _ (hΨH x), hΨA x hx]
  · rw [hR']
    exact hΦH _
  · rw [hR', hR𝓓 _ (h𝓓k x hx), map_zero]
  · have hA : A x = Φ (A (Ψ x)) := by rw [← hΨA x hx, hΦΨ _ (hAk x hx)]
    rw [hR', hA, ← map_sub]
    exact h𝓓 _ (hRA _ (hΨH x))
  · rw [htrace]
    exact htr

open Classical in
/-- The stage from the packet: clauses 1–4 of `primaryDivisorialAbsolutePW_stageBasis` for one
box and one strip, from those of the packet and the transport. -/
private theorem stage_assemble {E H 𝒯 : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m M : ℝ → ℕ) (r : ℕ) (hmr : ∀ t, m t ≤ r) (hmM : ∀ t, m t ≤ M t)
    (W : Submodule ℂ E) (u uk : E →ₗ[ℂ] H) (v : {j : ℝ × ℕ // j.2 < m j.1} → E)
    (hvW : ∀ j, v j ∈ W) (jet : {j : ℝ × ℕ // j.2 < m j.1} → E → ℂ)
    (𝓗 𝓓 𝓗k 𝓓k : Submodule ℂ H) (Pφ : 𝒯 → Prop) (A : 𝒯 → H →L[ℂ] H)
    (Mφ : 𝒯 → {j : ℝ × ℕ // j.2 < m j.1} → ℂ)
    (hpack : ∃ (a : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H) (C : ℝ) (N : ℕ),
      (∀ j, ∀ x ∈ 𝓓, a j x = 0) ∧
      (∀ j f, f ∈ W → a j (u f) = jet j f) ∧
      (∀ i j, a i (u (v j)) = if i = j then 1 else 0) ∧
      (∀ j, ‖a j‖ ≤ C) ∧ (∀ j, ‖u (v j)‖ ≤ C * (1 + |j.val.1|) ^ N) ∧
      (∀ x ∈ 𝓗, HasSum (fun t : ℝ ↦ 𝓓.mkQ (∑ n ∈ Finset.range r,
        if h : n < m t then a ⟨(t, n), h⟩ x • u (v ⟨(t, n), h⟩) else 0)) (𝓓.mkQ x)) ∧
      (∀ x ∈ 𝓗, (∀ j, a j x = 0) → x ∈ 𝓓))
    (hconv : ∀ (a : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H) (C : ℝ) (N : ℕ),
      (∀ j, ∀ x ∈ 𝓓, a j x = 0) →
      (∀ j f, f ∈ W → a j (u f) = jet j f) →
      (∀ i j, a i (u (v j)) = if i = j then 1 else 0) →
      (∀ j, ‖a j‖ ≤ C) → (∀ j, ‖u (v j)‖ ≤ C * (1 + |j.val.1|) ^ N) →
      (∀ x ∈ 𝓗, (∀ j, a j x = 0) → x ∈ 𝓓) →
      ∀ φ : 𝒯, Pφ φ → ∃ (B : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H)
        (R : nuclearEndomorphisms H),
        (∀ j, ∀ x ∈ 𝓗, B j x = a j (A φ x)) ∧
        Tendsto (fun I : Finset {j : ℝ × ℕ // j.2 < m j.1} ↦ traceNorm (R - ∑ j ∈ I,
          (⟨(B j).smulRight (u (v j)), smulRight_mem_nuclearEndomorphisms _ _⟩ :
            nuclearEndomorphisms H))) atTop (𝓝 0) ∧
        (∀ x, R.val x ∈ 𝓗) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
        (∀ x ∈ 𝓗, A φ x ∈ 𝓗) ∧
        (∀ x ∈ 𝓗, R.val x - A φ x ∈ 𝓓) ∧
        HasSum (Mφ φ) (hilbertTrace R))
    (htrans : ∃ Φ Ψ : H →L[ℂ] H,
      (∀ f ∈ W, Φ (u f) = uk f) ∧ (∀ f ∈ W, Ψ (uk f) = u f) ∧
      (∀ x ∈ 𝓗, Ψ (Φ x) = x) ∧ (∀ x ∈ 𝓗k, Φ (Ψ x) = x) ∧
      (∀ x, Φ x ∈ 𝓗k) ∧ (∀ x, Ψ x ∈ 𝓗) ∧
      (∀ x ∈ 𝓓, Φ x ∈ 𝓓k) ∧ (∀ x ∈ 𝓓k, Ψ x ∈ 𝓓) ∧
      ∀ φ : 𝒯, Pφ φ →
        (∀ x ∈ 𝓗k, A φ x ∈ 𝓗k) ∧ ∀ x ∈ 𝓗k, Ψ (A φ x) = A φ (Ψ x)) :
    ∃ (a : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H) (C : ℝ) (N : ℕ),
      (∀ j, ∀ x ∈ 𝓓k, a j x = 0) ∧
      (∀ j f, f ∈ W → a j (uk f) = jet j f) ∧
      (∀ i j, a i (uk (v j)) = if i = j then 1 else 0) ∧
      (∀ j, ‖a j‖ ≤ C) ∧ (∀ j, ‖uk (v j)‖ ≤ C * (1 + |j.val.1|) ^ N) ∧
      (∀ x ∈ 𝓗k, HasSum (fun t : ℝ ↦ 𝓓k.mkQ (∑ n ∈ Finset.range r,
        if h : n < m t then a ⟨(t, n), h⟩ x • uk (v ⟨(t, n), h⟩) else 0)) (𝓓k.mkQ x)) ∧
      ((∀ t, M t ≤ 1) → ∀ x ∈ 𝓗k,
        HasSum (fun j ↦ 𝓓k.mkQ (a j x • uk (v j))) (𝓓k.mkQ x)) ∧
      ∀ φ : 𝒯, Pφ φ → ∃ (B : {j : ℝ × ℕ // j.2 < m j.1} → StrongDual ℂ H)
        (R : nuclearEndomorphisms H),
        (∀ j, ∀ x ∈ 𝓗k, B j x = a j (A φ x)) ∧
        Tendsto (fun I : Finset {j : ℝ × ℕ // j.2 < m j.1} ↦ traceNorm (R - ∑ j ∈ I,
          (⟨(B j).smulRight (uk (v j)), smulRight_mem_nuclearEndomorphisms _ _⟩ :
            nuclearEndomorphisms H))) atTop (𝓝 0) ∧
        (∀ x, R.val x ∈ 𝓗k) ∧ (∀ x ∈ 𝓓k, R.val x = 0) ∧
        (∀ x ∈ 𝓗k, R.val x - A φ x ∈ 𝓓k) ∧
        HasSum (Mφ φ) (hilbertTrace R) := by
  obtain ⟨a, C, N, ha𝓓, hajet, hbi, haC, hvC, hsum, htot⟩ := hpack
  obtain ⟨Φ, Ψ, hΦW, hΨW, -, hΦΨ, hΦH, hΨH, h𝓓, h𝓓k, hA⟩ := htrans
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := stage_coordinates m M r hmr hmM W u uk v hvW jet
    𝓗 𝓓 𝓗k 𝓓k Φ Ψ hΦW hΨW hΦΨ hΨH h𝓓 h𝓓k a C N ha𝓓 hajet hbi haC hvC hsum
  refine ⟨fun j ↦ (a j).comp Ψ, |C| * (‖Φ‖ + ‖Ψ‖), N, c1, c2, c3, c4, c5, c6, c7,
    fun φ hφ ↦ ?_⟩
  obtain ⟨B, R, hB, hR, -, hR𝓓, -, hRA, htr⟩ :=
    hconv a C N ha𝓓 hajet hbi haC hvC htot φ hφ
  exact stage_convolution (fun j ↦ u (v j)) (fun j ↦ uk (v j)) 𝓗 𝓓 𝓗k 𝓓k Φ Ψ
    (fun j ↦ hΦW _ (hvW j)) (fun j ↦ hΨW _ (hvW j)) hΦΨ hΦH hΨH h𝓓 h𝓓k (A φ)
    (hA φ hφ).1 (hA φ hφ).2 a (Mφ φ) B R hB hR hR𝓓 hRA htr

open Classical in
/-- Paper: (11.3.1.3)–(11.3.1.4), p. 494, and (11.2.2.12), p. 491, as used on p. 496.
At every stage `k` there are a Fourier box `X₀` and polar tests `v j` in that box, one for each
admitted orbital jet `j` of the packet of the `k`th prime, such that on every larger box `X`
and every half-twisted strip:

1. the undepleted orbital jets are coordinates `a j` on the completed stage quotient
   `𝓗 / 𝓓` (they vanish on `𝓓`), biorthogonal to the classes of the depleted lifts;
2. every element of the closed stage `𝓗` is, modulo `𝓓`, the unconditional sum over the
   ordinates of its jet blocks; when every mode of the packet is simple this says that the
   classes of the lifts are an unconditional Schauder basis of `𝓗 / 𝓓`;
3. the coordinates are uniformly bounded and the lifts grow at most polynomially in the
   ordinate;
4. for every test `φ` supported at norms `≥ 1`, the finite-rank kernels
   `∑ (a j ∘ A(φ)) ⊗ v j` of (11.2.2.12) converge in trace norm on the strip space to an
   operator that maps into `𝓗`, kills `𝓓`, induces the convolution by `φ` on `𝓗 / 𝓓` and has
   trace `∑_j M_φ(i t_j - 1/2)`.

Reconstruction: the paper omits this ("we are going to omit all of this"). `𝓗` is the strip
closure of the stage-`k` images of the box tests and `𝓓` that of the smooth next-stage
denominator of `primaryDivisorialAbsolutePW_quotient_bounds`; `𝓗 / 𝓓` is the completion of the
quotient seminorm there.
Deviation: at a repeated mode the expansion is by blocks and the operator of (4) is the
triangular one of (11.2.2.12), not the diagonal `∑ d_φ(t_j) a_j ⊗ v_j`: the convolution is not
diagonalizable on a block. The constants depend on `k`. -/
theorem primaryDivisorialAbsolutePW_stageBasis (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ) {d : ℝ}
    (hcard : 2 * ((above(primaryDivisorialPrime (F := F) S k)).card : ℝ) ≤ d) :
    let ω := χ.comp res
    let p := primaryDivisorialPrime (F := F) S k
    let T := primaryDivisorialPlaces F S k
    let J := OrbitalJetIndex χ above(p) d
    ∃ X₀ > (0 : ℝ), ∃ v : J → primaryDivisorialAbsolutePWTests (F := F) S X₀,
      (∀ i j : J, (∫ g, homogeneousAdelicTheta ω (v j).val.val g *
          spectralZeroJet χ 0 i.val.1 i.val.2 g ∂μ𝔽) = if i = j then 1 else 0) ∧
      ∀ {X α s : ℝ}, X₀ ≤ X → ∀ (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s)),
        (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
          modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) →
        let W := primaryDivisorialAbsolutePWTests (F := F) S X
        let uk : P₀ →ₗ[ℂ] Strip(α, s) := u.comp (adelePolarPrincipalValue T)
        let D' : Submodule ℂ P₀ := W ⊓
          (divisorialThetaStage ω (primaryDivisorialPlaces F S (k + 1))).comap
            (divisorialThetaRepresentative ω T)
        let 𝓗 : Submodule ℂ Strip(α, s) := (W.map uk).topologicalClosure
        let 𝓓 : Submodule ℂ Strip(α, s) := (D'.map uk).topologicalClosure
        ∃ (a : J → StrongDual ℂ Strip(α, s)) (C : ℝ) (N : ℕ),
          -- (1) coordinates on the quotient, given by the undepleted jets
          (∀ j, ∀ x ∈ 𝓓, a j x = 0) ∧
          (∀ (j : J) (f : P₀), f ∈ W → a j (uk f) =
            ∫ g, homogeneousAdelicTheta ω f.val g * spectralZeroJet χ 0 j.val.1 j.val.2 g ∂μ𝔽) ∧
          (∀ i j : J, a i (uk (v j).val) = if i = j then 1 else 0) ∧
          -- (3) costs
          (∀ j, ‖a j‖ ≤ C) ∧ (∀ j : J, ‖uk (v j).val‖ ≤ C * (1 + |j.val.1|) ^ N) ∧
          -- (2) unconditional expansion by blocks in `𝓗 / 𝓓`
          (∀ x ∈ 𝓗, HasSum (fun t : ℝ ↦ 𝓓.mkQ (∑ n ∈ Finset.range (above(p)).card,
            if h : n < spectralBoundaryMultiplicity d
                (orbitalEulerMultiplicity χ above(p) ((t : ℂ) * Complex.I)) then
              a ⟨(t, n), h⟩ x • uk (v ⟨(t, n), h⟩).val else 0)) (𝓓.mkQ x)) ∧
          -- (2') simple modes: an unconditional Schauder basis
          ((∀ t : ℝ, orbitalEulerMultiplicity χ above(p) ((t : ℂ) * Complex.I) ≤ 1) →
            ∀ x ∈ 𝓗, HasSum (fun j : J ↦ 𝓓.mkQ (a j x • uk (v j).val)) (𝓓.mkQ x)) ∧
          -- (4) the nuclear expansion of the convolution
          ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)} →
            ∃ (B : J → StrongDual ℂ Strip(α, s)) (R : nuclearEndomorphisms Strip(α, s)),
              (∀ j, ∀ x ∈ 𝓗, B j x = a j (conv(hα, hs, φ) x)) ∧
              Tendsto (fun I : Finset J ↦ traceNorm (R - ∑ j ∈ I,
                (⟨(B j).smulRight (uk (v j).val), smulRight_mem_nuclearEndomorphisms _ _⟩ :
                  nuclearEndomorphisms Strip(α, s)))) atTop (𝓝 0) ∧
              (∀ x, R.val x ∈ 𝓗) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
              (∀ x ∈ 𝓗, R.val x - conv(hα, hs, φ) x ∈ 𝓓) ∧
              HasSum (fun j : J ↦ nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2))
                (hilbertTrace R) := by
  have hpS := primaryDivisorialPrime_under_ne (F := F) S k
  have hχ := primaryDivisorialPrime_unramified S χ hω k
  have hC6 := primaryDivisorialAbsolutePW_packetBasis S hPic χ hω
    (primaryDivisorialPrime (F := F) S k) hpS hχ hcard
  obtain ⟨X₀, hX₀, v, hbi, hC6⟩ := hC6
  refine ⟨X₀, hX₀, v, hbi, ?_⟩
  intro X α s hX hα hs u hu
  have hXpos : 0 < X := hX₀.trans_le hX
  exact stage_assemble
    (fun t : ℝ ↦ spectralBoundaryMultiplicity d (orbitalEulerMultiplicity χ
      above(primaryDivisorialPrime (F := F) S k) ((t : ℂ) * Complex.I)))
    (fun t : ℝ ↦ orbitalEulerMultiplicity χ
      above(primaryDivisorialPrime (F := F) S k) ((t : ℂ) * Complex.I))
    (above(primaryDivisorialPrime (F := F) S k)).card
    (fun t ↦ stage_mult_le_card χ _ d _) (fun t ↦ min_le_left _ _)
    (primaryDivisorialAbsolutePWTests (F := F) S X) u
    (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))
    (fun j ↦ (v j).val) (fun j ↦ primaryDivisorialAbsolutePWTests_mono S hX (v j).property)
    (fun j f ↦ jet(χ, j.val.1, j.val.2, f))
    ((primaryDivisorialAbsolutePWTests (F := F) S X).map u).topologicalClosure
    ((primaryDivisorialAbsolutePWTests (F := F) S X ⊓
      Den(χ, primaryDivisorialPrime (F := F) S k)).map u).topologicalClosure
    ((primaryDivisorialAbsolutePWTests (F := F) S X).map
      (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))).topologicalClosure
    ((primaryDivisorialAbsolutePWTests (F := F) S X ⊓
      (divisorialThetaStage (χ.comp res) (primaryDivisorialPlaces F S (k + 1))).comap
        (divisorialThetaRepresentative (χ.comp res) (primaryDivisorialPlaces F S k))).map
      (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))).topologicalClosure
    (fun φ : 𝒟 ↦ tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)})
    (fun φ : 𝒟 ↦ (conv(hα, hs, φ) : Strip(α, s) →L[ℂ] Strip(α, s)))
    (fun (φ : 𝒟) j ↦ nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2))
    (hC6 hX hα hs u hu)
    (fun a C N h1 h2 h3 h4 h5 h7 ↦ primaryDivisorialAbsolutePW_packetConvolution S hPic χ hω
      (primaryDivisorialPrime (F := F) S k) hpS hχ hcard hXpos hα hs u hu
      (fun j ↦ (v j).val) (fun j ↦ primaryDivisorialAbsolutePWTests_mono S hX (v j).property)
      a C N h1 h2 h3 h4 h5 h7)
    (And.right (primaryDivisorialAbsolutePW_stageTransport S hPic χ hω k hXpos hα hs u hu))

/-- The trace-norm expansion and trace on a packet transport to its stage through
bounded maps which intertwine the convolution and are inverse on the stage. -/
alias stageNuclearExpansion_of_packetTransport := stage_convolution

end RiemannMasullo
