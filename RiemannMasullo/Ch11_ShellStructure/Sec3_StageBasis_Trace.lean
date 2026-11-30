module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box
import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Trace
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis
import RiemannMasullo.Ch11_ShellStructure.Sec3_StageBasis_Division

/-! # Simple modes and the Poisson trace of the stage `k`

Masullo, Theorem 11.3.2.1 and (11.3.2.4)–(11.3.2.5), pp. 495–496.

* `orbitalJetIndex_countable`: the admitted jets are countable (`orbitalJetIndex_summable`).
* `orbitalJetIndex_hasSum_zeros`: a sum over the admitted jets of an unramified packet with
  `2 |above p| ≤ d` regroups as the sum over the zeros of the reciprocal Euler product, counted
  with multiplicity: extend by zero to pairs `(t, n)`, sum each ordinate, and pass from
  ordinates to zeros, which lie on the zero line.
* `primaryDivisorialAbsolutePW_stageTrace_eq_poisson`: `d = 2 |above p|`; the kernels of clause 4
  of `primaryDivisorialAbsolutePW_stageBasis` along an exhausting sequence of finite sets of jets
  are finite-rank approximants; the trace `∑_j M_φ(i t_j - 1/2)` regroups over the zeros and is
  the Poisson side by `orbitalEulerSum_eq_poisson`.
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

/-! ## Simple modes and the Poisson trace -/

/-- Paper: Theorem 11.2.0.2, p. 485. The admitted jets of a finite set of places are
countable.
Reconstruction: a summable family of positive reals has countable support
(`orbitalJetIndex_summable`). -/
theorem orbitalJetIndex_countable (χ : PontryaginDual C𝔽) (T : Finset V) (d : ℝ) :
    Countable (OrbitalJetIndex χ T d) := by
  have hc := (orbitalJetIndex_summable χ T d).countable_support
  have hsupp : Function.support (fun j : OrbitalJetIndex χ T d ↦ ((1 + |j.val.1|) ^ 2)⁻¹) =
      Set.univ := by
    ext j
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    positivity
  rw [hsupp] at hc
  exact Set.countable_univ_iff.mp hc

/-- A positive multiplicity is a zero of the reciprocal Euler product. -/
private theorem trace_zero_of_mult_pos (χ : PontryaginDual C𝔽) (T : Finset V) {z : ℂ}
    (h : 0 < orbitalEulerMultiplicity χ T z) : reciprocalPartialHeckeEulerProduct χ T z = 0 := by
  classical
  rw [orbitalEulerMultiplicity_eq_card, Finset.card_pos] at h
  obtain ⟨v, hv⟩ := h
  rw [Finset.mem_filter] at hv
  change (∏ v ∈ T, (finiteHeckeEulerFactor χ v z)⁻¹) = 0
  exact Finset.prod_eq_zero hv.1 hv.2

/-- Paper: Theorem 11.2.0.2(1), p. 485, and (11.3.2.5), p. 496. A sum over the admitted jets
of an unramified packet with `2 |above p| ≤ d` regroups as the sum over the zeros of the
reciprocal Euler product, each counted with its multiplicity.
Reconstruction: every zero lies on the zero line (`orbitalEulerZero_re_eq_zero`) and its
admitted orders are all orders below the multiplicity; `HasSum.sigma`. -/
theorem orbitalJetIndex_hasSum_zeros (χ : PontryaginDual C𝔽) (p : HeightOneSpectrum (𝓞 ℚ))
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d) (G : ℂ → ℂ) {a : ℂ}
    (h : HasSum (fun j : OrbitalJetIndex χ above(p) d ↦ G ((j.val.1 : ℂ) * Complex.I)) a) :
    HasSum (fun z : {z : ℂ // reciprocalPartialHeckeEulerProduct χ above(p) z = 0} ↦
      (orbitalEulerMultiplicity χ above(p) z.val : ℂ) * G z.val) a := by
  classical
  let mult : ℂ → ℕ := orbitalEulerMultiplicity χ above(p)
  let m : ℝ → ℕ := fun t ↦ spectralBoundaryMultiplicity d (mult ((t : ℂ) * Complex.I))
  have hm (t : ℝ) : m t = mult ((t : ℂ) * Complex.I) := by
    refine spectralBoundaryMultiplicity_eq_of_card ?_ hcard
    change orbitalEulerMultiplicity χ above(p) _ ≤ _
    rw [orbitalEulerMultiplicity_eq_card]
    exact Finset.card_filter_le _ _
  have hline {z : ℂ} (hz : reciprocalPartialHeckeEulerProduct χ above(p) z = 0) :
      ((z.im : ℝ) : ℂ) * Complex.I = z := by
    have hre := orbitalEulerZero_re_eq_zero χ above(p) hχ hz
    apply Complex.ext <;> simp [hre]
  -- from the jets to the pairs `(t, n)`
  let s : Set (ℝ × ℕ) := {j | j.2 < m j.1}
  let f : ℝ × ℕ → ℂ := fun j ↦ G ((j.1 : ℂ) * Complex.I)
  have h' : HasSum (f ∘ ((↑) : s → ℝ × ℕ)) a := h
  have h1 : HasSum (s.indicator f) a := hasSum_subtype_iff_indicator.mp h'
  -- sum each ordinate
  let g : ℝ → ℂ := fun t ↦ (m t : ℂ) * G ((t : ℂ) * Complex.I)
  have h2 : HasSum g a := by
    refine h1.prod_fiberwise fun t ↦ ?_
    have hfin : ∀ n ∉ Finset.range (m t), s.indicator f (t, n) = 0 := by
      intro n hn
      refine Set.indicator_of_notMem ?_ _
      exact fun h' ↦ hn (Finset.mem_range.mpr h')
    have hs : HasSum (fun n ↦ s.indicator f (t, n))
        (∑ n ∈ Finset.range (m t), s.indicator f (t, n)) := hasSum_sum_of_ne_finset_zero hfin
    have hval : ∑ n ∈ Finset.range (m t), s.indicator f (t, n) = g t := by
      rw [Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem
        (show (t, n) ∈ s from Finset.mem_range.mp hn) f]
      simp [g, f, Finset.sum_const, Finset.card_range]
    rwa [hval] at hs
  -- from the ordinates to the zeros
  let ι : {z : ℂ // reciprocalPartialHeckeEulerProduct χ above(p) z = 0} → ℝ := fun z ↦ z.val.im
  have hι : Injective ι := by
    intro z w (hzw : z.val.im = w.val.im)
    apply Subtype.ext
    rw [← hline z.property, ← hline w.property, hzw]
  have hzero (t : ℝ) (ht : t ∉ Set.range ι) : g t = 0 := by
    have h0 : m t = 0 := by
      rw [hm]
      by_contra hpos
      refine ht ⟨⟨_, trace_zero_of_mult_pos χ above(p) (Nat.pos_of_ne_zero hpos)⟩, ?_⟩
      simp [ι]
    simp [g, h0]
  have h3 := (hι.hasSum_iff hzero).mpr h2
  refine h3.congr_fun fun z ↦ ?_
  change (mult z.val : ℂ) * G z.val = (m z.val.im : ℂ) * G ((z.val.im : ℂ) * Complex.I)
  rw [hm, hline z.property]

/-- The data of clause 4 of the stage give a sequence of finite-rank operators converging in
trace norm, with the trace of the limit fixed by the sum of the diagonal terms. -/
private theorem trace_assemble {H J 𝒯 : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Countable J]
    (a : J → StrongDual ℂ H) (wk : J → H) (𝓗 𝓓 : Submodule ℂ H) (Pφ : 𝒯 → Prop)
    (A : 𝒯 → H →L[ℂ] H) (Mφ : 𝒯 → J → ℂ) (Pois : 𝒯 → ℂ)
    (hpois : ∀ φ, ∀ c : ℂ, HasSum (Mφ φ) c → c = Pois φ)
    (h4 : ∀ φ : 𝒯, Pφ φ → ∃ (B : J → StrongDual ℂ H) (R : nuclearEndomorphisms H),
      (∀ j, ∀ x ∈ 𝓗, B j x = a j (A φ x)) ∧
      Tendsto (fun I : Finset J ↦ traceNorm (R - ∑ j ∈ I,
        (⟨(B j).smulRight (wk j), smulRight_mem_nuclearEndomorphisms _ _⟩ :
          nuclearEndomorphisms H))) atTop (𝓝 0) ∧
      (∀ x, R.val x ∈ 𝓗) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
      (∀ x ∈ 𝓗, R.val x - A φ x ∈ 𝓓) ∧
      HasSum (Mφ φ) (hilbertTrace R)) :
    ∀ φ : 𝒯, Pφ φ → ∃ (K : ℕ → nuclearEndomorphisms H) (R : nuclearEndomorphisms H),
      (∀ n, FiniteDimensional ℂ (LinearMap.range (K n).val.toLinearMap)) ∧
      Tendsto (fun n ↦ traceNorm (R - K n)) atTop (𝓝 0) ∧
      (∀ x, R.val x ∈ 𝓗) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
      (∀ x ∈ 𝓗, R.val x - A φ x ∈ 𝓓) ∧
      hilbertTrace R = Pois φ := by
  classical
  intro φ hφ
  obtain ⟨B, R, -, hR, hRH, hR𝓓, hRA, htr⟩ := h4 φ hφ
  -- an exhausting increasing sequence of finite sets of jets
  obtain ⟨I, hImono, hIcov⟩ : ∃ I : ℕ → Finset J, Monotone I ∧ ∀ j, ∃ n, j ∈ I n := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ le_rfl, fun j ↦ (IsEmpty.false j).elim⟩
    · obtain ⟨e, he⟩ := exists_surjective_nat J
      refine ⟨fun n ↦ (Finset.range n).image e, fun k n hkn ↦
        Finset.image_subset_image (Finset.range_subset_range.mpr hkn), fun j ↦ ?_⟩
      obtain ⟨k, rfl⟩ := he j
      exact ⟨k + 1, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩
  have hI : Tendsto I atTop atTop := tendsto_atTop_finset_of_monotone hImono hIcov
  let K : ℕ → nuclearEndomorphisms H := fun n ↦ ∑ j ∈ I n,
    (⟨(B j).smulRight (wk j), smulRight_mem_nuclearEndomorphisms _ _⟩ : nuclearEndomorphisms H)
  refine ⟨K, R, fun n ↦ ?_, hR.comp hI, hRH, hR𝓓, hRA, hpois φ _ htr⟩
  -- each `K n` has range in the span of finitely many lifts
  have hle : LinearMap.range (K n).val.toLinearMap ≤
      Submodule.span ℂ (((I n).image wk : Finset H) : Set H) := by
    rintro _ ⟨x, rfl⟩
    have hx : (K n).val.toLinearMap x = ∑ j ∈ I n, B j x • wk j := by
      simp only [K, ContinuousLinearMap.coe_coe, Submodule.coe_sum, sum_apply,
        ContinuousLinearMap.smulRight_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem wk hj)))
  exact Submodule.finiteDimensional_of_le hle

/-- The spectral side of one packet is its Poisson side. -/
private theorem trace_poisson (χ : PontryaginDual C𝔽) (φ : 𝒟) (p : HeightOneSpectrum (𝓞 ℚ))
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    (π : ∀ v : V, (v.adicCompletion F)ˣ)
    (hπ : ∀ v ∈ above(p), Valued.v.IsUniformizer (π v : v.adicCompletion F))
    {d : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d) (c : ℂ)
    (h : HasSum (fun j : OrbitalJetIndex χ above(p) d ↦
      nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2)) c) :
    c = ∑ v ∈ above(p), ∑' n : ℤ, orbitalPlacePoissonTerm χ φ v (π v) n :=
  (orbitalJetIndex_hasSum_zeros χ p hχ hcard (fun z ↦ nuclearityTestMellin χ φ (z - 1 / 2))
    h).unique (orbitalEulerSum_eq_poisson χ φ p hχ π hπ)

open Classical in
/-- Paper: Theorem 11.3.2.1 and (11.3.2.4)–(11.3.2.5), pp. 495–496. The statement that p. 496
takes from the omitted step, in the fixed-box form: on the completed stage-`k` quotient of
every sufficiently large Fourier box, the convolution by a test supported at norms `≥ 1` is
induced by a nuclear operator of the strip space that is a trace-norm limit of finite-rank
operators, "the limit of the finite rank kernels from (11.2.2.12)", and its trace is the
Poisson side of (11.3.2.1) for the places over the `k`th prime, which is (11.3.2.5).
Deviation: the printed left side of (11.3.2.1), an integral of the geometric kernel against
the weight (11.3.2.2), is refuted (`Printed.orbitalTracesOnPaleyWienerLevels_false`); here the
left side is the trace of the fixed-box stage operator. The identification of that operator
with a geometric shell is not asserted.
This is derived from `primaryDivisorialAbsolutePW_stageBasis` and `orbitalEulerSum_eq_poisson`. -/
theorem primaryDivisorialAbsolutePW_stageTrace_eq_poisson (S : Finset V)
    (hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F))) (χ : PontryaginDual C𝔽)
    (hω : NormOneCharacterUnramifiedOutside (χ.comp res) S) (k : ℕ)
    (π : ∀ v : V, (v.adicCompletion F)ˣ)
    (hπ : ∀ v ∈ above(primaryDivisorialPrime (F := F) S k),
      Valued.v.IsUniformizer (π v : v.adicCompletion F)) :
    let ω := χ.comp res
    let p := primaryDivisorialPrime (F := F) S k
    let T := primaryDivisorialPlaces F S k
    ∃ X₀ > (0 : ℝ), ∀ {X α s : ℝ}, X₀ ≤ X →
      ∀ (hα : 0 ≤ α) (hs : 0 ≤ s) (u : P₀ →ₗ[ℂ] Strip(α, s)),
        (∀ b, (u b : C𝔽 → ℂ) =ᵐ[μ𝔽]
          modulationWeight m𝔽 (1/2) (homogeneousAdelicTheta ω b.val)) →
        let W := primaryDivisorialAbsolutePWTests (F := F) S X
        let uk : P₀ →ₗ[ℂ] Strip(α, s) := u.comp (adelePolarPrincipalValue T)
        let D' : Submodule ℂ P₀ := W ⊓
          (divisorialThetaStage ω (primaryDivisorialPlaces F S (k + 1))).comap
            (divisorialThetaRepresentative ω T)
        let 𝓗 : Submodule ℂ Strip(α, s) := (W.map uk).topologicalClosure
        let 𝓓 : Submodule ℂ Strip(α, s) := (D'.map uk).topologicalClosure
        ∀ φ : 𝒟, tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)} →
          ∃ (K : ℕ → nuclearEndomorphisms Strip(α, s)) (R : nuclearEndomorphisms Strip(α, s)),
            (∀ n, FiniteDimensional ℂ (LinearMap.range (K n).val.toLinearMap)) ∧
            Tendsto (fun n ↦ traceNorm (R - K n)) atTop (𝓝 0) ∧
            (∀ x, R.val x ∈ 𝓗) ∧ (∀ x ∈ 𝓓, R.val x = 0) ∧
            (∀ x ∈ 𝓗, R.val x - conv(hα, hs, φ) x ∈ 𝓓) ∧
            hilbertTrace R = ∑ v ∈ above(p), ∑' n : ℤ, orbitalPlacePoissonTerm χ φ v (π v) n := by
  have hχ := primaryDivisorialPrime_unramified S χ hω k
  have hcard : 2 * ((above(primaryDivisorialPrime (F := F) S k)).card : ℝ) ≤
      2 * ((above(primaryDivisorialPrime (F := F) S k)).card : ℝ) := le_rfl
  have hB := primaryDivisorialAbsolutePW_stageBasis S hPic χ hω k hcard
  obtain ⟨X₀, hX₀, v, -, hB⟩ := hB
  refine ⟨X₀, hX₀, ?_⟩
  intro X α s hX hα hs u hu
  have : Countable (OrbitalJetIndex χ above(primaryDivisorialPrime (F := F) S k)
      (2 * ((above(primaryDivisorialPrime (F := F) S k)).card : ℝ))) :=
    orbitalJetIndex_countable χ _ _
  exact trace_assemble (Exists.choose (hB hX hα hs u hu))
    (fun j ↦ u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)) (v j).val)
    ((primaryDivisorialAbsolutePWTests (F := F) S X).map
      (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))).topologicalClosure
    ((primaryDivisorialAbsolutePWTests (F := F) S X ⊓
      (divisorialThetaStage (χ.comp res) (primaryDivisorialPlaces F S (k + 1))).comap
        (divisorialThetaRepresentative (χ.comp res) (primaryDivisorialPlaces F S k))).map
      (u.comp (adelePolarPrincipalValue (primaryDivisorialPlaces F S k)))).topologicalClosure
    (fun φ : 𝒟 ↦ tsupport φ.val ⊆ {g : C𝔽 | 1 ≤ ((ideleClassNorm F g).val : ℝ)})
    (fun φ : 𝒟 ↦ (conv(hα, hs, φ) : Strip(α, s) →L[ℂ] Strip(α, s)))
    (fun (φ : 𝒟) j ↦ nuclearityTestMellin χ φ ((j.val.1 : ℂ) * Complex.I - 1 / 2))
    (fun φ : 𝒟 ↦ ∑ v ∈ above(primaryDivisorialPrime (F := F) S k),
      ∑' n : ℤ, orbitalPlacePoissonTerm χ φ v (π v) n)
    (fun φ c hc ↦ trace_poisson χ φ _ hχ π hπ hcard c hc)
    (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec
      (hB hX hα hs u hu)))).2.2.2.2.2.2.2

end RiemannMasullo
