module

public import RiemannMasullo.Ch12_TraceGeometric.Sec4_FiniteAngularDecomposition
public import RiemannMasullo.Ch12_TraceGeometric.Sec4_CofinalTraceLimitUnconditional
import RiemannMasullo.Ch03_IdelicZeta.Sec3

/-!
# Theorem 12.4.1.1 for every compact test over a field of degree one

Over a number field of degree one, Theorem 12.4.1.1 (#7354) holds for every compactly supported
Bruhat test, with no hypothesis on the angular types of the test, in the form of the multi-type
theorem of #7937 in `Sec4_CofinalTraceLimitUnconditional`. Two ingredients are assembled:

* `exists_sLocalTrace_finiteAngularDecomposition_of_lift` (#7973): in degree one the kernel of the
  restriction to the norm-one quotient is open, so a test, its S-local restriction and any chosen
  lift split into finitely many components of pairwise distinct angular types;
* the multi-type theorem of #7937, applied to these components.

The only further step is finite linearity of the sharp orbital masses in the lift:
`Σⱼ Σ_ξ sharp(f j) = Σ_ξ sharp(Σⱼ f j)`. Each component sum converges at large radii by
`sLocalTraceSharpMass_asymptotic`. The S-class group is trivial in degree one, so no hypothesis
on it is needed.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped BigOperators ContDiff ENNReal NNReal NumberField.AdeleRing SchwartzMap Topology

namespace RiemannMasullo

set_option maxSynthPendingDepth 8
set_option quotPrecheck false

universe u

variable {F : Type u} [Field F] [NumberField F]
  {S : Finset (HeightOneSpectrum (𝓞 F))}

local notation "A" => SAdeleRing F S
local notation "I" => (SAdeleRing F S)ˣ
local notation "H" => sProjectedDiagonal F S
local notation "J" => SIdeleQuotient F S
local notation "J₁" => (sIdeleQuotientNorm F S).ker
local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "Q" => continuousSIdeleQuotientNorm F S
local notation "ℓ" => logSIdeleQuotientNorm F S
local notation "μJ" => sLocalQuotientTamagawaMeasure F S
local notation "μI" => sMultiplicativeTamagawaMeasure F S
local notation "ν(" s ")" => intervalSobolevMeasure μJ ℓ 0 0 s
local notation "W(" s ")" => CompactIntervalSobolev μJ ℓ 0 0 s
local notation "halfPos" => (show (0 : ℝ) < 1 / 2 by norm_num)
local notation "expLog" => fun x : ℝ ↦ positiveRealLogEquiv.symm (Multiplicative.ofAdd x)
local notation "modS(" z ")" => ((∏ w : InfinitePlace F, ‖(z : A).1 w‖ ^ InfinitePlace.mult w) *
  ∏ v : S, ‖(z : A).2 v‖)
local notation "normS(" x ")" => (((sIdeleNorm F S x).val : ℝ))
local notation "νₛ" => sAdditiveTamagawaMeasure F S
local notation "fourierₛ" => tamagawaFourier νₛ (sAdeleStandardCharacter F S)
local notation "testₛ" => SchwartzBruhat (Multiplicative A)
local notation "testAt(" f "," x ")" => (f : testₛ) (Multiplicative.ofAdd x)

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassT2Sec1
  instIdeleClassLocallyCompactSec1 instSIdeleQuotientMeasurableSpaceSec1
  instNormOneSIdeleQuotientMeasurableSpaceSec1 instSAdeleMeasurableSpaceSec1
  instSIdeleLocallyCompactSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSIdeleQuotientBorelSpaceSec1 instSIdeleQuotientT2Sec1
  instSIdeleQuotientLocallyCompactSec1 instSIdeleQuotientSecondCountableSec1
  instSIdeleQuotientHaarMeasureSec1

local instance instSIdeleT2DegreeOneAllTests : T2Space I := (sIdeleGroup_description F S).2.1

local instance instDegreeOneAllTestsFinite (s : ℝ) :
    IsFiniteMeasureOnCompacts (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

local instance instDegreeOneAllTestsInnerRegular (s : ℝ) :
    Measure.InnerRegular (ν(s) : Measure J) := by
  let : IsLocallyFiniteMeasure (ν(s) : Measure J) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_intervalSobolevDensity_comp_logSIdeleQuotientNorm (F := F) (S := S) s)
  infer_instance

/-- The translated test of a sum of lifts is the sum of the translated tests. -/
private theorem sLocalTraceEta_add_degreeOne (f g : BruhatCompactSupport I) (ξ : H) (z : A) :
    sLocalTraceEta (f + g) ξ z = sLocalTraceEta f ξ z + sLocalTraceEta g ξ z := by
  unfold sLocalTraceEta
  by_cases hz : 1 + z ∈ range (Units.val : I → A)
  · obtain ⟨u, hu⟩ := hz
    rw [← hu]
    simp only [Units.val_injective.extend_apply]
    change (f.val ((ξ.val⁻¹ * u)⁻¹) + g.val ((ξ.val⁻¹ * u)⁻¹)) /
        (Real.sqrt (normS(ξ.val⁻¹ * u)) : ℂ) = _
    exact add_div _ _ _
  · rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hz,
      Function.extend_apply' _ _ _ hz, zero_add]

/-- The Fourier transform of the translated test is additive in the lift. -/
private theorem fourier_sLocalTraceEta_add_degreeOne (f g : BruhatCompactSupport I) (ξ : H)
    (w : A) :
    fourierₛ (sLocalTraceEta (f + g) ξ) w =
      fourierₛ (sLocalTraceEta f ξ) w + fourierₛ (sLocalTraceEta g ξ) w := by
  obtain ⟨T, hT⟩ := sLocal_fourier_continuousLinear (F := F) (S := S)
  obtain ⟨Ef, hEf⟩ := SLocalTraceEta.eta_test f ξ
  obtain ⟨Eg, hEg⟩ := SLocalTraceEta.eta_test g ξ
  have hFT (E : testₛ) : fourierₛ (fun z ↦ testAt(E,z)) w = testAt(T E,w) := by
    rw [hT E]
    rfl
  have hf : sLocalTraceEta f ξ = fun z ↦ testAt(Ef,z) := funext fun z ↦ (hEf z).symm
  have hg : sLocalTraceEta g ξ = fun z ↦ testAt(Eg,z) := funext fun z ↦ (hEg z).symm
  have hfg : sLocalTraceEta (f + g) ξ = fun z ↦ testAt(Ef + Eg,z) := by
    funext z
    rw [sLocalTraceEta_add_degreeOne, ← hEf z, ← hEg z]
    rfl
  rw [hfg, hf, hg, hFT, hFT, hFT]
  exact congrArg (fun v : testₛ ↦ testAt(v,w)) (T.map_add Ef Eg)

/-- The sharp orbital mass is additive in the lift. -/
private theorem sLocalTraceSharpMass_add_degreeOne (f g : BruhatCompactSupport I) (ξ : H)
    (R : ℝ) :
    sLocalTraceSharpMass (f + g) ξ R = sLocalTraceSharpMass f ξ R + sLocalTraceSharpMass g ξ R := by
  have hInt (f : BruhatCompactSupport I) : Integrable (fun w ↦
      fourierₛ (sLocalTraceEta f ξ) w * ((Real.log R - Real.log (modS(w)) : ℝ) : ℂ)) νₛ := by
    refine (((sLocalTraceEta_fourier_integrable f ξ).mul_const (Real.log R : ℂ)).sub
      (sLocalTrace_fourier_log_integrable f ξ)).congr (ae_of_all _ fun w ↦ ?_)
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    ring
  unfold sLocalTraceSharpMass
  rw [← mul_add, ← integral_add (hInt f).integrableOn (hInt g).integrableOn]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [fourier_sLocalTraceEta_add_degreeOne, add_mul]

/-- The sharp orbital mass of a finite sum of lifts is the sum of the sharp orbital masses. -/
private theorem sLocalTraceSharpMass_sum_degreeOne {ι : Type*} (s : Finset ι)
    (f : ι → BruhatCompactSupport I) (ξ : H) (R : ℝ) :
    sLocalTraceSharpMass (∑ j ∈ s, f j) ξ R = ∑ j ∈ s, sLocalTraceSharpMass (f j) ξ R :=
  map_sum ({ toFun := fun f ↦ sLocalTraceSharpMass f ξ R
             map_zero' := sLocalTraceSharpMass_zero ξ R
             map_add' := fun f g ↦ sLocalTraceSharpMass_add_degreeOne f g ξ R } :
    BruhatCompactSupport I →+ ℂ) f s

/-- The S-Picard group in degree one is a quotient of the trivial ideal class group of the
rational integers. -/
private theorem pic_subsingleton_of_finrank_one_degreeOne (hF : Module.finrank ℚ F = 1) :
    Subsingleton (CommRing.Pic ((S : Set V).integer F)) := by
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr hF
  let i := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv e.toRingEquiv)
  let : IsPrincipalIdealRing (𝓞 F) := IsPrincipalIdealRing.of_surjective i.toRingHom i.surjective
  let : Subsingleton (CommRing.Pic (((∅ : Finset V) : Set V).integer F)) := by
    rw [Finset.coe_empty, integer_empty]
    let e₀ := Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 F) F)
    let := IsPrincipalIdealRing.of_surjective e₀.symm e₀.symm.surjective
    infer_instance
  obtain ⟨_, _, _, hsurj, _⟩ := picard_localization_exact F ∅ S (Finset.empty_subset S)
  exact hsurj.subsingleton

/-- Paper: Theorem 12.4.1.1, pp. 515–517. Over a number field of degree one, for every
outside-unit-invariant compact Bruhat test `φ` with S-local restriction `Φ` and compact lift `f`
in (12.4.1.4), the conclusion of the multi-type Theorem 12.4.1.1 of #7937 (in
`Sec4_CofinalTraceLimitUnconditional`) holds with the sharp side `Σ_ξ sharp(f, ξ, p.1 p.2)` of the
test itself. The test, its restriction and its lift split into finitely many components `φj j`,
`Φj j`, `fj j` with pairwise distinct angular types `χ j`, outside-unit invariance, shared values
and lifts (`exists_sLocalTrace_finiteAngularDecomposition_of_lift`). Along the same filters
`l ≤ atTop ×ˢ atTop` with `p.2 / (p.1 - ε p) → 0` and with the same profiles `m`, `b₀`, at every
Sobolev order `s ≥ 0`, there are kernels `κ j p`, the smooth annular orbit kernels of `fj j`, and
nuclear operators `C j p` of `W(s)` with kernels `K j p`, such that eventually along `l` the range
of `C j p` has the type `χ j`, and the operator `Σⱼ C j p`, compressed to the closed sum of the
full bands of the types of radius `p.2`:
- has trace `Σⱼ` (trace of the compression of `C j p` to the full band of type `χ j`);
- has trace minus `Σ_ξ sharp(f, ξ, p.1 p.2)` tending to zero along `l`;
- if one type `χ j₀` is trivial, minus the trace of the compression to the closed sum of the
  polar-free bands tends to `∫ k(t) e^{-|t|/2} dt`, `k` the angular average of `Φj j₀` along `τ`;
  if no type is trivial, the two compressions have the same trace.

The sharp side is `Σⱼ Σ_ξ sharp(fj j)` in the multi-type theorem; it equals `Σ_ξ sharp(f)` at large
radii because the sharp mass is additive in the lift and each component sum converges there
(`sLocalTraceSharpMass_asymptotic`).
Reconstruction: as in the order-zero theorem of #7854, the limit `λ, λ' → ∞` of (12.4.1.1) is
read as a cofinal filter of spatial and frequency radii with prescribed smooth monotone cutoff
profiles.
Deviation: The number field has degree one, so that every test has finitely many angular types
and the S-class group is trivial. The reduction to homogeneous tests on p. 515 is the finite
decomposition into components of distinct types; the band is the closed sum of the full bands of
the types that occur; the smooth frequency multiplier is retained in the kernels; the inner
radius of the spatial cutoff is the inverse of the outer one. -/
theorem exists_sLocalTrace_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_finrank_one
    (hF : Module.finrank ℚ F = 1)
    (φ : BruhatCompactSupport C𝔽)
    (hRam : ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S)
    (hOutside : ∀ (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
      φ.val (QuotientGroup.mk a.val * g) = φ.val g)
    (Φ : BruhatCompactSupport J) (f : BruhatCompactSupport I)
    (hLift : ∀ x : I, HasSum (fun ξ : H ↦ f.val (ξ.val * x)) (Φ.val (QuotientGroup.mk x)))
    (hShared : ∀ x : I, Φ.val (QuotientGroup.mk x) =
      φ.val (QuotientGroup.mk (sIdeleInsertion F S x)))
    (τ : ℝ≥0ˣ →ₜ* I) (hτ : RightInverse τ (sIdeleNorm F S))
    (D : Set I) (hD : IsFundamentalDomain H D μI)
    (ε : ℝ × ℝ → ℝ) (hε : ∀ p, 0 < ε p ∧ ε p ≤ (1 + |p.1|)⁻¹)
    (l : Filter (ℝ × ℝ)) (hl : l ≤ atTop ×ˢ atTop)
    (hSmall : Tendsto (fun p ↦ (p.1 - ε p)⁻¹ * p.2) l (𝓝 0))
    (m b₀ : ℝ × ℝ → ℝ → ℝ)
    (hmSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (m p))
    (hbSmooth : ∀ p, ContDiff ℝ (∞ : ℕ∞ω) (b₀ p))
    (hmAnti : ∀ p, Antitone (m p)) (hbAnti : ∀ p, Antitone (b₀ p))
    (hmLow : ∀ p r, r ≤ p.1 - ε p → m p r = 1)
    (hmHigh : ∀ p r, p.1 ≤ r → m p r = 0)
    (hbLow : ∀ p r, r ≤ p.2 - ε p → b₀ p r = 1)
    (hbHigh : ∀ p r, p.2 ≤ r → b₀ p r = 0)
    {s : ℝ} (hs : 0 ≤ s) :
    let N (q : J) : ℝ := (Q q).val
    let ρ (p : ℝ × ℝ) (q : J) := m p (N q) + m p ((N q)⁻¹) - 1
    let b (p : ℝ × ℝ) (r : ℝ) : ℂ := b₀ p r
    ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → PontryaginDual J₁)
      (φj : ι → BruhatCompactSupport C𝔽) (Φj : ι → BruhatCompactSupport J)
      (fj : ι → BruhatCompactSupport I),
      Injective χ ∧ (∑ j, φj j) = φ ∧ (∑ j, Φj j) = Φ ∧ (∑ j, fj j) = f ∧
      (∀ (j : ι) (a : outsideIntegralIdeleUnits F S) (g : C𝔽),
        (φj j).val (QuotientGroup.mk a.val * g) = (φj j).val g) ∧
      (∀ (j : ι) (x : I), (Φj j).val (QuotientGroup.mk x) =
        (φj j).val (QuotientGroup.mk (sIdeleInsertion F S x))) ∧
      (∀ (j : ι) (x : I),
        HasSum (fun ξ : H ↦ (fj j).val (ξ.val * x)) ((Φj j).val (QuotientGroup.mk x))) ∧
      (∀ (j : ι) (q : J) (h : J₁), (Φj j).val (q * h.val) = (χ j h : ℂ)⁻¹ * (Φj j).val q) ∧
      let typeTrace (j : ι) (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
        let B : Submodule ℂ W(s) := Isolated.sLocalFullPWSobolev (F := F) (S := S) (s := s) hs
          halfPos (χ j) p.2
        letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
        hilbertTrace (Isolated.nuclearCompress B.starProjection C)
      let fullTrace (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
        let B : Submodule ℂ W(s) := (⨆ j, Isolated.sLocalFullPWSobolev (F := F) (S := S)
          (s := s) hs halfPos (χ j) p.2).topologicalClosure
        letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
        hilbertTrace (Isolated.nuclearCompress B.starProjection C)
      let polarFreeTrace (p : ℝ × ℝ) (C : nuclearEndomorphisms W(s)) : ℂ :=
        let B : Submodule ℂ W(s) := (⨆ j, sLocalInvariantPWSobolev (F := F) (S := S) (s := s) hs
          halfPos (χ j) p.2).topologicalClosure
        letI : CompleteSpace B := (show IsClosed (B : Set W(s)) from
          Submodule.isClosed_topologicalClosure _).completeSpace_coe
        hilbertTrace (Isolated.nuclearCompress B.starProjection C)
      ∃ (κ : ι → ℝ × ℝ → J → J → ℂ) (C : ι → ℝ × ℝ → nuclearEndomorphisms W(s)),
        let K (j : ι) (p : ℝ × ℝ) (x : J × J) : ℂ :=
          (Real.sqrt (N x.1 * N x.2) : ℂ) * κ j p x.1 x.2 /
            ((sLocalTraceMeasureFactor S : ℂ) * (intervalSobolevDensity 0 0 s (ℓ x.2) : ℂ))
        (∀ᶠ p in l, ∀ j : ι, (∀ x y : I, κ j p (QuotientGroup.mk x) (QuotientGroup.mk y) =
            ∑' ξ : H, sLocalTraceCutoffKernel (fj j) (fun z ↦ (ρ p (QuotientGroup.mk z) : ℂ))
              (fun z ↦ b p (modS(z))) x (ξ.val * y).val) ∧
          ∃ hK : MemLp (K j p) 2 ((ν(s) : Measure J).prod ν(s)),
            (C j p).val = (integralKernelOperator ν(s) (hK.toLp (K j p))).val) ∧
        (∀ᶠ p in l, ∀ (j : ι) (g : W(s)) (h : J₁), ∀ᵐ x ∂μJ,
          ((C j p).val g : J → ℂ) (h.val⁻¹ * x) = (χ j h : ℂ) * ((C j p).val g : J → ℂ) x) ∧
        (∀ᶠ p in l, fullTrace p (∑ j, C j p) = ∑ j, typeTrace j p (C j p)) ∧
        Tendsto (fun p ↦ fullTrace p (∑ j, C j p) -
          ∑' ξ : H, sLocalTraceSharpMass f ξ (p.1 * p.2)) l (𝓝 0) ∧
        (∀ j₀ : ι, χ j₀ = 1 → ∃ k : 𝓢(ℝ, ℂ),
          (∀ x : ℝ, k x = ∫ h : J₁, (Φj j₀).val (h.val * QuotientGroup.mk (τ (expLog x)))
            ∂(sLocalNormOneQuotientMeasure F S)) ∧
          Tendsto (fun p ↦ fullTrace p (∑ j, C j p) - polarFreeTrace p (∑ j, C j p)) l
            (𝓝 (∫ t, k t * (Real.exp (-|t| / 2) : ℂ)))) ∧
        ((∀ j : ι, χ j ≠ 1) → ∀ p : ℝ × ℝ,
          fullTrace p (∑ j, C j p) = polarFreeTrace p (∑ j, C j p)) := by
  classical
  intro N ρ b
  have hPic : Subsingleton (CommRing.Pic ((S : Set V).integer F)) :=
    pic_subsingleton_of_finrank_one_degreeOne hF
  have hDec :=
    exists_sLocalTrace_finiteAngularDecomposition_of_lift hF φ Φ f hOutside hShared hLift
  obtain ⟨ι, _, χ, φj, Φj, fj, hχ, hφ, hΦ, hf, ho, hsh, hl', ht⟩ := hDec
  refine ⟨ι, inferInstance, χ, φj, Φj, fj, hχ, hφ, hΦ, hf, ho, hsh, hl', ht, ?_⟩
  intro typeTrace fullTrace polarFreeTrace
  have hMulti :=
    exists_sLocalTrace_multiType_compressedTrace_sub_sharpMass_tendsto_zero_and_polar_of_survivalProfiles
      φj hPic hRam ho Φj fj hl' hsh χ hχ ht τ hτ D hD ε hε l hl hSmall m b₀ hmSmooth hbSmooth
      hmAnti hbAnti hmLow hmHigh hbLow hbHigh hs
  obtain ⟨κ, C, hK, hRange, hSplit, hLim, hPolar, hNoPolar⟩ := hMulti
  refine ⟨κ, C, hK, hRange, hSplit, hLim.congr' ?_, hPolar, hNoPolar⟩
  -- Each component sum of sharp masses converges at large radii.
  have hSum (j : ι) : ∀ᶠ R in atTop, Summable fun ξ : H ↦ sLocalTraceSharpMass (fj j) ξ R := by
    have hLiftGlobal (x : I) : HasSum (fun ξ : H ↦ (fj j).val (ξ.val * x))
        ((φj j).val (QuotientGroup.mk (sIdeleInsertion F S x))) := by
      have h := hl' j x
      rw [hsh j x] at h
      exact h
    obtain ⟨-, -, M, -, -, hM, -⟩ :=
      sLocalTraceSharpMass_asymptotic (φj j) hPic hRam (ho j) (fj j) hLiftGlobal
    exact hM.mono fun _ h ↦ h.summable
  have hR : Tendsto (fun p : ℝ × ℝ ↦ p.1 * p.2) l atTop :=
    (tendsto_fst.atTop_mul_atTop₀ tendsto_snd).mono_left hl
  filter_upwards [hR.eventually (eventually_all.mpr hSum)] with p hp
  -- Finite linearity of the sharp masses in the lift.
  have hSharp : ∑ j, ∑' ξ : H, sLocalTraceSharpMass (fj j) ξ (p.1 * p.2) =
      ∑' ξ : H, sLocalTraceSharpMass f ξ (p.1 * p.2) := by
    rw [← Summable.tsum_finsetSum fun j _ ↦ hp j, ← hf]
    exact tsum_congr fun ξ ↦ (sLocalTraceSharpMass_sum_degreeOne _ fj ξ _).symm
  exact congrArg₂ (· - ·) rfl hSharp

end RiemannMasullo
