module

public import RiemannMasullo.Ch11_ShellStructure.Sec3_OrbitalLifts_Box

/-! # Smooth division in one prime packet

Masullo, (11.3.1.3), p. 494, and Theorem 11.2.0.2, p. 485.

`mem_divisorialThetaStage_iff_orbitalJet_eq_zero`: when the character is unramified above the
rational prime `p` and `2 |above p| ≤ d`, a polar test lies in the smooth denominator of the
packet over `p` exactly when all its admitted orbital jets vanish.

The theta denominator of the packet is the finite nuclearity denominator of §7.4, which
`mem_finiteNuclearityDenominator_iff_iteratedDeriv` describes by the derivatives of the global
Z-function at the zeros of the reciprocal Euler product, to their orders. The orbital jets are
fixed nonzero multiples of these derivatives on the zero line
(`homogeneousTheta_orbitalJet_eq_iteratedDeriv`). Every zero lies on the zero line
(`orbitalEulerZero_re_eq_zero`), its order is the orbital multiplicity, and with
`2 |above p| ≤ d` every order below the multiplicity is admitted.
-/

@[expose] public noncomputable section

open Function IsDedekindDomain MeasureTheory NumberField Set
open scoped NNReal

set_option quotPrecheck false

namespace RiemannMasullo

section StageBasisDivision

variable {F : Type*} [Field F] [NumberField F]

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "P₀" => adelePolarSubspace F
local notation "res" => (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "above(" p ")" => (finite_nuclearityPlacesAbove (F := F) p).toFinset
/-- The orbital jet of a polar test (its undepleted coordinate). -/
local notation "jet(" χ ", " t ", " k ", " f ")" =>
  ∫ g, homogeneousAdelicTheta (ContinuousMonoidHom.comp χ res) (f : P₀).val g * spectralZeroJet χ 0 t k g ∂μ𝔽
/-- The homogeneous theta class of a polar test. -/
local notation "θq(" χ ")" =>
  ((homogeneousAdelicThetaLinearMap F (ContinuousMonoidHom.comp χ res)).domRestrict P₀).ker.mkQ
/-- The theta denominator of one prime packet, pulled back to the polar tests. -/
local notation "Den(" χ ", " p ")" =>
  ((divisorialThetaStage (ContinuousMonoidHom.comp χ res) above(p)).comap θq(χ) : Submodule ℂ P₀)

/-- Paper: (10.2.1.6), p. 440, and Theorem 11.2.0.2(2), p. 485. The multiplicity cutoff of the
admitted jets is inactive when the multiplicity is at most `c` and `2 c ≤ d`: every order below
the multiplicity is admitted.
Reconstruction: the cutoff is `⌈(d - 1) / 2⌉`, which is at least `c` when `2 c ≤ d`. -/
theorem spectralBoundaryMultiplicity_eq_of_card {N c : ℕ} {d : ℝ} (hN : N ≤ c)
    (hcard : 2 * (c : ℝ) ≤ d) : spectralBoundaryMultiplicity d N = N := by
  rw [spectralBoundaryMultiplicity, min_eq_left]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · have hlt : ((N - 1 : ℕ) : ℝ) < (d - 1) / 2 := by
      have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hpos]
        simp
      rw [this]
      have : (N : ℝ) ≤ c := by exact_mod_cast hN
      linarith
    have := Nat.lt_ceil.mpr hlt
    omega

/-- For a character unramified at the places of `T`, the reciprocal Euler product is analytic and
its order at every point is the orbital multiplicity (in particular finite). -/
private theorem stageDivision_analyticOrderAt_eq (χ : PontryaginDual C𝔽) (T : Finset V)
    (hχ : ∀ v ∈ T, (ideleClassNormTwist χ 0).IsUnramifiedAt v) (z : ℂ) :
    analyticOrderAt (reciprocalPartialHeckeEulerProduct χ T) z =
      orbitalEulerMultiplicity χ T z := by
  have hE (w : ℂ) : AnalyticAt ℂ (reciprocalPartialHeckeEulerProduct χ T) w :=
    Finset.analyticAt_fun_prod T fun v _ ↦
      (reciprocalEulerProduct_over_prime_order_le_factor χ v w).1
  have hne : analyticOrderAt (reciprocalPartialHeckeEulerProduct χ T) z ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (fun w _ ↦ hE w)
      isPreconnected_univ (mem_univ 1) (mem_univ z) ?_
    rw [analyticOrderAt_eq_zero.mpr
      (.inr fun h ↦ one_ne_zero (orbitalEulerZero_re_eq_zero χ T hχ h))]
    exact ENat.zero_ne_top
  obtain ⟨n, he⟩ := ENat.ne_top_iff_exists.mp hne
  simp [orbitalEulerMultiplicity, (hE z).meromorphicOrderAt_eq, ← he]

/-- Paper: (11.3.1.3), p. 494, and Theorem 11.2.0.2, p. 485. A polar test lies in the smooth
denominator of the packet over `p` exactly when all its admitted orbital jets vanish. With
`2 |above p| ≤ d` the admitted jets are all orders below the multiplicity.
Reconstruction: `mem_finiteNuclearityDenominator_iff_iteratedDeriv`,
`homogeneousTheta_orbitalJet_eq_iteratedDeriv`, and the zeros of the Euler product of an
unramified packet lie on the zero line with the multiplicity `orbitalEulerMultiplicity`. -/
theorem mem_divisorialThetaStage_iff_orbitalJet_eq_zero (χ : PontryaginDual C𝔽)
    (p : HeightOneSpectrum (𝓞 ℚ))
    (hχ : ∀ v ∈ above(p), (ideleClassNormTwist χ 0).IsUnramifiedAt v)
    {d : ℝ} (hcard : 2 * ((above(p)).card : ℝ) ≤ d) (f : P₀) :
    f ∈ Den(χ, p) ↔ ∀ j : OrbitalJetIndex χ above(p) d, jet(χ, j.val.1, j.val.2, f) = 0 := by
  obtain ⟨c, hc, hjet⟩ := homogeneousTheta_orbitalJet_eq_iteratedDeriv χ
  have hord := stageDivision_analyticOrderAt_eq χ above(p) hχ
  -- The packet denominator is the finite nuclearity denominator of §7.4.
  -- (`rfl` alone times out comparing the abstracted proof terms of the two definitions.)
  have hD : divisorialThetaStage (χ.comp res) above(p) = finiteNuclearityDenominator χ p := by
    delta divisorialThetaStage finiteNuclearityDenominator
    congr 1
  rw [Submodule.mem_comap, hD, mem_finiteNuclearityDenominator_iff_iteratedDeriv]
  constructor
  · intro h j
    have hk : (j.val.2 : ℕ∞) < analyticOrderAt (reciprocalPartialHeckeEulerProduct χ above(p))
        ((j.val.1 : ℂ) * Complex.I) := by
      rw [hord]
      exact_mod_cast ((lt_spectralBoundaryMultiplicity _ _ _).mp j.property).1
    rw [hjet, h _ _ hk, mul_zero]
  · intro h z k hk
    -- Every zero of the Euler product lies on the zero line.
    have hz : reciprocalPartialHeckeEulerProduct χ above(p) z = 0 := by
      by_contra hne
      rw [analyticOrderAt_eq_zero.mpr (.inr hne)] at hk
      exact (not_lt_zero hk).elim
    have hre := orbitalEulerZero_re_eq_zero χ _ hχ hz
    have hzt : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    rw [hord, hzt] at hk
    have hk' : k < orbitalEulerMultiplicity χ above(p) ((z.im : ℂ) * Complex.I) := by
      exact_mod_cast hk
    have hmult : orbitalEulerMultiplicity χ above(p) ((z.im : ℂ) * Complex.I) ≤
        (above(p)).card := by
      rw [orbitalEulerMultiplicity_eq_card]
      exact Finset.card_filter_le _ _
    -- With `2 |above p| ≤ d` the order `k` is admitted.
    let j : OrbitalJetIndex χ above(p) d := ⟨(z.im, k), by
      rw [spectralBoundaryMultiplicity_eq_of_card hmult hcard]
      exact hk'⟩
    have hj := h j
    rw [hjet] at hj
    rw [hzt]
    exact (mul_eq_zero.mp hj).resolve_left hc

end StageBasisDivision

end RiemannMasullo
