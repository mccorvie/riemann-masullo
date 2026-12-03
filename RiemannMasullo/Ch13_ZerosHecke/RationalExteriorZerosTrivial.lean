module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5
public import RiemannMasullo.Ch13_ZerosHecke.Targets

/-! # The exterior zeros over ℚ for tests of the norm and the Riemann hypothesis

`traceFormula_exteriorZeros` (Theorem 12.5.1.1, pp. 519–520) is a recorded gap: for a test
vanishing on the norm-one classes, the zero terms outside an open strip of positive half-width
sum to zero. For a test that is a smooth compactly supported function of the logarithm of the
norm only the trivial character contributes (`exteriorZeros_normTest_zeroTerm_eq_zero`), and the
cancellation for all such tests at a half-width `α` is the absence of zeros of the completed
Hecke L-function of the trivial character with `|Re s − 1/2| ≥ α`
(`hasSum_exteriorZeros_normTest_iff_isEmpty`). This file proves that over ℚ the cancellation for
these tests at every positive half-width is equivalent to Mathlib's `RiemannHypothesis`
(`traceFormula_exteriorZeros_rat_normTest_iff_riemannHypothesis`), and already for one norm
section and the half-widths `1/(n+1)`
(`traceFormula_exteriorZeros_rat_normTest_reciprocalWidths_iff_riemannHypothesis`).

* In the right half-plane the order of the continued completed Hecke L-function of the trivial
  character is that of `riemannZeta`, through the trivial Dirichlet character of level one, whose
  L-function is `riemannZeta` (`DirichletCharacter.LFunction_modOne_eq`).
* Under the Riemann hypothesis that L-function has no zero with `1/2 < Re s` (there are none with
  `Re s ≥ 1`), and the functional equation reflects this to `Re s < 1/2`
  (`introTrace_completedL_no_left_zeros`).
* Conversely, a zero of `ζ` with `Re s > 0` and `s ≠ 1` is a zero of that L-function, and `ζ` has
  only its trivial zeros in `Re s ≤ 0` (`riemannZeta_eq_zero_iff_of_re_nonpos`).
-/

@[expose] public noncomputable section

open NumberFieldKB.Chebotarev.RatIdele NumberField
open Filter Function IsDedekindDomain MeasureTheory Set
open scoped NNReal NumberField.AdeleRing Topology ContDiff

namespace RiemannMasullo

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instFiniteCompletionUnitsLocallyCompactSec4b

local notation "Cℚ" => IdeleClassGroup (𝓞 ℚ) ℚ
local notation "C₁" => (ideleClassNorm ℚ).ker
local notation "μℚ" => ideleClassTamagawaMeasure ℚ
local notation "mℚ" =>
  (⟨ideleClassNorm ℚ, (isProperMap_ideleClassNorm ℚ).continuous⟩ : Cℚ →ₜ* ℝ≥0ˣ)
local notation "hmℚ" => (⟨isProperMap_ideleClassNorm ℚ, ideleClassNorm_ne_one (F := ℚ)⟩ :
  IsModulation mℚ)
local notation "M(" φ ", " c ")" =>
  modulatedFourierMellin mℚ univ hmℚ μℚ (φ : BruhatCompactSupport Cℚ).val c
local notation "twist(" χ ", " s ")" => ideleClassNormTwist (F := ℚ) χ s
local notation "ord(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := ℚ) χ) univ s
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * M(φ, twist((z).val.1.val, (z).val.2 - 1 / 2))
local notation "exteriorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual Cℚ // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}

/-- The finite Hecke L-function of the trivial character of ℚ is the Dirichlet series of the
trivial Dirichlet character of level one. -/
private theorem finiteHeckeL_one_eq_LSeries_levelOne (s : ℂ) (hs : 1 < s.re) :
    finiteHeckeL (1 : PontryaginDual Cℚ) ⟨s, hs⟩ = LSeries ((1 : DirichletCharacter ℂ 1) ·) s := by
  obtain ⟨ψ, -, hval, hL⟩ := DirichletCharacter.IsPrimitive.exists_finiteHeckeL_eq_with_values
    (DirichletCharacter.isPrimitive_one_level_one (R := ℂ))
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  have h1 (x : IdQ) : ψ (QuotientGroup.mk x : Cℚ) = 1 := by
    have hu : (resMod 1).toHomUnits x = 1 := Units.ext (Subsingleton.elim _ _)
    refine Circle.ext ?_
    rw [hval x, coe_ideleChar, hu, map_one, Units.val_one, inv_one, Circle.coe_one]
  have hψ : ψ = 1 := by
    refine ContinuousMonoidHom.ext fun g ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    exact (h1 x).trans (PontryaginDual.one_apply _).symm
  rw [← hψ]
  exact hL s hs

/-- In the right half-plane the order of the continued completed Hecke L-function of the trivial
character of ℚ is the order of `riemannZeta`. -/
private theorem order_one_eq_riemannZeta {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt (continuedCompletedHeckeL (1 : PontryaginDual Cℚ)) s =
      meromorphicOrderAt riemannZeta s := by
  rw [← meromorphicOrderAt_finiteHeckeL_continuation (1 : PontryaginDual Cℚ)
    (meromorphic_dirichletLFunction (1 : DirichletCharacter ℂ 1))
    (fun z ↦ by rw [DirichletCharacter.LFunction_eq_LSeries _ z.2,
      finiteHeckeL_one_eq_LSeries_levelOne z.1 z.2]) hs,
    DirichletCharacter.LFunction_modOne_eq]

/-- Under the Riemann hypothesis the continued completed Hecke L-function of the trivial
character of ℚ has no zero with `Re s > 1/2`. -/
private theorem order_one_nonpos_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    meromorphicOrderAt (continuedCompletedHeckeL (1 : PontryaginDual Cℚ)) s ≤ 0 := by
  have hspec := continuedCompletedHeckeL_spec (1 : PontryaginDual Cℚ)
  by_contra hpos
  rw [not_le] at hpos
  have hs0 : 0 < s.re := by linarith
  have hs1 : s.re < 1 := completedHeckeL_continuation_zeros 1 _ hspec.1 hspec.2 hs0 hpos
  have hne1 : s ≠ 1 := fun h ↦ by rw [h] at hs1; simp at hs1
  have hA : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hne1
  have hz : riemannZeta s ≠ 0 := fun hz ↦ by
    have h := hRH s hz (fun ⟨n, hn⟩ ↦ by
      rw [hn] at hs0
      norm_num at hs0
      linarith [n.cast_nonneg (α := ℝ)]) hne1
    linarith
  have hzero : meromorphicOrderAt riemannZeta s = 0 := by
    rw [hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.mpr hz]
    rfl
  rw [order_one_eq_riemannZeta hs0, hzero] at hpos
  exact lt_irrefl _ hpos

/-- The Riemann hypothesis holds exactly when every zero of the continued completed Hecke
L-function of the trivial character of ℚ lies on the critical line. -/
private theorem riemannHypothesis_iff_ord_one :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < ord(1, s) → s.re = 1 / 2 := by
  constructor
  · intro hRH s hs
    have hpos := (exteriorZeros_ord_pos_iff (1 : PontryaginDual Cℚ) s).mp hs
    rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
    · have := introTrace_completedL_no_left_zeros (1 : PontryaginDual Cℚ)
        (fun z hz ↦ by rw [inv_one]; exact order_one_nonpos_of_half_lt_re hRH hz) s hlt
      exact absurd hpos (not_lt.mpr this)
    · exact heq
    · exact absurd hpos (not_lt.mpr (order_one_nonpos_of_half_lt_re hRH hgt))
  · intro h s hz htriv hs1
    rcases le_or_gt s.re 0 with h0 | h0
    · exact absurd ((riemannZeta_eq_zero_iff_of_re_nonpos h0).mp hz) htriv
    · refine h s ((exteriorZeros_ord_pos_iff (1 : PontryaginDual Cℚ) s).mpr ?_)
      have hA : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
      have hne : analyticOrderAt riemannZeta s ≠ 0 := hA.analyticOrderAt_ne_zero.mpr hz
      rw [order_one_eq_riemannZeta h0, hA.meromorphicOrderAt_eq]
      revert hne
      induction analyticOrderAt riemannZeta s using ENat.recTopCoe with
      | top => exact fun _ ↦ WithTop.coe_lt_top 0
      | coe k =>
        intro hk
        rw [ENat.map_natCast]
        exact WithTop.coe_lt_coe.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hk))

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Over ℚ, for one fixed norm section, the exterior zero
terms of every test that vanishes on the norm-one classes and is a smooth compactly supported
function of the logarithm of the norm sum to zero at every half-width `1/(n+1)` exactly when the
Riemann hypothesis holds (Mathlib's `RiemannHypothesis`).
Deviation: Only F = ℚ, one section, countably many widths and tests that are functions of the
norm; for these tests only the trivial character contributes
(`hasSum_exteriorZeros_normTest_iff_isEmpty`). -/
theorem traceFormula_exteriorZeros_rat_normTest_reciprocalWidths_iff_riemannHypothesis
    (τ : ℝ≥0ˣ →ₜ* Cℚ) (hτ : RightInverse τ (ideleClassNorm ℚ)) :
    (∀ (n : ℕ) (φ : BruhatCompactSupport Cℚ), (∀ g : C₁, φ.val g = 0) →
      (∃ g : ℝ → ℂ, ContDiff ℝ (∞) g ∧ HasCompactSupport g ∧
        ∀ x, φ.val x = g (Real.log ((ideleClassNorm ℚ x : ℝ≥0) : ℝ))) →
      HasSum (fun z : exteriorZeros(τ, (1 / (n + 1 : ℝ))) ↦ zeroTerm(φ, z)) 0) ↔
      RiemannHypothesis := by
  rw [riemannHypothesis_iff_ord_one]
  constructor
  · intro H s hs
    by_contra hne
    have hpos : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact ((hasSum_exteriorZeros_normTest_iff_isEmpty τ hτ _).mp (H n)).false ⟨s, hs, hn.le⟩
  · intro H n
    refine (hasSum_exteriorZeros_normTest_iff_isEmpty τ hτ _).mpr ⟨fun s ↦ ?_⟩
    have hle := s.property.2
    rw [H s.val s.property.1, sub_self, abs_zero] at hle
    have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith

/-- Paper: Theorem 12.5.1.1, pp. 519–520. Over ℚ, the exterior-zero cancellation of
`traceFormula_exteriorZeros`, for every norm section, every positive half-width and every test
that vanishes on the norm-one classes and is a smooth compactly supported function of the
logarithm of the norm, holds exactly when the Riemann hypothesis holds (Mathlib's
`RiemannHypothesis`).
Deviation: Only F = ℚ and tests that are functions of the norm; for these tests only the trivial
character contributes (`hasSum_exteriorZeros_normTest_iff_isEmpty`). -/
theorem traceFormula_exteriorZeros_rat_normTest_iff_riemannHypothesis :
    (∀ (τ : ℝ≥0ˣ →ₜ* Cℚ) (_ : RightInverse τ (ideleClassNorm ℚ))
      (φ : BruhatCompactSupport Cℚ) (_ : ∀ g : C₁, φ.val g = 0)
      (_ : ∃ g : ℝ → ℂ, ContDiff ℝ (∞) g ∧ HasCompactSupport g ∧
        ∀ x, φ.val x = g (Real.log ((ideleClassNorm ℚ x : ℝ≥0) : ℝ)))
      (α : ℝ) (_ : 0 < α),
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔ RiemannHypothesis := by
  let τ₀ : ℝ≥0ˣ →ₜ* Cℚ :=
    ⟨(QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 ℚ) ℚ)).comp
      (canonicalIdeleNormSection ℚ),
      continuous_quotient_mk'.comp (canonicalIdeleNormSection_continuous ℚ)⟩
  have hτ₀ : RightInverse τ₀ (ideleClassNorm ℚ) := canonicalIdeleNormSection_rightInverse ℚ
  constructor
  · intro H
    exact (traceFormula_exteriorZeros_rat_normTest_reciprocalWidths_iff_riemannHypothesis τ₀
      hτ₀).mp fun n φ hφ hn ↦ H τ₀ hτ₀ φ hφ hn _ (by positivity)
  · intro hRH τ hτ φ hφ hn α hα
    refine (hasSum_exteriorZeros_normTest_iff_isEmpty τ hτ α).mpr ⟨fun s ↦ ?_⟩ φ hφ hn
    have hle := s.property.2
    rw [riemannHypothesis_iff_ord_one.mp hRH s.val s.property.1, sub_self, abs_zero] at hle
    linarith

end RiemannMasullo
