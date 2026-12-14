module

public import RiemannMasullo.Ch14_ZerosHecke.Sec1
public import RiemannMasullo.Ch14_ZerosHecke.Comparisons

/-!
# From the criterion of Theorem 14.1.0.1 to the Comparator targets

This file cites the edition of 7 December 2026.

Theorem 14.1.0.1, p. 610, proves that three conditions on a number field are equivalent.
Condition (3) places every zero of every completed Hecke L-function on the critical line. The
edition does not prove condition (1): the author has announced Chapters 12 and 13, which are
to supply it, and they are not in this edition. Condition (1), for every number field, is
therefore the one open statement that the targets rest on, `positiveWidthIdentity_awaited`.

The rest of the file deduces the two target statements, by the classical comparisons with the
Mathlib L-functions in `Comparisons.lean`.
-/

@[expose] public noncomputable section

open Filter NumberField Set
open scoped BigOperators Topology

namespace RiemannMasullo

section Hecke

variable {K : Type*} [Field K] [NumberField K]

local notation "U[" K "]" => PontryaginDual (IdeleClassGroup (𝓞 K) K)
local notation "halfPlane" => Complex.re ⁻¹' Ioi (1 : ℝ)

/-- Paper: Theorem 14.1.0.1, p. 610, condition (1), for every number field: the identity
(14.1.0.3) between the sum over the completed Hecke zeros in a closed strip and the Weil
functional holds for every positive half-width and every test supported at norm greater than
one.
Gap: The edition of 7 December 2026 proves that this condition is equivalent to the other two
of Theorem 14.1.0.1, and does not prove it yet. It awaits the author's Chapters 12 and 13,
which are not in this edition. -/
theorem positiveWidthIdentity_awaited (K : Type*) [Field K] [NumberField K] :
    GRHCriterion.positiveWidthIdentity K := by sorry

/-- Paper: Theorem 14.1.0.1, p. 611, condition (3). Every zero of every completed Hecke
L-function of a number field lies on the critical line. It follows from condition (1) by the
equivalence of the theorem. -/
theorem zerosOnCriticalLine (K : Type*) [Field K] [NumberField K] :
    GRHCriterion.zerosOnCriticalLine K :=
  ((GRHCriterion.criterionForGRH K).out 1 3).mp (positiveWidthIdentity_awaited K)

/-- Paper: Theorem 14.1.0.1, p. 611, condition (3), in the open critical strip: a zero there
of the continued completed Hecke L-function of a unitary character has real part one half. -/
theorem heckeL_zero_re_eq_half (χ : U[K]) (s : ℂ) (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hz : 0 < meromorphicOrderAt (continuedCompletedHeckeL χ) s) : s.re = 1 / 2 :=
  GRHCriterion.heckeL_zero_re_eq_half_of_zerosOnCriticalLine (zerosOnCriticalLine K) χ s hs₀ hs₁ hz

/-- Every zero in the open critical strip of any meromorphic continuation of a unitary Hecke
L-series lies on the critical line. This is the target `heckeLFunction_zeros_re`: it restates
condition (3) of Theorem 14.1.0.1 with Mathlib's finite Hecke series and positive meromorphic
order. -/
theorem heckeLFunction_zeros_re :
    ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter (𝓞 K) K), (∀ x, ‖χ x‖ = 1) →
      ∀ f : ℂ → ℂ, MeromorphicOn f Set.univ → (∀ s : ℂ, 1 < s.re → f s = χ.LSeries s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < meromorphicOrderAt f s → s.re = 1 / 2 := by
  intro K _ _ χ hχ f hf h s hs₀ hs₁ hz
  let ψ := unitaryHeckeCharacterToPontryaginDual χ hχ
  rw [meromorphicOrderAt_finiteHeckeL_continuation ψ hf
    (fun z ↦ (h z z.property).trans (finiteHeckeL_unitaryHeckeCharacter χ hχ z).symm) hs₀] at hz
  exact heckeL_zero_re_eq_half ψ s hs₀ hs₁ hz

/-- Specializing condition (3) to the trivial character places the critical-strip zeros of
any meromorphic continuation of Dedekind zeta on the critical line. -/
theorem dedekindZeta_zeros_re :
    ∀ (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ),
      MeromorphicOn f Set.univ → (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < meromorphicOrderAt f s → s.re = 1 / 2 := by
  intro K _ _ f hf h s hs₀ hs₁ hz
  rw [meromorphicOrderAt_finiteHeckeL_continuation (1 : U[K]) hf
    (fun z ↦ (h z z.property).trans (finiteHeckeL_one_eq_dedekindZeta (K := K) z).symm) hs₀] at hz
  exact heckeL_zero_re_eq_half (1 : U[K]) s hs₀ hs₁ hz

end Hecke

section Rational

/-- Riemann zeta zeros away from the negative even integers and the point one
lie on the critical line. The Dedekind specialization over the rationals handles
the open strip, and Mathlib classifies the zeros outside it. -/
theorem riemannZeta_eq_zero_re :
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2 := by
  intro s hz htriv hs
  have hs₀ : 0 < s.re := lt_of_not_ge fun h ↦ htriv ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz)
  have hs₁ : s.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz
  have hm : MeromorphicOn riemannZeta univ := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using meromorphic_dirichletLFunction
      (1 : DirichletCharacter ℂ 1)
  have ha := analyticOn_riemannZeta s hs
  exact dedekindZeta_zeros_re ℚ riemannZeta hm (fun z hz ↦ (dedekindZeta_rat_eq_riemannZeta hz).symm)
    s hs₀ hs₁ (lt_of_le_of_ne ha.meromorphicOrderAt_nonneg fun h ↦
      ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h.symm hz)

/-- The Riemann hypothesis in the form used by Mathlib. This is the target
`riemannHypothesis`. -/
theorem riemannHypothesis :
    ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2 :=
  riemannZeta_eq_zero_re

end Rational

end RiemannMasullo
