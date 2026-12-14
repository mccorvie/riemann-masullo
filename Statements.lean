import Mathlib

/-!
# Target statements

The statements this project aims to prove, written with Mathlib definitions only.
`Challenge.lean` states them with `sorry`; `Main.lean` is where the proofs go.

There are two. The first is the Riemann Hypothesis in Mathlib's own formulation,
`RiemannHypothesis`, which needs no definition here.

The second, below, is the generality claimed by Masullo: all number fields, all unitary Hecke
characters. It is this project's own formulation: we know of no public formal statement of GRH
for Hecke L-functions to take it from. Mathlib defines `HeckeCharacter.LSeries` only as a
Dirichlet series (convergent for `Re s > 1`), so the statement is phrased for *any* meromorphic
continuation `f`, and a zero is a point where `f` has positive order. This avoids junk values
at poles.
-/

open NumberField

/-- GRH for Hecke L-functions: for every number field `K` and every unitary Hecke character `χ`
of `K`, every zero in the critical strip of any meromorphic continuation of `L(s, χ)` lies on
`Re s = 1/2`. -/
def HeckeLZerosOnLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter (𝓞 K) K), (∀ x, ‖χ x‖ = 1) →
    ∀ f : ℂ → ℂ, MeromorphicOn f Set.univ → (∀ s : ℂ, 1 < s.re → f s = χ.LSeries s) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < meromorphicOrderAt f s → s.re = 1 / 2
