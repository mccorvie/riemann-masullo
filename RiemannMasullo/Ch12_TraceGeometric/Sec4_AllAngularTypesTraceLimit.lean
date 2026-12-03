module

public import RiemannMasullo.AppA_AlgebraicNT.Sec1
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Theorem 12.4.1.1 for tests with infinitely many angular types

Row C3 of the uniform domination of the projection defects over the angular types in Theorem
12.4.1.1 (#7354).

Theorem 12.4.1.1 (p. 514) assumes that the ring of S-integers has trivial Picard group and that
`S` contains the places of `F` ramified over `ℚ`. The proof of Theorem 12.5.1.1 (p. 520) chooses
such an `S`; all its further conditions concern the places outside `S`, so it may enlarge `S`.
Every finite set of finite places is contained in one with both properties
(`exists_finset_superset_pic_subsingleton_and_ramified`).
-/

@[expose] public noncomputable section

open IsDedekindDomain NumberField

namespace RiemannMasullo

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)

/-- Paper: Theorem 12.5.1.1, proof, p. 520. Every finite set `S₀` of finite places is contained
in a finite set `S` of finite places whose ring of S-integers has trivial Picard group and which
contains every finite place ramified over `ℚ` (every prime dividing the different): the
hypotheses of Theorem 12.4.1.1 on p. 514. The primes dividing the different are finitely many,
and adding finitely many primes kills the Picard group (`picard_uniformization`). -/
theorem exists_finset_superset_pic_subsingleton_and_ramified (S₀ : Finset V) :
    ∃ S : Finset V, S₀ ⊆ S ∧ Subsingleton (CommRing.Pic ((S : Set V).integer F)) ∧
      ∀ v : V, differentIdeal ℤ (𝓞 F) ≤ v.asIdeal → v ∈ S := by
  classical
  have hfin : {v : V | v.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
    Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F))
  obtain ⟨S, hS, hPic⟩ := (picard_uniformization F (S₀ ∪ hfin.toFinset)).1
  refine ⟨S, Finset.union_subset_left hS, hPic, fun v hv ↦ hS (Finset.mem_union_right _ ?_)⟩
  rw [Set.Finite.mem_toFinset]
  exact Ideal.dvd_iff_le.mpr hv

end RiemannMasullo
