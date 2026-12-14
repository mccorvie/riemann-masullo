module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec2

/-! # Global relative principal parts on a component plane -/

public section

open IsDedekindDomain NumberField Set

namespace RiemannMasullo

/-- Recenter the residue that extracts a Laurent coefficient at `s`. -/
private theorem sLocalRelativePrincipalParts_residue_translate (g : ℂ → ℂ) (s : ℂ) (n : ℤ) :
    complexResidue (fun u ↦ u ^ n * g (u + s)) 0 =
      complexResidue (fun z ↦ (z - s) ^ n * g z) s := by
  unfold complexResidue
  congr 1
  funext r
  congr 1
  simp only [circleIntegral, deriv_circleMap]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← circleMap_sub_center s r θ, sub_add_cancel]

/-- Paper: Remark 8.2.1.2, p. 428. Two global sections with poles bounded by the full
divisor have the same retained coefficients exactly when their difference has poles
bounded by the truncated divisor. The order tests the punctured germ at a canceled pole.
Taking the second section to be zero gives the kernel.
Deviation: Global sections are represented by meromorphic functions in the norm-twist
coordinate on the component, as in `sLocalRelativePrincipalParts_lift`. -/
theorem sLocalRelativePrincipalParts_eq_iff {F : Type*} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (χ : PontryaginDual (SIdeleQuotient F S))
    (m : QuasiCharacter (SIdeleQuotient F S) → ℕ) (g h : ℂ → ℂ)
    (hg : MeromorphicNFOn g univ) (hh : MeromorphicNFOn h univ) :
    let c := quasiCharacterNormTwist (G := SIdeleQuotient F S) (sIdeleQuotientNorm F S)
      (isProperMap_sIdeleQuotientNorm F S).continuous
      ((⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp χ)
    let d := fun s : ℂ ↦ sLocalRhoPoleOrder (c s)
    let M := fun s : ℂ ↦ min (m (c s)) (d s)
    (∀ s, ↑(-(d s : ℤ)) ≤ meromorphicOrderAt g s) →
    (∀ s, ↑(-(d s : ℤ)) ≤ meromorphicOrderAt h s) →
      ((∀ s (k : ℕ), M s < k → k ≤ d s →
        complexResidue (fun z ↦ (z - s) ^ ((k : ℤ) - 1) * g z) s =
          complexResidue (fun z ↦ (z - s) ^ ((k : ℤ) - 1) * h z) s) ↔
        ∀ s, ↑(-(M s : ℤ)) ≤ meromorphicOrderAt (g - h) s) := by
  intro c d M hgd hhd
  refine forall_congr' fun s ↦ ?_
  have hg' : MeromorphicAt (g ∘ (· + s)) 0 :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.mpr
      (by simpa only [zero_add] using (hg (mem_univ s)).meromorphicAt)
  have hh' : MeromorphicAt (h ∘ (· + s)) 0 :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.mpr
      (by simpa only [zero_add] using (hh (mem_univ s)).meromorphicAt)
  have hgd' : ↑(-(d s : ℤ)) ≤ meromorphicOrderAt (g ∘ (· + s)) 0 := by
    simpa only [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add] using hgd s
  have hhd' : ↑(-(d s : ℤ)) ≤ meromorphicOrderAt (h ∘ (· + s)) 0 := by
    simpa only [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add] using hhd s
  have hsub : (g ∘ (· + s)) - (h ∘ (· + s)) = (g - h) ∘ (· + s) := rfl
  simpa only [hsub, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt, zero_add,
    Function.comp_apply, sLocalRelativePrincipalParts_residue_translate] using
    (relativePrincipalParts_stalk_eq_iff (d s) (m (c s)) _ _ hg' hh' hgd' hhd').symm

end RiemannMasullo
