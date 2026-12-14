module

public import RiemannMasullo.Ch08_SchauderBasesZeta.Sec4

/-! # Fourier-side moments in an absolute Paley–Wiener level -/

public section

open IsDedekindDomain MeasureTheory NumberField Set
open scoped ComplexOrder

namespace RiemannMasullo

/-- Paper: Definition 8.4.1.1, p. 464. Subtracting the indicated multiple of the
bump supported away from zero kills the integral of the first bump and preserves
its positive value at zero. The second bump supplies the positive integral coordinate. -/
theorem sLocalPW_fourierBump_moments {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (_hPic : Subsingleton (CommRing.Pic ((S : Set (HeightOneSpectrum (𝓞 F))).integer F)))
    (X : ℝ) (_hX : 0 < X) (u v : SchwartzBruhat (Multiplicative (SAdeleRing F S)))
    (_hu : tsupport u.val ⊆ Multiplicative.toAdd ⁻¹' interior (sLocalPWBox S X))
    (_hv : tsupport v.val ⊆ Multiplicative.toAdd ⁻¹' interior (sLocalPWBox S X))
    (_hu_nonneg : ∀ x, 0 ≤ u x) (_hv_nonneg : ∀ x, 0 ≤ v x)
    (_hu_pos : 0 < u (Multiplicative.ofAdd 0)) (_hv_away : Multiplicative.ofAdd 0 ∉ tsupport v.val) :
    let I := fun f : SchwartzBruhat (Multiplicative (SAdeleRing F S)) ↦
      ∫ x, f (Multiplicative.ofAdd x) ∂sAdditiveTamagawaMeasure F S
    let moments := fun f : SchwartzBruhat (Multiplicative (SAdeleRing F S)) ↦
      (f (Multiplicative.ofAdd 0), I f)
    0 < I v →
      let w := u - (I u / I v) • v
      moments w = (u (Multiplicative.ofAdd 0), 0) ∧ moments v = (0, I v) := by
  intro I moments hvI w
  have hv0 : v (Multiplicative.ofAdd 0) = 0 :=
    image_eq_zero_of_notMem_tsupport _hv_away
  have hv : moments v = (0, I v) := Prod.ext hv0 rfl
  let M := (sAdelePolarValues_isLinear (F := F) (S := S)).mk' _
  have hM (f : SchwartzBruhat (Multiplicative (SAdeleRing F S))) : M f = moments f :=
    Prod.ext rfl (sAdeleSchwartzFourier_apply_zero f)
  refine ⟨?_, hv⟩
  calc
    moments w = M w := (hM w).symm
    _ = M u - (I u / I v) • M v := by
      change M (u - (I u / I v) • v) = _
      rw [map_sub, map_smul]
    _ = (u (Multiplicative.ofAdd 0), 0) := by
      rw [hM u, hM v, hv]
      apply Prod.ext
      · change u (Multiplicative.ofAdd 0) - (I u / I v) * 0 = _
        rw [mul_zero, sub_zero]
      · change I u - (I u / I v) * I v = _
        rw [div_mul_cancel₀ _ hvI.ne', sub_self]

end RiemannMasullo
