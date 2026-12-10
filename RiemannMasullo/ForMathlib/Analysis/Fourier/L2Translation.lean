module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Translation and the Fourier transform on `L²(ℝ)`

For `a : ℝ` write `τ_a v (x) = v (x + a)` for the translation of `L²(ℝ)`, realized as
`Lp.compMeasurePreserving (· + a)`. Its Fourier transform is `𝓕 (τ_a v) (ξ) = e(a ξ) 𝓕 v (ξ)` almost
everywhere, with `e(t) = exp(2π i t)` (`fourier_compMeasurePreserving_add_right_ae_eq`). The proof
checks the identity on Schwartz functions with `VectorFourier.fourierIntegral_comp_add_right` and
extends it by density, through the multiplication operator by `e(a ·)` on `L²`.

Consequently every operator on `L²(ℝ)` that acts on Fourier transforms by multiplication with a
fixed function commutes with all translations (`fourierMultiplier_comp_add_right`), and so does
the inverse of such an operator when it is a linear isometry equivalence
(`fourierMultiplier_symm_comp_add_right`).
-/

@[expose] public noncomputable section

open MeasureTheory Complex Filter
open scoped FourierTransform ENNReal SchwartzMap Real

namespace RiemannMasullo

/-- The Fourier integral turns translation into multiplication by a character:
`𝓕 (f (· + a)) ξ = e(a ξ) 𝓕 f ξ`. -/
theorem fourier_comp_add_right (f : ℝ → ℂ) (a ξ : ℝ) :
    𝓕 (fun x ↦ f (x + a)) ξ = (𝐞 (a * ξ) : ℂ) * 𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) f a) ξ
  simp only [Circle.smul_def, smul_eq_mul] at h
  have hin : (innerₗ ℝ) a ξ = a * ξ := by simp [mul_comm]
  rw [hin] at h
  exact h

/-- The character `ξ ↦ e(a ξ)` by which translation by `a` multiplies Fourier transforms. -/
private def translationSymbol (a : ℝ) : ℝ → ℂ := fun ξ ↦ (𝐞 (a * ξ) : ℂ)

/-- The character `e(a ·)` has modulus one, so it is essentially bounded. -/
private theorem memLp_top_translationSymbol (a : ℝ) :
    MemLp (translationSymbol a) ⊤ (volume : Measure ℝ) :=
  memLp_top_of_bound
    ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul continuous_id)))).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ by simp [translationSymbol])

/-- Multiplication by `e(a ·)` as a continuous linear operator on `L²(ℝ)`. -/
private def translationMultiplier (a : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2
    ((memLp_top_translationSymbol a).toLp (translationSymbol a))

/-- The multiplication operator by `e(a ·)` acts pointwise almost everywhere. -/
private theorem coeFn_translationMultiplier (a : ℝ) (r : Lp ℂ 2 (volume : Measure ℝ)) :
    (translationMultiplier a r : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ (𝐞 (a * ξ) : ℂ) * r ξ :=
  ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((memLp_top_translationSymbol a).toLp (translationSymbol a)) r).trans
    ((memLp_top_translationSymbol a).coeFn_toLp.mono fun ξ hξ ↦ by
      simp only [ContinuousLinearMap.mul_apply']
      rw [hξ]
      rfl)

/-- The identity `𝓕 (τ_a v) = e(a ·) 𝓕 v` as an equality in `L²`. -/
private theorem fourier_compMeasurePreserving_add_right_eq (a : ℝ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    (𝓕 (Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a) v) :
      Lp ℂ 2 (volume : Measure ℝ)) = translationMultiplier a (𝓕 v) := by
  set T := Lp.compMeasurePreserving (E := ℂ) (p := 2) (fun x : ℝ ↦ x + a)
    (measurePreserving_add_right volume a)
  have hT : Continuous T := (Lp.isometry_compMeasurePreserving _).continuous
  have hF : Continuous (𝓕 : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) :=
    ContinuousFourier.continuous_fourier
  refine DenseRange.induction_on (p := fun v ↦ 𝓕 (T v) = translationMultiplier a (𝓕 v))
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) v
    (isClosed_eq (hF.comp hT) ((translationMultiplier a).continuous.comp hF)) ?_
  intro f
  simp only [SchwartzMap.toLpCLM_apply]
  set g : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-a) f
  have hg (x : ℝ) : g x = f (x + a) := by
    simp [g, SchwartzMap.compSubConstCLM_apply]
  have hTf : T (f.toLp 2) = g.toLp 2 := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    refine EventuallyEq.trans ?_ (SchwartzMap.coeFn_toLp g 2 volume).symm
    have h := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
      (SchwartzMap.coeFn_toLp f 2 volume)
    filter_upwards [h] with x hx
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, hg]
  rw [hTf, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  refine (SchwartzMap.coeFn_toLp (𝓕 g) 2 volume).trans ?_
  refine EventuallyEq.trans ?_ (coeFn_translationMultiplier a _).symm
  filter_upwards [SchwartzMap.coeFn_toLp (𝓕 f) 2 volume] with ξ hξ
  rw [hξ, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have hgf : (g : ℝ → ℂ) = fun x ↦ f (x + a) := funext hg
  rw [hgf, fourier_comp_add_right]

/-- The `L²` Fourier transform of the translate `τ_a v = v (· + a)` is `e(a ξ) 𝓕 v (ξ)` almost
everywhere, where `e(t) = exp(2π i t)`. -/
theorem fourier_compMeasurePreserving_add_right_ae_eq (a : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 (Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a) v) :
      Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝐞 (a * ξ) : ℂ) * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  rw [fourier_compMeasurePreserving_add_right_eq]
  exact coeFn_translationMultiplier a _

/-- A Fourier multiplier on `L²(ℝ)` commutes with translations: if `U` multiplies the `L²` Fourier
transform of every vector by a fixed function `m`, then `U (v (· + a)) = (U v) (· + a)` for all `a`. -/
theorem fourierMultiplier_comp_add_right
    {U : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)} {m : ℝ → ℂ}
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (a : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    U (Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a) v) =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a)
        (U v) := by
  set T := Lp.compMeasurePreserving (E := ℂ) (p := 2) (fun x : ℝ ↦ x + a)
    (measurePreserving_add_right volume a)
  have h : (𝓕 (U (T v)) : Lp ℂ 2 (volume : Measure ℝ)) = 𝓕 (T (U v)) := by
    apply Lp.ext
    filter_upwards [hU (T v), fourier_compMeasurePreserving_add_right_ae_eq a v,
      fourier_compMeasurePreserving_add_right_ae_eq a (U v), hU v] with ξ h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    ring
  have h' := congrArg (𝓕⁻ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)) h
  simpa only [FourierPair.fourierInv_fourier_eq] using h'

/-- The inverse of a Fourier multiplier on `L²(ℝ)` that is a linear isometry equivalence commutes
with translations as well. -/
theorem fourierMultiplier_symm_comp_add_right
    (U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) {m : ℝ → ℂ}
    (hU : ∀ v, ((𝓕 (U v) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ m ξ * ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ)
    (a : ℝ) (w : Lp ℂ 2 (volume : Measure ℝ)) :
    U.symm (Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a)
        w) =
      Lp.compMeasurePreserving (fun x : ℝ ↦ x + a) (measurePreserving_add_right volume a)
        (U.symm w) := by
  apply U.injective
  rw [U.apply_symm_apply, fourierMultiplier_comp_add_right (U := U) hU, U.apply_symm_apply]

end RiemannMasullo
