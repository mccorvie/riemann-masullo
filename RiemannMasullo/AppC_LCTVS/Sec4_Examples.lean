module

public import RiemannMasullo.AppC_LCTVS.Sec4
public import Mathlib.Analysis.Distribution.TestFunction

/-!
# The Euclidean example of the Pettis–Weil formula

In Example C.4.4.6 the two coordinates of the additive plane carry Lebesgue measure.
The vertical axis is the subgroup, and the first coordinate parametrizes the quotient.
The example starts on p. 939 and the integral formulas appear on p. 940.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions

namespace RiemannMasullo.EuclideanWeil

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (g h : Fin 2 → 𝓓((⊤ : Opens ℝ), ℂ)) (v : Fin 2 → E)

/-- Paper: Example C.4.4.6, p. 939. The function on the plane is the sum of the two
separated scalar functions, each multiplying its corresponding vector.
Deviation: Throughout the example, indices `0, 1 : Fin 2` correspond to the printed indices
one and two. -/
def integrand (p : ℝ × ℝ) : E :=
  ∑ j, (g j p.1 * h j p.2) • v j

variable [TopologicalSpace E] [tAdd : IsTopologicalAddGroup E] [tSMul : ContinuousSMul ℂ E]
  [lc : PolynormableSpace ℂ E] [t2 : T2Space E]

include tAdd tSMul lc t2 in
/-- Paper: Example C.4.4.6, p. 939. At a point of the plane the two terms have
coefficients `g₁(x) h₁(y)` and `g₂(x) h₂(y)`. -/
theorem integrand_apply (x y : ℝ) :
    integrand g h v (x, y) = (g 0 x * h 0 y) • v 0 + (g 1 x * h 1 y) • v 1 := by
  exact Fin.sum_univ_two _

/-- Paper: Example C.4.4.6, p. 940. The first coordinate identifies the additive quotient
of the plane by the vertical axis with the real line. -/
theorem exists_quotientEquiv_fst :
    let H := (⊥ : AddSubgroup ℝ).prod (⊤ : AddSubgroup ℝ)
    ∃ e : ((ℝ × ℝ) ⧸ H) ≃ₜ+ ℝ, ∀ x y : ℝ, e (QuotientAddGroup.mk' H (x, y)) = x := by
  intro H
  let p := AddMonoidHom.fst ℝ ℝ
  have hker : p.ker = H := AddMonoidHom.ker_fst
  let e₀ := QuotientAddGroup.quotientKerEquivOfRightInverse p (fun x ↦ (x, 0)) fun _ ↦ rfl
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans e₀
  refine ⟨{ e with continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ _ ↦ rfl⟩
  · exact (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr continuous_fst
  · exact QuotientAddGroup.continuous_mk.comp (continuous_id.prodMk continuous_const)

section

private theorem hasPettisIntegral_smul_sum {X : Type*} [MeasurableSpace X]
    (v : Fin 2 → E) (μ : Measure X) (coeff : Fin 2 → X → ℂ)
    (hc : ∀ j, Integrable (coeff j) μ) :
    HasPettisIntegral (.positive μ) (fun x ↦ ∑ j, coeff j x • v j)
      (∑ j, (∫ x, coeff j x ∂μ) • v j) := by
  have htest (φ : StrongDual ℂ E) :
      (fun x ↦ φ (∑ j, coeff j x • v j)) = fun x ↦ ∑ j, coeff j x * φ (v j) := by
    funext x
    simp only [map_sum, map_smul, smul_eq_mul]
  have hi (φ : StrongDual ℂ E) (j : Fin 2) :
      Integrable (fun x ↦ coeff j x * φ (v j)) μ := (hc j).mul_const _
  refine ⟨fun φ ↦ ?_, LinearMap.ext fun φ ↦ ?_⟩
  · change Integrable (fun x ↦ φ (∑ j, coeff j x • v j)) μ
    rw [htest φ]
    exact integrable_finsetSum _ fun j _ ↦ hi φ j
  · change φ (∑ j, (∫ x, coeff j x ∂μ) • v j) =
      ∫ x, φ (∑ j, coeff j x • v j) ∂μ
    rw [htest φ, integral_finsetSum _ (fun j _ ↦ hi φ j)]
    simp only [map_sum, map_smul, smul_eq_mul, integral_mul_const]

private theorem testFunction_integrable (f : 𝓓((⊤ : Opens ℝ), ℂ)) :
    Integrable f (volume : Measure ℝ) :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

private theorem hasPettisIntegral_fibre_sum (g h : Fin 2 → 𝓓((⊤ : Opens ℝ), ℂ))
    (v : Fin 2 → E) (x y₀ : ℝ) :
    HasPettisIntegral (.positive volume) (fun y : ℝ ↦ integrand g h v (x, y₀ + y))
      (∑ j, (g j x * (∫ y : ℝ, h j y)) • v j) := by
  have hsum := hasPettisIntegral_smul_sum v (volume : Measure ℝ)
    (fun j y ↦ g j x * h j (y₀ + y))
    (fun j ↦ ((testFunction_integrable (h j)).comp_add_left y₀).const_mul (g j x))
  simp only [integral_const_mul, integral_add_left_eq_self] at hsum
  exact hsum

end

include tAdd tSMul lc t2 in
/-- Paper: Example C.4.4.6, p. 940. For every continuous linear functional, integrating the
translated fibre gives the sum of the two tested vectors weighted by `gⱼ(x) ∫ hⱼ`. -/
theorem integral_fibre_apply (x y₀ : ℝ) (φ : StrongDual ℂ E) :
    (∫ y : ℝ, φ (integrand g h v (x, y₀ + y))) =
      ∑ j, g j x * φ (v j) * (∫ y : ℝ, h j y) := by
  have hφ := LinearMap.congr_fun (hasPettisIntegral_fibre_sum g h v x y₀).choose_spec φ
  change φ (∑ j, (g j x * (∫ y : ℝ, h j y)) • v j) =
    ∫ y : ℝ, φ (integrand g h v (x, y₀ + y)) at hφ
  rw [← hφ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_right_comm (g j x) _ _

include tAdd tSMul lc t2 in
/-- Paper: Example C.4.4.6, p. 940. Any two representatives of the same vertical coset
give the same scalar fibre integral. -/
theorem integral_fibre_apply_eq (x y₀ y₁ : ℝ) (φ : StrongDual ℂ E) :
    (∫ y : ℝ, φ (integrand g h v (x, y₀ + y))) =
      ∫ y : ℝ, φ (integrand g h v (x, y₁ + y)) := by
  rw [integral_fibre_apply g h v x y₀ φ, integral_fibre_apply g h v x y₁ φ]

/-- Paper: Example C.4.4.6, p. 940. The descended function `fᴴ` in the quotient coordinate
has one coefficient `gⱼ(x) ∫ hⱼ` for each vector. -/
def fibreAverage (x : ℝ) : E :=
  ∑ j, (g j x * (∫ y : ℝ, h j y)) • v j

include tAdd tSMul lc t2

/-- Paper: Example C.4.4.6, p. 940. The descended value at `x` represents the Pettis
integral along the fibre through any representative `(x, y₀)`. -/
theorem hasPettisIntegral_fibre (x y₀ : ℝ) :
    HasPettisIntegral (.positive volume) (fun y : ℝ ↦ integrand g h v (x, y₀ + y))
      (fibreAverage g h v x) := by
  exact hasPettisIntegral_fibre_sum g h v x y₀

/-- Paper: Example C.4.4.6, p. 940. Integrating the descended function over the quotient
gives the vector with coefficients `(∫ gⱼ)(∫ hⱼ)`. -/
theorem hasPettisIntegral_quotient :
    HasPettisIntegral (.positive volume) (fibreAverage g h v)
      (∑ j, ((∫ x : ℝ, g j x) * (∫ y : ℝ, h j y)) • v j) := by
  have hsum := hasPettisIntegral_smul_sum v (volume : Measure ℝ)
    (fun j x ↦ g j x * (∫ y : ℝ, h j y))
    (fun j ↦ (testFunction_integrable (g j)).mul_const _)
  simp only [integral_mul_const] at hsum
  exact hsum

/-- Paper: Example C.4.4.6, p. 940. The same vector represents the Pettis integral of
the original function against the positive product of the two Lebesgue measures. -/
theorem hasPettisIntegral_prod :
    HasPettisIntegral (.positive ((volume : Measure ℝ).prod (volume : Measure ℝ))) (integrand g h v)
      (∑ j, ((∫ x : ℝ, g j x) * (∫ y : ℝ, h j y)) • v j) := by
  have hsum := hasPettisIntegral_smul_sum v ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (fun j (p : ℝ × ℝ) ↦ g j p.1 * h j p.2)
    (fun j ↦ (testFunction_integrable (g j)).mul_prod (testFunction_integrable (h j)))
  simp only [integral_prod_mul] at hsum
  exact hsum

end RiemannMasullo.EuclideanWeil
