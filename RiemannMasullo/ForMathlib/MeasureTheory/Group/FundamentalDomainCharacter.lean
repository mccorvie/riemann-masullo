module

public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure

/-! # Character orthogonality on a measurable fundamental domain -/

public noncomputable section

open MeasureTheory Set Function
open scoped Classical Pointwise

namespace RiemannMasullo

variable {G K : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- A quotient character integrates to zero on any measurable fundamental domain
of the kernel unless it is trivial. The integral of the trivial character is
the real measure of that domain. -/
theorem integral_character_fundamentalDomain (q : G →* K) (hq : Surjective q)
    [Countable q.ker] (μ : Measure G) [μ.IsMulLeftInvariant] {E : Set G}
    (hE : IsFundamentalDomain q.ker E μ) (ω : PontryaginDual K) :
    (∫ x in E, (ω (q x) : ℂ) ∂μ) = if ω = 1 then (μ.real E : ℂ) else 0 := by
  classical
  by_cases h : ω = 1
  · simp [h]
  rw [ite_eq_right_iff.mpr fun he ↦ (h he).elim]
  obtain ⟨k, hk⟩ : ∃ k, ω k ≠ 1 := by
    by_contra! h'
    exact h (DFunLike.ext _ _ fun k ↦ h' k)
  obtain ⟨g, rfl⟩ := hq k
  let f (x : G) : ℂ := ω (q x)
  have hinv (a : q.ker) (x : G) : f (a • x) = f x := by
    change (ω (q (a.val * x)) : ℂ) = _
    rw [map_mul, show q a.val = 1 from a.property, one_mul]
  have hI : (∫ x in E, f x ∂μ) = (ω (q g) : ℂ) * ∫ x in E, f x ∂μ := by
    calc
      _ = ∫ x in g • E, f x ∂μ := hE.setIntegral_eq (hE.smul_of_comm g) hinv
      _ = ∫ x in E, f (g * x) ∂μ :=
        (measurePreserving_mul_left μ g).setIntegral_image_emb (MeasurableEquiv.mulLeft g).measurableEmbedding f E
      _ = _ := by
        simp only [f, map_mul, Circle.coe_mul, integral_const_mul]
  have he : ((ω (q g) : ℂ) - 1) * (∫ x in E, f x ∂μ) = 0 := by rw [sub_mul, one_mul, ← hI, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (fun hh ↦ hk (Subtype.ext hh)))

end RiemannMasullo
