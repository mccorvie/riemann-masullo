module

public import RiemannMasullo.Ch06_Complements.Sec2

/-! # The real-place periodization for the rational field

The stage `SAdeleRing ℚ ∅` is the real line in its unique infinite coordinate.
The empty set indexes only the finite places.
-/

@[expose] public noncomputable section

namespace RiemannMasullo

open IsDedekindDomain NumberField

local notation "A" => SAdeleRing ℚ ∅
local notation "E" => SchwartzBruhat (Multiplicative A)
local notation "Φ" => sLocalAdelicTheta ℚ ∅
local notation "L" => schwartzBruhatUnitTranslate (R := A) (-1)

/-- Paper: Example 6.2.2.1, p. 294. The only rational units at the stage
with no finite places are the two signs. -/
theorem ratEmpty_sUnit_eq_one_or_neg_one
    (u : (Set.integer ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)ˣ) :
    u = 1 ∨ u = -1 := by
  let R := (Set.integer ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)
  have hR : R = ⊥ := by simp only [R, Finset.coe_empty, integer_empty]
  let e : ℤ ≃+* R := Rat.ringOfIntegersEquiv.symm.trans
    ((Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 ℚ) ℚ)).symm.trans
      (Subalgebra.equivOfEq _ _ hR.symm)).toRingEquiv
  obtain ⟨v, rfl⟩ := (Units.mapEquiv e.toMulEquiv).surjective u
  rcases Int.units_eq_one_or v with rfl | rfl
  · exact Or.inl (map_one (Units.mapEquiv e.toMulEquiv))
  · exact Or.inr (Units.map_neg_one e)

/-- Paper: Example 6.2.2.1, p. 294. At a nonzero real argument the period
is the sum of the values at the argument and its negative. -/
theorem ratEmpty_theta_apply (f : E) (x : Aˣ) :
    Φ f x = f (.ofAdd (x : A)) + f (.ofAdd (-(x : A))) := by
  classical
  let R := (Set.integer ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    Set (HeightOneSpectrum (𝓞 ℚ))) ℚ)
  let term (u : Rˣ) := f (.ofAdd (sUnitEmbedding ℚ ∅ u * x).val)
  have hne : (1 : Rˣ) ≠ -1 := by
    intro h
    have h' := congrArg (fun u : Rˣ ↦ (u.val : ℚ)) h
    change (1 : ℚ) = -1 at h'
    norm_num at h'
  have hneg : sUnitEmbedding ℚ ∅ (-1 : Rˣ) = -1 := by
    apply Units.ext
    simp
  rw [sLocalAdelicTheta_apply]
  change (∑' u : Rˣ, term u) = _
  rw [tsum_eq_sum (s := {1, -1}), Finset.sum_pair hne]
  · simp only [term, map_one, one_mul, hneg, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul]
  · intro u hu
    exact (hu (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      ratEmpty_sUnit_eq_one_or_neg_one u)).elim

private theorem ratEmpty_thetaKernel_add_apply (f : E) (hf : f ∈ (Φ).ker) (x : A) :
    f (.ofAdd x) + f (.ofAdd (-x)) = 0 := by
  let w := Rat.infinitePlace
  let j := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
  let i := InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace
  let e : A ≃ₜ ℝ := ((Homeomorph.prodUnique _ _).trans
    (Homeomorph.piUnique fun v : InfinitePlace ℚ ↦ v.Completion)).trans i.toHomeomorph
  let r : A ≃+* ℝ :=
    { e.toEquiv with
      map_add' := fun a b ↦ map_add j (a.1 w) (b.1 w)
      map_mul' := fun a b ↦ map_mul j (a.1 w) (b.1 w) }
  have hd : Dense (Set.range (Units.val : Aˣ → A)) := by
    refine ((dense_compl_singleton (0 : ℝ)).preimage e.isOpenMap).mono fun y hy ↦ ?_
    have hy' : r y ≠ 0 := hy
    have hu := (isUnit_iff_ne_zero.mpr hy').map r.symm.toMonoidHom
    exact (r.symm_apply_apply y) ▸ hu
  have hsum : Set.EqOn (fun y : A ↦ f (.ofAdd y) + f (.ofAdd (-y))) (fun _ ↦ 0)
      (Set.range (Units.val : Aˣ → A)) := by
    rintro _ ⟨u, rfl⟩
    change f (.ofAdd (u : A)) + f (.ofAdd (-(u : A))) = 0
    rw [← ratEmpty_theta_apply]
    exact congrArg (fun g : C(Aˣ, ℂ) ↦ g u) (LinearMap.mem_ker.mp hf)
  have hc : Continuous (fun y : A ↦ f (.ofAdd y)) :=
    (continuous_schwartzBruhat_apply f).comp continuous_ofAdd
  exact hsum.closure (hc.add (hc.comp continuous_neg)) continuous_const (hd x)

/-- Paper: Example 6.2.2.1, p. 294. Vanishing of the period on the units
also gives twice the value at the additive origin equal to zero. -/
theorem ratEmpty_thetaKernel_two_mul_apply_zero (f : E) (hf : f ∈ (Φ).ker) :
    2 * f (.ofAdd (0 : A)) = 0 := by
  simpa only [neg_zero, two_mul] using ratEmpty_thetaKernel_add_apply f hf 0

/-- Paper: Example 6.2.2.1, p. 294. The kernel consists exactly of functions
that are odd on the whole additive real line. -/
theorem ratEmpty_mem_thetaKernel_iff_odd (f : E) :
    f ∈ (Φ).ker ↔ ∀ x : A, f (.ofAdd (-x)) = -f (.ofAdd x) := by
  constructor
  · intro hf x
    exact eq_neg_of_add_eq_zero_right (ratEmpty_thetaKernel_add_apply f hf x)
  · intro hf
    apply LinearMap.mem_ker.mpr
    apply ContinuousMap.ext
    intro x
    simp only [ratEmpty_theta_apply, hf, add_neg_cancel, ContinuousMap.zero_apply]

private theorem ratEmpty_negTranslate_apply (f : E) (x : A) :
    L f (.ofAdd x) = f (.ofAdd (-x)) := by
  rw [schwartzBruhatUnitTranslate_apply]
  change f (.ofAdd ((-1 : A) * x)) = _
  rw [neg_one_mul]

/-- Paper: Example 6.2.2.1, p. 294. For a kernel element, taking the
primitive to be half the function gives the prescribed single difference. -/
theorem ratEmpty_thetaKernel_half_difference (f : E) (hf : f ∈ (Φ).ker) :
    let h := (2 : ℂ)⁻¹ • f
    h - L h = f ∧ ∀ x : A,
      h (.ofAdd x) - L h (.ofAdd x) = (f (.ofAdd x) - f (.ofAdd (-x))) / 2 := by
  let h : E := (2 : ℂ)⁻¹ • f
  have hdiff (x : A) : h (.ofAdd x) - L h (.ofAdd x) =
      (f (.ofAdd x) - f (.ofAdd (-x))) / 2 := by
    rw [ratEmpty_negTranslate_apply]
    change (2 : ℂ)⁻¹ * f (.ofAdd x) - (2 : ℂ)⁻¹ * f (.ofAdd (-x)) = _
    rw [← mul_sub, div_eq_mul_inv, mul_comm]
  refine ⟨SchwartzBruhat.ext fun x ↦ ?_, hdiff⟩
  change h (.ofAdd x.toAdd) - L h (.ofAdd x.toAdd) = f (.ofAdd x.toAdd)
  rw [hdiff, (ratEmpty_mem_thetaKernel_iff_odd f).mp hf, sub_neg_eq_add, ← two_mul,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- Paper: Example 6.2.2.1, p. 294. Every difference by the negative unit
has zero period. -/
theorem ratEmpty_sub_negTranslate_mem_thetaKernel (h : E) :
    h - L h ∈ (Φ).ker := by
  refine (ratEmpty_mem_thetaKernel_iff_odd _).mpr fun x ↦ ?_
  change h (.ofAdd (-x)) - L h (.ofAdd (-x)) = -(h (.ofAdd x) - L h (.ofAdd x))
  simp only [ratEmpty_negTranslate_apply, neg_neg, neg_sub]

/-- Paper: Example 6.2.2.1, p. 294. The even functions representing the
class of a given function modulo the kernel consist of its half-sum alone. -/
theorem ratEmpty_even_representative_iff (f g : E) :
    ((∀ x : A, g (.ofAdd (-x)) = g (.ofAdd x)) ∧ (Φ).ker.mkQ g = (Φ).ker.mkQ f) ↔
      g = (2 : ℂ)⁻¹ • (f + L f) := by
  let e : E := (2 : ℂ)⁻¹ • (f + L f)
  have he (x : A) : e (.ofAdd x) = (f (.ofAdd x) + f (.ofAdd (-x))) / 2 := by
    change (2 : ℂ)⁻¹ * (f (.ofAdd x) + L f (.ofAdd x)) = _
    rw [ratEmpty_negTranslate_apply, div_eq_mul_inv, mul_comm]
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
  change (_ ∧ _) ↔ g = e
  constructor
  · rintro ⟨hg, hq⟩
    refine SchwartzBruhat.ext fun x ↦ ?_
    change g (.ofAdd x.toAdd) = e (.ofAdd x.toAdd)
    rw [he]
    have h := ratEmpty_thetaKernel_add_apply (g - f) hq x.toAdd
    simp only [SchwartzBruhat.coe_sub, Pi.sub_apply, hg] at h
    linear_combination (1 / 2 : ℂ) * h
  · rintro rfl
    refine ⟨fun x ↦ ?_, (ratEmpty_mem_thetaKernel_iff_odd _).mpr fun x ↦ ?_⟩
    · rw [he, he, neg_neg, add_comm]
    · change e (.ofAdd (-x)) - f (.ofAdd (-x)) = -(e (.ofAdd x) - f (.ofAdd x))
      rw [he, he, neg_neg]
      ring

end RiemannMasullo
